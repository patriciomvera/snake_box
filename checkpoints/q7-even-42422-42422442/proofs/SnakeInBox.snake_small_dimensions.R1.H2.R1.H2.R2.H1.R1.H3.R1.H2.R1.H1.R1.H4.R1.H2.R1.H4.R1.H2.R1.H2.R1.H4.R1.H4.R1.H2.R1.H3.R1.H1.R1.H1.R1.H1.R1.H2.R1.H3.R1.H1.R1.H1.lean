import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349643374616) (lf 57349) (lf 57349)) (node (lf 97318121824393) (lf 8707601870102859120652) (lf 97318121824393) (lf 97318121824393)) (lf 9003002018649834406084) (lf 2056315)) (node (node (lf 9597722763) (lf 131952670539816) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132547092496) (lf 846773497975144484) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1826975) (lf 3424537)) (node (node (lf 97317584773261) (lf 105565599039546) (lf 97317584773261) (lf 97317584773261)) (lf 12953559227) (lf 136905372803301) (lf 3490139)) (node (node (lf 156132396138508) (lf 127558315409512) (lf 156132396138508) (lf 156132396138508)) (lf 1044949476048404616) (lf 62129722695761) (lf 9150359758868735950864))) (node (node (node (lf 2483134469) (lf 8265096191712208519192) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 103364831592462) (lf 1400875) (lf 1400875)) (lf 1777815) (lf 68727732084845)) (node (node (lf 95117487743109) (lf 9298239969427482083368) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446778294416) (lf 1062952877561839658) (lf 864788446778294416) (lf 864788446778294416)) (lf 1892581) (lf 3195173)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 1432179870104240158) (lf 16040943819) (lf 3309929)) (node (node (lf 8191210140627843072142) (lf 1540179) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1495254455284219972) (lf 132507057660081) (lf 131951059927056))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 1098968479770247204) (lf 59926403964965) (lf 59926403964965)) (lf 14564368537) (lf 14093884496544365527102)) (node (node (lf 711647915559436422) (lf 1835104) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466517) (lf 13960183888) (lf 1466517) (lf 1466517)) (lf 15906709733) (lf 3309873)) (node (node (lf 1677910023) (lf 9372062984415078187066) (lf 1677910023) (lf 1677910023)) (lf 21475369008) (lf 139104396091565) (lf 3187075)) (node (node (lf 1008911880453030032) (lf 10738532360) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 8781650092016033906830) (lf 66528306045013) (lf 9372062961325334003728))) (node (node (node (lf 9740061028098951421956) (lf 9297996769550045495326) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 6936768500368374268044) (lf 130854501482606) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 2056403) (lf 3211529)) (node (node (lf 10035244958226898321416) (lf 136352327729216) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 2039961) (lf 15638257863) (lf 3522881)) (node (node (lf 10268893321) (lf 9372081002112122585152) (lf 10268893321) (lf 10268893321)) (lf 125358554259588) (lf 132507192058063) (lf 6862873421732043227152)) (node (node (lf 1384489) (lf 720654015100207116) (lf 1384489) (lf 1384489)) (lf 16175079633) (lf 8523817079) (lf 94568200896536)))) (node (node (node (node (lf 1106053) (lf 8855274908481676066840) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 846773496364531724) (lf 128104447402121) (lf 128104447402121)) (lf 9003002017000365523092) (lf 8523833451)) (node (node (lf 11476787339) (lf 116559507521576) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333628944) (lf 1062952877159186468) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 193520556818512) (lf 3391773)) (node (node (lf 114909770817673) (lf 131953878499386) (lf 114909770817673) (lf 114909770817673)) (lf 16980091067) (lf 16712081641) (lf 3408225)) (node (node (lf 19059081228) (lf 1004399484933111844) (lf 19059081228) (lf 19059081228)) (lf 647243) (lf 111225344864161882050265136) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 9298239960631389061144) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431499) (lf 738678309751390228) (lf 102815948431499) (lf 102815948431499)) (lf 1630359) (lf 1711436586065756268)) (node (node (lf 94567664820362) (lf 105564659515436) (lf 94567664820362) (lf 94567664820362)) (node (lf 1080969475564830864) (lf 936852088397889584) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 1990887) (lf 3162407)) (node (node (lf 5704458261) (lf 138555109113976) (lf 5704458261) (lf 5704458261)) (lf 140200686117023) (lf 9224444023324234301610) (lf 3342703)) (node (node (lf 123705863954585) (lf 1099000917376532542) (lf 123705863954585) (lf 123705863954585)) (lf 1695823) (lf 1085498367919390896) (lf 7084387473004291375120))) (node (node (node (lf 11208302727) (lf 139648580960286) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 11141382182) (lf 59926672416781) (lf 59926672416781)) (lf 2040025) (lf 1148555360443547838)) (node (node (lf 927828394254614662) (lf 2080894) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1548453) (lf 15973449838) (lf 1548453) (lf 1548453)) (lf 16443613413) (lf 3326259)) (node (node (lf 10671562903) (lf 9298086860234290741312) (lf 10671562903) (lf 10671562903)) (lf 12953575601) (lf 1080994218402152620) (lf 3416479)) (node (node (lf 1315106069726666756) (lf 90169080578056) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 5436465169) (lf 16980549875) (lf 86871619387416))) (node (node (node (lf 92918464454789) (lf 8855301933377975222302) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709974640019669132) (lf 13154648132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 2056347) (lf 3162383)) (node (node (lf 88520417992845) (lf 131955220676686) (lf 88520417992845) (lf 88520417992845)) (lf 34638576115755) (lf 16577781927) (lf 3457357)) (node (node (lf 14563877001) (lf 950349690455752712) (lf 14563877001) (lf 14563877001)) (lf 15503843527) (lf 1144046262788374758) (lf 86871082516496)) (node (node (lf 26940786663433) (lf 78074720927756) (lf 26940786663433) (lf 26940786663433)) (lf 1080987069898670224) (lf 17114783987) (lf 1245208)))) (node (node (node (node (lf 1204359) (lf 7600923333064909127704) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 936852085981970444) (lf 11342749833) (lf 11342749833)) (lf 974931) (lf 16980599019)) (node (node (lf 7453250302387237781643) (lf 9150422822457658785832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 846773498109362214) (lf 132503030833321) (lf 132503030833321)) (lf 1013431976714764448) (lf 3522845)) (node (node (lf 7674566190327676371080) (lf 113262583201856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139101174472877) (lf 7315742795) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 14966620196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 5436432453) (lf 132507192107241) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 7084306415907579953182) (lf 10000375941) (lf 10000375941)) (node (lf 128654404575370) (lf 846773496901402644) (lf 128654404575370) (lf 128654404575370)) (lf 8120901717) (lf 1139548161054703804)) (node (node (lf 17043571204107) (lf 139649520484396) (lf 17043571204107) (lf 17043571204107)) (node (lf 168232929935411) (lf 12617908272) (lf 168232929935411) (lf 168232929935411)) (lf 7315726437) (lf 3326247)) (node (node (lf 117108257235091) (lf 7822284280641524072506) (lf 117108257235091) (lf 117108257235091)) (lf 1144019871287689374) (lf 68727060930605) (lf 3178869)) (node (node (lf 123705863905425) (lf 16376389748) (lf 123705863905425) (lf 123705863905425)) (lf 100949364644900102929465358) (lf 16577880243) (lf 8265006115321614434320))) (node (node (node (lf 11208417415) (lf 116558836432926) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577771) (lf 1044931881311469616) (lf 130304007577771) (lf 130304007577771)) (lf 1007643) (lf 3162371)) (node (node (lf 44531361898509) (lf 131953878499386) (lf 44531361898509) (lf 44531361898509)) (lf 2007205) (lf 16443547813) (lf 3244351)) (node (node (lf 1253401) (lf 9298113881832055013440) (lf 1253401) (lf 1253401)) (lf 12953559201) (lf 1957999) (lf 3539325)) (node (node (lf 1026915284316102788) (lf 846773496096096264) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 7583965201) (lf 16980582645) (lf 7822131139562495524888))) (node (node (node (lf 11342651529) (lf 8855392005370522796062) (lf 11342651529) (lf 11342651529)) (node (lf 26941055115281) (lf 15839002732) (lf 26941055115281) (lf 26941055115281)) (lf 16980353237) (lf 3326223)) (node (node (lf 97316511015049) (lf 131956428636256) (lf 97316511015049) (lf 97316511015049)) (lf 103916399583387) (lf 66527500754985) (lf 3539279)) (node (node (lf 221195) (lf 1044951121154342920) (lf 221195) (lf 221195)) (lf 15638143173) (lf 1144045712696983758) (lf 9150296708473952649232)) (node (node (lf 57727649128485) (lf 103364831576076) (lf 57727649128485) (lf 57727649128485)) (lf 1745107) (lf 1693419988264583272) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 9150449835259330035736) (lf 1409359877) (lf 1409359877)) (node (lf 15637815465) (lf 104463000387596) (lf 15637815465) (lf 15637815465)) (lf 974871) (lf 17114816699)) (node (node (lf 139277) (lf 8855301938875533361192) (lf 139277) (lf 139277)) (node (lf 106114751733905) (lf 12617826342) (lf 106114751733905) (lf 106114751733905)) (lf 876645) (lf 3473695)) (node (node (lf 7674638256168252833928) (lf 138551351017536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244511) (lf 16846266603) (lf 3342691)) (node (node (lf 105014031999119) (lf 1044957720908464176) (lf 105014031999119) (lf 105014031999119)) (lf 7315529797) (lf 132507192074417) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 9371702681051725103134) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 792723705108496420) (lf 26941055131685) (lf 26941055131685)) (lf 8120901657) (lf 1139544861982818492)) (node (node (lf 87420906365067) (lf 1523770) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308986035) (lf 12617924658) (lf 16308986035) (lf 16308986035)) (lf 7315693637) (lf 3326251)) (node (node (lf 14295408773) (lf 9371810782835944980538) (lf 14295408773) (lf 14295408773)) (lf 175926223028272) (lf 132507057873069) (lf 3424633)) (node (node (lf 1008894837821472912) (lf 81372987424776) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8781650092566125297862) (lf 68727597867123) (lf 9371810759746200797200))) (node (node (node (lf 79790579942186610048679940) (lf 139648580960286) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 104466222415934) (lf 97318390243469) (lf 97318390243469)) (lf 2056413) (lf 3318163)) (node (node (lf 26939175837705) (lf 113262583201856) (lf 26939175837705) (lf 26939175837705)) (lf 1581209) (lf 7047274535) (lf 3408193)) (node (node (lf 1261056275853262856) (lf 9298239982621621616704) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 1613893) (lf 13503521126143666995278) (lf 3506559)) (node (node (lf 15436415143) (lf 12617580552) (lf 15436415143) (lf 15436415143)) (lf 14027448465) (lf 16980549861) (lf 9297870665461944008728))) (node (node (node (lf 2885804043) (lf 94569274638376) (lf 2885804043) (lf 2885804043)) (node (lf 35737416572945) (lf 91270471270436) (lf 35737416572945) (lf 35737416572945)) (lf 778271) (lf 3391763)) (node (node (lf 114910844559503) (lf 136355548954736) (lf 114910844559503) (lf 114910844559503)) (lf 9224227824150620029082) (lf 136905372803303) (lf 3490133)) (node (node (lf 10671579275) (lf 1004407180440879124) (lf 10671579275) (lf 10671579275)) (lf 15638077577) (lf 62129856946225) (lf 7084306408210998558736)) (node (node (lf 11342766245) (lf 10738565132) (lf 11342766245) (lf 11342766245)) (lf 64327135043605) (lf 1693419988130267224) (lf 102264782405656))))) (node (node (node (node (node (lf 90117) (lf 138548666662936) (lf 90117) (lf 90117)) (node (lf 128104984289447) (lf 6494019602851450667020) (lf 128104984289447) (lf 128104984289447)) (lf 8117540287063797563540) (lf 8523849851)) (node (node (lf 10403029131) (lf 139649252048936) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333661736) (lf 8560081973902582349860) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1843297) (lf 3490073)) (node (node (lf 114909770817677) (lf 113262180548666) (lf 114909770817677) (lf 114909770817677)) (lf 106115557187757) (lf 16175145189) (lf 3539291)) (node (node (lf 19059130388) (lf 1310803) (lf 19059130388) (lf 19059130388)) (lf 1044953874766020744) (lf 62129722695729) (lf 9371720687753653223440))) (node (node (node (lf 4630618117) (lf 8855392002071987912728) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966965354539) (lf 96766553096206) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 2023635) (lf 1711436586065756268)) (node (node (lf 774698310208405636) (lf 9372062974519473537064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564863656) (lf 1098981674580869162) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1925349) (lf 3227941)) (node (node (lf 1677893651) (lf 138553498501216) (lf 1677893651) (lf 1677893651)) (lf 1432213954964701214) (lf 16040943787) (lf 3342697)) (node (node (lf 8191210140077751713934) (lf 1728700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1495239061718728716) (lf 132506789224625) (lf 136349106503696))) (node (node (node (lf 2617368583) (lf 131951999451166) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 11007164452) (lf 59926403964941) (lf 59926403964941)) (lf 1843417) (lf 14093884494345342271550)) (node (node (lf 927820697673220230) (lf 1966192) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 2007219) (lf 15570796648) (lf 2007219) (lf 2007219)) (lf 16443580645) (lf 3162419)) (node (node (lf 2080563219) (lf 7822347334334842257472) (lf 2080563219) (lf 2080563219)) (lf 12953575613) (lf 139104127590573) (lf 3219847)) (node (node (lf 1315106069726691365) (lf 6125057697579801018376) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 1712209) (lf 13724918087124272316500) (lf 9372080975723843518480))) (node (node (node (lf 92918464454791) (lf 9371783745845017919518) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488486564) (lf 134153036365940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1728667) (lf 3227913)) (node (node (lf 10035389073414974177288) (lf 138551351017536) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16711688345) (lf 15638257831) (lf 3547567)) (node (node (lf 88520954912905) (lf 9298276019115222040654) (lf 88520954912905) (lf 88520954912905)) (lf 1695943) (lf 140203907735759) (lf 7084234350616960499728)) (node (node (lf 26940786663461) (lf 7674485122781442850828) (lf 26940786663461) (lf 26940786663461)) (lf 15101206673) (lf 16712130803) (lf 94568200896536)))) (node (node (node (node (lf 1138821) (lf 9150422813661565763608) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 8707655913298387664908) (lf 11879653541) (lf 11879653541)) (lf 974937) (lf 8523833403)) (node (node (lf 13624270987) (lf 123156577386536) (lf 13624270987) (lf 13624270987)) (node (lf 91882494649641645356941328) (lf 12617809956) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 123709622460577) (lf 3440925)) (node (node (lf 114910844559497) (lf 136351925076026) (lf 114910844559497) (lf 114910844559497)) (lf 139100906021037) (lf 16175145129) (lf 3440993)) (node (node (lf 1302559) (lf 1004407181514620964) (lf 1302559) (lf 1302559)) (lf 614411) (lf 13577312605488510795824) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 9298275989428408090648) (lf 10000343173) (lf 10000343173)) (node (lf 129205167038635) (lf 103364831641620) (lf 129205167038635) (lf 129205167038635)) (lf 2023575) (lf 208915598835820)) (node (node (lf 94567463469188) (lf 138550008840236) (lf 94567463469188) (lf 94567463469188)) (node (lf 8855301943827363070096) (lf 1044938479454978096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1990891) (lf 3211559)) (node (node (lf 5704425477) (lf 139654620758136) (lf 5704425477) (lf 5704425477)) (lf 140200551866527) (lf 1941613) (lf 3457393)) (node (node (lf 106113677910161) (lf 14966833214) (lf 106113677910161) (lf 106113677910161)) (lf 61028331806735) (lf 1085498367650955440) (lf 9150422809263519252496))) (node (node (node (lf 13355786375) (lf 102265185058846) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 103365502828586) (lf 59926403915789) (lf 59926403915789)) (lf 1777817) (lf 1148555359906676926)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (node (lf 1548437) (lf 16376103028) (lf 1548437) (lf 1548437)) (lf 15906676933) (lf 3359035)) (node (node (lf 10268893319) (lf 9371873836529263165504) (lf 10268893319) (lf 10268893319)) (lf 12953575585) (lf 1135039063399415980) (lf 3441021)) (node (node (lf 11611218085) (lf 6494001586253917896712) (lf 11611218085) (lf 11611218085)) (lf 62127843434513) (lf 16443662549) (lf 86871619387416))) (node (node (node (lf 9731907717) (lf 9150449838557864919070) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488437388) (lf 1044949473497514064) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9224371956932425629850) (lf 3211535)) (node (node (lf 97316511015053) (lf 123159530176596) (lf 97316511015053) (lf 97316511015053)) (lf 11585104751532957909018) (lf 15503777959) (lf 3490125)) (node (node (lf 7969714099905612644488) (lf 1004392885984198664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 15637995717) (lf 1080995317913796814) (lf 86871082516496)) (node (node (lf 57727649128487) (lf 846758103201513484) (lf 57727649128487) (lf 57727649128487)) (lf 696403) (lf 17114783975) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 7822284261949826400280) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 1062952875548573708) (lf 15637749925) (lf 15637749925)) (lf 679959) (lf 16980598971)) (node (node (lf 1155085) (lf 9297996775047603634216) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 8560081975002093977638) (lf 106114751766673) (lf 106114751766673)) (lf 1013431976714698912) (lf 3359007)) (node (node (lf 7674638247921714299016) (lf 116561118134336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16980091053) (lf 7315742763) (lf 3539297)) (node (node (lf 105014166282395) (lf 1004399485067329574) (lf 105014166282395) (lf 105014166282395)) (lf 5436432397) (lf 132507192107217) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 7822176178857304195102) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204810) (lf 96766955749396) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 5973385241) (lf 1139548161054572732)) (node (node (lf 43432789811215) (lf 9150422824656682041388) (lf 43432789811215) (lf 43432789811215)) (node (lf 168232929878034) (lf 107763951239216) (lf 168232929878034) (lf 168232929878034)) (lf 7047258181) (lf 3162411)) (node (node (lf 14295408787) (lf 8855301948771138011194) (lf 14295408787) (lf 14295408787)) (lf 1144019871287689374) (lf 7584194605) (lf 3342709)) (node (node (lf 123708011454617) (lf 720652915320127496) (lf 123708011454617) (lf 123708011454617)) (lf 131405666967695) (lf 16846315699) (lf 8855301925681393827856))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 11812470832) (lf 95119232770189) (lf 95119232770189)) (lf 12765696389844098957338) (lf 3252619)) (node (node (lf 26939175854089) (lf 136351925076026) (lf 26939175854089) (lf 26939175854089)) (lf 2007189) (lf 15369543845) (lf 3277119)) (node (node (lf 1261021641035644936) (lf 9371900858127027437632) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557105825) (lf 69826572574799) (lf 3359103)) (node (node (lf 1368103) (lf 8560081958509419560968) (lf 1368103) (lf 1368103)) (lf 62128917192721) (lf 16712114405) (lf 8264852997332330070040))) (node (node (node (lf 6198790635083801870468) (lf 9150666011339979096094) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 35737416605713) (lf 16375873652) (lf 35737416605713) (lf 35737416605713)) (lf 794719) (lf 3375377)) (node (node (lf 114908697059465) (lf 136354475212896) (lf 114908697059465) (lf 114908697059465)) (lf 105015911276715) (lf 66528037642281) (lf 3375445)) (node (node (lf 483355) (lf 1044957718224109576) (lf 483355) (lf 483355)) (lf 15637979273) (lf 1974385) (lf 9297870661063897497616)) (node (node (lf 57727112224777) (lf 855771899526365196) (lf 57727112224777) (lf 57727112224777)) (lf 1990867) (lf 1693419988264583256) (lf 136349643374616)))) (node (node (node (node (lf 2483101701) (lf 9298023787849274884120) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 129751768203276) (lf 128104984289417) (lf 128104984289417)) (lf 1777875) (lf 16846315707)) (node (node (lf 3020038157) (lf 9371810772940340330536) (lf 3020038157) (lf 3020038157)) (node (lf 132504104607913) (lf 846773498377797674) (lf 132504104607913) (lf 132504104607913)) (lf 876647) (lf 3490079)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 69823350956091) (lf 15906726091) (lf 3178857)) (node (node (lf 8191075032088930599054) (lf 14966718512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 5436383245) (lf 132507191877809) (lf 113259361976336))) (node (node (node (lf 13221798021) (lf 1294366) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 103365100175396) (lf 26941055131661) (lf 26941055131661)) (lf 15101272277) (lf 2089087)) (node (node (lf 87420906365063) (lf 1572928) (lf 87420906365063) (lf 87420906365063)) (node (lf 133053390676114) (lf 12752224318) (lf 133053390676114) (lf 133053390676114)) (lf 7315693605) (lf 3178801)) (node (node (lf 954846693886673028) (lf 9150666026733141884986) (lf 954846693886673028) (lf 954846693886673028)) (lf 21475369022) (lf 139104127639725) (lf 3449251)) (node (node (lf 1008911880453079192) (lf 792721504474628104) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8191291231262545068174) (lf 66528306159701) (lf 9371954874934276915216))) (node (node (node (lf 9739988966106397196292) (lf 7084387480700872769566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 107764757299268) (lf 130304007577765) (lf 130304007577765)) (lf 1810587) (lf 3350935)) (node (node (lf 44531361882121) (lf 116561118134336) (lf 44531361882121) (lf 44531361882121)) (lf 2040001) (lf 7449927719) (lf 3440961)) (node (node (lf 1261056275853246472) (lf 9372026958916594040896) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 15369674949) (lf 140203907735787) (lf 5829855753602429288464)) (node (node (lf 126455112851590) (lf 107761266884616) (lf 126455112851590) (lf 126455112851590)) (lf 132506252353743) (lf 16980549845) (lf 92369177608216))) (node (node (node (lf 2885902347) (lf 1376296) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446953) (lf 6494019616045590200356) (lf 62126769446953) (lf 62126769446953)) (lf 1843423) (lf 3178773)) (node (node (lf 88520417976457) (lf 138555109113976) (lf 88520417976457) (lf 88520417976457)) (lf 9224227824150619963546) (lf 16175145191) (lf 3539285)) (node (node (lf 12550660251) (lf 14966489108) (lf 12550660251) (lf 12550660251)) (lf 15638143113) (lf 62129856913489) (lf 94567664025616)) (node (node (lf 92919941079177) (lf 6272631652368769122316) (lf 92919941079177) (lf 92919941079177)) (lf 12544308436063486623812) (lf 16712130793) (lf 105563317338136))))) (node (node (node (node (node (lf 90119) (lf 139648178307096) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 846770197829599244) (lf 11342766217) (lf 11342766217)) (lf 9003002018649834406036) (lf 8389615723)) (node (node (lf 11476770955) (lf 102265856147496) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 8707655926492527198244) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1585320401457315920) (lf 3522841)) (node (node (lf 114910844559501) (lf 116560715481146) (lf 114910844559501) (lf 114910844559501)) (lf 139101174472891) (lf 132506789388457) (lf 3318163)) (node (node (lf 19059130380) (lf 1826976) (lf 19059130380) (lf 19059130380)) (lf 1044953874766004360) (lf 62129722499121) (lf 1179664))) (node (node (node (lf 2483200005) (lf 9150539907251877609496) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966025822218) (lf 12617629710) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 2023647) (lf 208915598884980)) (node (node (lf 79174300680324) (lf 1409068) (lf 79174300680324) (lf 79174300680324)) (node (lf 1080961228892078224) (lf 12617859114) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1990885) (lf 3309861)) (node (node (lf 5704425491) (lf 139653010145376) (lf 5704425491) (lf 5704425491)) (lf 106115691405471) (lf 16846250155) (lf 3162479)) (node (node (lf 88521357598865) (lf 1540191) (lf 88521357598865) (lf 88521357598865)) (lf 1495254455284219916) (lf 1085498367919587536) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 136350046027806) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 103365234393126) (lf 26941055082509) (lf 26941055082509)) (lf 16711950553) (lf 140204310388927)) (node (node (lf 927828394321764490) (lf 2031736) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685041829) (lf 1099008064067895404) (lf 12685041829) (lf 12685041829)) (lf 15638241477) (lf 3227955)) (node (node (lf 2080563207) (lf 8855365002464456196160) (lf 2080563207) (lf 2080563207)) (lf 106115691421873) (lf 1135039063399416036) (lf 3375485)) (node (node (lf 10773348923201055662084) (lf 6493992579054663139336) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 6510223439) (lf 139104933028083) (lf 6198817661073102192664))) (node (node (node (lf 9731907719) (lf 7600923336363444011038) (lf 9731907719) (lf 9731907719)) (node (lf 8707655931444491223180) (lf 1540256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2056395) (lf 3293449)) (node (node (lf 10035389090457605750796) (lf 139650862661696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 136352328122520) (lf 16577847527) (lf 3375437)) (node (node (lf 10805780617) (lf 9150593983432754987092) (lf 10805780617) (lf 10805780617)) (lf 1892551) (lf 140203773485263) (lf 8855121781696298680336)) (node (node (lf 22542605918217) (lf 8707502790911056789516) (lf 22542605918217) (lf 22542605918217)) (lf 16174948497) (lf 17114800375) (lf 6862963498122637312024)))) (node (node (node (node (lf 1204357) (lf 9297996766251510611992) (lf 1204357) (lf 1204357)) (node (lf 97318121808009) (lf 96766418878476) (lf 97318121808009) (lf 97318121808009)) (lf 729111) (lf 17114833147)) (node (node (lf 11476885643) (lf 138549740404776) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766697) (lf 127554355527716) (lf 106114751766697) (lf 106114751766697)) (lf 1013431976714764496) (lf 3473693)) (node (node (lf 114910844690577) (lf 138550948364346) (lf 114910844690577) (lf 114910844690577)) (lf 12953559213) (lf 9150666052579048063144) (lf 3473761)) (node (node (lf 10551960965571011592206) (lf 1044951123033391140) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 15772278987) (lf 13577312605488242360368) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 9372080980121890029592) (lf 11074084997) (lf 11074084997)) (node (lf 102266125508746) (lf 10738630676) (lf 102266125508746) (lf 102266125508746)) (lf 9076798002143725928598) (lf 139104664527037)) (node (node (lf 94567664820356) (lf 139649520484396) (lf 94567664820356) (lf 94567664820356)) (node (lf 1466419) (lf 1062952877964492848) (lf 1466419) (lf 1466419)) (lf 133056612319460) (lf 3227943)) (node (node (lf 10182981044251920580612) (lf 139654889193596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 105565935583390) (lf 8389501035) (lf 3482023)) (node (node (lf 123705863954577) (lf 15571083368) (lf 123705863954577) (lf 123705863954577)) (lf 100949364644900102929465414) (lf 1085497268139327664) (lf 9371783738148436525072))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 11409817642) (lf 97318390292645) (lf 97318390292645)) (lf 1007691) (lf 1148553160883421374)) (node (node (lf 9346855575561) (lf 116560715481146) (lf 9346855575561) (lf 9346855575561)) (lf 2007229) (lf 15906676901) (lf 3391803)) (node (node (lf 10671546515) (lf 8855392024062220468288) (lf 10671546515) (lf 10671546515)) (lf 106115691323553) (lf 1135037413930598572) (lf 3473789)) (node (node (lf 15369314469) (lf 8560036922513145774088) (lf 15369314469) (lf 15369314469)) (lf 7584096337) (lf 139104933028069) (lf 6862900447727854010392))) (node (node (node (lf 10268844169) (lf 9298023791147809767454) (lf 10268844169) (lf 10268844169)) (node (lf 1450033) (lf 13959954512) (lf 1450033) (lf 1450033)) (lf 15101305045) (lf 3244303)) (node (node (lf 114908697059469) (lf 131955623329876) (lf 114908697059469) (lf 114908697059469)) (lf 11585104751532957843482) (lf 9076870068535266164902) (lf 3359055)) (node (node (lf 1269787) (lf 950356287525617672) (lf 1269787) (lf 1269787)) (lf 15638077637) (lf 1144046262788374734) (lf 6862900443329807499280)) (node (node (lf 57727112241161) (lf 81373255860236) (lf 57727112241161) (lf 57727112241161)) (lf 942163) (lf 1144050661371822310) (lf 105563317338136)))) (node (node (node (node (lf 80273610948740) (lf 8265006119719660945432) (lf 80273610948740) (lf 80273610948740)) (node (lf 128104447385737) (lf 1098981672567603212) (lf 128104447385737) (lf 128104447385737)) (lf 974919) (lf 17114816755)) (node (node (lf 1140957195) (lf 7600923341861002149928) (lf 1140957195) (lf 1140957195)) (node (lf 132504104607917) (lf 96768163708966) (lf 132504104607917) (lf 132504104607917)) (lf 1013431976446263456) (lf 3408159)) (node (node (lf 7674638256168252850316) (lf 131954281152576) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1135012671898730668) (lf 7449960491) (lf 3162467)) (node (node (lf 88521357582479) (lf 1044957720237375526) (lf 88521357582479) (lf 88521357582479)) (lf 5033730061) (lf 132507192107185) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 9150341752166807830558) (lf 13221601413) (lf 13221601413)) (node (lf 128655344099466) (lf 1062952876085444628) (lf 128655344099466) (lf 128655344099466)) (lf 8120967257) (lf 1139548160517701820)) (node (node (lf 9961376916589078724614) (lf 9371783753541599313964) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1378164162030886930) (lf 127555160834096) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 7047258149) (lf 3195179)) (node (node (lf 10268876933) (lf 9150449853951027707962) (lf 10268876933) (lf 10268876933)) (lf 139650863194270) (lf 8389500973) (lf 3252619)) (node (node (lf 123708011454609) (lf 846753704886501384) (lf 123708011454609) (lf 123708011454609)) (lf 131405532717199) (lf 9224480056519836713138) (lf 9150449830861283524624))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 103366039699506) (lf 130303739125925) (lf 130303739125925)) (lf 1810643) (lf 3260675)) (node (node (lf 44531361898505) (lf 138550948364346) (lf 44531361898505) (lf 44531361898505)) (lf 1098981675118133396) (lf 1892455) (lf 3350935)) (node (node (lf 10330573011789929414664) (lf 8855446067257749012544) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953460897) (lf 69826438291535) (lf 3383707)) (node (node (lf 1324114368224616454) (lf 96766150443016) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 15101206735) (lf 16712114389) (lf 8855148807692109463576))) (node (node (node (lf 1006739467) (lf 9298239963929923944478) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 6494001601647080685604) (lf 62126769446957) (lf 62126769446957)) (lf 778319) (lf 3457297)) (node (node (lf 97317584773263) (lf 138553498501216) (lf 97317584773263) (lf 97317584773263)) (lf 7010609527555859234970) (lf 108807751488355205487820840) (lf 3391829)) (node (node (lf 3959676955) (lf 14966390792) (lf 3959676955) (lf 3959676955)) (lf 15638143185) (lf 62129856946281) (lf 92368640737296)) (node (node (lf 57727649128457) (lf 1062937482385784844) (lf 57727649128457) (lf 57727649128457)) (lf 1728659) (lf 13872496543863466164312) (lf 138548666662936)))) (node (node (node (node (lf 4630585349) (lf 9371810764144247308312) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 134149814779916) (lf 15637749897) (lf 15637749897)) (lf 1777863) (lf 16846250171)) (node (node (lf 368653) (lf 8855364989270316662824) (lf 368653) (lf 368653)) (node (lf 132503030800529) (lf 8707655929791062081578) (lf 132503030800529) (lf 132503030800529)) (lf 942187) (lf 3522847)) (node (node (lf 82814444134824463330082835) (lf 131955220676686) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 69823350956063) (lf 15906726059) (lf 3211625)) (node (node (lf 8191210140627843104918) (lf 1004407182454145074) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7315529741) (lf 132507057856721) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 102265185058846) (lf 1105927) (lf 1105927)) (node (lf 59926672416811) (lf 882795697656070180) (lf 59926672416811) (lf 59926672416811)) (lf 1777877) (lf 14093884496544902529118)) (node (node (lf 113810124972175) (lf 1687630) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548467) (lf 1062957276816310340) (lf 1548467) (lf 1548467)) (lf 7852564517) (lf 3211569)) (node (node (lf 1237015) (lf 9298239979323086733370) (lf 1237015) (lf 1237015)) (lf 175926223028272) (lf 139104396091621) (lf 3473785)) (node (node (lf 1008911880453079184) (lf 103364831543304) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 8781650092566125297806) (lf 68727597867109) (lf 9372026932528314974224))) (node (node (node (lf 9740061023700435124228) (lf 8855274911780210950174) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 127555966599272) (lf 130304007577741) (lf 130304007577741)) (lf 2056415) (lf 3547567)) (node (node (lf 44533509398541) (lf 123158187999296) (lf 44533509398541) (lf 44533509398541)) (lf 1384601) (lf 16040927463) (lf 3473729)) (node (node (lf 10268893333) (lf 9298276011418640646208) (lf 10268893333) (lf 10268893333)) (lf 14295801989) (lf 132507192090831) (lf 83572547584016)) (node (node (lf 126455112851590) (lf 114358336749576) (lf 126455112851590) (lf 126455112851590)) (lf 123709085573265) (lf 9298276040563618513108) (lf 92369177608216))) (node (node (node (lf 5033517067) (lf 105564391079976) (lf 5033517067) (lf 5033517067)) (node (lf 62125695639569) (lf 846770199440212004) (lf 62125695639569) (lf 62125695639569)) (lf 1827023) (lf 3293461)) (node (node (lf 97316510998665) (lf 139654620758136) (lf 97316510998665) (lf 97316510998665)) (lf 9224218816401005428890) (lf 132506789404841) (lf 3359067)) (node (node (lf 12550627475) (lf 122606553661476) (lf 12550627475) (lf 12550627475)) (lf 1044953874766020804) (lf 62129856913457) (lf 94567664025616)) (node (node (lf 128104447402149) (lf 6493992581253686394892) (lf 128104447402149) (lf 128104447402149)) (lf 12544182333624451366932) (lf 16712016089) (lf 113259898847256))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7084387477402337886232) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15637749927) (lf 8707628891700623392780) (lf 15637749927) (lf 15637749927)) (lf 9002984002601856041108) (lf 8389615675)) (node (node (lf 13624254603) (lf 105564391079976) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161333661712) (lf 96768029491236) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 193520556818520) (lf 3375389)) (node (node (lf 97317584773257) (lf 123157785346106) (lf 97317584773257) (lf 97317584773257)) (lf 12685107373) (lf 16712016101) (lf 3375457)) (node (node (lf 156132396138508) (lf 1004393987374891044) (lf 156132396138508) (lf 156132396138508)) (lf 1663051) (lf 62129454063665) (lf 102264245534736))) (node (node (node (lf 4630814725) (lf 9150593950447406153752) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965346314) (lf 9002866869972572291086) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 2023623) (lf 208915598884972)) (node (node (lf 774698310208405636) (lf 102266124582956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564863632) (lf 882808892869345328) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1925351) (lf 3326245)) (node (node (lf 1677893637) (lf 138554572243056) (lf 1677893637) (lf 1677893637)) (lf 140200686117051) (lf 15772246187) (lf 3285391)) (node (node (lf 106113677910169) (lf 1827004) (lf 106113677910169) (lf 106113677910169)) (lf 1495254454881517580) (lf 1085498367919587504) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 138549069316126) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 936839992696242214) (lf 59926672416805) (lf 59926672416805)) (lf 15101272217) (lf 1148555360443678942)) (node (node (lf 927828394321764486) (lf 2064508) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443138213) (lf 15839232108) (lf 16443138213) (lf 16443138213)) (lf 15638241445) (lf 3309875)) (node (node (lf 10268893331) (lf 9150512907644345892928) (lf 10268893331) (lf 10268893331)) (lf 106115691421857) (lf 9298240007368016167084) (lf 3391869)) (node (node (lf 1315106069458231300) (lf 8560027915313891016712) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 7583965263) (lf 16712114419) (lf 6346391613663047041048))) (node (node (node (lf 10268778631) (lf 7822284265248361283614) (lf 10268778631) (lf 10268778631)) (node (lf 8707709976289488486540) (lf 12751994942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1663131) (lf 3358987)) (node (node (lf 79724190736521) (lf 116562057658446) (lf 79724190736521) (lf 79724190736521)) (lf 1531963) (lf 16040911015) (lf 3391821)) (node (node (lf 14563942553) (lf 9372081032898448162936) (lf 14563942553) (lf 14563942553)) (lf 1630343) (lf 140203773452495) (lf 9150269686876188377104)) (node (node (lf 57727112241189) (lf 9002650696090946486284) (lf 57727112241189) (lf 57727112241189)) (lf 132506252353681) (lf 16712130791) (lf 9371720692151699734552)))) (node (node (node (node (lf 1138823) (lf 9371783742546483036184) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 882808890453426188) (lf 128104984289445) (lf 128104984289445)) (lf 680007) (lf 16980599027)) (node (node (lf 13624500363) (lf 139649252048936) (lf 13624500363) (lf 13624500363)) (node (lf 97318390276241) (lf 130852890460196) (lf 97318390276241) (lf 97318390276241)) (lf 8302034753247350751392) (lf 3490077)) (node (node (lf 6493974569610265067656) (lf 139650460008506) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16980123837) (lf 7449976939) (lf 3490145)) (node (node (lf 10551960982613777399830) (lf 1044957720103157796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 128656686538890) (lf 13577312604388730732592) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 92369580261406) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107691) (lf 846770198366470164) (lf 128655344107691) (lf 128655344107691)) (lf 6510288981) (lf 1139548161054703836)) (node (node (lf 1171471) (lf 102266124582956) (lf 1171471) (lf 1171471)) (node (lf 168229171781650) (lf 1098981674983522352) (lf 168229171781650) (lf 168229171781650)) (lf 1876069) (lf 3309863)) (node (node (lf 10268876947) (lf 7600923351756606799930) (lf 10268876947) (lf 10268876947)) (lf 139650863194298) (lf 8389533805) (lf 3506545)) (node (node (lf 123708011454623) (lf 15839518828) (lf 123708011454623) (lf 123708011454623)) (lf 100948774286038799349235726) (lf 7852679219) (lf 7600923328666862616592))) (node (node (node (lf 11208351879) (lf 113260301500446) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292621) (lf 103365905481776) (lf 97318390292621) (lf 97318390292621)) (lf 614427) (lf 9408965512754617893054)) (node (node (lf 26939175854093) (lf 123157785346106) (lf 26939175854093) (lf 26939175854093)) (lf 1351829) (lf 16443547845) (lf 3211583)) (node (node (lf 10671546503) (lf 9150539929242110165056) (lf 10671546503) (lf 10671546503)) (lf 12953559217) (lf 1135039063399366828) (lf 3506557)) (node (node (lf 15369347237) (lf 91268592222216) (lf 15369347237) (lf 15369347237)) (lf 6510223377) (lf 139104933028053) (lf 7084261376612771282968))) (node (node (node (lf 11342585993) (lf 9371810767442782191646) (lf 11342585993) (lf 11342585993)) (node (lf 35737416605737) (lf 15570567272) (lf 35737416605737) (lf 35737416605737)) (lf 16980386013) (lf 3293455)) (node (node (lf 88520417992841) (lf 138552693194836) (lf 88520417992841) (lf 88520417992841)) (lf 11585104749883086422042) (lf 1908841) (lf 3457359)) (node (node (lf 253979) (lf 1004399483054063624) (lf 253979) (lf 253979)) (lf 14027366537) (lf 1144046262788341966) (lf 7084261372214724771856)) (node (node (lf 26940786647049) (lf 792721504743063564) (lf 26940786647049) (lf 26940786647049)) (lf 679955) (lf 2039929) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 8855301930079440338968) (lf 872488965) (lf 872488965)) (node (lf 11879653513) (lf 12617613324) (lf 11879653513) (lf 11879653513)) (lf 581655) (lf 17114816747)) (node (node (lf 3020038157) (lf 8265006128515753967656) (lf 3020038157) (lf 3020038157)) (node (lf 132503030833297) (lf 1044938478783889446) (lf 132503030833297) (lf 132503030833297)) (lf 843877) (lf 3440927)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564735) (lf 16040960235) (lf 3309923)) (node (node (lf 105014166282383) (lf 14966636582) (lf 105014166282383) (lf 105014166282383)) (lf 7315480589) (lf 132507192074449) (lf 102264245534736))) (node (node (node (lf 11074183301) (lf 9297915704756752678942) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 12617678868) (lf 1417261) (lf 1417261)) (lf 6510288921) (lf 9335178535360133824700)) (node (node (lf 9961593089371192508422) (lf 9372062976718496792620) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12550824083) (lf 134152230699056) (lf 12550824083) (lf 12550824083)) (lf 7852630117) (lf 3244331)) (node (node (lf 14295441557) (lf 9298023806540972556346) (lf 14295441557) (lf 14295441557)) (lf 1581121) (lf 139104396091627) (lf 3408249)) (node (node (lf 864779649745617040) (lf 720654014831771656) (lf 864779649745617040) (lf 864779649745617040)) (lf 131405532684431) (lf 2007157) (lf 9298023783451228373008))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 11946688562) (lf 130303739125901) (lf 130303739125901)) (lf 1810635) (lf 3293443)) (node (node (lf 44533509398543) (lf 139650460008506) (lf 44533509398543) (lf 44533509398543)) (lf 1581225) (lf 7449944167) (lf 3375425)) (node (node (lf 1261056275853262868) (lf 9150666030031676768320) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 869299194305052832) (lf 13503584177088541573222) (lf 3408255)) (node (node (lf 11275657350) (lf 855787292420718600) (lf 11275657350) (lf 11275657350)) (lf 16174948559) (lf 139104664461525) (lf 9150296712871999160344))) (node (node (node (lf 2885787659) (lf 9298275992726942973982) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672337) (lf 8560036937906308562980) (lf 62125695672337) (lf 62125695672337)) (lf 1040479) (lf 3522833)) (node (node (lf 114909770817679) (lf 139653010145376) (lf 114909770817679) (lf 114909770817679)) (lf 9224227824150620029098) (lf 13282160193960349040680) (lf 3424597)) (node (node (lf 10671579283) (lf 14966423564) (lf 10671579283) (lf 10671579283)) (lf 14564335753) (lf 62129856946257) (lf 92368640737296)) (node (node (lf 97318121824421) (lf 1098966279404814348) (lf 97318121824421) (lf 97318121824421)) (lf 1744981) (lf 1693419988264484952) (lf 139648178307096)))) (node (node (node (node (lf 1409392645) (lf 9150512885654113337368) (lf 1409392645) (lf 1409392645)) (node (lf 8560081976655523119240) (lf 792721504877281294) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 2023641) (lf 2072701)) (node (node (lf 95117487743115) (lf 8855446054063609479208) (lf 95117487743115) (lf 95117487743115)) (node (lf 132504104607889) (lf 882808892466692138) (lf 132504104607889) (lf 132504104607889)) (lf 1594336947366314084) (lf 3178789)) (node (node (lf 7748434236364146507923) (lf 131955623329876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823216705567) (lf 16846282987) (lf 3228009)) (node (node (lf 8191210140627843104910) (lf 14966734898) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7315431437) (lf 132507057856689) (lf 123154966773776))) (node (node (node (lf 1006706695) (lf 105563719991326) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 936838893184614436) (lf 24741897609229) (lf 24741897609229)) (lf 16711885013) (lf 14093884496544902398014)) (node (node (lf 113810124955787) (lf 1736788) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466533) (lf 13154877508) (lf 1466533) (lf 1466533)) (lf 6778560549) (lf 3244337)) (node (node (lf 2080579607) (lf 9298276008120105762874) (lf 2080579607) (lf 2080579607)) (lf 175926223028272) (lf 132507057823917) (lf 3506553)) (node (node (lf 8265006124671624741008) (lf 1044923083607834632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8781650092566125265038) (lf 68727597867093) (lf 9298275985030361579536))) (node (node (node (lf 9740061028098951421958) (lf 9150422816960100646942) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130303739076749) (lf 129754989854828) (lf 130303739076749) (lf 130303739076749)) (lf 1826971) (lf 3178761)) (node (node (lf 44533509398537) (lf 131954281152576) (lf 44533509398537) (lf 44533509398537)) (lf 2039977) (lf 16577798375) (lf 3506497)) (node (node (lf 10805780631) (lf 9372062987713613070400) (lf 10805780631) (lf 10805780631)) (lf 125908377182341) (lf 140203907735783) (lf 83572547584016)) (node (node (lf 15436406918) (lf 134149546344456) (lf 15436406918) (lf 15436406918)) (lf 132505178595473) (lf 2023543) (lf 7822176175558769311768))) (node (node (node (lf 80396297311661228071944203) (lf 123156577386536) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62126769446929) (lf 8707628904894762926116) (lf 62126769446929) (lf 62126769446929)) (lf 2089183) (lf 3408153)) (node (node (lf 114908697043081) (lf 139654889193596) (lf 114908697043081) (lf 114908697043081)) (lf 9224227823600260169882) (lf 16712016103) (lf 3391835)) (node (node (lf 12550627467) (lf 122606687879206) (lf 12550627467) (lf 12550627467)) (lf 972891882010476680) (lf 62129856716849) (lf 8855211853688846254096)) (node (node (lf 11879653543) (lf 846766899294666764) (lf 11879653543) (lf 11879653543)) (lf 12544308436063486623764) (lf 1121531563521933528) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p19883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f02202c5db0809307609f81569837015c0ac477d81321df260cc1210305305e225806d0232045c04080ab006a00c41bf8c15885205aa603c5f70aa6301c39e46f98e221be233bc6e30ced1bb63aa86ec9827184c18485d10c65028e01480a2982311bc0adc47b0352111c248415382b610340a94c0f88a2060a606c15718172eec36d4b9587e22e52604c09907920392601c4731805301e2c6872b8e5a1caa2f3c099031113e62f384f90bfd2f662398bd8980b11fc2f28648964b0fc423885db16492e562e78b94979f10cc5e7440587e211c4202470f979a1b7e38787110dbe0d02601cb8717992f665ec8bcc97eb181c2f08bf4980304a40c14b5d88f22d725f8c3f108091d1e5f8874696b70c6409f833b16b62dca5ffcb750db12fd618f8ad788ee2b5a573c43917e91a0604c868115ce06025fec43907d604a42df83ff17f72f7c2f94b7b88ee2dea5f3c3eb02522f9a5fcc139026600525fbc4710c6d2f2e239860317952fd60ab86830be52fce343818497e31d2439b4bef8d1e1c443a74bed825204fc5b64ad795ae063a5e8c47f17a12fae22c845b05f12fa61f58be78b7e0ffa5f2c4390b7e2e425f1c5e106362dea34dc69b031d2f861d980c4979311ec5e44bdf95d21cda5b1c473086a2d8a366c7490d992f7639b85f297b717a42f584ac97b32e1419f4bd788f60f84221848c8dc31b8c37046ef8e5a1bba5eac1290b7e2db25e9c087089e06125e8c60d0c912cde2ed8b36979f04a40ab4bcd886a121a5e5c63f1702121a5e4c3e709252f1e240832b15a1101609b840497730c145dc4bc389022f0a5e2c42508562f0e1928ad0972b11c420246938dae1b7c3aa87110d261c3c5ca818e96770fc459d4bc196fa04fc389818f0d3b1b8c34e4bbf886e2df40ab8bbd8e162eee39d86808bc7179c2f184ac96bb2d740c74bb98c2618ca5dbc6df0e221c3c2434ba788ee2e9a5dac47f06520674234864897172e2c3494bb38c2e18542564b8387e618542da469b8d362e0c19e4bb188fe1864195864e975f02f41dd4bad87e210125d5c093030910061f8840097531c443874b478a2e16445a34ba7886e2e965c38486974705cc0c14ba1830619fe344867e96af05bc09f8b57031d2e7e0a78b9d86ce10b25cdc46f0c65173628085cc973302a45cbc099142d2e5620684869727171c2e984ac972304a45b3c3eb16cd2e3e3038624971b156c2af84ac96d711dc5b54b8b8eaa1c1a5b5c4870e0e1d54349875316d52db621983eb16d92e265678b8786762e163878b838e221b7a5c0c70716ff1d543a94b7d886e121a5bdc63f0ea61d5436b833a96d311ec5b44b7986c60e0a5bbcae10c492dd63a4874696e711e418c8175031d1bde39d86f696e30fac21783ff15d62b3a5b7c7470e921d5a5b6c3ff02ae1bd637a87490cfd2dae0c784190c7d2da62228b5e96cf0ffc37b873b0d16060a5b2c4dd0c8d2d8e312848715c32b843a345cd8bca11fc27c84ad0c2e156c32345c58b8a17342564b6195c6060a344c7490d112d7e23784908e7f1c3c388873e96bb0cec5adc6930eaa1b5a5acc6030c492d5e0c186930eaa1a1a2a7c47b0a9d2d5601381c496a710e40ac4b51810a2c0a354c05d0d521d0432f44eb89d613a42164b4f8a4615a2029c4eb00a51a0e39f87110d052d3604280a296971b0c34f4b49898214325a3c4c10a912d1607580a2963b2c74350462d8c5a13242a640ad899218ca054c0a9001602b2585c4e70a462c2c0ef4b438a3a08ba5a0c51516792cfe2718203163d2bd620e841f15e92cf603c8224967711b42024b39811208c259bc4710c65020e04180aa966b0d9c00a4b338d422c741414733887a10b2029c05303b9196e32d87328e3f1cd438f4b3182fe05f400a4b2f8d6e194c58046518ca2001a596c0cf05012cae0be82f896531aa43a086bb05012c9e58a8288964b10f4202467b8cf61b0e3a086c28d0b056432ec65d0d092c8e36287350d6d18c631884590c712c8626e850c963f013c0ed4b1d8e861af2356c7410d51194e32986ac8e33127c32d87189637151458cc5190a3611aa58bc283162b1aa43a086ba96271aac35ac7430d692c360fb8b1303a212842518b0c9627002400581db094e08c2588c51d04612c3e08d82ae8cfb04b432cc6590cf91ace3a086b2961b076c585c00f04612c2601d84d303a11a8e39a86a2960f12ec01281c8960b149c04782329607148c118454f88da10ec247454b8a96128c2a74b018086075257fc7550d25031e265862e818b031400780c695fb010457dc4d903a92be6047846a95ef17842fb833f0e721cec36d4af588f6122c323846507712bce23d844307c6123a4e3c1eb03c6271a1dfc47d077d2bc6042824f01452bbe1b8836b08592bb6291856a8c3b1494118461b8c3a186c2564ad595aa068c1c2c17900290e061c2841d0701147e290851f08d52bae3848ae98e921bd2048c17901212b9e39d868a95cb06042428ae38d122b863a4870895bf0e241d14add888611ec1ea8adb08ae12321dfc363077d2b6e1b1847b07aa0eea56cc6190c9515be29182348adb15bc253856c95af18fc34d87110eb10bde0b982ea85e30bc4046823285eb0bdc23482f495ab05340bb81a295a714ec2a184ac95a305ec0ce4acf88e610bc2434087879e0e8a041c083010e11aa566c0310149) (ReplayFast.packedGroup 6 0x110c1f0849499ef17845fe4cf58956152233cc6790e9d33ce30b864e99e314d4313450b8a160f941c04cef8a8209aa674cce919e233bc54d4cf1847209145024cef847e2822674ca8119d229f2676c239048e2a82675c241155933a611d89fe997720ec18f88b8904310d441049658a82098a410c43108722082412c825086e2592261c4c31975339e11c84be99cb17843d34cd78bc2335a671c5e1100933862f089248c3b0be430e82f499bf002c1184cdd827e2152249c3db0925336e12b8b10995302146544cd9845612b266bc4310b7e2fea66ac4430921287e35a86bc93c305cc0c249b793c226dc06c8a1e99a70f4c2444cc5998a1c5a668c6490c9617a46278b8d199f17643184b6f8c060c7c5c78b6f0c7d33362a885a699970c3c3184cc980ae054a663c5bf0be5331638486890305330e333868699832dd43124cbf8112005265ec1290e7532ee260863096db04a45b64cb982522d860b78b6116f932de5718b7c996b16842464cb388ae1232658c0850461314e0248c52995f10ac0d14cad8a4e023c1184cab8bc217ca654c4a30461329e28b84ac994b186417c4ca389e617e263ec44f07492ace0ba8c7c8acf2acc1fc8a328acb159c2b284ac994305bc0c747598dd61d6264fc6070ccd32763438aff0dda3216642818c993730242bc83a499332ea42434c978c32193a64ac3630771324e22683a4830705bc0c14c4f8a7a313a648c3890ccd323e20f842b02d5309661283fe991b013c0ef46378c260c2431b4c8b8a22199a644c0e907752e2e5c58484990f1834535c5e50c8d291e09e818c89a7134c1b04a3f94d6291c0f38a3e990b105c1d74c83862e15443274c818a2e152263fc4dd0ad52fee5fd83fe98fb0c7c61f4c7b8102029a63cc42b033931de05781a298eb0e94639c6e90d1931ae30185e118d531c61958c6f8c321922377c6ef0d312e760268b9c98db10642f94c6b8aa618f2071c0af01c531a6228863e8e8710ec3a14c678c06178431e4c6582f6068a581c0891605318e305851f8bc218fa1dac51f076a0e3a630c36307752f2e2f08bca98bf111424a4c5d888a1232623c13f02de0632311c6030c452bae2df8acf15d60fea618c48702de1c1c57f818c97032e042434c2595d21c242434bf58e1212125efc14d00292f762f086030c7d2f360cd817b065d2efe3a58624976f2f7c1fd4b6d886616fc1ff8b6d15d210645ee4b1d838a2c741454b9f87120eba5abc48515d60ffa5aac14d023d2bf627381de8caf195c37e4ae597761c0c21c8c25179d2b56173831481df03bc034872c938f183432343ad87120eb23aac36306f9012e025842c8e930484203474388da12323a0c6ed0dc91cee2398bbe8e7311cc5db473588f22d5a349c4730d251cb62408ad48e5311cc57247278896311a392c17517e91c8e0ba8c30897f12fc5aa471788e62f3238ac481173d1c460f489c68e0b07b457e419188f206421d7c475075d0ffe1f583fe87f70fac1fd448988e6122231fc4770c7d063623c818c8c8311dc320463d88ee18f21d6c47507590ec623a83b08cf31c4433c468f8e221a3a331c7350cc51a863a186a08dd31cb437446758e5a19d2381c73b0e7119563a48654823b1d2408e46e78e921b9a333c7550ccd01fe3aa807e8d971d5436546d58daa1ca2380c6d50e4519be382866e8ccb1c1433246d38e4e1b4a24fc741093d19463a086508dff1d0439246698e8219a224fc715093d1bf638b849e88a71c0c22946798e02114a333c6fd08a5195637f8452823b19e408e407f8cce01fa003c655000d063e23c818e98b710dc242c4730909190e23b864296cb11fc5b24c37889630da56cc4e715d916d623f8ad887eb0fcc2da411f87ea047a249c47b0925124623d8490891f11ec247448d88f61232204c3f10811100e1f88402880f0fc420343bb88fa0eea24ac47b09290ef623e83bc877311f41dc43c188fa0f02327c47f0c9d191e23f86468c9711fc32541a1890206820cdc48103352b462408ad0833b12040ce419f8902067a324c47f0c91193623f864c980b18346024b838bd22e0a586c24d161931660a3816a834712040d146858d0a1c4a62bc44918ab14242ff4c53805201ca628c4a90a192d962f58b64989f14dc5ed46398a7a176431c4c4d8e9e1bae38886ea98971be43a74b7d88e62df205dc0b9017600525f3c43917cd13861c0837f098613842864c4982922f1a243c473090d311e1f2806d02d610a41c14c458c0e2d8a621cba102a52fd609f8bf48d07056434185f68b1317fc31784ef0a561622620c2cb0c6530fe23c813f031d30f60948ba28e1f11cc3874c3b8242054a307c6110c1e12b25decbbd02a50ce661183388dc71c4c5d186918dc61a4261cc31b174d30de0a481a500da05aa5d2c60b06362e942058b7a97c711dc3058be28ea71d5423b87530c7d2d7e23d8b5e974b11cc18d8ba48d8b1cd43624c358bc21cfe39f85f69867182c5b5c173063e2b5e5b5840d08162b5a618c4350c160c7c5b54baf89020d8c1ec8bae880b110420243fd87d60ff2617c099030930b6221847b092212341f181b6985711ec248848d18530f9c0db4c2782522db2609c46f18251a6e23c869a984b10642fb4c238d121b62610c46f17ad19ce3768672972b10fc5ca4c1f84f60cfa32bc0070e0a195a5e0c16f08f2)) (q (ReplayFast.packedGroup 6 0x26b2199c33708fe12041998d7b1355267e0198d489333128c0e84995810a08b24bbc4c7106300cc0e844bd81ea0312111c515044500864c2833708f612046bf8985066e26544cd8d79004106fe27181d8804325dc19b81bf12ea005c4d580211062269c212c2c905960af4166899112f6267c4d885af023612f415a8b4b038d008619b89ab1b1e269c19b81bf12ea25dc22f845d084a0b2415e82cd13220fd417f80211332092c4d741bf88f612040b28107037d266628e81f303ca26b44cb84e3098212b2010c9770042269c16582bd059a25ec4cf89b1023616bc25e8d96932b25dc4c28337134e25e423d8481059226441228879135206ea4c7c4c7042a00b40e849898412265202cc6a50cca01624c0c6650d4925fe33480b692e708ec6a8496b92d625cc0f7898e92d707c44b5497d83c225f40f181f112fe26544c0496f931225bc0f989989b33266c4d4c985132205940f78974933b0c7c480498b8a2608924bcc48108fe269c1868307066608dc16482cb057a0b346c7898b135225e44ce84bd004a16bc08d8d9783921a7c36182b28d0704fc341496b83ea25aa6cac4e703b1364e15f82f89b23013c0eb4d8f9af611fc2408d8b11c9363641f88d901661e226c5c83b1b130c7445d4d8786320c6c4244d858092076a6c1c04903ad360650f8286932b01244c9c4e303b5261e4c98d81130e07c44ca4d8183d6078c4c74993931226640f389929aff0b740dd4d7b890235ec6bec31d0636212a6bdc47f119135e623f8481066920e60dd8984906311fc240883910620c7c44d483988fe120418c831b107135de465883f063e23925b5c60716d535ae0208d6a9aeb080402484e703b535ce28a82249ae315f46b7c4d709ed35b60218d6b89b607526b4c47d08fe16442b64d678a2a352a57dc04315f53596044856e9ac705bc0c04d618cc61afa6afc7010d61352e03c8d4b050135762738b1e9ab708e46acc01b0389355e28e82511671355626b8d549aa301dc6a84d55896a34546a9c0210389354628a82851a97287c1124b15850a2c540ea4d4780ee0892696c02901ce34b269ec5170a89158621f84710b9e10021b4c56106d20ee2693c06d0e4e05ac281842906c20dfa5e8c04f03bd2aee5c3848695732824540824b1559272e1178235010a09aa4e2c51d099a09542a449c384a600cc05544e189c207c40f581f5138513864e281f303ce272a05fc60d061e1384251864b17a217a42f58ab905ae34f41ab842708561764319863108ae116c2378ad3189e15ac16c88a5017e2aec5a88a759a4e2ac24e2ca751389349e5458245142d02fe0dc8d27034602fc1184d3d85a218c428b8d4a95730c3c5e885eb0bd2138455c8ad3199d322604c878e9573322455c8d46991313846a8860d061e192c2ca8cce95731384251830f17a217ac213860d0c9608dc6448c4f099218cc22b8d3d157202a269ec30f1912132425184cd1aa634f45454d538c1a0c3c3198457046e2f442f584270c962ce42b583bb1a9e354616b82a49a9f04345324c89861e333a55ccc890ad51386270830f17a218343258bdb0a2e18c41618ab89a8f0a4c45241c383ce070a6a1c4cd0c61349e05482a519d13226075810507752aee1ab8ce902063222008c009002204ea270c60d061e0ab45e8864b1576138431a863117d617646a38d43117113865e885eb0c1a192c60284e105ae3532270c2d717a21384306864b0a2e2aec156830f180a349c17a8ac31a8622144858c4f09e624226a6c5911691349e6938d3482c7058c0394d4b899a2f6a6a4c4cd03a113861878bd10bd217ac30684e115a618d2270c30f17a217ac2f484e115a63516168863089c318343258bd109c2145c2a18bda89c30c3c2378bd10bd2107c306864b180a18c42ec8d4517b62e342b2852304c609a41468293005200d41f484e09a8b0c3c1568beb0c1a192c6a2826304d6148c04282349a8b0a3414a82931a89351e2918bda9a8b2f442f58c05061e34e431885d908e20d8423785e9084e107c306864b0aca0fa41be4b57885e2d5a55dc30f1575350e1748aa49a8319dc3894d3f834e067269eca17047e2a9269dc1b316bd34e6261850c9a6f025c3d545d7819e03745c5818c818f11c42eb80c708012fd65718184960b1a245fa42f1960a148c178846a9a6b148c1174a7583da29d2646c43509e61cfc24345ed89ce323226fc4df0bd9338e31d8ce3100134ce325864d0bd62eca698c329017534be01a8d2d810202925e9c7090dce1a245e94d2b810a02921a1c34314c934a6251856a83bf077c2f584e70c9d349e17a82f902fe08c20abc43902ad349621d846d09211d661c48553074a1d6431e4d2386a21242690c27713dd347e22c845b05f500c60188035080502ee0a680ba9a3b130410f40bb81760e160a681a1033e053c1c24d1b97b6193268cc06900c6005268bc0810185345627b8d138e021a9a285c1ab064a0d5a0bbc17b033d01be037850a829b05dc0a6819c9a230f9408c4b5582ee2d52687c5f30e8e18aa686c4f700ba1c8633287209a170ecc1f44d0980520292683c389076131e62a0863497bf053c5ef4bb598f2124420f84211769341622183e3070531e622d8459065231e41948648999b14ac6664d03883e1922680c44307c6125267fc16f187d33f62a0863099f714bc303862699f3) (q (ReplayFast.packedGroup 6 0x1e84484840f07aa2472098c16f0cf6241436381310a9d1b1e48f8c3f0f3904c6223815108da04dc2018bad0b6e172c1b7813105760b3429386c6920b0f8c2a7890515ee247a3bec27f06790abe33d8447137a05bc157877d0929051e1ac81468efb27dc1f380a90efa27e2157c447092a0fdc2df843116ce049415749f7860e2992157c2e70bde0f8c1578a63060e02a44fb877d813a1df2157cd4d05860b441668a551476297c15786c30d3e14d458349bd9a4a22fa363ca55137a28ac587811b003219f633e86c69ba3025c0c2427584ea0d022b1c0310149124e249856307b6115c22c83b9084e191a61fc52f01320f440c2868d0d221ba43a88c3e95ef05bc18c8af719f609b43a2874f15fe1a3c0c88185015e024c08a467b866e17bc33d843916b6060c0938a65057a0b341648a5714e6290c58785bd0d861a7c0e381e105c919ee53282bd05960b341648a57145a29cc521811b0b7e16e4012812d0cf60aca1d1c38918e60e8a0c1cc1d0cfe060a28fc4350a3e1c1c2434c6d82de06140c683410126369a206c40d18d936ae6d58b5c96472c8c1124dcf8cce37361cb86268743189c22683a09b972fbc0c24dc987ca16b24e0ca53138207bc5214dc78bbe31ba64ec0b3071232740c24dc584fe1e126d5c6db081a36aa6e1c09904fe061461183409b8309ec1a04dbf87ce125263ac09918ea30ba6dec359070136ee18c833a973f178464643c5878a2e7a6d4c3891b5136e621883fa871f0e3c2354a23941a27540668a22969b094c5a64db78b2a191a6d3c0af1b4d36d63068db3865a19226d8c5d90b9212b26d7c175063236bc2068b5c9b5f0c640ba833b16ba36ac36d49f58a6627d26d6c44315f30f5424645f189e617c2293c319171e2ffc19d438f8c322be417d8527071d368e13f834095bf0f2456f438782ea0c645c7874515fe0ed41c38da303212f7618e8bdc881f02cc1c4847902ea0c643038191081e1a5420986549b571c0c6364af786322bda1d3cc4d074d36a61e483ae9b4336841d34da784da043a59dc43b16753696221836307aa0dfa456c27311592bd61e8809b0a660e92249c56307b6124c57a848c881f11e420746ef971a191a207c38901660f24377818d081e195434a4da3815e2b6a6d0c3590b6e26ba6cfc23915151aa638280410d51367613783408c4b16fc3124d9b8bd6193a6ccc60d18f1365e1c486ed0cce103c1d64d8f89d60772253c4a1094d2fee2188bfa9b0f01140604d1180da3442269c03b09a534e65b28d388d07015c3414d7f83ae076402884ea8e6714cc13b809b14150d9e1b3873299eb129467a42338a3a08ca2c7c4f30b1d35f62188be89af7094468f45f98e0617e2253c4a70a892b9e09f8ae69af3011403944ab894612ac2ee44d189a209644184d4d9a9a129425585448f3711e43cd4d5b84520bea6a8c52b04cd0f7e1ef83bc9a9b13242ee44cf899e0df26a4cae1171d14e629c84ac98c70c7c63140e380aa038a311c5bf0a6a188a69fc53501360e9269dc0bd033d0f061b183c099e734f4679854495f311fc30c8af905f5349e29a862a993f13bc1c147478e8e17c262cc319121d218e6be8d8710c52bde67d8bff06790cfe18e833f081a2bda377c3890166063437783ae8a3f2bfc5bf851e987f324c313433f8bc20c7419f869b0dae11443a94c158a5e18aa28fc31d0a3e114461f4bb795fe2dfc0c884510a3d1cbe21c85f68d0710e434146eb8dd61cba553c4fd0a0a2eca2c5c5e112350286299858a813f027c0508014826311040988c58828f10c45db411f856e051c08f4a31954e2abc1fc8a30883b107460a4c0787060dfc262836080c31784603405f80be000403045f18be2102c2fc4bb7976e17e23cdc175193d052e23c87970f361e843d28cfb0c0e05d41c4867880cf052c033816a99d70f64630448f87ba123c20e84210776119c0cd4c1b8872306a651c439194525f628e897c99b708ec6a341638056058a5dac1ef1ab5070e25a81c295d708e46754825904220921f7c42f15d504761f7811c972313746a64b4b829234fa4e1c085138516ce044822c895316c425584a90ad616cc32744038876100a58ac4471a752b5e0d78bb4952711bc62e4a838c160c6c28f4a778c260c2459b49d385722e0a156c2ad05de088413382c504c92736301831d15ad272e2f585e917662e34325473387e21cca1dacaff08f2181c5b981750826199a045c46b01160ed24d8c5d10c611d661e38758935f10ec23684009323312c3154711841a0742270c4e113221c4453b81ef139926b618f863f135710640c749a99396098a4cdc6130c6926662258d26932f15041898630932313844e98a8303ca2a4a4c2c20f12ed25f612885488a3334f42a285190c8d1d561eb8754880711b4201497b88662e4222ec1bf08b925d601a896f89960d824b5c22d045e002c4cc4839810a336a22fc3f50959008619b847b00420b7424088388667010c58a40218666008419b8979054204044c24425809201ca199c4251336117c170897b066600844c881ef12ea00a4024807301f625f222fc333084a0cdc6cc82e488bb25ac4b74333866600844bc845f08ba0b2401982bf03a232a417e442586660b9c212497b86660b9c4cb8425934e109416482cb132200944bd499792f2265c4cd81e303d207ac4c88975131e) (ReplayFast.packedGroup 6 0x16d42158b030345290604c8b0513c128a601f8017019a01724ffc4b109b2160427b4235811208d234dca2913fd0e3e195817b0c3211fc1c7408b811632ba0efc1df17a2053c0d1464388822fc219ec603063a05bc34d833d0832190a330c68916ea198251ec6870e8a19865d18b8f02421982514ca29157209145094a298496091c50449ff951227fc55c49b1948228a41fc8a3c8d3318345cd45258a4a08ba34ac313136119ce1e78488891f19cc604442988e2183431743b1817a123c0d6845708b60eec214819a831b0e241e480b3013205bc0c683b10d2a1a6437386751935292630c864685e70bcc2b749ad87ce317a36fc6df19a5241628e8b388a0f16fc5b1419182521cd20bac1750632064227fc50709fe2eca431c90510c5123e0d6848e93573524243469d82ea2dfc57f860b13590ec6059869d07611d4e66086d88c871d4c36b464195fe2dfc320864308a226aa4ffc24913fd291e301862693ef25bc1c049cb899a072c2a449278a06249a4ccc0331699249e27d84ac923b0f4c24249158d46354a484c13f02ad226e57086268e530c6445c46fd8c0e1966298862684ef196437e40a184ee028238cc5b90e311c9e1c480b31909112e44684f3124d019e03388ba87ff04a41ff441d9a062eb20e3c1211649063e21e8bac82bb272c32441358bbe320a097ca4303c6292208fcb7b022f247419d41118daa1ac2036c31d0675019e033889b0221019e46081c700ce047c38b870715fe05bc21a844b00da2f640c8818f04da02bc09e8117021e05ac1e1809302421ca208fc31d1191019e0e3891502220c242028613083a0b7438b870715fe1c34395816f08fe112c0368067026a323c0b5813d031e0c5c64b887b118615441e682b480cf044418487170e0e2bfc38986e10e121a240b7844b00da184c0338121025e05741608d630126047c5ec8da70321047e18b82f910f6230c231817f191a2cd42ef842c80cf0c240b7844b0c26047c033816b027a063c18b88c31662005413a82fb0452229220ec44b00da0f944848135191e1074393864706fe166401a8d1092130f94225806d1332301c1698427121236dc31849bd98322eb248ac1c7122a241c036831902ea112c5ae833b027a1b640b58689123f04845d1491d8db21a246074915917210d42a7490987ca265c60b4905863a316219fc27b09e60cfa0e3c111038e226e2378af2902b11bc5e447a186122992378c5db167519862db8b3a838f071c460447983d235aa0e3c1c70fd10ad6279827b0b19071e0888b7d027e10d43858bbb183a04845928cbd117d051e2ed8bf6822311e408885cb056a19840e385bf088e0f8c03689150a5e1bc420e8c9f028d1bc621885bf0de1051e20e814706fd1bc6090899117d1071e2e581c711b51986088814b0569071e69281119136071c08885ef0b9619845398d4d14e214bc48a46618b9616fc46d4111838e172c15a8435090e1c245748435089604440908be91225162e32389d31719071e48285ef0de219842e581c7102a0b74297889714e213cc25387a087b3132c2648400838f1bc448285cb038e0b74484858b191a0f62484c5cb110e14bc2798c8d14e229bc2ef84c10a3124163788904856b198415a41c78cc2172c0e388148de3172c46e8435090e19842e587fb088204dc088c7090d121c1c57f816f00da04440b580af148d19862e5866111c51a76378869d031919860b78be50b96236c6928660920b172c46f48f5912a17e46398c929137172c46e46618b96198446e48958a6a17e4444cbef0c4d198623c8151038d11e62e588e287b310d4243870716fe226444d83cd18d629b41ec8894838f172c0e387ec856b172c3f641c7838e11e2088c3e5175604420e3c435090e1c2c5dd813f02b205bc3838aff031a00fc5e083170e76049c09180cb0b960b9c21a84870e161c0c2f782e503c2017432f86610d861a840e385f30bbe31bc2c541c78b7216f415a81c714ae0afc5214479886a121c2e5898308f224023d0cb4914dd11e6384868902de11e4303851113c11e7665b89e08d8f16fc622467d867a308c0c2417d827e200a08fc17d023d17e604e8184826304c447a45cb918e04c6098898317ba1d5c5ba86890c0611e40b781851b9a1952175cdab067504c609888c10b9610d424387130dc20bac2fc890f14ca0c1c45882dd1b3a223a2fcc16f086a121c3848689030a024c66285f905d61c4c370870b0e060cec1a083170cfa31bc13685df0be60b742df888904f609e448f8d110f3919f600f815107ee0fc4220867d05ba008443d8d7f04de22941838a55148a0afc0f18a3a8cfb2c3c33dc11b0cf917e617588b88b9704c446085cb0fd1175e04e87e28b9705bc21a84870e121a240c287130dc21c2c5dd870715fe04fc1a08b530bae0154636878487eb172c1fa42eb886a121c38986e10e122dd438386cb15fe05d4175454f86322aea293ca73059a2992288c7070e122dd46e7440f859629921c3c431198d0abe36282b282630abc67c813085d70c643038b8f076a2dcc1768191067a0bac31385b90a22050c03c82b3047a2c8a0a5c4471b7d04c60b7867b02620fac21885bf081e153c2938c3f02960e1c3cb45278b7e149a2a7c2dd0a4e14bc57b862b110a1d2c27985f88a4f149c484440f826205bc1f583e3081e30fc1ea814a881f)))) (q (q (ReplayFast.packedGroup 6 0x622500c44f08a231341d2482782e630fa412c329035634ea410c825104210bc219882693f705cc6e58b8e931b0d5453246158c2a185c5c68d1a804f009c58e47478e8e2e3a33dc3cd17de33ea08dc11b003e19ec59c4971837629923a9c7531b450cce2668d1c819f033c199496992d207c40f7897092d325a40fa898c8c8f07ac57d4645860e22a226dc1fb1b0912f6094880c88fb1994360828088c300bc4b743f3896a079c26c84f6876f13741db437f898a0dfa1dcc455083632d21dbc3f30982329a068c03f01a60172021c0d10085044626d8d6d022215621a6caad1412090c54d423984720914124823b14fd08e61a68a010472281a1a6c23d048e27ea19ac335032e0d3425e80f5037a06dc1ed8d6a866b0cd40cb80f5097a11f41a681b7037a1184223848d08ae11641dc8647076e2fda1dcc4270c8a0ee26b5c2dd05510cd60cb834d06691186230842308aa0d3407a8197036e06f4223864717c21232589c5151ad62c4c112450f802e036c02e4043808601d42874df391361212652c17b194932be04080ed076632ba6f8c59b1a151ce618e87389bdf2a2445d4d31835634c2520c3cf148130962178c248a53185c29443fd88660ff26d5c23d1799218e0d788629b2f17946d545478a2e151a2aec0ed1a5d0ffe21983fe871b0e342ae45cb8c3e172a4c2c2591309267e12f899e8b1718642c54c7988ea365a050c3d1014126762378c7891130c744ce474d861e2cda226c74d089e11344448c2e8e9b02641d28c750dd211443a6862698f700a463d432f86860cba55bc4bb0389159e2b38ab6870b002c044838482f316cc0bc4ded897635626f5c1731129327e1e48c9e82f3067c0bc822c98a3219c2df886a894b12946284de9978e10ac5d84de7864a02f40bb414b8362052a6f2c26f0e1d378e3018894970f11bc5c34de1883e271a6efc42b18e130960948c249bbb16fc31543878b7e17841c38b589bb706d46804dd9825206226ebc603113537560da8d24996f32dc61e42d385a6100a6e9caa5156208f45634ca18252312a5fac09717e92e2e5c58ca0985711bc2228c2a983b2e8460e4dcf8baa101a220c5d5031b11040c64dbf8c2636fa63bc16d18ed36fe5f58634880311c42004db7820602a229cc53f0a7119c6237848c8a1f143c3384dab888a17fa39dcc8d08321cea6d3c39f142d36861868a64870f1d2c38183869b3b1a1c6174d9b859e2b3413049b3819e26ca1a1c34b0685350e1688d4303a1218e639842117850cc6198886314cd35266a486729ac7026433983af95c606220c6c137080d02ce059827f031a105c1d743ad878e14bc3018a470aa60eb43a246e58dca0e926afc31d032119e633c86269ab70f6c24a4d4d835a26b26a4cae3185d19fe33f8bce8a53156c29444298bb610a26a0c1b1135934fe1a580be9a731a8c25f4c299a4a30a43a14d1188b229aa2a3c4c10b22151a676c5170b2a152236ac4d909ee357c58046718aee136c1d580b70ab21b543384a698dfe1562521ca65059229a45214047808e05840394b4581022d12534c241149929561fc8a68891f13642474711805a1c42525ca4b047e28ea0eec1dd14a9333e66389f914a608ec5264cc7846e02a2660c1b100cd32ce22183d519663252657c04f01851cd609483190e69327e1c48d3e87fb04a41fe4c9d863a2f0264dc03f0282055264cc5e518dd31366268626992f1a3434886e90ea2189c315844d1b41323e2fc845119e1195e26b8656977f1bdc2288bbe990b0d04605cc0b02a52be6236843b15f1320e00780a4830304a40c04c73835e2d7a56fc09915bd31b62f28c7098d711c423549cd82de273231fc6870d122dfc384863f0816121a0d2c17b029206940ce4c699b962d62321c5d50c850396072848898bf05bc04c83c9193931662248382989f0ecc2b64b3d82f6186419582fa966b136c28a8b3489eb1ab43598b0109362cf2247c1d51abe13d21d7c389091e0eba5dec1d91b2a366a5c3c54117c92bae5de848687972e1c5be4061879601824f7c9ef019a26ea544c729107529ee1218a7a85d30ba445c4a81863a05bc3018b7b08322d72341c4f30d0526be1f0874285a70b4c4d74a7d94fa33b45758a9a94fb2a04544823d14f9312e2df8b8f189635f2618c60d1a71306619380be982f0054598cb311ab5302629e8cce8abb157464a4c07834a31225e4c1a9179112f60cb84bc97ef059c0af842c8c7312ec1258d52882b183423786990c6a18e42e48c4f0ddd0eb63768b7f075a105431e4bf199321d3a5f7cae109090bde30382f68d2b150434a4bcb886a2f2a5c0c5b716b12a0e21a8b8115051ce636b87390d262dfc2058c6897d32b1c545824115492f96309830b0c692cbe5978b3c97bb138c58f4bcd8a262cf25e4c44709292eae11b854894b3041405441dd94b20ba4525405380a60774028842c97372f3419a4b679476293c0f18a4496a7003c0058072967316bc1594b05803a2c1402e46b98d621ae459ac1d5000a0892591c1ad1a010f8e1f1844309192c3e19480be8e4f1bb457f816f0e4d0f7659d89af02420d641d1818887630f741d84b0783ca07bc54a44a784d6129c5a448a39866228a582c981097d2bde1d28c73030d2ae634487090911117622e8d7e94df10d46184a6d835a2bca072cd4101c9297e195817b18de) (q (ReplayFast.packedGroup 6 0x8b6162822c93a706a46244529938e0c4c6cc85411812115c5c685291491271e2e489d293371864647440f881e2312423cbcf0deb1bd41fe4753817a17ac57646ef9456296c1fc8a628dcb13746948b208a77271c29d8bda8dbb0c1c59e45d3865616d2215cc71065610ac63245c7865605ec17f458987921b92207c2e1081e162424e85d30b8e1794377845917ad19362ce85911a2231722c4c58903161b74544864c8dbb179463783170c9b06445c487ee8b13103c2c4849d0b6e174c32687ef17120c5c0ae464d88661932340cb77090d19364bd83ff02e62ba43848487120d16262f28c7118de0c5c2c4458d8bca0c242e88c090b1516265c4884089ff159445e419b88b6066a207c2e1108e1a043f48337025213fc0db840e89ff230c22285e509fe18346028c87152611bc18b855107861e1413f877d0db21b74574872b07fe16dc2c444ff98da13fc18b87850efa329436c44ff888a179432686490aa2116424683c3194e09fc2c685e50c92185c300864d09fe243426e8d970b6e1d4a2c6cc3d02e61a344bd872b0b6e266c2c644ff8bca19245c984ff1b2d329e3cb8c3d0d121b6416f834104f61dda423c84716461a02207c40f14591a064238681194e32d434087f0996b10bc24387130dc20d0413d82df0fb5329e42387ef0d031a044608b7d0e1232963448c3d11711a0631d832b1182230c3408b7d0e1204a45ba8689181e32562978626908f211c3f48c05062e064441d48479076211c3f48191062e3262423cc950f9232943488751108e20f467d8842994b30f441e4c958fd230760b7843302523072294cbdb045614a2647c30919a1322e6338ccd148d320e0b783190cf91bae0b98dc2814302843758af49847368c611866c98d706b45064bff97fe09d2631cd2b04c52a161a18a848ae30df41b2857098ab0afc1314c4d82de378a393c00919051b9604c83890e4e1b9224ac3d5092930fe1818a6497b31a746ce4ba1836a36825c5c0a9142d0f061e083e896d314bc1e8844c96572dd43448c8e95f7115c23286328eaf06e453246cd82e617e208dc31f18c61a743ab86870e8a1b3408d461582f2290a0aec61502b908861108d5095d705cc6e84aaf852a0c441ab4aab90721b123d0c1bb0f412a8e60d841919192a7610f82c91b252a466e884510cb129f60d58de69427297c59e4a0d9bbe2f1a045c61902f612041958c71011616d24cdc4ef1b2d046e17b8b8f1746046c4f0498f82e6181c44a4815861a26a20b5c447035205240b545b393b22a2c0f98ac285fb285c5638243154902ae21b8aea8107184c5dc845b05f900c61f880310105022616c829f01560c4404489650a823512087cd911b06043a055c30f0156266c0198c0905ae0742261c2d7133d08f65938afa8233010426c8d0c815702ac044829f19d22292064c61305f902ae16b8c0903a200240eb80ab1812074401688a5053e0224065834d141a27445488a9b155502ae044829f098616cc4cd898f023206ac45288150426044c05581d10b220b44004800b019208f4319845719292816558834d869a2a9208cc98f102a0462337c0b70cde1b024cdc29f01122294362caa51b3e2ac22d9c089053e16742d9810301fe205416b8a7d0d89205610989768b670a7c2ce808901562292044c0890b6606d446045b3902a022446044fd856e2caa044c0890fd10b1e2f18c56845f337c0e84089942608bc044830516850226509822f16860f94044411589fa12b2044ca13045e14dc14f85b3058e08c4044834b02290b1e30982c68b6720e411742c7914a29d416882bf17d618ca117ca13053e08bc2d983050c620b1c2d48a050a4636c2163c3050c620f0c54e83171b7e0d5c1638103133516ce509829f1a6a16ca4cdc69b114908be509822f061e11c42928851860a266a117cccb053e08bc29185b2845f284c5518aaf045e0a7c2858850955f0c141174aa3853e16dc0948b5707862a8a509c29f0a820c44509850b170e2f9423888c10fd218c42db8aaf184a2142557c6310b6e2fb445f4aa3940a36c2550c2d11351284e18885410c620a7c1688cef010a15bc2d945259686149431a4a058b5213742d6467f82de04fc33f81808c1f11d41c481730c16199a1b4caaf142a08ec551434d8476285a11ec46506d2183a055c34d015608f411d8a12847b2a84055c249047a2812006c013001a02aa53dc4a30ae1294e1f88c6a8d8b270443c412f825e294a2d9c3e50b510f7e07680a8847302f41ef422d84721b12046c22d0b6602340cd4a0388e210224fec31f03211b1636289fd049629ea4fec9fd0482280a5afcb7d0e2e202a3acc5330eb10c9e1938356969737845af4a9d827e10dc5c54a859696116c0ad470d869e2992340c8c7180a232215ac1290d022f3a09ac7170e1a1cac13d8c8d056a04d45ec4a0b835a2da2302c6051916189a500cba102ad1b1611c8a85153a08fc505466d87a202642978a01185d19ae1a280be884708c4656822f02fe11aa045c4230115127622485e518a90ace1a88a5281e70cac6524045808a0ecc079808901850896336866b0d8a1ad4159849d04492fde22482cd0bfd2fbe2cc859b07052ae625a81f303892ab60048360953707b43544a7f80ee079411f8b128d53005c354445f81d6345a179c2f308bd287e11e80d31b56287c1424a079572) (ReplayFast.packedGroup 6 0x10ec236817b01920f143018a2b07b214bc56343d9860e1dea1e2c52f0cfa2b1c1838782876311b41f1419388da0cdc0c9808b036d064e46381ad0fd20c2c4618439107605bc09f8a0116ba048418b8b3b0a5e16dc6e38d0e818f176c692846d08760fc423d860d08521a6406383130a92320458c81930c950eb616582cd1675045e4fd83c9022d0e9e04e8c970bf10d7657f82c708262dca198c5510b510456195861902f60c1c36e80f3045208ac15b82b91a322a74282811486370c4c5698146861700e4462408784fe1e5201cc087061600e4236864280730c2c043803908da0cdc61640878072021c18d830b080a0cdc0dd833714ee0cc42f2858d1b690c6e043803902a623041ae88bf05be0c6c5ca8121080a0e9c64e87f1063a327439c8405183e1f721d3cb6110090c6e20283a711861f2c18d882e874f2ddc42c435d8c1a175c1708c05062e230416f835d02de2f043498823183e1f7a1aec87110661f4418dc3cd183e2e1462d408785c2021a047c535013a2254678844f074d021e1858039081e0c6c047883b06ba021c401435d939a2322047c0390616103c18d808f10a50c6e19b85e5087e17542ff84f90a022ecc2c58db2811f248c5408924810f327449640398072054c0478086822f16dc1ee4087917e11b40ad88bf135e22fc3f485d5167604843c288c31492298a01cc08f02a6021c01c835d022e0eb45ca8121063622e21d6c1170f160f643394117822e1014475411791d62e54090877d022e1ffa01cc15306ba00e445f435d810e023c0a988bf1182231c21f87850ce609bc6b1870906b204845ba8b81080d09be04c8bd30ce5021e047830b04de0d7404387a686bb0c2c47b826f811e230421988c31b8a1e1436f88c2810f026421f86731ac61c2409086890dce30bc227808706b2373a099c35d080d023e0a9808f026606b45058d4d1a4a0ec447788ed075a239a099c13304dd0c6e18d860b0c7e2e8a137c2e10fd104ce0a9808f026609bc61c88b882db116c0b689bc84df22fc1378b9502421df408b426f92461df423b8603120e05cc19d8b7b0dae1b6420886670d122dd44f08397148d04ce0a9808f11822df438986e10e0e1bb445f843f07e2120416f8d7f0266230c5d3826f062e04f420b8c65015e02f41e288bc84df2df438986e10e162eec21b8159068221ec0fa826f03d222942848307152d04ce6e0887a822f045c09943d98e261b8419d831b119904ce5bd833b0832102c60640c987e20f6458d408f9646127201cc48108e205ec1f8861308d62e542b080390b9e10fc184863702662c641ec85e30e2a005404782c10191127624e88c88cfb2cac36c8274893b054c24e88bf0c1a175e23885cf18822e5224ec153081e22fc219c5d50939103e18582e1087e10cc20782e10fdd10ce2ea843f1182231c5be870916ea1b9c34484370866230a207c7f1079a122438486890dce2dd43fa8c150b6e14bc207862688670f342978df3081f0e8460783590e910d6e1ad84068617054c45f42c788ea32420c1c16f02e6217a0a9c8c505c20b1c185840f066e060c33e8153086630ac2eb87fe82a7103c18582c7030619f419b8d5f02a630ac0dd87348cfb1fdc37a885883070c2c1638183066e30ac3d04183858e103c0c187f708671f2c54088c683070b1c20781831abe054e1858433058e054c52d885688670b1c33e8852830710cc094818310b11cd619b83308deb1cd446b467d959e1c245ba8ae90d1219f442b87cb148e04a41fe839f031119f64e68c9d100514de13c8882858f0b841634339915a1e52163c2c706723084185433986160b1c20783390a6e1fdc6a682df0ebe02643fc87dd02e60c6c13c867c8a6f0c2c207853702a60ffc37d86f70d221d2c61e8b59121914de29b81538b6e054a29bc97b02e6243a19cc33906160b1c29b8d4d0fea0b7c28483e1088a1d7c3ee809904f20d0436c86890dce2dd4595818916b2291c3f183f90b6e14ac1838adf0bfe16b42d28a170ffa109c5f78d2d15b914de19c840f0fed0ce6094830b058e353420783390b6e0ffc37d86f70d221d2c29b8b590bce1e9229bc5e70f4d0ce6163830b02a704a422283e10a1217fc2138c5906fa01541ac86f502a50b1e185840f15120b1c19c85370baf2b3c38486890ff2278434a85d68a6f1fbc19cc12906722dc456785b70e121a245748ba307fa0d642f385090892315c3cb842707ca0df219cc9250d2a0b7c452890711160c6c61e826f06710b1e544830b0ba20c243188c090a6e0b1a544c40f118e23243f4812908662304243833d8e121a245748b7503120ff41cf8a468617230c1858a89067a0b845c9c337171311bc616433d95120c2c5058c11081e0cf43c24a899512230a5bbc3371b152a264608acf0e261b846e08a62867b09fc19e880518261fe40b9831b013219f219ec12914922a245bb8ba306360cf25bbcc1305be2212544ca4905be223a185c2e10615292602b8c0b1b450c2e461830b0f0a09fc3f481291492298e16f887a94b725ec5df83fe9493015c642477d8636233a19ec6890db21df2185c8c706160cdc5248a5b1b120cf40c888c304f621ec16e87e894b7230c41d83b1075a22f2524c40f119128ae5ff865886170b8446187e9061604a460788c1159e1c245ba8c95118d0c2e3448709159e2302162c30b19f9))) (q (ReplayFast.packedGroup 6 0x7c21c83c70e261b841a081730e121a240c280d90f0a01542b9809304da181c38386cb16ea189c29582ad188a16dc5d181210e161c0c55d831716b620ec20588c9046e13bc0fa887b050a072c05586bb05aa074c334806900ea00fc05a40ab83960a4410f406d8b6e176c61288be807300e400f830b02a2021c19b806d02b60f1c384870b15d22eec45c80ef117e32f465c812915ca0ff409e883b015613bc1ac832b00aa0452077c0ef1076071c4844115978e31940e080f7070103be4e3860d06260fc423881470636150c2f583c5071d01b601c8313046e007c185843902b60f1c384870b0d122ba438188c91172178428f8cab0c261cbc41d85b700da230c53b8633191a22fc22b887b197a04a41fe81cb028202ac2f38785160a0a3c5d78a870ada15f4547406d8616007c1e3870b0e0623242f0872f09de147c41d86130e122ba438386ed0626054404383370a82051c45f8cbd02520ff409e841701560d6402a838107ca0f5c0e08785117a2b440c98b9a8073056c1e387130dc21c2c381806d003e0c2c0a8808700720cdc1e5834104da231c45c812d022a03bc08f4115866e06ec2e5883a81df072c45c8307062e18ec11b8151066e062c0798115026a0c8c15c81c10da2054c51d8a5d0d46070a034c01f02a2103c45f8337010e050c0e5830b00d20b2c16680ef08b218042348617175a189c210852b034608d413280e9033903be0ef8d0302d901a610f82bd059a2e0c0a9406380aa01a40318159017604f4077415389de09bc2ef872e82870c1c30c8135037628845e88a44826b1864183817b022a077c0e08a44822b1864195817b03be0452096c15105c901b600f830b02b60f1c38387090e161c4c5bf8b750e061b841a088c90bc21cbc46384ef04da291c633852b0b0615442d388c2803f1fa416e815b078e089438986e1061610d443d8de50a9e22e400f88c70c2601b4461833f026a2322036c8c7114a14a403688c8803f0c2c0ad83c7044a05bc3848b750d12061400f8153073e0fba00fc15b078e1c1c112887b090209ec461816f061610d43848689030a0c64136801f0126066c04383370b9606f4385870316ea11cc3f4816504f202bc53784130832050c20686050bee04b42dc85bd09e209da13cc3e5022509be5538505171a193a112c19b107504d61e68134834b0fe445f4131810e04c4185419b8fd2066c0d2815a835b322c18541a5834a0c2c54188b8834b06b41ee8317034a1e120cdc15b03360f1c38486890fd222e45d18121035a30dc3c2419b82b61fa40cd81ad180e1e120d6c48104f20b7443d418d831a0d64137419b8fd2056c1e387130dc2062c24083d905ba14da0adc087118105163018658823f28342158c710ba61b743a981c081671044058c3970ca9021e0ad846f07c61e140cd80b3010e02c445f40b38f0a02cc0a2819b02b611bc6d6827f0316089404c8c8281671e1408f815b061223245cc815b06121a642ec861308de18d44e3815b033614ec05984fe823f047c3c7815b061210543d3411f9186056c5c3811e833720ec0ad8c1102b611bc5368087117e1fa40a2878504fe066a0a2c145118505d616589ec828b30840ad412b95a62f92092c4a509bd047e452809706122e2a058c30b08620c740b785e1023e2d741758b7b067604ac09281450b76170430486d70db619045db87030162195c2fb41638022058a0adc8c702b6021c28088be82b7231c1858175066e056c66081ad0f09056e2b0815a82eb056c0d681750ac21e140a58565061622e46258121186d05d60ba815b035a103c29389d30ac6052c2b2c30b0b7e230c60a874b0e0617c416e882e8ac7103c29389d30ed1149e3ae8c6b0f910f6619d879510920c5c0d241ad918e149c46483d9092606b2293c527118d0b9619b82e48a4f056c2b0883b061616fc2934561881e1fa20bac17502b60c2c2df88490a4f06a4293419b82520d0436c86890bcd05d60ad88ff081e1fda0adc087117d031e0cd815a810f05d42028563010e102c45c408782ea2e4c2368a6d02ea26bc06385630ac21bc409085650f5a2e8c34486d9010d1596375890e8ac729dc0ba4561935e230a1a7ccd905f5021e043834085670d3c1594501870e0c2a24ec0f91be11206387830a88d707b44ff444f8c32171a219c01b157110a60738c7a881f2db4185440b97c60c2a1eecc0306150e361eb838c878f1c5c18540398bde00e21dac0f917c10e9e1658d9a85930b246a140b3878e02ca0a9cddd02a50d7667a86308633331418542f7936e27bc06989b285db11b421d826b04c602142b1417582ea349208bc099022d04461d5811082eb26bc0ba42259096317c48141ad98be22f20c9c0af1b5105d646188c716d205d40d8878482eb230c0ba86eb032623546118175832605d41768765101206b411287d485db0f740bac40b02ea06b43ae4175881605d43fa4225861636ec6d786d90b6e1a2448f8b3a82eb102c2078a3d0d962bfc30381730f920c641ae83b516e605d429783a705ee0bb41c58143028a089405b440f83261faa205c40b035a1e4c0c9840b035a1e1c33086d91b8a0d02205c19308162d6c41d440b909605bc09f872916b90f761ee81ad0f1d0f760c988d116b6210a0c9c193118e0f665b488c2878b15945d8419387621e4c1d8878f066e064c1d881b708f6) (q (ReplayFast.packedGroup 6 0x7b456185a30b32131c5608ac91a66010c1228a24854b009450b8a99158e0a940f2c40d03ca0fbe13f89d883cb07940f68a8b15860fbc5648a65021a03d456080431449103e1b9839f157d10364c682a8854b007c0128a17054a0fd614b829f013a22a2152ca99054a08d44ec42a5803e07b456185a31582036c53283550f6a1ee43d88435186a1c5a078ca99151607940f389d91586168c2cc8ac11592010c51280f1046b29941aa8336826b1bbc45f402587ea009419f824f158e2b2409a80eb020a28945608cad075615dc1de88e8826b093c152402587ea0094075810501fa2b1c54c8aa5144a2b044ec8135052608d45458985158612c40f685810da908d61208234826b2a6400f80fd13b22b1c2068a8b04b213444548631026910360f2887c804b0fd45638aa506822a64049826d055608dc12c8a8b004a0794205c9d901cb0cdc5324025803e226444b877907a6039450384f5004a1a7c55b43f587ea0cfc1278ac9003e102c0758105053e28945608cad07560ef446c440b849e02a21fac3f504b22c245638abf081604141cc8ac08817096405443f5931a2b1c54c8aa51516007c120887d11ba22a40f3829715861e242d183cf15810fce26e856d0ad2148463043dd8a261ae206ec3dd01b90fbe2638b2085e7157c2ad8bdb05e605721eec0df01b228421ecc02d08490f5e00b805c818f06a406340dd936a03744ee43cb962e11e213ac4e30bfa09d21e3c78f079e23c21e2c0df16390ed60698b1c871f1c7c27b43778ca61c121bac59b076a099462784e518e10dc6331839f0a1e2afc1b68ac0869f0aa41a0c3550e190cfe291824f1961072600d84bb167e28945a086b70d46072219dc25316a10ce61d4856a866f05940e04111899a096c6768ac9138600cc4cf8985066a2a945a281e103ee2b0c5608515144a2a642bd8110866b0414195c25d0151040e08180a8864703d4532431d8496355218dc39f06da2afa0ffc3a90ab103de07b8a64838b02a412c8a8b049e2a9411b848313b2076c56082851bda1a7c35981c5179a28920e2c0a9046e09645458ded0d4e1c0434f86b30d5a12ec1278aa5093a2b2459a8a99167e07fc5614001896a13641f9871b0e3a1ab435081d50002071218ccd7300060712185c9d9157e007425980d10e4235c2175c1e10052268c4d380ff06f22b0c0f58a990092011c1bb8d8e814f2ac40148ac701fe0dbc55f84b9169a2a946e98379014e2b0c51285831b561b5435b8a990e3e13dc26a84da85cb160456040a7958e2b0c2588ab10b0600cc04080ed014e094c5528513055a2a646578ac90b4e35c426b83e90e360ea453442ad89b213dc38086b8850b2a2c4ec89a3134e07842d981e515320dd46bf41ff8aea35ba0edca8b13b2268c4d38399157e076c0f085b303ca0dc46bf8a9883b70f0c4ec801b1bda1a9435386650e020f3c14284a1098a2b0c2c0846b00ba2a6401e81ff03b50a1601a89d906c210f402e803d007e01045128a99167e2de422f426f846e10ca03bc07700ea09bc55240e981d2299213fc10714c909ee07d8a648207040c5324279873a0e7c560836f157d09de53f8a9884eb17ec029421b958e2a9428981e1046e086c1068201158609a454c8d2d09b22cbc51242739072267c362426f9aae2892132c3b315d9091619a8a6480e3034c03889d8846b079443c422588861252063c149018d07fe0f08219042e082c0ff8ac313b22a2c54c84b51ab2344c1f94221847e285a0efc52f10d9074e49a806710b5072e00f8951189a219a0c3cd7d0df61bdc348874b030e114431241c3902616fc40c411b803e27844fd811b0d0e16fc34e886a8237007c4a7811b10cd06f649889350b7e24da0d6c01f12c227ec49c41a3803e02643b7419d848a28ea0cdc35514e9064e0f48a7882b711b421d8d2282a714cc29a88288287317c4a141358a6614d44ac41318a6a286a096c6910ea2349a08fc98d1561045662f894681df251c2a98c788167186c1a740b181260882055c6030c0e2502043c01f11c501be00f88de80d3007c4704063803e237201cc01f11c900863f6801f803e0084031815b079632e418c8317117e048423880390c1a176c20e40398616007c010815b078e1c4c3708341066e021c0a8818b0376019c64e80390671018e1858021010e007c0a88337031606ec2e5816f007222ac03183c70e12019c3448dd10f25018e0438021003e054419b818b037604c2010c83b02b6008405583c70e121a2436688b880430f1c38986e1003e02ac13a83cb062e0084461899b0042186400f830b01560f2c18b817b03be0f1c38986e1068209cc1368de50e162eec38184390f0a21ec4638063081e2a7405888be804302ac0bd83c70e261b8400f830b068209cc1e5831704ea37943848ae9004200e4034861306120bec6568a53117e0ff4461878510f60d640374069878e1c4c37082751192230c03488c68163054c2f482b907e902ae01c88a480d30c2c00f83c70e261b841a0826d0e161c0c3848b750e0e2dfc2f081ad09de1cba01cc01f0072056c1e387090d1230f45d188bf024201a459288c680d300e40ad83c70e122dd40348cfb118501a6185803902b6007c1e3870916ea181c313868902e606143858bbb0e0610e423980ab0e5e01a40ac8413016102ae5ba80b30c4d01a601c815b0616) (ReplayFast.packedGroup 6 0x5a46c7407b800209ec1ec4071837e000202dcb0910f22afc6d3897710622b0c25081f51b0a276202ccac7154a00045458241000a2ac41318879007707bc0f889d913122b0a002c98d0007007c000800303c200140fb81fd03f62ac46e989d91152017c1338a25007632bc2d68ac101be03a43d9403b8b4e01ba002c003158e2a9400f800115160904454826904c60804148828f038a2552001caa5003e2b1c000803b1562374c4548267000635745128dab0d661aec141828701a6035c4ec82eb1581000e02c803b003e374c454826715622a9456389a1134a000456482d10c622b2c038895512b2188405380cb050e1afc35d86630d6635cc6d58003000a01f403d8a250cce039c38389d916fa016a053c01f000200ec6e988a900e22ac44d389a30f6629940e0833702be059c4ec84eb01a62c7c512407184ce169c2d4899307ca1c9a01dc0011b2a016455280011b222894037801f158e01c450b824311520a5c01d840a80e3261412c85a5020a0a8202cc01f0002237c00f8aa5158e2a2c12088a904c609a414b872703ad010e0b28c52807703340124019846e08c2000c01905ae000200cc01f15322b1c00081e100862b0c00c8ab10b0600ec50b8249115209ac108801f13b2036414583770d7d00ee0218ac3158e00645588583003e2a6400081e1007601640388253133210a4065823d144901c65638ab10b0612c45528dd3014d016601d804315862b1c00c8ab10b06007c54c800103c22a2c123810d144a039c072403b80862b0c00c8a99000207844ec821f13862b1c5588583003e374c01d40198002085c00089d90416006450b80431586007c54c8ac700020784545824b0c7222a43538291051e09a438080f908d628945608059159215d404c80168033010c00f8ac70002006407e820d00522bc45458aa50482086c4544019958612c454c81e1003209640198b45144a1b542c08a59158100664ec8ac31532078454580710aea16045648ac1067e12745528019144901c6037829d052202a202fcab1003e2b1c5528dd30a26017a021c01f02162ac45638043142e092400088a9042609aa021c10b15622b1c00080430ae615e42c28ac91582084c1b68abf09ba2ac400f8ac7000207845458247097e22a435082630d7a0994512828114ca032c03881c08087084c5638a9915620464512801f03c22a2c12388a904c6010c10e89d8808712ec123801f0036033c58e8ac901be2b042cb80428233007c0f08119151608544ec8a1f01a62a9414486bf0ca611e419d8ac88233007c12384bb05061afc3518d59097e27641b98abe8217086400040f98c7203d6352866514510066120801881e32c9c23c405986ea3592021c4dd04c900b600d80591bd9009600f8788803313d434f8dec802f007c3d94001804a2b1c54c804300322b0c00b802d000209e450b400195622b0c0f58879158e160c00084b104a62a94053c513055900b60128a9900860064561801715622b1c000802d046e374c12481d11952285a000cab103d62b1c2c18a8b048e000200bcab103d62b1c2c184b109b2276405380f1002e07ac43c8041158e160c25884d904a60b4455286311596144c35c88a10e32123a078cab1158e08dc6e98249142e32a441840a7958e2ac42c180f4808b006c1e28ac08033009454c801913b203c4563401980862ac456380a700322b041b68abf1b4e0064560801f01f201140678ac910f2094c552851300be28941d980ed07d1017e0698d4a8033010402280f9003e161406f889f05161afc331837100ba017c00c83af16f9029e5638ab101f201140538878819f15e41e540a780822ac45638a8b04c6006c6f6869f0d4a1ab4332847900ba034456480df144a13741328ac0808b078c0f48a8b13b20b441678a3715960dcc1bd8abf080e0692021c57315622b1c0218ac30b5a169c26c81eb021604640538a17049221e41338045019e289208ccab103d62b1c00f8a8b048e21e41318045144a043658b8646821715cc0218ac309b22ac40f580f513b22b1c258810b002f285c06c80170231042e5588ac303d62b1c25884d90ae613dc4e18701154a374c1ee40f593b22b1c2588ab11516091c68a843280872ac4563801f01ea042c4ec810d0b2e010a086c3790b51042e07c88790ae601041e58ac90b2e2b0406f828b0d7e1aec35186630d6637b4545837100ba285c001825313162a9207cc2370492091c50b8977151503d65588ac703d22764078c37900872b041b98399157d00ee58b8704804b010c00f8025142e2a64563803b01e20d3c4c6889901ea2764207810b05ca2b0a07ac0cb003e226444b80f50cbe0e7c55f8b09046e093455284f5144a0f3407c8ac081e3010c0128a1715322b1c54586390d4a199407880cb07de03d602083d681e30d3c01dc01f004a285c1fa8ac7004a285c02180f1151608d42b98a1715322b1c4ec801700762b0c25880f5052a21e404b811881eb007c43e403b942e168c07a8ac100760e6c55f40f5803e168c2638ac103a2036c14a877881e3007c1258879052e0a5404c877880872b1c0128a1700862994206810d073a2b02021c0f1004a2a6402189d904fe0b6c0724043942e2b1c0f68ac30b4616645608ac900862894532835501ea0b840e040f1804a285c54c8ac7054a079454c80f1048a276413f8234848b))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2027c03b0ae62ac44ec801f00020784086815f1592013c06580d901be285c560855d0152167455f823704ae097c56184b3154a01c4545404f82be2b2400e810d009e078401d85731562276400f800101ce2b0c2d584d70216007c28a89730512285c35d808101da1bfc0ff80c282bf04342f6801c821b078401d8573156200744ec801f144a034c08640d19516006c06841198cca1b04144410d85121afc33180d1003607e4545403b803a0b5c6c882d71562276401d8ac303ea007400f8001144a034c6ca8ac90afa0c2c14484cb0d7e1a8c03b81038206000203bcab100022a9403b8973133e285a085caa5020b241403e8237007a2a2a081c51d138a15241378a8a81f3285c11b80cf80ea19bc59640539562007c0008aa500f202dc33486bb0502272c362403b803a269c4d1800109c6130401d81e104ea143201dc01d09c62764029803b019e2c7c073c2070039033e5588ac9158215fc51283ab040e0efc44e403b89c600ec5128207163d00ee0298ac900021304558801f01a6081c05386650d820a0411b803b133e152428e80779562007c55286c51acd014e000820700a500764ec800115320074073829f0b2a168414d859f15922b0456181ed01f228946ab8aa500ee033c50b40f981aa1dd2073c01d0ae62a644ec801f156207a407380f9159216ac23c83cb0d5a08dc35d828901b2040c50b40f99532276400e8ab101ce2b0c26c81e90ae6010400f80010b262b0406f823d144a03e407f40e783d2007c00085910b3a2b240728ac080ef07b40008077013a2c4a00ec98d0039033e00080eb0655007616b8a9913b2007c55881e901ce033c564847901ca1aac35786b115821a843328701003a2b0c2be83cb020a12bc6b8401d956207a4020801c820b08dc1ef803b80760002067ca9905ae039c4ec8ab103d2010400f8001019e2b0c26c80f9020a2b0406f858705163584074410583d2010400f80ff0196342a07fcb2903a903e611b8b030d8a130c1a640cf956207a4020801f000213040678ac101be037423e80e98002143c02e8a170036267c54540e793b22ac40f4801f144a03a456180e7159211e407280f18d5e2b0433280a68077281401d8a7481d32ac44ec80d303d2007c00086470d5e1ab433286bb050209cc4ec8a29142d039e0008517144a2ac44ec84c117221374073856b0a2e0d8c1dd805b1a79039e06981e9003e000405386650d820a0411b8b4681cb037c05640dd8002035e11b8c80803b00041b68abf003a017406c8a65142e20e46db8aa504be339c54540cf8a2e0ecc63f4005800a152a056c57f01e1029e1b680d1003a2afa03ec255120901ee0b98c7480a7138c5a484c10892145c1db8d690bc6014a02dc5c515f5011626680450959012600f8956808b36c41ae40439af21124017837c807b12d400d8b1c805b14740168b428077095428e822e805b184c211402993d6283c1fc8a14804f03744e88a0901b62aa2002c3c1000a115c23280ac800b152428d83c08007292c4f84001800200140fc80011b2a2b1c0008003000a2c345588ac90af2230c5638b0d0b4e16a44e1831b142d001601382d7004e07845458ac7000a2ac41238003003e0004454826b010a00ec273856f00522d3c57e85ed085600f40248a2513b2034c016815112e100a60f08ac71562091c25d801f0ae601142d685ed144a010c042802901fe029201dc005003e2b1c5588ac90af2237c563800515622b242bc802703c22a2c123801f0002169c10489d9166637b2013ca8b158e0014000803b004e2ac46ca8ac90af22202013cac7156212ec1238d95159215e400f80268087010c4ec403b951600ec558404380360ed2013c5a70b522f741b68379144a2afc4ec80d3004d00165458005158e000c021833f142e000410089d903c2016a021c00104062b0c5638ac90aea01f4021828d053201ea03ec00104062b0c5638ac90aea0784001807d014e0c7450b40a7959215d400f824f015232b40758105144a2b041de83ab128901f600f829d052202a402f88a8800b2634002407b8152017e1258a16800b007c43e8001037e360c2d94003958e0004001800500be2ac42c18ac303fa06fa02fc005000615cc563800103ee06fc5618581158226340fb8d4f055100160018aa5158e00045458241000a2ac413185831586081c43c81ef13122762002ca8b00062b1c000800503c2080c1008ac313b215d4564805f051a0a640548a1700b703e402d405f951600040028201154a2b1c120801f115209a414781c511b900164c68aa5158e2a2c12080030ae6007c00088a904d2017c44b8005159235d4154810503b62b02002c2410009017e000805f159235d40df85b280bf2a945638a8b0482000c00080058aea15dc5618ac106f207244ec4003800200140fc800503c2000c5638aa5003e000454582410976010c558807100be2b22038c2830d7e1aec35186b30631017e10281e113b2017c02dc5ed144901160f0801f0412165c02289d880b31afc3518bb480870a3414c829b17321dfa002caa5003e2b1c0008059000a2ac46e9805b04ce01ec6ae8a251b5601c43598ac30d760a0c14381f5019627640218a6480f700140008ac700b22ac46e9805b04ce007c5648071158612c426b807b05060e3c35f407b9562269c4d1800103ea276403d804902c2) (ReplayFast.packedGroup 6 0x46c068885a800b031c0d480051a5a27e2074c01f004e032c18388a9013a02a44fc81a9039603a40b78c2f0d221d4431188e281d322a44368c5101cb14d450e8a1b01c712ac3164027803e03944af8027126a182c0b98c2f0d0e1a2c34686910dee19d423b881901c622fc3a183c307c20f54077804881c702641f583fd08a60b1c1ac8391128e2b740718da481cb007c3f680e5062603a2073c0a901cd03a600f83ad117e032c05488a90136039e094817481cb009c00f88e301ce03943a183e107aa209c08b894481cf2da45b6893300fb26bc45f4027803e009c184830712be2574301881900fa22a206ac8a901322064065847b02520624345868d08862f5c67c86f70dd2115422b845908b606dc1fe80d515b60d646598363071a1d540ca8197160610b449385b105fd01f629a809919e211343a783c30d1e1d0c0c48129117d009e183801f115201f429a844d004e0f0c3a1407d803e01f2072cb6d117d037e00f895c81bb007c4a440db803e21b206cc2cd1b2d035e1d688be81432194050886881ab327c4a340a18712154c0504027917e009c45f8cd702521fb2068c5e102de03445b78c6901a702643d440d18bde187c2df81bd0f16026408d40458b7e0112020c0411201033e00f8866819b007c3d440c3803e1dba05bc31f13e502d63f38ca1116902b649f882b13fa21da053c30d1149020640c88bf03860fac6dc83950f35019e3e78067103101f618488e280f326ec52881f3147101de297881a80e30c7c41f405d9112213202dc80d063e1f6202cc81b183a21b2029cb0302ed013e18488ca808b26445f3404199421fec16e85bf0e8e13cc443403f86b21b9c5ba83a0807b14bc523403b99ee238a013cb6d1039006e0948186800b0b2c0b54001807a0004002801d06460aa2000c005007a007415189d9004e2b0401d8ac3007a289400d803f000a000411b825b151616cc219898101d100ee0208ac913b200f4002801d0546000412e803b142d01060138ac113b200f4512801b000a007400f807709ba00045c8851709820fcc2b585e519d6016c28c402793b200f40008a250036001400e801f004e353c01e403b8002094412d8aa5037e09dc545402785561de412d8284800b00f44ec80050196006c5128045004e2b0406d83811a5e285a013c03d0002001419a8b96803700ec0004005807a007400080051aae2a9400d81f71516009c012401b9532006c5608005007a007400f832300ed009e00f828f01d60884454401b93b2010401e8001000a355c5528335142e006c54d8ac28037000419a8a1703c227641078a8b047e0db45828abe800b00f400e801f144a013c54c82031586006c5648005158215ec1d583bf1289001600d803d009e2a641018ac303ee2a2c25a8a250002009c55282511a9e001200dc03d009e2a640fb8a8b13b2006c512803f03c2000428b84e70ad60ea40298aa500f201744bf865e80a709445854027807a078401389d8809f07840228ac3144a00f44ec84d9007e000458086a90d5e285c08886651516006c02e4045843200f601e8ab1003a276400f8045158607d443e4045807a06fc4ec8ab1153207a400e801f10fa00f600e803d0196299416e81c0807b01140f08ab113b2007c00080531582013c5618587020a01640298ac11562013c561858703c2276400f81f915161b1401e40598002013c0298ac11562007400f89d90702132c0f08a99043e039456480dd1152016412a8aa4809f081c00084c100a62b040f08ab1003a276400f8a990082039456480dd115201640278aa480b3010400f8001050203fc35f86bb092e126c35186b3176a336c545825f142d014e022801d01ee0092022c04515862ac44ec8a2501a600fc0f0801d003e00040298ac90afa0c2c26b89550512132c35f86bb0d461acc33486ff02062a9428a8079044e155c61980b480a7016455889d9144a034c01f81e1003e00040298ad910722c2c1d480f880a7139c00085171562034c01f81e10672014a02cc04515862ac44ec8a2501a600fc0f0801f00022a64199823d09b215f407f80d71591011651281e1156200744ec801f008a2b2403881fd00b22b042bf88de80b3000402c851d098201f412b854880fb2ac400f8a1714ea2cb435f8663014d01c65588a2515922764069801f153235b405680f0808b2ac44ec8a2501a600fc0f0801d003e00040228a9903fa01c456080591072044c03bc7b3079a1ec202cca8b1562034c00f8aa50d8a352c140849900b101c60008ab1003e01c456c88390752285c53a80ce80e32a2c558801f0d8a0db41408abf1a721afa022c0011562276451280d3007e078403884dd0002145c558801f154a01dc11b86c5008a151a03bc0ff0936352a038cb47009f007c000823704ae095407f8281142e2a2c24b89150d7d00764c6801c807703540668ac1066a285a002c0050001009e0008335142e08fc07a8d52803b276400f8001156200ec2b9804f003a07bc0fa8a8b1586267c2c8859d142e2b24560802700e2289403e8aa5069a14546c08d4680e315cc00f803f00ea0eac05b86690d760274143401d809e00740388d91144901c6027803b0ae62ac44ec801f0002034c0388ac900ee0a2435f866301022b0c18580d104aa2c22040c03f000216740748ac080e3034c01f8573003e00042c98ac10232)) (q (ReplayFast.packedGroup 6 0x1d3c34786f907f60fac0b7801f0bf206144548395060e1e6c0664031805e062c5c483f7005e05bc2f78021003e00c42df8bed102e01dc31587450e9e1a3c37c85f9030a22a40408307100d00c60c5801f00b100be06b802f00b6007c0178b23004221a43e78b89003e036c0ef8044805f008400f802f10d2030c018846f06120c4c42d88a515d61a343748af5071202da018cb6901b500be0108005005e304400f88e300de274c00f8040805f00c42378dad0062007c3f68313114a0274002860d08de008409480430312110c2db868d0ce218bc37483c30a5631f400f8129118624441c4802e8063007c01888a9060e00f4066876319421eda01ec021003e017440b8b69103500c60108005046e0c54054854b14be0a9c116844e804300840538099003e238400f802111520c4c1838005092600c403d814b011626bc01e408b800a00c400f802111520c4c183807b02a203742df83f70296111c0c5849307c22f5c22c8d8d018a36cc6f7832d084e17a451385dd0a06133a03dc18b0926007c61488bf07d610c460e881b1022201c2df83890c0e1e6c0454031803e00844548313060e0014249807b029600c406d886510b6068c06183c9015a033c09b840313c20d641d140ad82e60e2423a83eb004e2fca03dc0d7003e00844548313060e001424983eb07ee10c403d881b1022070c40384750712181c013808b8d0e1bcc3a283fb0c520e7c4f0407b87d6007c01088a906260c1c002849300f6036c432885b17ce11d41c480270de501ee591801f004222a4189805d803e010c2df891880630f845e4402180f608dc0688021013a08dc0028493003e0c24018808b0296274c05480c51b1a017406e853513ca02b432680d8815b007c08a87b48117007c04c8818806300140a8808b117e05440028309004208dc00f8031183a0172018cc6b0061017600f809910d500c663680df01aa1ed2010c23701a2031c04e8237000a124c00f8309004200c40c5805d029602a4056403d803e00f202ec08b102500c606383090042001430c809d046e124c00f847b01a601743e780cf088e052c2368031015b03146c689e8804300142f7809d046e124c00f83f7015a062c06e85350b7e00840a580a9018a36344f280e313cd0376249801f01ba206c62f814b0f6d02b611b849301a6017443287cf029602a406180c51b1a0f84056405d93a631ac21585d310221d8c057855107920172069c0db13a6206a063c237018e03466108314818f05440028309011622fc04e801b010d022e236808b18510266002809901b102de6d68864816b0c4445240ad8792278a055c0d9190e17445a3862e8133173416682bd170500be04e802e80f70d4467c40278c0e009a02ecc9f0e82341a01cc1531435009e0b98666800b001416d801f004e246a017c53315ed009e01c802f08de009c6164039800a00bc2378dad1842282c6088a930786007c6098313075a22a404e8039129a1e2c4a189310a660e2403d403988ee007c1f580390f5e03341c481730c16330c366403987d6007c01c812903121a1c34686e91222007c1c48af50c1e24ca01cc477003e2044403838902e6182c6618aea805f00bc01c403d82861e2a017c00505c2007c3fd801f005e00ee1d68912805f0014017803b003e017418388a9013a00f202ec01f00ba0644426403b807606dc67c402f805e2c8c00f87fb003e02641d689510f162da44a64099807a007c04c8798807b04a400f81890d221d4448c803d1185010e1ff86fb0d2204a400f897b031205cc04e88a9060e034a017c005075a353422283e10a120b7c1668bf709f2109c1be8383005e118402183610b4a2b7453d403b888a35346a08c2907ce26b42848bf7084e0df46828461020e3722013c2e10009005e04d8130800b009c6ed8027061e005c00287bf002e00143e08603004e0c0418687ab1bd61e02013c069002f007c0028027061e11bc00b83e30f71005e0138005002e11bc1f140178bc20c4c4528309061e007c066809d0c1611bc6108dad002e1d643d74027804e376c01d8027003e25841d689530156016c40e40ab803e011465085350c8a24e201dc0271bb600ec1c380d68077009c00f803b0762254201dc0270076016e0d88d008077007c01d881a804f00140138301061a016c3e187ad131e1e0a02dc00500b60eb43c5405b870e00143c94027803e1e24002c00502b60014065830d015202644fc805b000a009c180830d114a02ac0d78183112902865168a5514e5016e013800500b62c544b38b15013206cc22380cb06020c3449f80a9114a2a1443b8c5f016e258c1a28d5b1a4223e202dc027117e0fac002830f06020c344b380ad127e229436681af0c1605cc34382c7044a258a013c00505b200141878099117e00140658301061a02a402d80a10b7e009c05a40a1818e20b202dc0cb000a0c340548099117e02840658005061a02a418080c713f206bc1a3805b1431031e065830d01cd02862df88a5004f026c072400580d2009c223801f01420014608867110de317c1ea894a800b258400289530e8634940d4886f18be252c1ed8b6912b500164b085bf0132258400281ad10de0c1c0b788a9025a17e2050c027018e007c18483131152111c3388c1118420f540508c5f02de2f6449740c7875a009c00f80e90132054406588e3000a) (q (ReplayFast.packedGroup 6 0xb644654025803e0094013401b8602006c41f4027802e009c02188ca804f005c00d802711960b6c02087610f9a202c0b7807a804f006c0028027007a0c1c18088a90376019c21b84870e122dd429a8a46807b009c00d8017000a00f402181bb03a5010e18688a6807b005c02087ea8037007c01e83010036010a01ec01b002e005446b401b803e008418083071152180c00d853500b1006e010830100362382010c0171171006e00d860300420c1c18088a9004e11041ac808e804f0084012c301060e22a402083010fd9008600b82db1195006e00d802500420c1c18088a9004e1e2c040894e804f0c04301842f0d0216fc4704021804a006c30180170042009c06387a88043180c00b830d117e10bc01e8149034e2b3c34087090b7e2dd401088b2807b10bc3018acf0d021c242df8689101622cc69b8dd8804b00f418383011152009445f403d8036180c00b803d126a06f45b1403d802e0c3445f86030a0e22cc567808d1bad009e40389310f5204a46b1401b85c2005c16d801b060e22a401380411025009e18388a9004b00f4567401b900e24c4094833d16f9005e00f80150036239400f801b16d6005c013886b00e22f2a00bc01b004e005c0b98025086a35243da40178136005a013c2e1002f007c00a8027003e006c00b8c33107d005e00f8015002e009e00d88e4802f007c002801b002e07043f68437090e1c245ba8a47086e121c383898308e601743ce4017803e005c00d806f004e1fb414b8437090e1c245ba8a470a561c1c5bf88e118ce0f941984027974a009c00d879902e63522013cba50bde006c3038473002e1fb421b89ab090e16dc383870916fe2dd452384b7196e1e740248913024210fc5d684570a5a0e5c013841107da18f42e185510e6208e424f8555122101be56a801b814e0b9c11b831505b2006a010c06f148d006e0488607004210dc243870916ea006c313408d83560d0c0464091846e2b52010c0150fee08dc17380210629023611b861480df08dc03740218c0e05cc3f484370f3a2df465b868100921c1c38481230d962dd452384b704860bbc59c85af0d92196c01085c2811700140314017800a230400b88c680df0234521401b80361e72021c01511c9005e00f8015002e010c037830d0602022c468830d06020b8c45381450e9e2ea45be87ea811722d41708041101d01be00a80170086239403782e1013222a40a2874f17522df43f64043802e0b6c02140498dc6121a021c0171186024417087fa802f00540218049002d016e16c87cc802f010c00b801500b6245c461860312020c1c062405b92b624e4437830702de02d44544043802e005402d808b015a010c46140ad98662152045c30d011610d405688b08117263c45b405b85ce005400b8d7712362f2c48b4017802a022c00b804980920c044684049861a0c0402480c30c06234c02d82d90fc9030e16c880e80930c3418080490c06030c02d88ae818722cc5be8ae1028901261868301116a010601e8b7c802f022c061804112021fec18388a90136005c3cc4041809224cc18380411151031e49a84350d0216dc0c681bc818b016c45440c38116005403784370186031418388a90a622fc452340c58c0624d42978058818724e4055cb7d060e02ac384408b91862314021c4350cf5005600f808b00860b8c00a408b802a0b8404540b7997e1cb200ac01505b6010a00ac00511ba00543fd40b58a6202741e688f4802b246400280150376022c4c18437090e1c1c57f80b51202326418b8cff109902d621b84870e122dd4344870708e6181c4f08dcd004d02ae59588a8812310dc33d4015802a022c2f28bf6802b005404585e518e2240200ac7ed01160af41658b55059a142416585fd0156179423f83f1175a101c22b845916ca29ac3248aef06da1c54034836b03320eec57680150122024c3ce408b81162382056c4870e122dd437e88c2815705cc5be87090d12300446d409b859630da045c01f0115026618388ca804b2904012408b8bde010c45d4087833e0684210816c81031c5c38486e70a6a026c1e78c9300b101ee5fa871680ef04e4034c43d026501761cb80268087010c053405b8a62016644d87168087010c4634045948629c2021c04300822312021c98f0075010638b803d96561c2201dc0050602233a01ccae30d9900be21e835a80431c5c0b986070e121a245ba81850c4e006e12482b2802f334c384868916ea2a42002c02f05b600bc6ed8005005e11ec00b846f0c1a0c1418883510cd602d42488b4b08360bc46674017805e0b64017815b005e0c3405480210a96001456b803900361f643ad80170f8d006e017830d015200842a58301117e001456b803b0036229404e89f480370084002802f15ae22fc180803b061a02a42a58353114a1ccc04e877300361dc201dc87310ea328442e4039805e0c3405480210076152c452809d007100ee60e88be8063007c45d402f806200bc18980050c1a11bc055403180620b840174031806200ea017c02f00d100c6018801f183a1fb2018c0311646007c426403b803e00ea018c01f0f3200c45b4808680630084461402f81ae00bc0b78021003e00c4223803d08de0c4c33888a5078602740c2868d0dd2237c29983a5071236b446c403d806200bc66080870b7e10c4017802100de14bc5b4862b0e8a) (ReplayFast.packedGroup 6 0x1e12033c7d30faa32343e2405985260c0c1ab405399c22b9a024c05306be00d40244053814a018c2658048804f0b643f480150906009c026c437027e1a145be404984c209ac1158544807f231c024803f002a1c5c384868913c211cc3838607009a016201fc03f00cd0126018883d007f0b6400a816f0062120c239803f0c0e299400e89a10372042407d8ac1142e0e741c98678807f012416d803f0fd62d7c5e08709062e2cac453829500aa057201fc7eb05b62d7c02988d10e121c2c38180690a5e0f340118ca3007e1cea029c2db11a500fe2db843d007d012600a82db003e22e43038b6b023e24ac13684350e2e311402c85b9100a012433d8a410e0e1c2429a8123050e1b2c3448b7511621afc1578052807f048401f840680d30b5c43d406780620b6c422405b890e1c1c42a869d1215008e16c80150046120c01880cb0ead008e3c2802305b60b644628089117e2b3c3848ae9118e2f9c3f4402385b6016c03682d9117e230c173802280bb005427e4023918a008c3f4405b85b622fc033805d00b61e5c16c8089117e2b3c3858bbb00ea24fc40684bd02fa055a02dc0310eda00c4044886105b6217c2df8c2500b5017616c806700de120c018808903720172033c2d900e201a4033807b017e0c5c5e087f880f70b6c03388bf00e22b3c3848ae900f6202449e8be7127501ee45f807b127e008c406407b917e01d6567870915d21fac5f388d280cf019c038c2d900da01a403780bf062e2f043f4406f917e0b6c65b88030d8e2002036c031107501a6034806d11ad008e567870b17761c2457486890e0e2bfc0b7842f0252309409f8c4703020ff439d802280db01a446882d9117e0b6c034806d00de234a011c5bb02aa326c03a8023145101be5678707085e1c2c5dd870915d21a2457f816f0fd604a4612813f188e2e7c0c083fd0b76055464d807507ae008e011865f0d861944158811c80db019c034c2d900d222fc65c8c330fed01a645f8acf0e121a240188c3d0f91019e41e8031805e00c2031cc6304d500be16c802e80bb0054532404d93420172017c007006100863068040800f0b5c010802f009a001c5878089132e16dc2ed88bf0fee04a41ff86fb0cba223c66487a680ab005425181cf0a7e26a2026c02f004200540038541132e013419282c31b7d0136010802f000e1a5424189970bb6208445f85b70a820a5400a82d112ca205429185a90b4e0f0c277848516ae1c2c094870319c617d43f9402f914a008400a8007011200bc0bd83250c2602a417c82fb05860afc3188b1103360e12017c021000e022416d8015005e01b43188b4301520d3408f402f805e1fca003c007118d00be3f087170e121a243f58aeb0eb9001e16b8015131a001a013c0550039001e01387e90042019c38b870915d22f9c45f8007009a232400a83250c3203cc59e85b505860b04114802f05e501363848ae917ce22fc19280151426018c3858bbb111e1e9c02688b080c70c9400a817b035605dc05d80b9027218741618068800f019c3f4802700de08dc03187170e0e2dfc6338bcb0e160c945dd82e70316007c3c2832110f6332436786d31836049c09186b5027a05041118c65000e02bc0b8838b012a01fa037c0670fd21c5c3848ae917ce22fc3858bbb0e06009c192843700de1c2c5dd878510f62294026c057183604f4026406f8bc20c9400d801502f606ac5e181770176108409e80b9027217dc65581590c3a13bc2db8055057e13845d6840710f2347c01a8b110d35019e16d88c480c70054285404d8e2619dc3848689012e37441388c7701c1009e00a88b908e605cc30389a10fd22df4288879c8043230c0108329017e013416d806307a60b5c4018c5b0e162eec0134063809a0f4c24487090d1219b2029c17313c2181c31380b105dd013616b80210fd2014c0268329017e005416d80630f221e5c36e80f304520adc5be870b0e061c2457487770f4a323439d8ca317ce177c09085b7117e10f403483f10e2a2f7c05b406380421fa4029804d065202fc21b867b0f49013600a832905ae0a4c0d582db00c601bc0a680bf009a019c442406f802a0ca40d582db029a0a4c05f88d3009b1b740798a7d1bd22f1c0bb8bc5057e2bb402684a1013e33cc1354063865206ac05f806311f62df43858703065202fc446844b0e76328c5728d31024216dc03488be80c72df43848b750d1232dc3038b8f117e189c52785b7010e160c2bc80bd14ba1b94530405385ae1fa43c282db16fa1c240108329017e00540d5805300c6234c03388791656224a033cb7d0e161c0c39d8ca3024204a42db88bf00d234c2031c021065200540d5805302f205340ee82bb095220942338bae80a737a40298b3c809f00540a34043800a2672020c015166d00f600a82d480770c140414039800a2ac2013c92915462232010c8c311920b5c16d8020804b09f43ed4021918a2e7c43d401b9b22075c0a78c64802f0d5c00ac005002e00541878062802f007c00d8015061e0c4c4548017080a22fc01c8ace80370054187804e802f005418783130fda2df438486890d9a22a200ac8c7002e001400a88f70036005c18688a5007605cc6f1401b8116005e00f8015002e239416c801f002a008418080170156207200bc017060e0c0400d801f1151006e626801f0036005e00f8025002e)))) (q (q (ReplayFast.packedGroup 6 0x1c01088c3004a2e7c42c4025986620140e3873a8043243c2f08c8d1185006e056892a801f003c01188bf002202fc18b8b0f05b21fbc0c88840801f0084008400985ae21ec003801b06220024012801b001211bc16d8007001e1e140248057004e242c0158855035e3352015c31f1566064434b88bf177630ec37840278f0a006c004800f009211bc2f08439118609f4279868300c2110c6d68c73109d003e00d8009001e2322012c2950a82010c4cb86111541003e2378d3f19a9002616d82d900360c44003800f052a15044cb85b705a2176c6778965117e208401180850ade169c2778009124a00941ff8ae90e6e24842f085f4804b176c01182d90fdd00265878008801f0b6c003800f0056009c01a88c105b6001c018843700b6178401240358f3e00c4619876a804f242c2f08797120e015c018804d004d00ae16d82d903c2338c3fc87ff006230cc03387d6801f006c188800f05b60b64402802b00ae2494018804d10b100ae3dd80350f81003e16d81e1017e183469f8c3106920104011802b001d009601288c2806b1ef46728c8c804f2174012c43509e61cfc48e401b8022006c1aa800514c9006e16d88c700360044003802511720cbc0b98005000e0d5c0d7804900ae310c09488bf0e860b4c1b789d719762322012c787065e0b640028357035e1e8c3af87a70e4a1daa00dc011000e006c02a815d069633e200dc8c300da00e2008c8c1000e00fa007ca5100e223ca003c00700d100263f78bed1081001e0138007001211bc0da8af28013009c00382d700120b44149801b0c260c0c02e80250039002616c8027060600245dc847108de18c41a5800705ae01bc00782bf04aa00ea007c8bf0526003c6c181bf03ae043c008897500e9003e149812e80130c0c013800f0c622ee468f825517d611c400381b50c260b5c02e82c100de22fc1498303004a020c0df81d7001225bc2b3808100e500960358065182d003e02c8007804e0c0c0038349052a01f416185d905ea25f46df400785b60b644bc80270c260b5c003846f177201042e482c305a2003c1a58cd4801f2e1c4318c1908de2ee42db8be50c260c0c17c812b08c621ec29588bf001e110c6bf400f88de020c2218dad06ca19c42b683c306f213b42ef800f004a021c66e8c26804b10c42f98bfb0e7a04a439587f1004a163a007c79117f604a43ae4007800e009c30982d7008201ba003c2d7000e0b44007801b869604bc6c189c0801f001c16180270bb616dc16d82d90c26306418182f902f622fc03c80230fde04a40298840800f009c30982d706060b1457d86310082001c6ca8d83037e075c6c88009078227da003c027000e0c0c318834b008e0afc0974007804e184c3a680270c260c0c007817b05f20afc16082d700360b6445f82c50c6201fc003802b8f1a09f4478400f8606009c309800f05b60b644bc8c1905ae06e4557802b009e00d417a825504ae00f45fc804b03b20144274836680970fc421e84010096361c03d8b9c809706e43c282f706de0dcc51f83d1078d00d61608b24805722fc18182d90372009c015863717d60b0415f826b00c600d4377402b804e0b641818613001e0b5c2a1802b05ea0e9c15f808a8057009c2a182d90372184c02e8303001e0b5c12a808b02760044015804b00461e32045c8bf0372022c6c181bf03ae2ab403a408b83722d9a041c08d01062c1c0c940878ece207c2c487d680ff020c230856680fb0c0c5dc8d7b0c6101ee09284e0808f00ec12a812e804f011c01381af06060c943868356808f0b6c01380471baa22fc0248303052606d419388c700f601f467b884480fb04fc5ea88c480f7216409f8bd511f9012616c87e8808f0b6c16b887b0092009c03e8049004e30fc1a58303008e0afc5f58bd680e7277c4ed83f91371011e0458027187e0d54039804907ee06cc16b834b010e01fc02b808d03b236540df81d709d216ac03d80090916011a046c0831392078c4e7407f8ed204fc42383e100fe36f2045c027187e06cc3f4408786aa06cc1a582d706062d4c6c38d0907c2110c03f8add04c209ac2d5822b08c215c2041c9d5160e2a1a03fc30317ae13ec281845b17d60ae4059404985ae21ec61f802703660b5c02488bf06aa1e1403f80570252020c4ea81631465020e13e8843191219fa03fc02703660b5c02488bf06aa0c0c03f80870106360c0eb8d910e4e288a043c2cf05a2134c2b34083952a2a1c58381e713aa2ad45a98d09094d01fe01287f080f725a44b6404986aa0d2c013847b060610ec23682d300f60124176817f019101ce0138c3f03660b5c181834b06aa1864637864b177a003c2f585e900e605742ad8539039e09ac17680931a1222fc03f87db0cfe20ba03fc92709c101ce61f834b18de17ac2ef83030c32192c01381b305ae0d5403f80730eea1f6c0418af9117d020e041883517fa20da041c13f02de0ad2039cc6f083e186432585eb00fe17a4213800f177a0f54039407f95da15ac17a851718a901ce246845708b62fac68f80b3057e2bb41dd8d8706fe1382025c0c1159a0bda023c07f09c2261c023804b00e502060f781f51519009e46080311182009c41d407f9b06117203dc2cf05a20afc5f58bac80f3008c479400f801e002c5984075936201e40f881ef137d01c627988f080df008c43f406d84fa) (q (ReplayFast.packedGroup 4 0xae001851d008e002c29e8029002a003401d8006800700540038003099a0b5c014802f005a0b4403b81348007001c00a80028053001c16b802a80070034001401b89861b12006c839000e0034663829f09860054362400d801a001c2618015155500360038035005200541a483551072003417a8d1f05862ee2006c007001a0aec00d402d899a00dc0154009801200f45f4400588de001c002847b007e21441dc802c808f0064003403b949e06744f8401b80362932000c00100762ac2012c2d70049001e00388a4808708dc051402d846e00b2020c2371621003611b800c807f08dc292403d846e265201dc2370e2100e611b8b42806b08dc67a4031846e25aa017c237161100ae11b81d0805308dc2a54027846e1532012c0070592001c1688015001618c45888025057e0b4401d4025800e0b3c58482d1140600544528025001600cc3188233117e009c1aa86ee804f0da45188029047628bc1fc8a9e804b001c1644023946200a41248a35157a0fe45624021800e29d4452401b94ce0ba452b4011814222fa007c007140a2292004cac700be2a2a003c2d700122e84460800f000e00bc16d80110036224445188348037003c01782db0022001c442882f0e46223a008c00f005e001c008801b121500460048011001e0b640118089005e) (ReplayFast.packedGroup 3 0x54004800704da00c40e6829b0001002600a801b0012001a00dc341000e00e400a800700362812005c015001500b600a8007013a00b2019c015156100b66638a168057005417e4029802a0082013cb53008500860108ab0804b040402240218042005450b40218492004e00a8ac6801f00cc0144005836a0072001c00306a20014006800f00060d44009851d000e133401280268027000c1aa800b801a0082002c35500070054001851d000e001401384cd001a263401d400585b2001400a8007000614745d584cb099200e40208a770016004c45f813b0ddd0016001851d008e005416b808905b22d4c01580050039))) (q (ReplayFast.packedGroup 2 0x34004400b8682002a009cddb0059002e00580070066004c00d4015800e00bc1a582cf003a008420488be800b041c00a800480430054011401d802a2faa00dc0151515004e1238012801300546e980068003005400d80070002374c01e80208003006c0048001002a001c015801d01fa083416c80268003) (q (ReplayFast.packedGroup 1 0x7400282cf05a2063c0084005805a001416b80030026002c00482bf0002005c16880148013002c0038009010a0064251800e801300b4003800d004a) (ReplayFast.packedGroup 0 0x7c45d8009000e000c000834900510006005800705ae00bc00982bf0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19883 : (runProg 6 (evenMask 217) (s19883,get4 s19883 0) p19883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h36 h64 h78 h87 h90 h91 h92 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4373 u23 23) u27 27) u87 87) u91 91)
  have u81 := (R (R (R (R Z4374 u23 23) u27 27) u87 87) u91 91)
  have u33 := (R (R (R (R Z4375 u23 23) u27 27) u87 87) u91 91)
  have u97 := (R (R (R (R Z4376 u23 23) u27 27) u87 87) u91 91)
  have u14 := (R (R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87) u91 91)
  have u100 := (R (R (R (R (R Z5523 u23 23) u27 27) u36 36) u87 87) u91 91)
  have u38 := (R (R (R (R (R Z5524 u23 23) u27 27) u87 87) u91 91) u102 102)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s19883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4999 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1021,Z6942,Z1021,Z1021⟩,Z2202,Z3105⟩,⟨⟨(R u65 Z221 65),(R (R Z5336 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1222 u23 23),(R Z7425 u30 30),(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3434⟩,⟨⟨Z393,(R (R Z5653 u27 27) u91 91),Z393,Z393⟩,(R u90 Z1546 90),Z2665,Z3739⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z6276 u16 16),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,(R u100 Z1886 100),Z2852,Z4810⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z7059 u16 16) u30 30),Z1042,Z1042⟩,(R u107 Z2230 107),Z3163⟩,⟨⟨Z285,Z5413,Z285,Z285⟩,⟨(R Z1248 u87 87),(R Z7601 u30 30),(R Z1248 u87 87),(R Z1248 u87 87)⟩,(R u113 Z2506 113),Z3489⟩,⟨⟨Z459,(R (R Z5699 u27 27) u91 91),Z459,Z459⟩,(R (R Z1593 u23 23) u27 27),(R u113 Z2719 113),Z3799⟩,⟨⟨Z775,(R (R (R Z6597 u30 30) u64 64) u128 128),Z775,Z775⟩,(R (R u38 Z1964 38) u46 46),Z2882,(R (R Z4845 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5230 u23 23) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R Z7305 u16 16),Z1102,Z1102⟩,(R u107 Z2272 107),(R Z3235 u64 64)⟩,⟨⟨(R Z347 u87 87),(R (R (R (R Z5527 u23 23) u27 27) u87 87) u91 91),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u113 Z2549 113),Z3550⟩,⟨⟨(R u43 Z521 43),Z5751,(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z2775,Z3866⟩,⟨⟨(R Z829 u78 78),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2048,Z2960,Z4902⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5266,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1142,(R (R Z7367 u16 16) u30 30),Z1142,Z1142⟩,(R u109 Z2323 109),Z3352⟩,⟨⟨(R Z374 u16 16),(R (R Z5548 u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u92 (R u90 Z1455 90) 92),(R u113 Z2604 113),Z3619⟩,⟨⟨(R u92 Z599 92),Z5788,(R u92 Z599 92),(R u92 Z599 92)⟩,(R (R Z1782 u97 97) u102 102),Z2819,Z4740⟩,⟨⟨Z989,(R Z6885 u16 16),Z989,Z989⟩,(R u100 Z2092 100),(R u43 Z3005 43),(R (R Z4952 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5008,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R Z6973 u30 30),Z1025,Z1025⟩,Z2206,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z232 65),(R (R Z5357 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1226 u23 23),(R Z7457 u30 30),(R Z1226 u23 23),(R Z1226 u23 23)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3452⟩,⟨⟨Z397,(R (R Z5659 u27 27) u91 91),Z397,Z397⟩,(R u90 Z1552 90),(R u100 Z2671 100),Z3759⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z6304,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,(R u45 (R u38 Z1892 38) 45),Z2863,(R (R Z4816 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z7173 u16 16),Z1076,Z1076⟩,(R u107 Z2239 107),(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5421 u23 23) u87 87),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1252 u87 87),(R Z7654 u30 30),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u113 Z2512 113),Z3498⟩,⟨⟨(R u14 Z472 14),(R (R Z5705 u27 27) u91 91),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1608,Z2731,Z3825⟩,⟨⟨Z810,Z6624,Z810,Z810⟩,Z1996,(R Z2890 u128 128),Z4849⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5234 u23 23) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1111,Z1111⟩,(R u107 (R u100 Z2276 100) 107),(R Z3260 u128 128)⟩,⟨⟨(R Z352 u87 87),(R (R (R (R Z5531 u23 23) u27 27) u87 87) u91 91),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,(R u113 Z2553 113),Z3561⟩,⟨⟨(R u107 Z545 107),Z5772,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u92 Z1656 92),(R Z2783 u102 102),Z3875⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z6792 u64 64) u128 128),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,(R u38 Z2053 38),(R u90 Z2979 90),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨Z179,Z5273,Z179,Z179⟩,⟨Z1146,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1146,Z1146⟩,(R u109 Z2327 109),Z3382⟩,⟨⟨Z381,(R (R Z5568 u23 23) u87 87),Z381,Z381⟩,Z1477,(R u113 Z2616 113),Z3675⟩,⟨⟨(R u92 Z611 92),Z5970,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u107 Z1827 107),(R Z2835 u87 87),(R (R Z4770 u23 23) u87 87)⟩,⟨⟨Z995,(R (R Z6900 u64 64) u128 128),Z995,Z995⟩,(R Z2099 u102 102),(R u107 Z3037 107),(R (R (R (R Z4967 u23 23) u27 27) u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5014,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1029 92),(R Z7003 u30 30),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u43 Z2217 43),(R u109 Z3139 109)⟩,⟨⟨Z244,Z5370,Z244,Z244⟩,⟨Z1240,(R Z7503 u30 30),Z1240,Z1240⟩,(R Z2484 u128 128),Z3458⟩,⟨⟨Z401,(R (R Z5665 u27 27) u91 91),Z401,Z401⟩,Z1560,(R u49 Z2687 49),Z3763⟩,⟨⟨(R Z748 u16 16),(R (R Z6348 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u38 Z1944 38),Z2867,(R (R Z4823 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5198,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z7229 u30 30),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u43 Z2245 43),(R Z3206 u128 128)⟩,⟨⟨Z302,(R (R Z5453 u27 27) u91 91),Z302,Z302⟩,⟨(R (R (R Z1276 u17 17) u26 26) u27 27),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R (R Z1276 u17 17) u26 26) u27 27),(R (R (R Z1276 u17 17) u26 26) u27 27)⟩,(R u49 Z2523 49),Z3506⟩,⟨⟨Z489,Z5711,Z489,Z489⟩,(R Z1621 u91 91),Z2749,Z3842⟩,⟨⟨Z821,(R (R Z6712 u64 64) u128 128),Z821,Z821⟩,Z2020,(R u113 Z2934 113),Z4863⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5252 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1125,(R Z7338 u16 16),Z1125,Z1125⟩,(R u45 Z2311 45),Z3317⟩,⟨⟨Z357,(R (R Z5538 u23 23) u87 87),Z357,Z357⟩,(R u92 (R u90 Z1348 90) 92),(R u113 Z2557 113),Z3609⟩,⟨⟨Z565,Z5777,Z565,Z565⟩,(R u92 Z1663 92),Z2787,Z3879⟩,⟨⟨(R Z932 u81 81),(R Z6820 u30 30),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u38 Z2065 38),(R u90 Z2985 90),Z4931⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5299,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1213,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1213,Z1213⟩,(R u109 Z2361 109),Z3390⟩,⟨⟨Z385,(R (R Z5577 u23 23) u87 87),Z385,Z385⟩,Z1500,Z2637,Z3688⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z6010,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R u100 Z1877 100),(R Z2839 u87 87),Z4781⟩,⟨⟨Z1002,(R (R Z6923 u16 16) u30 30),Z1002,Z1002⟩,(R u109 (R u107 Z2129 107) 109),(R (R Z3074 u28 28) u64 64),(R (R Z4975 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5018,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1033 92),(R (R Z7015 u64 64) u128 128),(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u43 Z2224 43),(R u109 Z3147 109)⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z5378,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1244,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1244,Z1244⟩,(R u49 Z2491 49),Z3464⟩,⟨⟨Z405,(R (R Z5670 u27 27) u91 91),Z405,Z405⟩,Z1575,(R u113 Z2712 113),Z3774⟩,⟨⟨Z767,Z6476,Z767,Z767⟩,(R u38 Z1955 38),Z2873,(R (R Z4839 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5207,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R Z7295 u16 16),Z1096,Z1096⟩,(R u43 Z2252 43),(R Z3210 u128 128)⟩,⟨⟨Z328,(R (R (R (R Z5521 u23 23) u27 27) u87 87) u91 91),Z328,Z328⟩,⟨(R u90 Z1287 90),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u49 Z2528 49),Z3525⟩,⟨⟨(R u90 Z505 90),Z5716,(R u90 Z505 90),(R u90 Z505 90)⟩,(R (R (R Z1646 u16 16) u28 28) u30 30),Z2764,Z3860⟩,⟨⟨(R Z825 u78 78),(R (R Z6763 u64 64) u128 128),(R Z825 u78 78),(R Z825 u78 78)⟩,Z2043,Z2947,Z4867⟩⟩,⟨⟨⟨Z162,(R (R Z5257 u27 27) u91 91),Z162,Z162⟩,⟨Z1133,(R (R Z7362 u16 16) u30 30),Z1133,Z1133⟩,(R u109 Z2316 109),Z3326⟩,⟨⟨Z365,(R (R Z5544 u23 23) u87 87),Z365,Z365⟩,(R u92 (R u90 Z1451 90) 92),(R u49 Z2579 49),Z3615⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5784,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1731,(R Z2810 u23 23),Z3885⟩,⟨⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R (R Z984 u81 81) u87 87) u91 91),(R (R (R Z984 u81 81) u87 87) u91 91)⟩,(R u100 Z2082 100),(R u90 Z2990 90),Z4935⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5313 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1218,(R (R Z7410 u64 64) u128 128),Z1218,Z1218⟩,(R u45 (R u43 Z2395 43) 45),Z3403⟩,⟨⟨Z389,(R (R Z5581 u23 23) u87 87),Z389,Z389⟩,Z1515,Z2659,Z3713⟩,⟨⟨(R u109 Z659 109),Z6204,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u100 Z1882 100),Z2844,Z4789⟩,⟨⟨(R u92 Z1017 92),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z2175,(R (R Z3078 u28 28) u64 64),(R (R Z4991 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5000 u27 27) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1022,Z6959,Z1022,Z1022⟩,Z2203,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z225 65),(R (R Z5339 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1223 u23 23),Z7429,(R Z1223 u23 23),(R Z1223 u23 23)⟩,Z2435,Z3437⟩,⟨⟨Z394,(R (R Z5656 u27 27) u91 91),Z394,Z394⟩,Z1547,(R u100 Z2666 100),Z3741⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,(R u100 Z1888 100),Z2853,Z4812⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5043,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1064 u17 17) u23 23),(R (R Z7117 u64 64) u128 128),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,(R u107 Z2233 107),(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z294 u78 78),Z5416,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1249 u87 87),(R Z7603 u30 30),(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R u113 Z2507 113),Z3491⟩,⟨⟨(R u14 Z460 14),(R (R Z5700 u27 27) u91 91),(R u14 Z460 14),(R u14 Z460 14)⟩,(R (R Z1598 u23 23) u27 27),(R u113 Z2720 113),Z3800⟩,⟨⟨Z776,(R (R (R Z6598 u30 30) u64 64) u128 128),Z776,Z776⟩,(R (R u38 Z1965 38) u46 46),Z2885,(R (R Z4846 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5231 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1105,Z1105⟩,(R u107 (R u100 Z2273 100) 107),(R Z3236 u64 64)⟩,⟨⟨(R Z349 u87 87),(R (R (R (R Z5528 u23 23) u27 27) u87 87) u91 91),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u113 Z2550 113),Z3553⟩,⟨⟨(R u43 Z525 43),Z5768,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u92 Z1652 92),Z2778,Z3868⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z6779,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,Z2049,(R Z2970 u26 26),Z4903⟩⟩,⟨⟨⟨Z173,Z5267,Z173,Z173⟩,⟨Z1143,(R (R Z7368 u16 16) u30 30),Z1143,Z1143⟩,(R u109 Z2324 109),Z3353⟩,⟨⟨(R Z375 u16 16),(R (R Z5549 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u92 Z1458 92),(R u113 Z2605 113),Z3620⟩,⟨⟨Z602,Z5850,Z602,Z602⟩,(R u107 (R u100 Z1815 100) 107),Z2821,Z4741⟩,⟨⟨Z990,Z6895,Z990,Z990⟩,(R u100 Z2093 100),(R u107 Z3028 107),(R (R Z4954 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5009,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1026 92),Z6978,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u43 Z2213 43),(R u45 Z3121 45)⟩,⟨⟨(R u65 Z233 65),(R (R Z5358 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1227,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1227,Z1227⟩,Z2479,Z3454⟩,⟨⟨Z398,(R (R Z5660 u27 27) u91 91),Z398,Z398⟩,Z1554,(R u100 Z2673 100),Z3760⟩,⟨⟨Z724,Z6320,Z724,Z724⟩,(R u45 (R u38 Z1899 38) 45),(R Z2864 u64 64),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5054,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1077,(R (R Z7179 u16 16) u30 30),Z1077,Z1077⟩,(R u107 Z2240 107),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5429 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1253,(R Z7655 u30 30),Z1253,Z1253⟩,(R u113 Z2515 113),Z3500⟩,⟨⟨(R u14 Z477 14),(R (R Z5706 u27 27) u91 91),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1614,Z2734,Z3829⟩,⟨⟨Z811,(R (R Z6628 u64 64) u128 128),Z811,Z811⟩,Z2006,(R Z2891 u128 128),Z4856⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5247 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R (R Z7323 u16 16) u30 30),Z1114,Z1114⟩,(R u107 (R u100 Z2277 100) 107),(R Z3261 u128 128)⟩,⟨⟨Z353,(R (R Z5532 u23 23) u87 87),Z353,Z353⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,(R u113 Z2554 113),Z3589⟩,⟨⟨(R u107 Z547 107),Z5773,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u92 Z1657 92),(R Z2784 u102 102),Z3876⟩,⟨⟨(R u90 Z920 90),Z6794,(R u90 Z920 90),(R u90 Z920 90)⟩,Z2059,(R u90 Z2982 90),(R (R Z4925 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z5274,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1147,(R Z7383 u16 16),Z1147,Z1147⟩,(R u109 Z2328 109),Z3384⟩,⟨⟨Z382,(R (R Z5572 u23 23) u87 87),Z382,Z382⟩,(R Z1489 u30 30),(R u113 Z2617 113),Z3677⟩,⟨⟨Z613,Z5972,Z613,Z613⟩,(R u100 Z1866 100),(R Z2836 u87 87),(R (R Z4772 u27 27) u91 91)⟩,⟨⟨Z996,(R Z6908 u30 30),Z996,Z996⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3042 107),(R (R Z4968 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5015,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1030 92),(R Z7005 u30 30),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u43 Z2218 43),(R u109 Z3141 109)⟩,⟨⟨Z247,Z5371,Z247,Z247⟩,⟨Z1241,Z7507,Z1241,Z1241⟩,(R Z2485 u128 128),Z3460⟩,⟨⟨Z402,(R (R Z5666 u27 27) u91 91),Z402,Z402⟩,(R u90 Z1563 90),(R u49 Z2688 49),Z3764⟩,⟨⟨Z753,Z6356,Z753,Z753⟩,(R u38 Z1947 38),Z2869,(R (R Z4824 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1093 u81 81),(R (R Z7237 u64 64) u128 128),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u43 Z2246 43),(R Z3207 u128 128)⟩,⟨⟨Z309,Z5461,Z309,Z309⟩,⟨(R (R (R Z1278 u17 17) u26 26) u27 27),(R (R Z7672 u64 64) u128 128),(R (R (R Z1278 u17 17) u26 26) u27 27),(R (R (R Z1278 u17 17) u26 26) u27 27)⟩,(R u49 Z2525 49),Z3517⟩,⟨⟨(R u90 Z495 90),Z5713,(R u90 Z495 90),(R u90 Z495 90)⟩,(R Z1622 u87 87),(R u38 Z2750 38),Z3849⟩,⟨⟨Z822,(R Z6715 u16 16),Z822,Z822⟩,Z2032,(R u113 Z2937 113),Z4864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5253 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1127,Z1127⟩,(R (R u45 Z2312 45) u46 46),Z3322⟩,⟨⟨Z359,(R (R Z5539 u23 23) u87 87),Z359,Z359⟩,(R u92 (R u90 Z1349 90) 92),(R u113 Z2558 113),Z3610⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5778,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1665,Z2795,Z3880⟩,⟨⟨Z936,Z6824,Z936,Z936⟩,Z2069,(R u90 Z2987 90),Z4932⟩⟩,⟨⟨⟨Z188,Z5307,Z188,Z188⟩,⟨Z1215,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1215,Z1215⟩,(R u45 (R u43 Z2383 43) 45),Z3392⟩,⟨⟨Z386,(R (R Z5578 u23 23) u87 87),Z386,Z386⟩,Z1503,Z2646,Z3707⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z6012,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,(R u100 Z1879 100),Z2840,Z4782⟩,⟨⟨Z1005,(R Z6924 u16 16),Z1005,Z1005⟩,(R u109 (R u107 Z2140 107) 109),(R (R Z3075 u28 28) u64 64),(R (R Z4976 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5019,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,(R (R Z7033 u64 64) u128 128),Z1034,Z1034⟩,(R u107 Z2226 107),(R u109 Z3150 109)⟩,⟨⟨(R u38 Z263 38),Z5381,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1245,(R Z7569 u30 30),Z1245,Z1245⟩,(R u49 Z2495 49),Z3465⟩,⟨⟨(R u1 Z414 1),(R (R Z5671 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1576,(R u113 Z2713 113),Z3793⟩,⟨⟨Z772,(R (R Z6492 u64 64) u128 128),Z772,Z772⟩,(R u38 Z1956 38),Z2876,(R (R Z4842 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5223 u23 23) u27 27) u87 87) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R Z7298 u16 16) u30 30),Z1098,Z1098⟩,(R u107 Z2269 107),Z3211⟩,⟨⟨Z331,(R (R (R (R Z5522 u23 23) u27 27) u87 87) u91 91),Z331,Z331⟩,⟨(R (R Z1306 u81 81) u91 91),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,(R u49 Z2529 49),Z3545⟩,⟨⟨(R Z507 u78 78),Z5747,(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z2769,Z3861⟩,⟨⟨(R Z826 u78 78),(R Z6767 u16 16),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2044,Z2949,Z4897⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5258,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1134,(R (R Z7363 u16 16) u30 30),Z1134,Z1134⟩,(R u109 Z2317 109),Z3328⟩,⟨⟨Z366,(R (R Z5545 u23 23) u87 87),Z366,Z366⟩,(R u92 (R u90 Z1452 90) 92),(R u49 Z2588 49),Z3616⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5785,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,(R u100 Z1771 100),Z2815,Z4734⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z6868 u64 64) u128 128),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,Z2083,(R u90 Z2991 90),(R (R Z4938 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z5328 u23 23) u27 27) u87 87) u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1219,Z7411,Z1219,Z1219⟩,(R u109 (R u107 Z2409 107) 109),Z3412⟩,⟨⟨Z390,(R (R Z5584 u23 23) u87 87),Z390,Z390⟩,Z1516,(R u100 Z2660 100),Z3715⟩,⟨⟨(R u109 Z660 109),(R (R Z6232 u64 64) u128 128),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u100 Z1883 100),Z2846,(R (R Z4799 u23 23) u87 87)⟩,⟨⟨Z1018,Z6933,Z1018,Z1018⟩,(R Z2176 u46 46),(R u92 Z3087 92),(R (R Z4992 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5001 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u92 Z1023 92),(R Z6962 u30 30),(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z2204,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z226 65),(R (R Z5352 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1224 u23 23),Z7430,(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R (R Z2457 u16 16) u46 46),Z3439⟩,⟨⟨Z395,(R (R Z5657 u27 27) u91 91),Z395,Z395⟩,Z1549,Z2667,Z3756⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,(R u100 Z1889 100),Z2856,(R (R (R (R Z4814 u23 23) u27 27) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5044,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R (R Z7144 u30 30) u64 64) u128 128),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u107 Z2236 107),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R (R Z5419 u23 23) u27 27) u87 87) u91 91),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1250 u87 87),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z1250 u87 87),(R Z1250 u87 87)⟩,(R u113 Z2508 113),Z3495⟩,⟨⟨(R u14 Z466 14),(R (R Z5701 u27 27) u91 91),(R u14 Z466 14),(R u14 Z466 14)⟩,Z1601,(R u113 Z2725 113),Z3818⟩,⟨⟨Z808,(R (R (R Z6599 u30 30) u64 64) u128 128),Z808,Z808⟩,(R (R u38 Z1967 38) u46 46),(R Z2887 u128 128),(R (R Z4847 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5232 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R (R Z7311 u16 16) u30 30),Z1107,Z1107⟩,(R u107 Z2274 107),Z3255⟩,⟨⟨(R Z350 u87 87),(R (R (R (R Z5529 u23 23) u27 27) u87 87) u91 91),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1338 90),(R Z7792 u30 30),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u113 Z2551 113),Z3557⟩,⟨⟨(R u43 Z530 43),Z5770,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1653,(R Z2781 u102 102),Z3873⟩,⟨⟨(R Z906 u17 17),Z6781,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u38 Z2051 38),Z2973,Z4921⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5270,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1144,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1144,Z1144⟩,(R u109 Z2325 109),Z3357⟩,⟨⟨(R Z377 u16 16),(R (R Z5550 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u92 (R Z1464 u91 91) 92),(R u113 Z2612 113),Z3671⟩,⟨⟨(R u92 Z608 92),Z5854,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u107 (R u100 Z1818 100) 107),Z2827,Z4747⟩,⟨⟨Z992,Z6897,Z992,Z992⟩,(R u100 Z2094 100),(R u107 Z3031 107),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1027,(R (R Z6981 u64 64) u128 128),Z1027,Z1027⟩,(R u43 Z2214 43),(R u109 Z3134 109)⟩,⟨⟨(R u65 Z237 65),(R (R Z5361 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,(R (R Z7482 u64 64) u128 128),Z1238,Z1238⟩,(R Z2482 u128 128),Z3455⟩,⟨⟨Z399,(R (R Z5661 u27 27) u91 91),Z399,Z399⟩,(R u90 Z1556 90),Z2676,Z3761⟩,⟨⟨(R Z746 u16 16),Z6330,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 Z1930 109),(R Z2865 u64 64),(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,(R u107 Z2241 107),Z3202⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5430 u23 23) u87 87),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1254,(R Z7656 u30 30),Z1254,Z1254⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3501⟩,⟨⟨(R Z483 u26 26),(R (R Z5707 u27 27) u91 91),(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R Z1619 u87 87) u91 91),(R u38 Z2742 38),Z3830⟩,⟨⟨Z812,(R (R Z6688 u64 64) u128 128),Z812,Z812⟩,Z2017,(R Z2892 u128 128),Z4858⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5248 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1122,Z1122⟩,(R u45 Z2309 45),(R Z3262 u128 128)⟩,⟨⟨Z354,(R (R Z5536 u23 23) u87 87),Z354,Z354⟩,(R u92 (R u90 Z1346 90) 92),(R u113 Z2555 113),Z3591⟩,⟨⟨(R u107 Z551 107),Z5775,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1659,(R Z2785 u102 102),Z3877⟩,⟨⟨(R u90 Z924 90),Z6801,(R u90 Z924 90),(R u90 Z924 90)⟩,(R u38 Z2063 38),Z2983,Z4926⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5275,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1201,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1201,Z1201⟩,(R u109 Z2356 109),Z3385⟩,⟨⟨Z383,(R (R Z5573 u23 23) u87 87),Z383,Z383⟩,(R Z1490 u30 30),Z2626,Z3680⟩,⟨⟨Z618,Z5982,Z618,Z618⟩,(R u100 Z1875 100),(R Z2837 u87 87),Z4773⟩,⟨⟨Z999,(R (R Z6916 u64 64) u128 128),Z999,Z999⟩,(R u45 (R u43 Z2114 43) 45),(R Z3047 u91 91),(R (R Z4969 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5016,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1031,(R Z7007 u30 30),Z1031,Z1031⟩,(R u43 Z2222 43),(R u109 Z3143 109)⟩,⟨⟨(R u38 Z251 38),Z5375,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1242,(R (R Z7511 u64 64) u128 128),Z1242,Z1242⟩,(R Z2486 u128 128),Z3462⟩,⟨⟨Z403,(R (R Z5668 u27 27) u91 91),Z403,Z403⟩,(R Z1569 u78 78),(R u49 Z2694 49),Z3765⟩,⟨⟨Z755,Z6384,Z755,Z755⟩,(R u38 Z1950 38),Z2870,(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5205,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R Z7261 u30 30),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,(R u43 Z2248 43),(R Z3208 u128 128)⟩,⟨⟨(R Z321 u23 23),Z5463,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R Z7681 u64 64) u128 128),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,(R u49 Z2526 49),Z3519⟩,⟨⟨(R u90 Z499 90),Z5714,(R u90 Z499 90),(R u90 Z499 90)⟩,(R (R Z1623 u87 87) u91 91),(R u38 Z2754 38),Z3854⟩,⟨⟨Z823,(R Z6722 u30 30),Z823,Z823⟩,Z2038,Z2942,Z4865⟩⟩,⟨⟨⟨Z141,(R (R Z5255 u27 27) u91 91),Z141,Z141⟩,⟨Z1128,(R (R Z7344 u16 16) u30 30),Z1128,Z1128⟩,(R u109 Z2314 109),Z3323⟩,⟨⟨Z360,(R (R Z5540 u23 23) u87 87),Z360,Z360⟩,(R u90 Z1358 90),Z2575,Z3613⟩,⟨⟨(R Z587 u16 16),Z5779,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u92 Z1668 92),Z2804,Z3881⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z6828 u64 64) u128 128),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u100 Z2080 100),(R u90 Z2988 90),Z4933⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5308,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,Z7399,Z1216,Z1216⟩,(R u45 (R u43 Z2393 43) 45),Z3395⟩,⟨⟨Z387,(R (R Z5579 u23 23) u87 87),Z387,Z387⟩,Z1513,Z2650,Z3708⟩,⟨⟨(R u45 Z634 45),(R (R Z6028 u64 64) u128 128),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u100 Z1880 100),Z2841,(R (R Z4785 u23 23) u87 87)⟩,⟨⟨Z1008,(R Z6928 u16 16),Z1008,Z1008⟩,(R u109 (R u107 Z2141 107) 109),(R Z3076 u28 28),(R (R Z4977 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5020,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1035 92),(R (R Z7036 u64 64) u128 128),(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u107 Z2228 107),(R u109 Z3151 109)⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z5399,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1246,Z7574,Z1246,Z1246⟩,(R u49 Z2499 49),Z3467⟩,⟨⟨Z429,(R (R Z5689 u27 27) u91 91),Z429,Z429⟩,Z1582,(R u113 Z2714 113),Z3794⟩,⟨⟨Z773,Z6504,Z773,Z773⟩,(R u38 Z1959 38),Z2878,(R (R Z4843 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z5224 u23 23) u87 87),Z88,Z88⟩,⟨Z1099,(R Z7300 u16 16),Z1099,Z1099⟩,(R u107 (R u100 Z2270 100) 107),(R Z3232 u64 64)⟩,⟨⟨Z335,(R (R (R (R Z5525 u23 23) u27 27) u87 87) u91 91),Z335,Z335⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z7778 u30 30),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,(R u49 Z2531 49),Z3546⟩,⟨⟨Z512,Z5748,Z512,Z512⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2771,Z3862⟩,⟨⟨(R Z827 u78 78),(R (R Z6770 u16 16) u30 30),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2046,Z2957,Z4900⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5264,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1137,(R (R Z7365 u16 16) u30 30),Z1137,Z1137⟩,(R u109 Z2320 109),Z3339⟩,⟨⟨Z369,(R (R Z5546 u23 23) u87 87),Z369,Z369⟩,(R u92 (R u90 Z1453 90) 92),(R u113 Z2602 113),Z3617⟩,⟨⟨(R u92 Z594 92),Z5786,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u100 Z1772 100),Z2816,(R (R Z4737 u23 23) u87 87)⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z6873 u64 64) u128 128),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2084,Z2993,(R (R Z4940 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5330 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1220,(R Z7414 u30 30),Z1220,Z1220⟩,(R u109 (R u107 Z2419 107) 109),Z3418⟩,⟨⟨Z391,(R (R Z5585 u23 23) u87 87),Z391,Z391⟩,Z1517,Z2661,Z3733⟩,⟨⟨(R u109 Z663 109),(R Z6236 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u100 Z1884 100),Z2847,(R (R Z4801 u27 27) u91 91)⟩,⟨⟨Z1019,Z6934,Z1019,Z1019⟩,(R Z2177 u46 46),(R u92 Z3098 92),(R (R Z4995 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5002,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u92 Z1024 92),Z6967,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z2205,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z227 65),(R (R Z5353 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1225 u23 23),(R (R Z7433 u64 64) u128 128),(R Z1225 u23 23),(R Z1225 u23 23)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3451⟩,⟨⟨Z396,(R (R Z5658 u27 27) u91 91),Z396,Z396⟩,(R u90 Z1550 90),(R u100 Z2668 100),Z3758⟩,⟨⟨(R (R (R u14 Z696 14) u30 30) u46 46),Z6296,(R (R (R u14 Z696 14) u30 30) u46 46),(R (R (R u14 Z696 14) u30 30) u46 46)⟩,Z1890,Z2859,(R (R Z4815 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5048,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1068 u17 17) u23 23),Z7150,(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,(R u107 Z2238 107),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z296 u102 102),(R (R Z5420 u23 23) u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1251 u87 87),(R Z7653 u30 30),(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u113 Z2511 113),Z3496⟩,⟨⟨(R u14 Z470 14),(R (R Z5703 u27 27) u91 91),(R u14 Z470 14),(R u14 Z470 14)⟩,Z1602,(R u113 Z2726 113),Z3823⟩,⟨⟨Z809,(R (R (R Z6600 u30 30) u64 64) u128 128),Z809,Z809⟩,(R (R u38 Z1968 38) u46 46),(R Z2888 u128 128),(R (R Z4848 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5233 u23 23) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R Z7314 u16 16),Z1108,Z1108⟩,(R u107 Z2275 107),(R Z3258 u128 128)⟩,⟨⟨(R Z351 u87 87),(R (R (R (R Z5530 u23 23) u27 27) u87 87) u91 91),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1342 90),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u113 Z2552 113),Z3560⟩,⟨⟨(R u107 Z542 107),Z5771,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1654,Z2782,Z3874⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z6788,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,(R u38 Z2052 38),(R u90 Z2976 90),Z4922⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5271,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1145,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1145,Z1145⟩,(R u109 Z2326 109),Z3361⟩,⟨⟨Z380,(R (R Z5566 u23 23) u87 87),Z380,Z380⟩,Z1466,(R u113 Z2614 113),Z3672⟩,⟨⟨(R u92 Z610 92),Z5872,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u107 (R u100 Z1819 100) 107),Z2830,Z4748⟩,⟨⟨Z993,Z6899,Z993,Z993⟩,Z2095,(R u107 Z3033 107),Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5011,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,(R Z7002 u30 30),Z1028,Z1028⟩,(R u43 Z2216 43),(R u109 Z3137 109)⟩,⟨⟨(R u65 Z239 65),(R (R Z5362 u27 27) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1239,(R (R Z7487 u64 64) u128 128),Z1239,Z1239⟩,Z2483,Z3456⟩,⟨⟨Z400,(R (R Z5662 u27 27) u91 91),Z400,Z400⟩,(R u90 Z1558 90),(R u49 Z2682 49),Z3762⟩,⟨⟨(R Z747 u16 16),Z6332,(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R Z1939 u97 97) u102 102),(R Z2866 u64 64),(R (R Z4822 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5196 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1090 u81 81) u87 87),(R Z7218 u30 30),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,(R u43 Z2243 43),(R Z3205 u128 128)⟩,⟨⟨Z300,(R (R Z5443 u27 27) u91 91),Z300,Z300⟩,⟨(R (R (R Z1275 u17 17) u26 26) u27 27),(R Z7658 u30 30),(R (R (R Z1275 u17 17) u26 26) u27 27),(R (R (R Z1275 u17 17) u26 26) u27 27)⟩,Z2522,Z3505⟩,⟨⟨(R u90 Z488 90),Z5710,(R u90 Z488 90),(R u90 Z488 90)⟩,(R (R Z1620 u87 87) u91 91),(R u38 Z2748 38),Z3831⟩,⟨⟨Z813,(R (R Z6700 u64 64) u128 128),Z813,Z813⟩,Z2018,(R u49 Z2902 49),Z4861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5251 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1124,(R (R Z7334 u16 16) u30 30),Z1124,Z1124⟩,(R u45 Z2310 45),Z3263⟩,⟨⟨Z356,(R (R Z5537 u23 23) u87 87),Z356,Z356⟩,(R u92 (R u90 Z1347 90) 92),(R u113 Z2556 113),Z3608⟩,⟨⟨(R u107 Z556 107),Z5776,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u92 Z1662 92),(R Z2786 u102 102),Z3878⟩,⟨⟨(R u90 Z927 90),(R (R Z6805 u64 64) u128 128),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u38 Z2064 38),Z2984,Z4927⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5276,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1212,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1212,Z1212⟩,(R u109 Z2358 109),Z3388⟩,⟨⟨Z384,(R (R Z5575 u23 23) u87 87),Z384,Z384⟩,(R Z1491 u30 30),Z2628,Z3684⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5984,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R u100 Z1876 100),(R Z2838 u87 87),Z4774⟩,⟨⟨Z1001,(R Z6920 u16 16),Z1001,Z1001⟩,(R u45 (R u43 Z2115 43) 45),Z3052,(R (R Z4974 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5017,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1032 92),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u43 Z2223 43),(R u109 Z3145 109)⟩,⟨⟨(R u14 Z261 14),Z5377,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1243,(R Z7534 u30 30),Z1243,Z1243⟩,(R u49 Z2490 49),Z3463⟩,⟨⟨Z404,(R (R Z5669 u27 27) u91 91),Z404,Z404⟩,Z1572,(R u113 Z2708 113),Z3773⟩,⟨⟨Z758,(R (R Z6400 u64 64) u128 128),Z758,Z758⟩,(R u38 Z1953 38),Z2872,(R (R Z4838 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1095,Z1095⟩,(R u43 Z2249 43),Z3209⟩,⟨⟨(R Z323 u23 23),Z5507,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1286 90),(R (R Z7687 u64 64) u128 128),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u49 Z2527 49),Z3521⟩,⟨⟨(R u90 Z501 90),Z5715,(R u90 Z501 90),(R u90 Z501 90)⟩,Z1625,Z2762,Z3859⟩,⟨⟨(R Z824 u78 78),(R Z6732 u16 16),(R Z824 u78 78),(R Z824 u78 78)⟩,Z2041,Z2946,Z4866⟩⟩,⟨⟨⟨Z158,(R (R Z5256 u27 27) u91 91),Z158,Z158⟩,⟨Z1131,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1131,Z1131⟩,(R u109 Z2315 109),Z3325⟩,⟨⟨Z363,(R (R Z5541 u23 23) u87 87),Z363,Z363⟩,(R u92 (R u90 Z1450 90) 92),(R u49 Z2576 49),Z3614⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5783,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R Z1675 u128 128),(R Z2809 u23 23),Z3882⟩,⟨⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R Z6848 u30 30),(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z983 u81 81) u87 87) u91 91)⟩,(R u100 Z2081 100),Z2989,Z4934⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5310,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1217,Z7406,Z1217,Z1217⟩,(R u45 (R u43 Z2394 43) 45),Z3399⟩,⟨⟨Z388,(R (R Z5580 u23 23) u87 87),Z388,Z388⟩,Z1514,(R Z2651 u36 36),Z3710⟩,⟨⟨(R u109 Z657 109),(R (R Z6100 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u100 Z1881 100),Z2843,(R (R Z4787 u27 27) u91 91)⟩,⟨⟨Z1016,(R Z6930 u16 16),Z1016,Z1016⟩,Z2155,(R (R Z3077 u28 28) u64 64),(R (R Z4978 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5039,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z7056 u16 16),Z1038,Z1038⟩,(R u107 Z2229 107),Z3158⟩,⟨⟨Z276,Z5408,Z276,Z276⟩,⟨Z1247,(R Z7598 u30 30),Z1247,Z1247⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3488⟩,⟨⟨Z455,(R (R Z5694 u27 27) u91 91),Z455,Z455⟩,Z1588,(R u113 Z2718 113),Z3795⟩,⟨⟨Z774,(R (R Z6532 u64 64) u128 128),Z774,Z774⟩,(R u38 Z1962 38),Z2879,(R (R Z4844 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5225 u23 23) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R Z7301 u16 16),Z1101,Z1101⟩,(R u107 Z2271 107),(R Z3234 u64 64)⟩,⟨⟨Z341,(R (R (R (R Z5526 u23 23) u27 27) u87 87) u91 91),Z341,Z341⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u49 Z2532 49),Z3547⟩,⟨⟨(R u43 Z519 43),Z5750,(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),Z2773,Z3863⟩,⟨⟨Z828,(R Z6774 u16 16),Z828,Z828⟩,Z2047,Z2958,Z4901⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5265,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1140,(R (R Z7366 u16 16) u30 30),Z1140,Z1140⟩,(R u109 Z2321 109),Z3351⟩,⟨⟨Z372,(R (R Z5547 u23 23) u87 87),Z372,Z372⟩,(R u92 (R u90 Z1454 90) 92),(R u113 Z2603 113),Z3618⟩,⟨⟨(R u92 Z597 92),Z5787,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1777,Z2818,(R (R Z4739 u27 27) u91 91)⟩,⟨⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R (R Z6883 u64 64) u128 128),(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,Z2085,Z2999,Z4946⟩⟩,⟨⟨⟨Z218,(R (R Z5335 u23 23) u87 87),Z218,Z218⟩,⟨Z1221,Z7419,Z1221,Z1221⟩,(R u109 (R u107 Z2420 107) 109),Z3433⟩,⟨⟨Z392,(R (R Z5586 u23 23) u87 87),Z392,Z392⟩,Z1518,(R u100 Z2662 100),Z3735⟩,⟨⟨(R u109 Z664 109),(R Z6240 u16 16),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u100 Z1885 100),Z2850,Z4809⟩,⟨⟨(R u92 Z1020 92),(R Z6937 u30 30),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R Z2178 u46 46),(R Z3099 u128 128),(R (R Z4997 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19883 ok19883)
