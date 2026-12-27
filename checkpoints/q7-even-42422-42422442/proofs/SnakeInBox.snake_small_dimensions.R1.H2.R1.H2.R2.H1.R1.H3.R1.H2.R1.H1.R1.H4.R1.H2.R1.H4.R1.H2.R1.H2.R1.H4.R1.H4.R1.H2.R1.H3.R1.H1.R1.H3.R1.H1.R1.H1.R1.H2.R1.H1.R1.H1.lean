import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s13702 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 869299194305052832) (lf 62129856716849) (lf 136350046027806)) (node (lf 5704687637) (lf 62128917192781) (lf 136905574121688) (lf 8855365009061525962828)) (node (lf 57727112224777) (lf 1810587) (lf 3309863) (lf 57727112224777)) (node (lf 64325255864357) (lf 15638257863) (lf 3391869) (lf 64325255864357))) (node (node (lf 13221666949) (lf 13893181639) (lf 68727597867061) (lf 9297996775047603634216)) (node (lf 14563942549) (lf 102762089264516544363790356) (lf 2072701) (lf 12617777208)) (node (lf 15772115115) (lf 8389369941) (lf 3506491) (lf 15772115115)) (node (lf 66524816023605) (lf 136905372803273) (lf 1376296) (lf 66524816023605))) (node (node (lf 13490266249) (lf 5302214667) (lf 139104664461525) (lf 113262180548666)) (node (lf 12550627467) (lf 974871) (lf 14093884496544365527102) (lf 104464745218086)) (node (lf 16040386703) (lf 1827023) (lf 3391829) (lf 16040386703)) (node (lf 16980091067) (lf 16040943819) (lf 1966192) (lf 16980091067))) (node (node (lf 43432789794823) (lf 100949364644900102929465414) (lf 16712130791) (lf 138552693194836)) (node (lf 123158188531870) (lf 16711885013) (lf 3244301) (lf 123158188531870)) (node (lf 12953460905) (lf 1925351) (lf 3195235) (lf 12953460905)) (node (lf 140200686117023) (lf 16980484301) (lf 9371702681051725103134) (lf 140200686117023)))) (node (node (node (lf 80273610948740) (lf 46734412161093) (lf 13577312604388730732592) (lf 9297996769550045495326)) (node (lf 12147925125) (lf 132506252353741) (lf 8389615723) (lf 14966833214)) (node (lf 57728185999369) (lf 2056403) (lf 3309867) (lf 57728185999369)) (node (lf 11363716797751741415444) (lf 15503777959) (lf 3539325) (lf 11363716797751741415444))) (node (node (lf 9597689991) (lf 57729259970569) (lf 139104933028083) (lf 105565196386356)) (node (lf 118757994446996) (lf 9003002018649834406084) (lf 1711436586065690716) (lf 134153036365940)) (node (lf 15906349221) (lf 1024093) (lf 3408193) (lf 15906349221)) (node (lf 11585104751532957909018) (lf 9150666052579048063144) (lf 102266661453876) (lf 11585104751532957909018))) (node (node (lf 5033271307) (lf 13893197963) (lf 9298276040563618513108) (lf 138550948364346)) (node (lf 1279072873453092876) (lf 2023623) (lf 1148555360443678942) (lf 12617908272)) (node (lf 1071953479747289230) (lf 12986944728738600517712) (lf 3359067) (lf 1071953479747289230)) (node (lf 16980091061) (lf 68727060930661) (lf 112162668904506) (lf 16980091061))) (node (node (lf 13892706443) (lf 131405532684431) (lf 2039929) (lf 139653010145376)) (node (lf 15369314469) (lf 1843417) (lf 3178773) (lf 15369314469)) (node (lf 102816485367955) (lf 6778560549) (lf 3178861) (lf 102816485367955)) (node (lf 17114325151) (lf 69826438291535) (lf 7527082316872943042590) (lf 17114325151)))) (node (node (node (lf 9463472261) (lf 117111478853765) (lf 16443662515) (lf 9298275992726942973982)) (node (lf 2080563219) (lf 1080987069898653896) (lf 16980599027) (lf 1044938476770623496)) (node (lf 1044931881915957412) (lf 2056347) (lf 3162419) (lf 1044931881915957412)) (node (lf 134702859460757) (lf 136905372803303) (lf 3473791) (lf 134702859460757))) (node (node (lf 13355835527) (lf 114912455598217) (lf 139104664576181) (lf 136351522422836)) (node (lf 1269787) (lf 729159) (lf 1139548161054703804) (lf 16375873652)) (node (lf 1062952877965000844) (lf 14832804045) (lf 3547567) (lf 1062952877965000844)) (node (lf 9224227824150620029098) (lf 7315742795) (lf 139650057355316) (lf 9224227824150620029098))) (node (node (lf 10403029131) (lf 42336231399437) (lf 9298276040562678857908) (lf 138551351017536)) (node (lf 8191075032088930599054) (lf 6510288981) (lf 9408965512754617893054) (lf 107764756545592)) (node (lf 62126769446953) (lf 1013431976714764496) (lf 3375457) (lf 62126769446953)) (node (lf 69823350956091) (lf 16175177963) (lf 139651399532616) (lf 69823350956091))) (node (node (lf 1543675923) (lf 8781650092016033906830) (lf 113643491687329514818043960) (lf 8265096210403906191418)) (node (lf 1026919682362613892) (lf 1007709) (lf 3391773) (lf 1026919682362613892)) (node (lf 133052988022930) (lf 15638241445) (lf 3408249) (lf 133052988022930)) (node (lf 1441187619047669808) (lf 17114734831) (lf 9150395795362336374814) (lf 1441187619047669808)))) (node (node (node (lf 10000375941) (lf 1026932878649892996) (lf 68727597867123) (lf 138549740404776)) (node (lf 1237127) (lf 1728659) (lf 17114816747) (lf 114359142055956)) (node (lf 163834346553387) (lf 6510321741) (lf 3391797) (lf 163834346553387)) (node (lf 1098981675319574676) (lf 136905372803301) (lf 136350046027806) (lf 1098981675319574676))) (node (node (lf 11342520455) (lf 8560262142083443769480) (lf 139104933028021) (lf 9150449850652492824628)) (node (lf 10671579283) (lf 974931) (lf 1139544861982818492) (lf 12617809956)) (node (lf 16040419495) (lf 778319) (lf 3162443) (lf 16040419495)) (node (lf 12953559227) (lf 16846266603) (lf 1671244) (lf 12953559227))) (node (node (lf 1207006482449645572) (lf 130305886822541) (lf 8523800691) (lf 139651399532616)) (node (lf 8191210140077751713934) (lf 8120967257) (lf 3293443) (lf 16375513144)) (node (lf 1974449) (lf 876647) (lf 3490145) (lf 1974449)) (node (lf 106115691405471) (lf 16175177957) (lf 138555109113976) (lf 106115691405471))) (node (node (lf 7748434236364146507923) (lf 62127843434569) (lf 136905708437736) (lf 9298276011418640646208)) (node (lf 15503515783) (lf 1007643) (lf 3359007) (lf 15503515783)) (node (lf 64325255864371) (lf 16443547813) (lf 3506553) (lf 64325255864371)) (node (lf 175926222979120) (lf 16040911055) (lf 109961766567966) (lf 175926222979120))))) (node (node (node (node (lf 1204357) (lf 106115624206496) (lf 62129722695729) (lf 138549069316126)) (node (lf 10182981059645083369476) (lf 62128917192777) (lf 2056315) (lf 1310803)) (node (lf 31339370061833) (lf 2056415) (lf 3162411) (lf 31339370061833)) (node (lf 64325255864341) (lf 15638257831) (lf 3416479) (lf 64325255864341))) (node (node (lf 13221798021) (lf 13490512007) (lf 66528305913909) (lf 9371783751342576058408)) (node (lf 14563942537) (lf 102762974726248130400632852) (lf 14020088513050675347548) (lf 1310776)) (node (lf 12550758539) (lf 761941) (lf 3522875) (lf 12550758539)) (node (lf 66524279119913) (lf 136905372803241) (lf 138549740404776) (lf 66524279119913))) (node (node (lf 900812293645844612) (lf 12175328513094859710474) (lf 139104664461493) (lf 116560715481146)) (node (lf 1279072873453092876) (lf 1777863) (lf 14093884494345342271550) (lf 12617859114)) (node (lf 16040583311) (lf 2089183) (lf 3424597) (lf 16040583311)) (node (lf 12953559221) (lf 15772246187) (lf 2031736) (lf 12953559221))) (node (node (lf 1215988393071165446) (lf 100948774286038799349235726) (lf 17114783987) (lf 139652204838996)) (node (lf 1351717) (lf 1777877) (lf 3211535) (lf 1351717)) (node (lf 16174817457) (lf 133056612319460) (lf 3228003) (lf 16174817457)) (node (lf 12819325087) (lf 9298240007368016167116) (lf 98966650126366) (lf 12819325087)))) (node (node (node (lf 1409392645) (lf 11953940565910847266820) (lf 1085498367919587504) (lf 9371783745845017919518)) (node (lf 14295408773) (lf 132506252353737) (lf 8389615675) (lf 10738532360)) (node (lf 128104447402149) (lf 1728667) (lf 3326251) (lf 128104447402149)) (node (lf 103915996995733) (lf 1908841) (lf 3359103) (lf 103915996995733))) (node (node (lf 11208302727) (lf 99135754527527676485877828) (lf 136905641320661) (lf 112162266251316)) (node (lf 118757323341960) (lf 8117540287063797563540) (lf 14020088513050675347548) (lf 1540256)) (node (lf 846773498378748044) (lf 15101305045) (lf 3440961) (lf 846773498378748044)) (node (lf 11585104751532957843482) (lf 8855486620552901755048) (lf 113261777895476) (lf 11585104751532957843482))) (node (node (lf 2885804043) (lf 15772246155) (lf 9298276040563618513076) (lf 139650460008506)) (node (lf 1302559) (lf 1630359) (lf 1148555360443547838) (lf 11945836594)) (node (lf 1071961176731369614) (lf 1585320401457348696) (lf 3391835) (lf 1071961176731369614)) (node (lf 1135012671898730676) (lf 68727060930637) (lf 138550948364346) (lf 1135012671898730676))) (node (node (lf 10671480967) (lf 8191291231262545068174) (lf 13872496543863466164312) (lf 138555109113976)) (node (lf 99517145063557) (lf 16711885001) (lf 3227925) (lf 99517145063557)) (node (lf 133603213615283) (lf 15906709733) (lf 3457393) (lf 133603213615283)) (node (lf 1144019871287689374) (lf 140203907735787) (lf 7822230222052832739358) (lf 1144019871287689374)))) (node (node (node (lf 10000343173) (lf 125908377247941) (lf 16846315699) (lf 98967321215016)) (node (lf 2080563207) (lf 696403) (lf 16980599019) (lf 104462731952136)) (node (lf 1044931881915957384) (lf 9224371956932425629850) (lf 3227955) (lf 1044931881915957384)) (node (lf 134702322458773) (lf 136904835915977) (lf 3506559) (lf 134702322458773))) (node (node (lf 13356032135) (lf 128106595131529) (lf 134706483601589) (lf 138550545711156)) (node (lf 253979) (lf 974937) (lf 1139548161054572732) (lf 97867541135396)) (node (lf 1062952877964951692) (lf 16980353237) (lf 3342661) (lf 1062952877964951692)) (node (lf 9224227824150619963546) (lf 7315742763) (lf 1523770) (lf 9224227824150619963546))) (node (node (lf 10403045515) (lf 59928551710733) (lf 2023543) (lf 139650862661696)) (node (lf 8191210140627843104918) (lf 5973385289) (lf 3162371) (lf 127555966140472)) (node (lf 167133284016168) (lf 8302034753247350751392) (lf 3408225) (lf 167133284016168)) (node (lf 69823350956063) (lf 16980484331) (lf 136353133035596) (lf 69823350956063))) (node (node (lf 3422724115) (lf 1712209) (lf 13872496543862660726840) (lf 9150593969139103825978)) (node (lf 1324114368224616454) (lf 761883) (lf 3440925) (lf 1324114368224616454)) (node (lf 133053390676114) (lf 16443613413) (lf 3424633) (lf 133053390676114)) (node (lf 175926223028280) (lf 17114718443) (lf 9297969747952281223198) (lf 175926223028280)))) (node (node (node (lf 11074117765) (lf 1026937276964839556) (lf 68727329415253) (lf 139649252048936)) (node (lf 10671546515) (lf 1744981) (lf 17114816699) (lf 11141382182)) (node (lf 163834346430474) (lf 8389402717) (lf 3178809) (lf 163834346430474)) (node (lf 1098977826827436180) (lf 136904835899593) (lf 138549069316126) (lf 1098977826827436180))) (node (node (lf 13490004103) (lf 1663051) (lf 136905641205973) (lf 9298023803242437673012)) (node (lf 10671579275) (lf 679959) (lf 2089087) (lf 114360215797796)) (node (lf 16040583339) (lf 1040479) (lf 3391821) (lf 16040583339)) (node (lf 139101174472891) (lf 15906726091) (lf 1687630) (lf 139101174472891))) (node (node (lf 13758472325) (lf 8707854109071898132676) (lf 8523800679) (lf 136353133035596)) (node (lf 12953329823) (lf 8120901705) (lf 3318163) (lf 12752224318)) (node (lf 12953460905) (lf 1594336947366314084) (lf 3514795) (lf 12953460905)) (node (lf 140200686117051) (lf 16980517101) (lf 139654889193596) (lf 140200686117051))) (node (node (lf 1220629) (lf 62128917192783) (lf 136905708437720) (lf 7600977402648716738632)) (node (lf 126455112851590) (lf 104576584825608356753915930) (lf 3408159) (lf 126455112851590)) (node (lf 29140480991253) (lf 15369543845) (lf 3187075) (lf 29140480991253)) (node (lf 106115691421873) (lf 17114718415) (lf 112160789856286) (lf 106115691421873))))) (node (node (node (node (lf 1138823) (lf 106115489988768) (lf 13577312605488510992464) (lf 139648580960286)) (node (lf 12147925139) (lf 123709085573321) (lf 8523849851) (lf 1540179)) (node (lf 57728186064937) (lf 1826971) (lf 3195179) (lf 57728186064937)) (node (lf 64324987297813) (lf 16040911047) (lf 3441021) (lf 64324987297813))) (node (node (lf 7231862348606289805445) (lf 13893165191) (lf 68727329300565) (lf 9372080988917983051816)) (node (lf 87970997764232) (lf 102762974726246480931749908) (lf 1711436586065756268) (lf 104466222415934)) (node (lf 15772115115) (lf 8389369933) (lf 3350935) (lf 15772115115)) (node (lf 66524816023593) (lf 136904835670185) (lf 139649252048936) (lf 66524816023593))) (node (node (lf 1006739467) (lf 13893214411) (lf 139104664330421) (lf 123157785346106)) (node (lf 156136825372692) (lf 2023641) (lf 115457101795695841518534718) (lf 103365904629808)) (node (lf 855780697633505422) (lf 1826975) (lf 3473749) (lf 855780697633505422)) (node (lf 139101174472885) (lf 9224444023324234301610) (lf 2064508) (lf 139101174472885))) (node (node (lf 1216014781350232070) (lf 100949364644900102929465358) (lf 17114783975) (lf 136354475212896)) (node (lf 1315106069458231300) (lf 15101272265) (lf 3244303) (lf 1315106069458231300)) (node (lf 1466419) (lf 7315726437) (lf 3309923) (lf 1466419)) (node (lf 17114325179) (lf 1957999) (lf 6862999530218191224862) (lf 17114325179)))) (node (node (node (lf 4630618117) (lf 117111747322053) (lf 7852679219) (lf 9150539910550412492830)) (node (lf 14295670933) (lf 8855446076609906966728) (lf 8523833403) (lf 846773496096096264)) (node (lf 128104447402121) (lf 2056395) (lf 3211569) (lf 128104447402121)) (node (lf 134702859460787) (lf 66528037642313) (lf 3383707) (lf 134702859460787))) (node (node (lf 13355786375) (lf 99135754527523827993837576) (lf 136905641320629) (lf 116560312827956)) (node (lf 118757994446984) (lf 9003002018649834406036) (lf 1711436585663037532) (lf 12751994942)) (node (lf 1062952877965000868) (lf 15101305037) (lf 3506497) (lf 1062952877965000868)) (node (lf 11585104749883086422042) (lf 9150634525732254580904) (lf 136351522422836) (lf 11585104749883086422042))) (node (node (lf 5033287691) (lf 1053955576194228362) (lf 9298276040563618382004) (lf 116561118134336)) (node (lf 10551960982613777399830) (lf 2023575) (lf 1148555359906676926) (lf 12617924658)) (node (lf 1071961176731336846) (lf 1585320401457348688) (lf 3490139) (lf 1071961176731336846)) (node (lf 1564735) (lf 13429734148749317144652) (lf 139650460008506) (lf 1564735))) (node (node (lf 13892706439) (lf 8781650092566125297806) (lf 13872496543863466164280) (lf 139654620758136)) (node (lf 12148056197) (lf 1777865) (lf 3293461) (lf 12148056197)) (node (lf 102266662445202) (lf 16443580645) (lf 3482023) (lf 102266662445202)) (node (lf 1581121) (lf 16175194347) (lf 8264952079822667284510) (lf 1581121)))) (node (node (node (lf 11074084997) (lf 117111747289221) (lf 9224480056519836713138) (lf 102265856147496)) (node (lf 1237139) (lf 1745107) (lf 16980598971) (lf 12617629710)) (node (lf 1044931881915941000) (lf 1810525) (lf 3309875) (lf 1044931881915941000)) (node (lf 846776247694688404) (lf 136904835915945) (lf 98966650126366) (lf 846776247694688404))) (node (node (lf 7305658333200028598407) (lf 8560262142083443769540) (lf 139104933028069) (lf 139650057355316)) (node (lf 483355) (lf 729111) (lf 1139548160517701820) (lf 103365099323428)) (node (lf 16040583345) (lf 16980353229) (lf 3424585) (lf 16040583345)) (node (lf 9224227823600260169882) (lf 8255266859) (lf 1572928) (lf 9224227823600260169882))) (node (node (lf 13624500363) (lf 100344827939109294114947140) (lf 8523817079) (lf 113263120072776)) (node (lf 8191210140627843104910) (lf 8120901717) (lf 3227907) (lf 134153036005432)) (node (lf 1450153) (lf 1013431976714764448) (lf 3440993) (lf 1450153)) (node (lf 69823216705567) (lf 15906726093) (lf 139651667968076) (lf 69823216705567))) (node (node (lf 10403094675) (lf 53331750412365) (lf 13872496542763149099064) (lf 9150539929242110165056)) (node (lf 11342766215) (lf 1007691) (lf 3490077) (lf 11342766215)) (node (lf 1482805) (lf 15906676933) (lf 3449251) (lf 1482805)) (node (lf 175926223028272) (lf 16040943823) (lf 102265185058846) (lf 175926223028272)))) (node (node (node (lf 13221601413) (lf 1630279) (lf 68727597867109) (lf 7822257249148155150376)) (node (lf 10805764245) (lf 64327135043605) (lf 16846315707) (lf 103365905481776)) (node (lf 1532075) (lf 794717) (lf 3359035) (lf 1532075)) (node (lf 1098981675319459988) (lf 136904835899561) (lf 139648580960286) (lf 1098981675319459988))) (node (node (lf 110512261111943) (lf 5302231115) (lf 136905641205941) (lf 105565599039546)) (node (lf 12550660251) (lf 974919) (lf 14093884496544902529118) (lf 134151425392676)) (node (lf 16040419471) (lf 778271) (lf 3359055) (lf 16040419471)) (node (lf 12685107381) (lf 15906726059) (lf 1736788) (lf 12685107381))) (node (node (lf 112159649513604) (lf 8707854109071898132620) (lf 16712130803) (lf 123159530176596)) (node (lf 15100813471) (lf 15101272277) (lf 3350935) (lf 13154877508)) (node (lf 16174686377) (lf 1925349) (lf 3539297) (lf 16174686377)) (node (lf 12953575583) (lf 16980484325) (lf 92369580261406) (lf 12953575583))) (node (node (lf 5704425491) (lf 53331750395977) (lf 1121531563521933528) (lf 8855355999663247949896)) (node (lf 1384489) (lf 1810635) (lf 3490079) (lf 1384489)) (node (lf 64324987412517) (lf 16040927463) (lf 3219847) (lf 64324987412517)) (node (lf 869299194305052832) (lf 1974385) (lf 116558836432926) (lf 869299194305052832))))) (node (node (node (node (lf 1204363) (lf 1613893) (lf 13577312605488242360368) (lf 8264979101420431556638)) (node (lf 14295408787) (lf 132506252353743) (lf 8389615731) (lf 1827004)) (node (lf 57727649128457) (lf 1728715) (lf 3244331) (lf 57727649128457)) (node (lf 11363716797751741530148) (lf 16577781927) (lf 3506557) (lf 11363716797751741530148))) (node (node (lf 2617368583) (lf 1035941177416278150) (lf 68727329169461) (lf 102266661453876)) (node (lf 972865490509791368) (lf 134704470204565) (lf 1711436586065756252) (lf 130854501482606)) (node (lf 15906250923) (lf 761933) (lf 3375425) (lf 15906250923)) (node (lf 1405189058262892584) (lf 9150666052579048063176) (lf 1474612) (lf 1405189058262892584))) (node (node (lf 2885787659) (lf 15772262603) (lf 134705544077493) (lf 136351925076026)) (node (lf 156136825372684) (lf 1777815) (lf 140204578824383) (lf 1044938479454978096)) (node (lf 1071961176731369638) (lf 1843297) (lf 3490133) (lf 1071961176731369638)) (node (lf 16980123837) (lf 1941613) (lf 2080894) (lf 16980123837))) (node (node (lf 10671480971) (lf 100949364644900102929432590) (lf 1144050661371822310) (lf 138553498501216)) (node (lf 12148088997) (lf 16711950553) (lf 3293455) (lf 12148088997)) (node (lf 1378164161628233746) (lf 7852630117) (lf 3342691) (lf 1378164161628233746)) (node (lf 140200551866527) (lf 69826572574799) (lf 7379508364282998194206) (lf 140200551866527)))) (node (node (node (lf 4630814725) (lf 125908377215173) (lf 16846332147) (lf 9298113863140357341214)) (node (lf 1237015) (lf 1080987069898670280) (lf 17114833147) (lf 103363220275208)) (node (lf 792726454291169416) (lf 1663131) (lf 3244337) (lf 792726454291169416)) (node (lf 134702322573461) (lf 66528037642281) (lf 3408255) (lf 134702322573461))) (node (node (lf 11208351879) (lf 128107132035269) (lf 139104664576213) (lf 123157382692916)) (node (lf 118757994430600) (lf 9002984002601856041108) (lf 1139548161054703836) (lf 15570567272)) (node (lf 1062946280492531852) (lf 16980386013) (lf 3522881) (lf 1062946280492531852)) (node (lf 7010609527555859234970) (lf 7449976939) (lf 138550545711156) (lf 7010609527555859234970))) (node (node (lf 9597722763) (lf 1679437) (lf 9298262528114529304756) (lf 123158187999296)) (node (lf 10551960982613777399822) (lf 9076798002143725928598) (lf 1148553160883421374) (lf 134152364916786)) (node (lf 1450033) (lf 1585320401457315920) (lf 3318163) (lf 1450033)) (node (lf 35738356244511) (lf 139104396091627) (lf 136352864600136) (lf 35738356244511))) (node (node (lf 13892837519) (lf 8781650092566125265038) (lf 13872496543863466033208) (lf 139654889193596)) (node (lf 15369412773) (lf 2040025) (lf 3375389) (lf 15369412773)) (node (lf 133053390684339) (lf 15638241477) (lf 3252619) (lf 133053390684339)) (node (lf 35738356228145) (lf 16175194343) (lf 8855247890182446678046) (lf 35738356228145)))) (node (node (node (lf 13221568645) (lf 1026937276964864197) (lf 2007157) (lf 112161460944936)) (node (lf 1302679) (lf 1990867) (lf 17114816755) (lf 12617678868)) (node (lf 1400875) (lf 6510321749) (lf 3375413) (lf 1400875)) (node (lf 1098981675319574692) (lf 128108608430249) (lf 1294366) (lf 1098981675319574692))) (node (node (lf 1122313) (lf 8560262138234951729288) (lf 139104933028053) (lf 7822284277342989189172)) (node (lf 3959676955) (lf 680007) (lf 9335178535360133824700) (lf 11006312484)) (node (lf 16040468623) (lf 794719) (lf 3457353) (lf 16040468623)) (node (lf 106115557187765) (lf 7181262891) (lf 1638472) (lf 106115557187765))) (node (node (lf 1155085) (lf 130306155323589) (lf 8121147495) (lf 136352864600136)) (node (lf 8191210140627843072142) (lf 6510288969) (lf 3252619) (lf 1540152)) (node (lf 1581233) (lf 1013431976446263456) (lf 3473761) (lf 1581233)) (node (lf 12953575611) (lf 139104396091621) (lf 136353669906516) (lf 12953575611))) (node (node (lf 12013707411) (lf 53331750412361) (lf 1121531563521933528) (lf 9298113881832055013440)) (node (lf 15503532199) (lf 614427) (lf 3522845) (lf 15503532199)) (node (lf 31339638579237) (lf 16443547845) (lf 3473785) (lf 31339638579237)) (node (lf 1441187619047669808) (lf 17114718439) (lf 105563719991326) (lf 1441187619047669808)))) (node (node (node (lf 11074183301) (lf 5302198343) (lf 68727597867093) (lf 8855274917277769089064)) (node (lf 10805747849) (lf 102762974726248130400632900) (lf 16846250171) (lf 11812470832)) (node (lf 1925291) (lf 6241820749) (lf 3391803) (lf 1925291)) (node (lf 35737953542185) (lf 128108474212521) (lf 98967321215016) (lf 35737953542185))) (node (node (lf 11342520453) (lf 7181295691) (lf 136905641074869) (lf 112162668904506)) (node (lf 12550627475) (lf 581655) (lf 14093884496544902398014) (lf 12617826342)) (node (lf 16040583335) (lf 1843423) (lf 3457359) (lf 16040583335)) (node (lf 139100906021045) (lf 16846282987) (lf 1835104) (lf 139100906021045))) (node (node (lf 1171471) (lf 8707854107422429315212) (lf 17114800375) (lf 136353669906516)) (node (lf 15101075617) (lf 14564368585) (lf 3178765) (lf 16376103028)) (node (lf 16174817457) (lf 1990885) (lf 3162467) (lf 16174817457)) (node (lf 17114341567) (lf 15906676941) (lf 6862945487022662680606) (lf 17114341567))) (node (node (lf 5704425477) (lf 62127843418185) (lf 136905708339416) (lf 8855365006862502707272)) (node (lf 31339370061863) (lf 2056413) (lf 3326245) (lf 31339370061863)) (node (lf 64324987412501) (lf 16577798375) (lf 3375485) (lf 64324987412501)) (node (lf 106115624304816) (lf 62129856946225) (lf 123155906297886) (lf 106115624304816))))))
set_option maxRecDepth 524288 in
private def p13702 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f6e03480088ecb11ec23c847708ba1d9206cc34501b11f661e787768a87109c2a147d786521f423eac3290e991f2e21387ca8a870a4c19485428fa7151c2c34767867e1d9a3e8c0b301891f3e22f87168f9b121419484a68a87129c040854287d7117c23d847f085a0faa38bc34309361c5a3e5c3290ed51b9e04b86e686970cdc1a547c989161c422c0c455090a0ca421085808f8f1154242832905aa107c2c0c46f0ae2160c2c084a68f8b15c423547c3887211ea3d4c07b0ea5124e03d80a88923124c2488362896f0c0418884b68a6b15d429a41f18f5207c23e0c55d0e9a13de29884f68f7f0cbc3b9473f891e1cfa3d7c48f0f5d1ef60c880a88f070cec24687828b17163419d858b097d1eee19f870a8f5f0d0c1f887ae8e7f0d0c39f45798af211ca3dcc34308be1cfa3dbc31d0f6b12343d9c0b503aa1cde39b82b5056606c23d8c43908f1111617184448f5f07a426647ad868a0c040f480d285430a4c15047ab868a0cbc17480dd06a91c1e19e87068f531c34294474585c21d12279c32309e51e9e22f847a8f4b0204062476b810213ca26cc0010a9e1362222c4450ed50ab614a833305591e8e149807b05451e8603d805701851e5e2b985750f2d151e2ad85468a7b163429e479f892a06fc21c84b28ac70cfc06e85628adb0d0c2b6479d85f20bc4062417f82fe03123a2c2950e891e6e14982d50102108c19182a285530a541544389852a0e22398c3370ede1cc4374456d87e213322b5c56d0ad51e6616382cd08f511de230839108ed1dd619b87748f2f14ac0fc47958686117c2654745886e1d123b5c29506661daa2acc5590ab614b40fc47758eea1dba384c33d0e111e4e14a876a83630cec0d847918efa11ba392c33b0e491e3e21087108edb0cdc18d84850ed91e360408323084613ca3c5c4f50ab6161a3c4c48b0f0f108425341b1836203323c2c293083e0a8a3c1c45503a21c92383c0cd0e0e07da3c0c07b01891dfe171875489e3160c27880c48efb15042b8477b88aa1c7a388c33705b20c6c388451f8b06147a3bcc3f30eef118c23283628eeb1cc40fb42ad85c60ab23b9c33f05160b941a8452f8a6214ba29fc56d0a7d1dc6210846e8edf0b6418e834a8edb12fc396834a8dcf0d140f386e68ed70234156476985b60e342394767865a0a241a8476587320d8c1e78493095d1c66059848503aa159e06285670e3107661a281d90dcd1d1619982ac89f3149c296858d0ab613e42ac87450199142e14a850a8ec70c44259476188c211741b1475f865e125425947098e1203323aec3450ac7078c2b1475b86860784069831109951d6624c849706c5105614b849708291d5e1a1849b03ce13423aac29506620ab23a9c29505590aa610682a88ea30a54154474f8ab6156203bc07702d91d3605a80c48e970d0c0f483f1099d1d2619784b287d70e641f5474789f2163429381f48e8b0ad41a54743885610ec3a0c3f307ee0d8a21ec42d087a0d8a39fc3f1099113ce14984f28e7b0db4227473b8916129a39cc2ef01511cde19d87368e330cec38c4737869615442c6871989f2162c38c471b86521c6a393c33f0e4d1cd6372873383e61cc62ac855b0a591cbe17583a108fd1cb62a8872b8b1a162a394c0810e411c6e0e9871a8e4f0b8419583548e4b12fc2c5858d0a4e07ca391c5830b01161619e81cf016e03322a1c5850a860a8a389c2ef0e25150e2ba85428e430c8c14982d105461bec372471f8676121438284bf0e3b16042c1858e8e370cec24287050b02160c27d858f0e33033416084be8e2f079426547158936117c1a181db099513ce15185430aea13cc062471381b6025c0544711894e0d2c379c6f30b010fae22f834307220d8c24c83eb09910f0614a843b07820d8a387c429086a0d8a27ec55b09f91c362c184f08e170cbc1aa45798ab2156c2bc470983e61c1e27c858d0a4d1c1624284a68e0713e42b3c58d09dd158e04b86e686a70cfc1a9451b88be10fc170847a81cb003c072438986620834155438787120e1c16742a786ee0a9c2284513859a02aa288c3770895142e19582ac8a0f0bac1d2847c8a0b073c2f1448185be0b3a23cc479058a1202060c0c1017e0022275c3350965134e269800089bb13ac2b784e08973144c2b78506896312c417f84b8806700cc16743e380460dec07842698ad20f3208cc1190766142c1ad84dd0acd00c60188269070a089a08cc3b302310eee1f183b907760c4a281c57d0a0913b6288857b0a35137e28184de89b7020c26d84ec8a0715ec28144d789ae158c1ad435386560b741a940f3804e03ca2ecc58d09f1175e1ba84ae8b5b16b42eb84270bb11c06089810f06e20e9a37fc45508e607dc2b985750a5515de2bb85378ada14da2f7c5e70be20e342f746ed867e0a5416e82ce893f0cfc1738354893b127c24e836281771bb406c80bb00110f061e083bf06251bf617680aa8df7154c2a0c5830a811be619182a101861bde2a1857509e51bd627886f38b06154a124c24904e10a1624a811d038206ca135c221067e0a1413546f189361332377c495096d06c625f84fd0ab6164a057c0b50351029605782c7014906be0d88311035d1bb604d80b901b11bae1b683a68dd306840f943dd87a60f741b146e7817a034a372c33705a20c5c1a546e380ee05c2370c01900b9) (q (ReplayFast.packedGroup 6 0x219e04b8866911b0b9c3d341d9812e07621cec2dd07391eee17487ba911712340e887e690ff0b542a14837810220da39bc48503a61cda290c1a90a42147c27e858f10fd222606f886483b3036c0ec4481852a1202443c5d9067a122c2c280b7057614ca224c19d032a104422445438f960be42a1467d847a19f2436c1df10d9221621c84b091070b74195875086ab070c102432d85ce0cb41aa488188be19fa43fc0b710fb075425f887b8582033243cc2e1055521ce21c84ad85de1e9a252c0e7032d0e7619582aa872b0e541ce43bf86fa0efc1b142f1894a0bc4256470b85d21c2a344c37303390fbe1f783ed06c504360868878860b0c14181884084c308f4242826081f303e400446878d0e070c0de868910e60d0c1a285f70ca6075431e4689837a070c3444879870600ac07d48778766046a1dbc01300850ed61da83b7109a12aa439c34510e621d60e981d10be921ce1a183450c96073c30246898d120d0c1a281ea8f670ca424587b28a1b14340a9487183a6188a437c3d506c5030e059831d018520a616888288d030ba41aa467f85de11fa33ec21f04ee098a33dc41102e114fe29f867d04ee1a022c8c28104f60a0c33d453f84ea09f433f407585c20ccc21b875080a701d4029800884c309ec1f3853f097a0acc15e83491002098229fc5910b2614fc3a7826105620d22399c31d0e660d2a119c47d0156005e00b836f04660862436c1c710d121ae0b081fe90d3055c0ff486781b6034a3ddc0df0f75175e19984410bae1d422bcc2d9071e15e41a543d785b20d2a027c33307ae1104257401d803a013c02e4023803e008c155486585ba0cac1aa42f585ea09823b4c53b0ed1218e1b9844a90c3112c1bb82aa87130bfc18081b2827304e40d942df85be0e223bcc019003a0aaa209c1b3082606ba266c777099d0b1e26587790999035605e80d4846f0b1c1658236813702e404d80d290bf109c39040118022017242ec275047a09923f8c2d50fe1216e16a878c90b304740d74857817e05c242ac1dd01ad210e0dc884290a70f6c25848518796122c25442e585ca0a2c1ab484f88421f22426c2fb0b0d0e06178834a86ff0e041bf82ce8efb1df4151484b8dbe1b340be86b8909311542e3484784120a82422c7d30e0916be21185ae9087075c420c11d036504ce0b081328f230b5420f83210f2120fe318841f0c6520f605a8329018d1f4618e87d090570c744158530907702d4063471d890a07542be871d097d20e627a85208df71bec3cd4837864620ac3724835848a01bc1384833890a150a415c5530e1a1f420dbc1b7105520c60b583628437005c10d482f87e2133a416c3f10de120ae0af81d703fd20a618b8348904f109c39d48258996133c3d3847f0932125c1be836d06c50e7e22a846e872f0e5c1cf83628a4b077c26544ff8a4a13fa411c7530ea212bc04583750431208605980cc903f089c16745238352148c2c4481d8fa2206e37a834a90331d3c1a5440f881e112a40bc49b09a1124624884ae8edf1c34391876e902b161c3a7834c902700e404c88028fb30f5c3ec4811847a14ca166c2cd0151203e177880d874611fa405c3a308f10d6e06c806780ce01ac004426986b609a2404c0f50069201e247880588be1322161c2c3059602aa1cec39d06c5200e17780aa900314fc2ab47ff812e02b23fec1cd07ca13423fdc3f707e61c3a3c8c7910545104e20986e28ff30fc426847f783d2126c26547a3882e1e8a3fac48509791fce160846e8fe31e6c21187908fdf0bd425e4123824606ca215c2dd08551fb622a84bc8fd702f406c47e9853a11aa3f3c455097d1ea620b87a88fcb11543b64247848e0c4a3f1c6fb053d1f86396834a8fbf11543cac485097d0c3e18782708edf1e74253476b83d21e5238cc4530df30e2c23e445186ee0862226c45106be11322c6c23d04c5152e26c854a8b070dbc10c457d86521cea2bdc57b08d513a61e5840489a7134c274457b857a08aa2bac48f0991095612a82f5095115ce02c800109c115be03d87548acb004c00b82aa805b00b4167456184261d422afc07b055d10ae1958350878310ac1e043eb85de0faa2adc3230ed5153e194871889f30cdc27c40bb868a02ea2a6c2930df103961b480e48a630cdc3b740cf867a033a1a7c337069d098e19c826285470a4c151429f85260a7a152c29305490d3619b834c897f0cec25f44c18676130225ec33b0979131619d84c484cf0ce4133426186720982132c33904c9148e298852285f7156c17d44f58ab613d2000c56f000115262be85488a7715d42b944d58b06135229cc5830a7514662c185188a67163429c451d8b1a1472292c5250a65139e2a784e686b715ec1ad42438af6090a269c57b09a50d6e2af835a8a9715941ad45498ac20d6a17dc54d05f514e62a482fa89ab152c17d42438a72090a000c4d50001033619e80cc86930cdc1a442a985be0cc415447dd812e034a261c33b09851c2e1a1870a8de30d0c37842498682092203cc29900f10d5619f835486a30cfc1a842ab852a0aaa157c295055d1b8602886e086af0cfc1ab426d868209b2137c34104dd09c61a0827089a30d0c26844c986861322266c3430999035e1a280d681a30d1406840d3868a034a06ac34501a9132e1a184ca899f0d0c2674795891e1e5220ac4630829) (ReplayFast.packedGroup 6 0x1ec416486185c60cc443087548de71b94379857c877b118422e83630e1e23021dcc3bd077206ca423c2ef08f5207e227887908951fbe0228058870f0e1c40f4749891e1d22257c15907de102a15ec1c91109099e199848f095d09961338265057a1fba404c2b30e3d0e6e18e834a816f02dc0e780ce848b01b4122439387360e4c3ac456d86360d322b0c43b05c2158201ec03d101111d63058474876b077c2b6431785a20c5a169c2d3108d0ece1d983b490470ccc411473786361cda33bc45f0ced1e1e18d8787116121f618d88bc902f02dc39585d9091a21f22c5c1e5102d130e2c5852685f3176439584c109860be443d4875890a12a214cc299052e05c2122c24510e9230e170875491830e6423c423780820bb411b80aa878706941e148bf86361c1245ec6f3095116be37f85af0cc10c5e18b829e82e70a6414b8172914b03d401a477183421dc240ec0410df9085610a82aa8fc7058c1a4406980d21f8a40dc1e5058d030e18e881b01851bee37d86e48efb01ec40e412385b20c5c211877d114900260608123001122ee0c180c49153072424047fd88a61ff244fc725113e07ca27cc4f903e921c6141834e9033073c438454980f61d32286c5490a1914b640c852c80f3021403c438185b20e020a2c11d02890096176808b00491d3e3c087528703149c296872b0e9e0e0244fc5290e1a1e72305c1d30c1507de0a8838f03ed21460598708905b105c124454b80fe152a3f9c0ed02551a760f7869c8faf0e3c0a884068e670bfc26541a38aa61c343e840fb83461602017c14b005e03ea341c37506e61d422bbc0e7023a06f40964521883e1f221c0c3810fcd01e605f807889bb00fc04480a4843308642e2425b839e1cca10cc25b02ea0864341889f0b2613f42c787230e1a12140e9833d01661c6c19480c70fae033406784d5083e12a400580450122094c26dc08309ba016225cc0b70a4109ae190841f0e75086610c826b0b7d103e41681f286a714ec20b87f284d7096c0ba826b06a622ec3254353905601ec1a9435780e6136a1a9c8a904b605d42d9826b85b222c42a987230aa214742ec831b06a5086645e82e904b605d410c841f0b660ca40e7873b097215fc2ec840e843322f413582e906ae0a2412d82190b7912e627b858909de14742ec832906a702cc0e7848b0e76221c2c281ab019e06a425484190762024402584b884d70ca4174825b04d615dc20f83528aef0ba42de808d0eaa105c174832906a716cc0e7873b0afe161c2ec84f5081d09ae194835305260b5420f85b910a216cc13585770b6d0d4e12d83530b790866174832b011a086245ec8bb04b50d4e046835306560ba410cc39d0ea60ddc10c80a48a2b079445c44db89b6145245dc1bd0d5522e60de885884231de402e4025842215943bc802300491d1e3a380cc916f0b64458478586421e12459c3210e75103e05980cd018a023c24942138426220a12dc8b30b4d083618682ff05520834207837304b522d624187109167068435148b186360d2a31dc2f103f2100c23642f3884206840f9852b0a761fcc31d82f30e111fce15a87f2905b20b438444b982ce12e408d432583da0c92457c1cf0c91144615585110ea50c960e586aa84ab0c9412a48ad8f16031a455c11d025d20b629582b5105922a61668716863f05440fc427f84fe0c7a453c2d5084602cc2ad4579834a15e2374c1cf0dd1163613a858c914b068c1e148a3839e189a29bc20911450c7e18f8209071a14da451c2d5063e0a7a111c099044514de16d85368863110c21883629143068405b81cf11420ad438448a1839e02dc0d086e90e1220b42954287850e10aa2bdc1a10f0515161c5841708d514de14f85450a8214dc2b8857a87870e3c236424d87860932135c0b7039e1cec2bf85d9110e08ec13580ce913f074c3ef482d8a761fca285c1e51059092616e850a81df03bc096422184420922135c05f04d511260ce83730891223e22184310e81110622087528037006c44745238a461cea1d3c38701f5044e1bf83a681e30104089401f803e03c244ec07b0903039c0ce445185ba142c228839c843308c42b282188447088c24041d58c8a075433446eb81ce04aa1c1c115021e0e0c375413381ce04ca2c1c22f0b051e1616a87849137055c0fe4899878e04c2447c37901e121d6112827084df04740a34249849209bc3f1c06d00111e1e379873a8e0f058c0ff46ff883e108431643d187a20d8a33bc1df105d0d260ed81fe84fb09f410487e306910a461bc844a84db09b413882210521029e2b280a68c17073c325447590ea11d4305463b83e61c2429482f90e461e1a0fbc1d303ee0ad437f463783a61c2417c872483ef11540e981f70e0e149c17c858a875b0f2c17843618bb21cac06782f90fcd05a60b48421083e18da0b4c63b084619da03cc16900f10d761ae8361075901e604a8078859b0b141664035813200d2404c223101111d60e7888e88db11b41598474912f06740ca841102e50926034824890a30cf42d985bb0b821714428848b016e08f44264895839e16ca449c041014903560f180d48baf123c26582c7058a175a448c46302e115de192841f04121cec3e9829e845711d42bb822a908f0c7c423488f83a218122c8c32510a114fe2c8853e90d7070c435471b81661c6a0e2c1c51109))) (q (q (ReplayFast.packedGroup 6 0x219c1ad8357092e123c17f8667063a180c33580b305b21e34330877d04510dfe007848f0ca10d6e007848f0ca20bfc34b4357891e18ca153c0dd0d01060e07086aa801f003c2d3416f82de154a0b3c50511461792039c07300160d5c0b3416f85c61ea2007c48f093607b40e5877b02de003a0bdc45f05ce22341b6847e82df117c184834305de05bc04e88470cfe0dfc1b6875882df126c24b816f08be126424782ff095a19fc1b6881f0fd605ea007c785001e1e2c247849b03da072c36b848f09060ca40c184a70b0e13d4153844d0dbd0a9e24b848f09360bfc114807b0faa191a0c1c49b030605e432382918faa20e4057422985c61442007c1cd0f16123c24b831109060bfc3e287d30876003c3ee860108421c4443f823d0bfe17f403d82e90a21003e21d878b039a1f4c3e284830fca003c0808229010208f2114c62d0cb9040621084270cbd003e247849b03da072c3c5849706220bfc14d82e30a22021c045809d013e04040d08421001d04061ad8600801f1a3c36a82a708960a441b686d10d6a1b4c1148101001d1f963e2873d81ba165a21dc43b05de117c24b848f08fe1cf423d443b891e126c0f681cb092e05bc21d87e48fd70e541f147e585c20bfc3a887e506f6212a21dc43b0fcb073424b87410d71034e04b80dd01a51f4e24d85b28f530ca424182ff0e1a1c8c06287a9094d133e3a084ce8f8b126c44a437987c60de440f4785891e126c0f681cb0f091e961bf82268f17123c2e2478583421b5a3bdc49b091e0c923b9c1d30dfb21ec3ca43ff87fe0e1234fc1e306b51a6e0d285dc869f21f41a74537883e14da2b2c49b10350e16194887481cb00e4452400f801e039218cc2dd0ac909f622f8384849b0c6413e42198942086202ac0550499158619885608d170b8c41143218642209a2bbc2d710e10c3e351869f02060c3c086868a861f1a7c35180ff0d350a3e06d8202842b0cc410a425f82aa15da023c51d0e1a1c8c0d58591008d097612f825d051e08c437e42cb87f6025c0f4806f05960364164830e8ae7011403085728c5b197c3c7862c8e970bbc06d87fe821f039c087430d865e0c3239bc0b3019d03563bd80d484c30c64130472f83ba21aa396c07b082e08f2381c1e110cd08f619487d509ee162439d423589160ce411e82348c23129c39187c484fb0b4413e450183be21a226fc0db0a0101660ee8866808f122c194883d0faa12a4005804700b2137c43b458385ce1d9a1ecc45f0e950dde21f83768267070c099437785c60dda181c30906060b3a1e8c3d907a10f5e24687e70e5a0f5a215c8b105661e52132c27b07ce09921d5c1e50bad0bd610f827907ce0bd43f64387822e06b21bbc08d055d0a2e046873684730b9c4064235909a164210dc2e70ee60a2c1d0872f065611e4164823504720ddc10d403380660e1a144c0df03be1842117c42b0492220c1b780210b0608bc14483aa8a1f02cc3e8870301990e8e40783a302ba0ef41e783ed0815136626c811a831f10440c7439188c20e4423f450182be215227fc45f0a1d139e04b8193014e019a079c02701e6018c273850089f30b8c3a840bb80ce02ea1b4c0b3063a13e217cc1550255082e0e982f881cb0da410584ff01c91dee07080970fd509961328828897f02cc3a381f50582149c294872b0e1a1e7425f4509866a0f84284475f865e1e7a39bc43f11851cce0e1889a8e4b0704259470988be1fda248c0b30e6d095e3c587cc80eb0ba41978351086e01d43a2808b108e11e4230858306de095c24844e58bb22082032c4ef0e1a1cac2a984bf05660d2a000c00109ca019233cc09703c61faa22ec0b303a6031c27785d90e562084160879487bb118422e83dc815700fc0554675887e1e4a2acc531034a156217dc48b0526107c17d85871165143e0ef82ef1049054e000850f02a518e63fd880684730bac11c401f86f2007a308c45f0e66127a0f3c0bd0936079c0d9430d87b61422165c1e900de1344186831104e20b2c06c414d82f20532306c321083e1dea2f9c1bf0ebd0146028805c8bd718342f945e78bce08242f5460f8432165a2f8c60d0be117ce31c85f28c1b183c30884270c19183e21084230c1d18e620f85ea805b026401645ad8b5e16b20b4c1690cf219d421386388e03074c05984850e4a0b043844381870207d2276c41f0afa1f4c3c243858cfe0db425641a786461e920a6c1a709da059a07ac03901ea00d40a683850e0102be24580ae8d9b02f436642bd87b60af23f0c2d90fc914b629681f4833715f403d8165082e066a3d6c0e7072a04420fbc1a503ed1d6e06e80970f5a1a02366c1e305091a9608b812e863f067c18f45238916148a132c2650aa11a8616c87e11115142624a81c10969136626c85088acb0cac2b2845086d70dac23c469d8d4a1a7435046b988be133a1c9c39309a110360eb88b8810701cc0414167881a059a0fdc6ab0d5a07ec34f469781be1a020bdc6b90d2e05ec366418f831e1b8a056c1b90409014e06d809703c2034c05682c500a51bd637a87d4815b036c04b875a80a702b405480290027004c029485583ba080a0c9c09701b62152053c2e30116029a00fc193003d1e4e1718792898712140e980b30e8e07d416084c284cb14f43958264905b0ca438687230faa20b439d487989de15fc3ea857d105b) (ReplayFast.packedGroup 6 0x3c0cd85c50b8216fc37285530e46154439585c70f9a0e1420b83cb108e0b2422987950fea074423a83e507ce18fc41a86408337003c0cd85c4846b02f40f18840844f01bc33c419b8b8e066c06ac0d50b7d066e0cd81e78b7e12442cb419b80f216fc37285530e461f3420b867900ce06f40768089033905ee324816f8c061edc333414d83a21214191871b0e02133c0a1c4b900fa053209fc72b0b120ffc260413b8646109c4048832826b2114151408f83a602cc04784be826318d4317811b89221392079c1c110a5009e0e480270e9102ae1ef886e80c70374373400f801e170a017c02f04dd012e04480aa804f110c44784b50aea0f4c3bb400f804e07b41f5800e80670c8c18b82a5010217b200dc12d003604c2007c00f0f71009e2e080330096009a01cc0b302dd009e01987cf0072009c2e283230b4e16cc04084ce804f009c025c6391119009e3e7845f03da00e400784c9089e072c09d8143027e04d436486bf0d2a1b0c0a88027009603cc031835909c6140c08d416f834e05bc2ad40398eb621cc0bd888d0f9e117c177847f085a165c2e285b30e8213a4402815109320e542d040338b8216fc0f6803301c200e40a0c597106e169a09bc59b0a86165201cc2d106460d2c2ab856b00720b44191834b0aa214742a9870d0e461574297813703ea04f644a8596826f21cc0a885b30b2e17142d081cf033500e6177845f0b160fec0f280390b7609ec2034039829e06f434e40338b7e00cc01c40d58b4e0e4c2e240398ed600e416883230696154c38680d501e302d40d385a681ab16a41c985ca8073117c0f6800f03d213443b582d106460d2c2ae852f068602f406a813d036a03c401c831f0b4d00e62d185430b3d00ce2df82d106460d2c2ab856b007200cc0f482cb10e6025c2a9870d066e0bbc22f82930b6616ec2e280b50e9a20ec13d8235091613541a7807b00ae101c2dc823b078e134417f825c806707a41658873012e0b44191834b0aa61c8c38682ef029e05442d985c50b421d3401988b300f6105c40982ea807307a422f81ed0eae035409e81bd03cd00ce165809705de117c1a183f707e610f423e8507052e00cc167810f0072089a078c1370282025c1778299059e00c41d280f0811f1d1c03d808f0e710bae22f84d106060c241a182ea88fb0e540aa84fa880f117c1f283f707e6101c21e86f885d711f417587a489f71eb423e80f7087913a60e78047891602d40fa8527008e14a2272c667106e18ca269c5ff0bc6180c1c9c08110bd0bae22f82eb072611f2267c1cf0166031411e829109de1c342ec85290b0a07cc0fa809102a205320cdc0e7015e066c3ea44cd83ca1bc444785f28997151408a43ef8a3e0fba263c1c70d55125e0ee8496895706643d081308927045c44c4163878e058a1dfc041077d0fe608083b487eb15442a9851d0e1a0fbe39180728107134c04143d5820220121cdc1a103f108660708218848b119412f851507be0f54418414b837221a2077c14b07f20fd41b183df01dd052e12287db0295016e02d87f28303154c1cd417f837a04740f34073816a02bc194857d0faa20f40bf807282fb124c3ea417782ee1b2c35981810d9d05de0bb86b702fa1b620a3c3ef028d0ef60ea85fe87230bbc1c8870f077a211a1d4c81709dd0dc61b883a888cb0fdc232858a894f02d4291433386661bba24bc86706020a9a227c45f0202132a1b3c495037e002215cc1d30f2a116422d82b9090a0cec19480b30e36113c22e84fb0e4613541c283b104d30d9c1298268889f02cc3b9444b8636164414088148883070c280443b88be0404292440b8a62155c2b5831d034a05442bc87d70ffa1dd21e4c28109d10efe40180a5012e03821bfc1c911390de624d81b486df0c743e086e482ef05dc0bc86bc86db0ccc220435786521dba188c0dd012e1ce2169c081034e1bdc169428385de1f0a13ec49709321ddc267420d816a0ca4456857c82df13bc15a84e482c7015c352410186ae0c440078101041a05bc05a84830f1e0dbc33b81630cbd05be1ab8311001e04041068677016a18c43e488b702de1bfa106c2ff001e1a5c317800f020219dc17f869706221994106865d02c70b8c0b1836c841b02d442d410186ae0c4400781df016a123c241810104e6169c1bc878f06de170414182810b7a09f42e7820d0ba50de613e8378820309f4080837985fe1a5c3328497091e0bfc317837910fe08a432e410185fe02d41948497091e0d342a9870d0e46031439d807b04521bfc24782ff092e01ec11481010c610de6194807b0faa13dc2c487890cc9007e00f8378801f003c2da437d87921094255436f85a21f2a1b6c49905fe077c1f8835b09990c46007836d09fe003c188836d893618f2188c3110936189a188c3570652125c247849b0622120c17f836d0e061a5c3398607084202cc253858709ea151c3cd86710f0208a21b6c49b0c8e108445a435b8d060d6c205427d892e1ae4440827d077d0d5e18883570e060dfa1abc48f06ae003c328848f05fe1a5c3334357891e0d5c301435b86de0db43a8435786b60d5c1be837e8783053c0a5437d83be1ae4247837d0e1a154c1cd82d90cd50df635c8497091e0bfc05987d1034e01ec114866086b7125c247831105fe0d0c1ad84ad110209f41be83c1089d0d6e263837f0622)) (q (ReplayFast.packedGroup 6 0x6ac0b184a880eb07a42eb406584fa0b1a007c00f00ca035406885bd0262165c08684170e3601d2098c017028e171a086c80b05ce11dc117847881e70ca425340d181aa034403285970b8203cc03ac0750b8903ce1958675021a171c2d3832901661c6c38080f311750436195867508be04042648743111903ce0e9813f09850356032810d001e16f42df85970e8a01ec06a81d301e504360328131021a16fc2cb8147028505be20b856e821b003c032813103da03842de85970b7e04340a1c5c709221712086c10108be0c7417781ed0b82171408685b9028613442c581cd039616cc1b486a707ea10041a64143863a1d0c1fd8755055201ec0d18142805f0474017414787e20f520a1c34d0aee09ec32a410d863a04320a0c08b042904ee0d78857036504c60688017887e1e6400b411b8e82162a079c7d10a1e1c3415a818080cb019400785bd00ef03743934065801e01dc079811b0b7e16f43a2807b00ca16ca08dc0f300ee003c2df85b302621712079c6cd001e16f42df85c50cf2017c113806b03c6025c18e82e1052a0d140f68143027616ec2dc80f3023609d41f2856d0aa214f433e85b702b20efc1d3826e82770cc42b0867900be089c04b82e1052a02f41a28143028216ec16f82cf0b6e087413b813a80ef003c03b85bd01ab03542e34077828e034403b85c6802f10fc04683770516200c00b847880ef16fc22f809702de040422f81e909a20f6404b816f0b660b842e085c508961d0c2dc85610eaa01dc20a874082df0b8421f808d06ee0a2c11941478e12171a079c31d0b820a041a685530e1a14e439180f30b89050e043808b00cd04ee18e834d0aa204ec2a9414188c21d8424e8246827714f409d8262823709d408d885c82770a5417b823b0f520c4a032c1d1063a1234032874c8263121418e81d107ea019421583ef0b1d02c618080b10e9d049614a86830775046e400834c821b0a041a685530e1a14e439180f281ff14a40f940f3875a105c1e584a904aa1e74103855e81e30b7c39682a881ab0b8421b87a681a3003c2de404b83da07ac36d40478e561e52007c00f0b8500e619c881080670c043b140298592065a007c04700520a5c025800f0b06165c05981d30b4e04ec2e287bf0b720b4c2db400f80960a5c0148047001e0c8c01980d100721ed441b8626807300cc0e980b3064607b431780810072069c27785d90a3a1cac0f5864510421cdc24682c100be06ac0d484c5022e05e41f283c103e1034614b800f008e00a402580d1009600a40a040d181a200cc0e9862f0072105c07940d18066046c0e981310276199a019c03308ea034406a85ff01e21cd2019c0d10c0617fc14d86e50aa615041ed850901e6105c21a84290e4200cc040819b074212ba078c19f0bc5035630183a30bb9034625084d28097003c0238029052e012c0f682bd0b2e07ac06885c503a61c6c2618701082e040c07f84790d26043436040d1808e034415e85c481a30a5c0238029009603442cb81d30646121406a81430c29035611c880b08a6105c38f40d180960a5c014804701aa034415e817a81a30a5c02383fd01a10356014804b052e011c06a82bd02de182206ac02903ce0a5a025c2970052011c06a85970b06086c02585c503a602cc191829b0e36105c23c88470732114c10b8795037a1b742c7829d09e1035614b80470052012c0f385c481a3074c059833b06460a4c38d8485084a117415c858f0b261c3439184d509fa031443a804907621cdc03f807d04a60f342b982430ad1023e070869c809710e414187b1037e0e6425883cf0ec100a6023802900960af43d580f080970af424a87ab05de0e441e783ed024a0f1417e8765082e16fc39485a68053011c02580dd00521d741924029812e0374153830101a20b9417783110ffe00a41db880b03221aaa025c2970096011c2df85c507fa1b942a987230f9a106c1c285510e56121438682d106760c8c14983170b661db426080b51076116c1d7826909a9012e06a804705de012c33c806b03c601e404b8345037a22e40ac811d046a05ac1848067074e0224076808f0d12051a025c079017a025c177804b0d3d0d2e08e81b483e307c43a6408f823a06f4076812c808f1704023800f011e1eac1a5834f0b66171c05a85a7034e0ea42cb434f86961eac2e38495065e169c2cb81d30072105c392434b8f5607b43af81eb08ea05f60e486da811f023c0be80f18b7e1b942a9870d01e216ca181c281081105f60238439011e003c19185bf05a21b942a9870d02fa171a175c08905d505f60be807b062e14b40a88302862f07442d9417d8e9a16ca047c00f02fa023c0a085be811f003c023817d03da10e407085c70b7e1b942a9870d0b2e023c3e8815100f60c0e45485a082fb19e402f806f02fa171a17cc5b104ca16aa175c1c901da067214cc1c90949066e2f385e882fb16fc13285ba828707440a1414d8b1e1c340be4047808e17020a1c71b0e02050c2a740478b8a0a5c14c819b0b660744191804702a2053409f874d00f60c442cb413f890a13bc27b813e85330a642e242c98f46065214cc2990b810a8e0aa86ea8533066c14b83230532158c2cb81d30276169a14cc5630546054414c85a08547130c2cb4299829e06f408e80e70256015c22e8596852f003c2e3425d837a039c08e82f88337) (ReplayFast.packedGroup 6 0xc041a5401d803a017401c8143063a1a842d940398d9a089c06285530e4615443958143063a1a8422a811d007206f40bc8483097a17142dd83e9117e0e1420c86c3083a046201cc14305b205042d385810b89007602e80c50aa61c340a1831d012e00742e382cb00721ebc24785c10b6616ec3a6827b00f6102c2d08075088a22a440e85bd0096105c12685b680eb03142a985410286169c3cd80750b79012e24781c9009622a427586168097110c0c040398b8e07a4165801d018a154c38685510a7a0c7404b81430b6617142dd80b50a42012c24587c90b7a16e420b82e3007202c415b80d900be163200ec5c70d9a05fc007871708c6114c1628679017a03142ae852f0aaa14ec0a182d9027e1b8c0a0846f082e16b41578861003a078c0fc814f00ca0dd409840cb8cde18d41c9866280bb008c2df404f8006118c114886105fa01741e2812f01d21dda025c0c50aa61c3418e874d00f6050c391826b0f9216f420b877e8093039c0884041818a15742978143027a0e6c309402f86521e22013c1c107b60cca012c46507e205640174023821a01240e48023021600940e984bb0196012a011c0250286042c02781f7021a012401180b3004e16f416a85b90b42010412e85b700ae09fc104841706fe1532013c3e104be1682012c049065e043c2478025004e169a087c115021e07b408580cb03d6182c0be8048822b009431a410f8092043426685c6821b00942d3404180820554073825f021e04541e980f7072e10c40b58298809f013c2e0410b8092018e3d58596809f0c34024c049009e01c42e2404f8b8a012402782e9090a0ca40a184550046018c34d85fd05aa107c02687cd0c2201ec2c3838b0a8e0a7c10382370bf20e3429b85c10ece17ea031c17b0bf9013e17480490046025c06e85630652050c054807b009a190c0a6888a809b0b5420f813480770b541c687e9007501262e2804d009e018c0a182d50166107c279807d00fe0cf41918293112a16cc245804880c7050c012804d083e171c2858023001e169c2e0806302161682024c26b05f608342bf80490bb2147441081ab01260ecc26c406382a2018a027c04f0eb6165a085c1e5093604740de824504be097407381b30dc21122043c44d03961b7a031c1a50f2e0f0a027c04d0046050c007841f0c0a0ba404b80dd0d621aac3de844c809b008c2de40258046009407985bc804b050c0d080230b7a1fc4012873d0e162122012c143009a003c01185bd05aa02040ba813702ea113421181a102ea07b401281cb0da900960318024809b050c0d0802308aa1fc42de40258bb621243c840238046009422285a68047050c011857b009a16ca011c14303420134012844505ba0cac02780b30046225420784170ea61d241338087025205b40bb40238286013c0d0804d004617340cd88a1064e105c154810c8047050c011804f034201342e885cd039e1ba4428852b05821da2011c0250322171c0b185c1004a123c34584170286068400782870e7e008c2dd404f828e165a011c46308a6123c02783f105ba0cac1a882730eee1f6408f83c502b212bc11d824b00460e2c1ae821108a204bc03d80e3021606240a485170a32017c29e857104c60ac4238404d82860094222818d033e0504026419f804a0eac2e3418d831a165a0c8c7bf0b81058e16e8162831b1b34012410d8baa04342e440c1818217c20bdc7c7028504f62ac8142821b1e0c0a140f3914e050a067c731028503162988142801f11a40074071890a0ca40a181d30fbe163c39184a901e60cf4059845503620aec26a82530b2613f4067870d018a002c022807105e6183426d40ff81b6139a079c32908b9030623485ea810720ac0a1402590ca171406e8025010502de2088228809b074c0a184550c6e227c0f9807b0a560d4c12440258b8a009405b80dd06561e4c20b81750536142c2d9804d10f102de01280b70286050407f850b0b6502de0a1802501ba07b4016850b03961b5a012c5c10b8a009406e80838b2e04342e3402d8342178a012c5c501ba0cac14d8025005a21e406081750f26105c026c23d041a002c2ec83290b2e04f42c28887016e03cc0488093009a020a060c143105a14a402ac5a70dd2165a01dc38d05b608b2016c5b3004b00b40bd819103ca0cac012808d073a1e4c219844700f2126c16e818d0e8208c401d8221018201520c8c08d06561e4c219844705ba0c640c6c513023505ee0a1846901ba05ec0c8807b031906461958025067e092411484630822088c0c8417b828611a406e832b031a01ec1ce82490452081c20b8463028605042c583fb033d00b606e802d02f615920cfc5b7033e087c2dd41418342169a016c2dd0282050c234833f052a063403d824910c2118c208813f0182026401682c30dd906362cb818d0b4d067e2db85bb071a0b6c13c822a8337050c37488a10a52105c3868549049103fe41681cf01fd0636059818c8323030409f418d828610840d08329018a0d5c27b85290ae2162431d418b88da100c178418183d2019202ac32b052a0cfc1898055036a06cc0c5818d049105ee223821282f306f411a41638ece17020a3c32b054d050e00785c2827f079408e837882630dec455410d865202cc0e9871b090a105c124807b0acd035616b865680471de4011812e81a302d4194848b107a)))) (q (q (ReplayFast.packedGroup 6 0x15601d8448803300ec076819d003204aa027c485007602d4057870510ea06ac0b28417078e045c255404b84060734025404d8dea22c2025c6a303f60c3c08286ae808f01ec04684ed0b7900de0af8036808b22f445b403787e20ed40ef882f00ca0bfc01b4041808a01041448024808b00940e38025111200ec22680df0b5a1ac2020c347003a00ee0e180248073122c05a8532806f0b141ad402f86e60daa016c02d0d8e1b14084868c801b00343f7402d805a1a4408186d2805b041c082868e803b00742df402785c602dc3a9401d803a1eec012401d803a00942e380270b8a00b406f87270b7a127c18a832d0b4e121414980b3067a0204419842705661f3438e857f0b0e14cc27a854701920a94128863e804f007444480df089a16f405980270c66216c33540278166009c318883f08aa1c7435481b90c4d009e2138257034d009600085b48047015c249401d803a018c01185ff01b6071c0ab81dd03f9008e00e80630045007600e8023004a17fc009c71300b2064c3a5806b0025009601185ff00b20c0405c80ff0b7a19a4333862f06520204026866480470004327401d804e00740ab80df004a1c9c10185bd039a077430285e30c06008c2fa4025892e178c30186010bea00bc2c385470f3622242de401d804e009406e8037003a00e403b803b039a034c180849e8077000431480010c7a008c32640398002194201bc001028e05a40434027804e00b60ab81d70372037c10040278ac6009600085f6804720cc19082b3008e15fa00ec0010ca5003e22585c080030004007805d018a155429a853b0aa61c342a885d902860c7400e802303da0384012874d00f600e444982cd014a00dc013858500ea16dc15f82c1088a1cfc01685bc8073050c02e802505b2009c12d81a50b41009e00e8596804b00e42d9400b8f6e171a000c00b0002074c01c801d004607b40f580e10d5900060008155001e039c02e80c50aa2002c01c85530e461c3428e801d03da192c0e780d103d605f4337400b828600e402e831d003a002c35085f480170074302400180ba03142a885d9007600e40a18045034a206439b831d00160094350820b0c3e0f9c0004025828601140d285a48017017401d8039028601140d2800f0082111418e83fd00161a84013861c801700ec02e80b3018a15442ec8039028601140d28819019a024c04887370aba14bc2a9870d063a188c41d874d03ea002c01240458286017401c803b05b2096c2d940418072017418e8143007601040d280450d4201c43104045807600e40a18041034a206402e80c50aa2154c391870d0a3a188c02586248083050c02e803b05b2096c01c805d003a050c23a864b0fc2192201dc03900ba0c7400e81430082069401d40418bc21a842ef403b803a00e402e80c50aba14bc23a81f28073003c0de801d004607b40c14027816603142a885d903a60334049809102860d842a9870d063a020c063838100fe00960228152800302cc06285510bb2033404980910aa61c3418e8083018e002c0228000801f0174062855d0a5e050c00e800f00e6009401380550c4d00b601d85c0804f017400e80cf01e607340208474804b01740628551001e154c391870d0a3a0074012862702ce012c3194025801e017406280730aba14bc2aa853b0aa61c8c0a182d9003a0684067839b039a11d445781010ee2013c22987f90b81003e02e802d001e074c06785a6801f00b4012801d0046003c013863503ca07b40e08155011d009e02e80c5010601ec2aa853b02860b640d080f30b7a0b8c156836d082e10bc23784530236171a007c02d0286007401181ed00720174062802d004e170400785530e1a0c7405980c700ae020c03d80250aba14bc2aa853b0e46050c0d080cf01e60e6c0e685bd029e0b8c027866f00ca0d7c07488ab10c60dd4157404f8842062a013c02d0286007401181ed004e00e610c8632804f00940ae83fd00ba00b4041807b018a154c386831d01fa155429d814305b2003c0d080390e2e0b14229846f082e16bc058813f004e224201cc14300ba03142ae852f073606842a985550a761c8c16c866f0f1e1dc42108489090e115c178846d06ca1432016c05d018a157429785550a76154c2a0870d02860c7416c801d005a07cc0e68039073e178c20b879b0b0217f430182e301620a1201cc14300ba03142ae852f003a00b40f981cd0aa6150401c86050bc61e6c020c5d70b7900e602e80c50aba14bc0a1801d005a07e40a781f3039a00942aa853b0aa61c3418e82d90046003c3028717058a114c231847308de105c06080b1027e05c437182af0eaa009c378806507f6083c1bd85ef0a7e0a3434c81850d75009e1f8800708c61194080811d07a2013a012c02500ba03142ae852f0aaa14ec2a9854102860b6400e8041017a074c0f785dd0bc60e7c18f879b01f6105c2e085fd004e180a012c05d008202f40f7802503821b5a012c05d018a01042aa853b02860b6401285c102a2186430d86130e2e114c3b8402580ba03140398041017a07bc0e6808300f6053c05985530286009406586350cde0b8c2108038817b03142ae852f0286033c0f981a50c2501d60f680e10c1d01ce0a181ed003a00b401180e10d45012e0a1826b00e500e63d483290e1a146439180c705e2015c1e388ab01c60f8c0c382ab02ca) (q (ReplayFast.packedGroup 5 0x1edc2d94025908e0f74258401983ae052a006c7b70cdd00162de8005001a006400185950df61662006c5bd001a006641b80050b4d00362de80050006165404080670e2a167416888330b3606ec17781d70e42105c258803308f60ee40178760800b019c0db80050882171a002c5c1001a019c2de82d10dca15442a985550a7a1cac29d80790b86115403581d70b8a00140ad802506ce026400c85bb04ca0bd402f803d0b6d001603385bd05a2003437285530b86155429d806b0b8a125422a85570ad600ec2d0838f08d6105c002814f096612c419a83c7060616e2002c5bd05a2019c006831d09761b942a985410076155c2b585c303ae155429d806b0b8a168422a838f08d6105c02185bb00f207f401f802905d60d9c0a2800501f200ac1b8802c80530d0424a8079007600a4031816b0112028404f809d06ce0014112803501f2119c1678307061604e41384043871e0f9c13d8405078e12dc142403f85a2170c22a86e50aaa14ec2d0838f08d6105c2a9806b0b8a01e402f82650b7601b41758366804b03ac01f84cb008500660368024801b00340db8066801b019c2e0800d007617140e2879f03ae07fc0938388801b16f403387150b8e019418e86e500f20bbc2a987230aa202cc1498347066e1214299823b02ae103408e816b001a16e41e58261094616ec20b801900b60f94034826c80b7155c2b585510e561fd438c83c8801b1b942a8872b0166176437e81cd0076093c02d800d01de16ea006c0b3063a1b942a883370526121429985530e460df42a0872b05a209041f38265047e1fd4030800c80d71c8c18e841f0e09019e2d985bd00ce01dc2d34067802a21b42de80670b8a14842e14067802a16f42568873082e1bcc2e240658006165a029c0030c01005602985b2801b116c22c84d7002a1384061800d0541014e2e380030f6e165a021c08900c9009611280e4802b01f42a54003804a036c04b800303c2014c06b400389be000a009c635109e19ba001c1dd0006056c147400383ba000c00985a10b82036c04b88670136035c180805f00de01ac05d80a70b7a0be404081230b85000e06d800309ba01fa001c08303b2036c04b81dd032601ac04d806701520bb40218003002a01d2041c0db014a0214033c08900ce064a03fc0db03ba064c04d806680ef02041b7406581d6018a027c48b0fce163c386851f0e46013a011c2d900760c743e4804d0046105c03d816500c9008e05a883d091612a401181ac80730ca401c40458636011203ac03b112d01ce01d848080e300ec151405b8076016a032c03b0331018e01d819c80bb00ec0cb405980760652014c03b0051) (ReplayFast.packedGroup 4 0x162c167802b006203d2015c343017e002411184630eee048409d402190d6003200bc44107f1003e0dc87e2801b00340dc80410035003600680df0041003600785bf02ae000c00281d7002e1c1c006400f801e0774434400f801e199400781570a02006400e85ff0cce191433481d5003d00a60ef87328047010410240218b42055c025401f8652013a00dc0030b7d0056001801c8027000c333400d85c60c1408e8389035e00340c784110cf6007c00d82ab017e04ac12c8124801b0e2417184f90ea60f8c010841302560034096400f8032000a006c25900a1000e2e2800d0026003c0018015109e178a006c013001e003400a803b116e154c386883d066e154424580450052094c3428038802b003c00a80528027000c2fa800f8b661ecc0118015001a0014007884f002618ac22580370b81003e3d98005001e00dc336400f801e196a011c015001a00142d987b3004600dc2e34023801e196c45b85510aa61474386872302ae008a00ac00500560052014c0030bf500362d98005001a0b8c16c80290b890036006802d0c8e19ac00282e301e20354014402d800a00ae28d843a80531e1c0b7804c801b0034336800d00a61edc323400d8052192c00180290b3a003400280f1005a01ec461841700561e1a016c04d00570b5c32c402980ca))) (q (q (ReplayFast.packedGroup 3 0x24003872f0019003e008807b001d0046148823d02ca105c02e400f891602d4073805900c6059420b857d041a15fc02b851d070e01c2003c00f000600340048161000e19941de8645003e19a2003c017001e000c3328009001e000c00380470c89001e0048029001e0034073868700760584039805900ea10440b98007012a20741c180a30042111c089804901ee0d8c08f812d025602ac0084021801200340738073001e105c00180550266015c1068644801f075c01080098012006400a40098b7e04041a1800d02c2000c00281b9015a003c0ed829505c6047442c8843071204ec01380bf06be118c045809d0012) (ReplayFast.packedGroup 2 0x6443687bb000d00262638002800f16cc00585be800700340b08009000e000c00c8012801300340b0800901be008a004c019002a00340b0801b03720d22003c0df06a9000e0018041001a058406f820480070034003872f000e00ec2808019000600341de80e7001e1912003c0190006001c21d801c800f)) (q (ReplayFast.packedGroup 1 0x21b4002801c8017000c0038009838e0092003c00700061eec2df40078012036c00181c710da055c00c81ff039a0c7400386010c0a0f5c2fa40078006) (ReplayFast.packedGroup 0 0x42da8005000e000c21c8008800b001c001800b086e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13702 : (runProg 6 (evenMask 217) (s13702,get4 s13702 0) p13702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h72 h76 h78 h87 h91 h92 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4001 u8 8) u27 27) u72 72) u91 91)
  have u81 := (R (R (R (R Z4002 u8 8) u27 27) u72 72) u91 91)
  have u33 := (R (R (R (R Z4003 u8 8) u27 27) u72 72) u91 91)
  have u97 := (R (R (R (R Z4004 u8 8) u27 27) u72 72) u91 91)
  have u14 := (R (R (R (R (R Z4756 u8 8) u27 27) u72 72) u78 78) u91 91)
  have u86 := (R (R (R (R (R Z4801 u8 8) u22 22) u27 27) u72 72) u91 91)
  have good : Claims4 f s13702 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z1675 u128 128),Z2850,(R (R Z5255 u27 27) u91 91)⟩,⟨(R u14 Z478 14),Z2063,(R (R Z3104 u92 92) u128 128),Z5819⟩,⟨Z1005,(R u109 Z2317 109),Z3505,Z1005⟩,⟨Z1322,(R u113 Z2604 113),Z3874,Z1322⟩⟩,⟨⟨(R u65 Z70 65),(R u107 Z1815 107),Z2959,Z5371⟩,⟨(R u76 Z604 76),Z2177,Z3158,(R (R (R Z7353 u16 16) u30 30) u92 92)⟩,⟨(R u86 Z1077 86),(R u45 Z2335 45),Z3595,(R u86 Z1077 86)⟩,⟨Z1426,Z2671,(R (R (R (R Z4787 u8 8) u27 27) u72 72) u91 91),Z1426⟩⟩,⟨⟨(R u76 Z187 76),(R u45 Z1905 45),Z2989,(R (R Z5656 u27 27) u91 91)⟩,⟨(R u109 Z664 109),(R u43 Z2224 43),(R Z3235 u64 64),(R (R Z7545 u64 64) u128 128)⟩,⟨(R u87 Z1193 87),(R u109 (R u107 Z2419 107) 109),Z3708,(R u87 Z1193 87)⟩,⟨(R u86 Z1554 86),(R u113 Z2719 113),(R (R (R (R Z4845 u8 8) u27 27) u72 72) u91 91),(R u86 Z1554 86)⟩⟩,⟨⟨Z318,Z2017,(R u107 Z3033 107),(R (R Z5696 u27 27) u91 91)⟩,⟨(R (R Z827 u72 72) u78 78),(R u107 Z2271 107),Z3375,(R (R Z827 u72 72) u78 78)⟩,⟨(R u86 Z1238 86),(R u113 Z2511 113),Z3767,(R u86 Z1238 86)⟩,⟨Z1608,(R u86 Z2780 86),Z5207,Z1608⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1742,(R Z2866 u64 64),Z5266⟩,⟨(R u76 Z499 76),Z2089,(R u45 Z3113 45),(R (R Z6628 u64 64) u128 128)⟩,⟨Z1009,(R u109 Z2323 109),Z3524,Z1009⟩,⟨(R Z1333 u30 30),(R u113 Z2617 113),Z3879,(R Z1333 u30 30)⟩⟩,⟨⟨(R u65 Z115 65),Z1853,Z2973,(R (R Z5588 u27 27) u91 91)⟩,⟨(R (R u76 Z614 76) u92 92),Z2202,(R (R Z3182 u30 30) u64 64),(R (R Z7368 u16 16) u30 30)⟩,⟨(R u86 Z1139 86),(R u45 (R u14 Z2339 14) 45),Z3615,(R u86 Z1139 86)⟩,⟨(R Z1489 u30 30),Z2676,(R (R Z4827 u8 8) u72 72),(R Z1489 u30 30)⟩⟩,⟨⟨(R u1 Z201 1),(R u109 Z1931 109),Z2993,(R (R Z5661 u27 27) u91 91)⟩,⟨(R (R u14 Z696 14) u30 30),(R u107 Z2238 107),(R Z3258 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1197 87),(R Z2457 u16 16),Z3733,(R u87 Z1197 87)⟩,⟨(R u86 Z1563 86),Z2745,(R (R Z4851 u8 8) u72 72),(R u86 Z1563 86)⟩⟩,⟨⟨(R u87 Z342 87),Z2041,Z3052,(R (R Z5701 u27 27) u91 91)⟩,⟨(R u86 Z922 86),(R u107 (R u76 Z2275 76) 107),Z3412,(R u86 Z922 86)⟩,⟨Z1286,(R u49 Z2532 49),Z3810,Z1286⟩,⟨(R u87 Z1618 87),Z2804,Z5239,(R u87 Z1618 87)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1772,(R u113 Z2928 113),Z5310⟩,⟨(R u43 Z525 43),(R Z2101 u72 72),(R u109 Z3137 109),(R Z6851 u30 30)⟩,⟨(R Z1037 u92 92),(R u109 Z2327 109),Z3553,(R Z1037 u92 92)⟩,⟨Z1352,Z2659,Z3884,Z1352⟩⟩,⟨⟨(R u65 Z127 65),Z1876,Z2979,(R (R Z5595 u27 27) u91 91)⟩,⟨Z618,(R u43 Z2212 43),(R Z3206 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨(R u86 Z1145 86),(R u109 Z2360 109),Z3620,(R u86 Z1145 86)⟩,⟨Z1514,(R u49 Z2687 49),(R (R Z4837 u8 8) u72 72),Z1514⟩⟩,⟨⟨(R u65 Z225 65),Z1950,Z2998,(R (R Z5670 u27 27) u91 91)⟩,⟨Z772,(R u43 Z2243 43),Z3263,(R (R Z7734 u30 30) u92 92)⟩,⟨Z1219,(R Z2482 u128 128),Z3758,Z1219⟩,⟨Z1576,(R u86 Z2764 86),(R (R Z4875 u8 8) u72 72),Z1576⟩⟩,⟨⟨(R u1 Z408 1),Z2048,Z3076,Z5738⟩,⟨(R Z933 u81 81),(R u45 Z2300 45),Z3452,(R Z933 u81 81)⟩,⟨(R (R Z1304 u81 81) u91 91),(R u113 Z2552 113),Z3859,(R (R Z1304 u81 81) u91 91)⟩,⟨(R (R Z1646 u16 16) u30 30),(R u87 Z2822 87),Z5244,(R (R Z1646 u16 16) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1780 u97 97),Z2947,(R (R Z5361 u27 27) u91 91)⟩,⟨(R u107 (R u76 Z547 76) 107),(R u109 (R u107 Z2141 107) 109),(R u109 Z3145 109),(R (R Z7282 u64 64) u128 128)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R u45 Z2331 45),Z3564,(R (R (R Z1064 u17 17) u22 22) u23 23)⟩,⟨(R Z1356 u92 92),Z2665,(R (R Z4781 u8 8) u72 72),(R Z1356 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),Z1888,Z2985,Z5614⟩,⟨(R u109 Z657 109),(R u43 Z2217 43),(R Z3210 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1187 87),(R u45 (R u43 Z2393 43) 45),Z3661,(R u87 Z1187 87)⟩,⟨(R u86 Z1547 86),(R u113 Z2712 113),(R (R (R (R Z4841 u8 8) u27 27) u72 72) u91 91),(R u86 Z1547 86)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z1988,(R u43 Z3011 43),(R (R Z5679 u27 27) u91 91)⟩,⟨Z776,(R u43 Z2248 43),Z3325,(R (R (R Z7768 u64 64) u92 92) u128 128)⟩,⟨(R u87 (R u86 Z1231 86) 87),(R u49 Z2495 49),Z3762,(R u87 (R u86 Z1231 86) 87)⟩,⟨Z1601,(R u86 Z2773 86),(R (R Z4901 u8 8) u72 72),Z1601⟩⟩,⟨⟨Z455,Z2055,(R (R Z3100 u92 92) u128 128),Z5786⟩,⟨(R u87 Z981 87),(R u45 Z2311 45),Z3460,(R u87 Z981 87)⟩,⟨Z1311,(R u113 Z2557 113),Z3863,Z1311⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R u87 Z2832 87),(R (R Z5249 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1676 u92 92) u128 128),Z2853,(R (R Z5256 u27 27) u91 91)⟩,⟨(R Z483 u12 12),Z2066,Z3105,(R (R (R Z6289 u16 16) u64 64) u128 128)⟩,⟨Z1006,(R u109 Z2320 109),Z3517,Z1006⟩,⟨Z1323,(R u113 Z2605 113),Z3875,Z1323⟩⟩,⟨⟨(R u65 Z71 65),(R u107 Z1819 107),Z2962,Z5372⟩,⟨(R u76 Z609 76),Z2178,(R Z3179 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩,⟨(R u87 Z1082 87),(R u45 (R u14 Z2336 14) 45),Z3596,(R u87 Z1082 87)⟩,⟨Z1428,Z2672,(R (R Z4797 u8 8) u72 72),Z1428⟩⟩,⟨⟨(R Z190 u72 72),(R Z1913 u33 33),Z2990,(R (R Z5657 u27 27) u91 91)⟩,⟨(R (R u14 Z693 14) u16 16),(R u107 Z2228 107),(R Z3236 u64 64),(R (R (R Z7604 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1194 87),(R u109 (R u107 Z2420 107) 109),Z3710,(R u87 Z1194 87)⟩,⟨(R u86 Z1556 86),(R u113 Z2726 113),(R (R (R (R Z4846 u8 8) u27 27) u72 72) u91 91),(R u86 Z1556 86)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z2018,(R u107 Z3037 107),(R (R Z5697 u27 27) u91 91)⟩,⟨Z883,(R u107 (R u76 Z2272 76) 107),Z3384,Z883⟩,⟨(R u86 Z1242 86),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3769,(R u86 Z1242 86)⟩,⟨(R u87 Z1612 87),Z2781,(R (R Z5235 u27 27) u91 91),(R u87 Z1612 87)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1755 u33 33),(R Z2888 u128 128),Z5267⟩,⟨(R u76 Z500 76),Z2092,(R u45 Z3115 45),(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨Z1019,(R u109 Z2324 109),Z3525,Z1019⟩,⟨Z1339,Z2628,Z3880,Z1339⟩⟩,⟨⟨(R u65 Z117 65),Z1858,Z2975,(R (R Z5590 u27 27) u91 91)⟩,⟨(R (R u76 Z615 76) u92 92),Z2203,(R Z3183 u30 30),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨(R u86 Z1142 86),(R u109 Z2356 109),Z3616,(R u86 Z1142 86)⟩,⟨(R Z1490 u30 30),Z2677,(R (R Z4831 u8 8) u72 72),(R Z1490 u30 30)⟩⟩,⟨⟨(R u1 Z206 1),(R u109 Z1936 109),Z2994,(R (R Z5662 u27 27) u91 91)⟩,⟨Z724,(R u107 Z2239 107),(R Z3260 u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128)⟩,⟨(R u87 Z1198 87),(R (R Z2458 u16 16) u64 64),Z3735,(R u87 Z1198 87)⟩,⟨(R Z1568 u78 78),Z2748,(R (R Z4857 u8 8) u72 72),(R Z1568 u78 78)⟩⟩,⟨⟨(R u87 Z343 87),Z2044,(R Z3073 u64 64),(R (R Z5705 u27 27) u91 91)⟩,⟨Z923,(R u107 Z2276 107),Z3415,Z923⟩,⟨Z1287,(R u113 Z2549 113),Z3829,Z1287⟩,⟨(R Z1621 u91 91),Z2815,Z5241,(R Z1621 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1774,(R u113 Z2937 113),(R (R Z5340 u27 27) u91 91)⟩,⟨(R u43 Z530 43),(R u45 (R u43 Z2103 43) 45),(R u109 Z3139 109),(R (R Z6862 u64 64) u128 128)⟩,⟨(R Z1040 u92 92),(R u109 Z2328 109),Z3557,(R Z1040 u92 92)⟩,⟨Z1353,Z2662,Z3885,Z1353⟩⟩,⟨⟨(R u65 Z130 65),Z1879,Z2982,(R (R Z5596 u27 27) u91 91)⟩,⟨(R u45 (R u14 Z622 14) 45),(R u43 Z2213 43),(R Z3207 u128 128),(R (R Z7443 u64 64) u128 128)⟩,⟨(R u86 Z1147 86),(R u109 Z2361 109),Z3641,(R u86 Z1147 86)⟩,⟨Z1516,(R u49 Z2688 49),(R (R (R (R Z4838 u8 8) u27 27) u72 72) u91 91),Z1516⟩⟩,⟨⟨(R u65 Z231 65),Z1953,Z2999,(R (R Z5671 u27 27) u91 91)⟩,⟨Z773,(R u43 Z2244 43),Z3317,(R (R Z7736 u30 30) u92 92)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z2483,Z3759,(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z1582,(R u86 Z2769 86),(R (R Z4880 u8 8) u72 72),Z1582⟩⟩,⟨⟨(R u1 Z414 1),Z2049,(R Z3077 u64 64),Z5744⟩,⟨(R (R Z959 u17 17) u23 23),(R u45 Z2301 45),Z3454,(R (R Z959 u17 17) u23 23)⟩,⟨(R (R Z1306 u81 81) u91 91),(R u113 Z2553 113),Z3860,(R (R Z1306 u81 81) u91 91)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R u87 Z2828 87),Z5245,(R (R (R Z1648 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1782 u97 97),Z2952,(R (R Z5362 u27 27) u91 91)⟩,⟨(R u107 Z551 107),Z2155,(R u109 Z3147 109),(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R u45 Z2332 45),Z3581,(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨(R Z1357 u92 92),Z2668,(R (R Z4782 u8 8) u72 72),(R Z1357 u92 92)⟩⟩,⟨⟨(R u76 Z176 76),Z1890,Z2986,Z5615⟩,⟨(R u109 Z659 109),(R u43 Z2218 43),Z3211,(R (R Z7478 u64 64) u128 128)⟩,⟨(R u87 Z1189 87),(R u45 (R u43 Z2394 43) 45),Z3672,(R u87 Z1189 87)⟩,⟨Z1549,(R u113 Z2713 113),(R (R (R (R Z4842 u8 8) u27 27) u72 72) u91 91),Z1549⟩⟩,⟨⟨(R u86 Z292 86),Z1990,(R u43 Z3016 43),(R (R Z5684 u27 27) u91 91)⟩,⟨(R u76 Z809 76),(R u43 Z2250 43),Z3326,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1232 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3763,(R u87 Z1232 87)⟩,⟨Z1602,(R u86 Z2775 86),(R (R Z4903 u8 8) u72 72),Z1602⟩⟩,⟨⟨Z459,Z2057,(R (R Z3101 u92 92) u128 128),Z5789⟩,⟨(R (R Z986 u81 81) u91 91),(R u45 Z2312 45),Z3462,(R (R Z986 u81 81) u91 91)⟩,⟨Z1315,(R u113 Z2558 113),Z3866,Z1315⟩,⟨Z1653,(R u87 Z2833 87),(R (R Z5250 u27 27) u91 91),Z1653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1677 u92 92) u128 128),(R Z2861 u64 64),(R (R Z5257 u27 27) u91 91)⟩,⟨(R u76 Z488 76),Z2080,(R u45 Z3108 45),(R (R (R Z6597 u30 30) u64 64) u128 128)⟩,⟨Z1007,(R u109 Z2321 109),Z3519,Z1007⟩,⟨Z1327,(R u113 Z2613 113),Z3876,Z1327⟩⟩,⟨⟨Z87,(R u107 Z1828 107),Z2963,Z5417⟩,⟨(R (R u76 Z612 76) u92 92),Z2180,(R (R Z3180 u30 30) u64 64),(R (R Z7362 u16 16) u30 30)⟩,⟨(R u87 Z1083 87),(R u45 Z2337 45),Z3613,(R u87 Z1083 87)⟩,⟨Z1431,Z2674,(R (R Z4798 u8 8) u72 72),Z1431⟩⟩,⟨⟨(R u1 Z195 1),(R u109 Z1918 109),Z2991,(R (R Z5658 u27 27) u91 91)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u107 Z2229 107),Z3237,(R (R Z7643 u30 30) u92 92)⟩,⟨(R u87 Z1195 87),(R u109 (R u107 Z2421 107) 109),Z3712,(R u87 Z1195 87)⟩,⟨Z1558,Z2731,(R (R (R (R Z4847 u8 8) u27 27) u72 72) u91 91),Z1558⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z2020,(R u107 Z3042 107),(R (R Z5699 u27 27) u91 91)⟩,⟨(R (R Z906 u17 17) u22 22),(R u107 Z2273 107),Z3385,(R (R Z906 u17 17) u22 22)⟩,⟨Z1254,(R u49 Z2523 49),Z3773,Z1254⟩,⟨(R u87 Z1613 87),Z2787,Z5236,(R u87 Z1613 87)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1768,(R u49 Z2902 49),Z5300⟩,⟨(R u76 Z501 76),Z2096,(R u45 Z3121 45),(R Z6820 u30 30)⟩,⟨Z1025,(R u109 Z2325 109),Z3546,Z1025⟩,⟨Z1340,Z2645,Z3881,Z1340⟩⟩,⟨⟨(R u65 Z118 65),Z1861,Z2976,(R (R Z5592 u27 27) u91 91)⟩,⟨(R (R u76 Z616 76) u92 92),Z2204,(R (R Z3184 u30 30) u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨(R u86 Z1143 86),(R u109 Z2357 109),Z3618,(R u86 Z1143 86)⟩,⟨(R Z1491 u30 30),Z2678,(R (R Z4835 u8 8) u72 72),(R Z1491 u30 30)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1939 u97 97),Z2995,(R (R Z5666 u27 27) u91 91)⟩,⟨(R Z747 u16 16),(R u107 Z2240 107),(R Z3261 u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1199 87),(R (R Z2459 u16 16) u64 64),Z3739,(R u87 Z1199 87)⟩,⟨Z1572,(R Z2757 u22 22),(R (R Z4858 u8 8) u72 72),Z1572⟩⟩,⟨⟨(R u87 Z345 87),Z2046,(R Z3074 u64 64),(R (R Z5706 u27 27) u91 91)⟩,⟨(R u86 Z926 86),(R u107 (R u76 Z2277 76) 107),Z3418,(R u86 Z926 86)⟩,⟨(R (R Z1301 u81 81) u91 91),(R u113 Z2550 113),Z3830,(R (R Z1301 u81 81) u91 91)⟩,⟨Z1625,(R u87 Z2817 87),Z5242,Z1625⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1775,Z2942,(R (R Z5352 u27 27) u91 91)⟩,⟨(R u107 (R u76 Z542 76) 107),(R u109 (R u107 Z2129 107) 109),(R u109 Z3141 109),(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨(R Z1041 u92 92),Z2329,Z3560,(R Z1041 u92 92)⟩,⟨(R Z1354 u92 92),Z2663,(R (R Z4771 u8 8) u72 72),(R Z1354 u92 92)⟩⟩,⟨⟨Z139,Z1884,Z2983,(R (R Z5597 u27 27) u91 91)⟩,⟨(R u45 (R u14 Z628 14) 45),(R u43 Z2214 43),(R Z3208 u128 128),(R (R Z7444 u30 30) u92 92)⟩,⟨(R u87 Z1183 87),(R u109 Z2363 109),Z3654,(R u87 Z1183 87)⟩,⟨Z1518,(R u49 Z2699 49),(R (R (R (R Z4839 u8 8) u27 27) u72 72) u91 91),Z1518⟩⟩,⟨⟨(R u65 Z239 65),Z1964,(R u43 Z3005 43),(R (R Z5673 u27 27) u91 91)⟩,⟨Z774,(R u43 Z2245 43),Z3321,(R (R Z7739 u30 30) u92 92)⟩,⟨(R u87 (R u86 Z1228 86) 87),(R Z2484 u128 128),Z3760,(R u87 (R u86 Z1228 86) 87)⟩,⟨Z1588,(R u86 Z2770 86),(R (R Z4882 u8 8) u72 72),Z1588⟩⟩,⟨⟨(R u65 Z437 65),Z2051,(R Z3078 u64 64),Z5776⟩,⟨(R u87 Z968 87),(R u45 Z2309 45),Z3456,(R u87 Z968 87)⟩,⟨Z1307,(R u113 Z2554 113),Z3861,Z1307⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R u87 Z2829 87),(R (R Z5247 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1784,Z2957,Z5367⟩,⟨(R u76 Z592 76),Z2175,(R u109 Z3150 109),(R (R Z7334 u16 16) u30 30)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R u45 (R u14 Z2333 14) 45),Z3589,(R u87 (R u86 Z1070 86) 87)⟩,⟨(R Z1359 u92 92),Z2669,(R (R Z4783 u8 8) u72 72),(R Z1359 u92 92)⟩⟩,⟨⟨Z177,(R u45 Z1892 45),Z2987,(R (R Z5653 u27 27) u91 91)⟩,⟨(R u109 Z660 109),(R u43 Z2222 43),(R Z3232 u64 64),(R (R Z7488 u64 64) u128 128)⟩,⟨(R u87 Z1190 87),(R u45 (R u43 Z2395 43) 45),Z3680,(R u87 Z1190 87)⟩,⟨(R u86 Z1550 86),(R u113 Z2714 113),(R (R (R (R Z4843 u8 8) u27 27) u72 72) u91 91),(R u86 Z1550 86)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z1993,(R u107 Z3028 107),(R (R Z5693 u27 27) u91 91)⟩,⟨(R u76 Z810 76),(R u107 Z2269 107),Z3328,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1234 87),(R u113 Z2507 113),Z3764,(R u87 Z1234 87)⟩,⟨(R u87 Z1606 87),(R u86 Z2778 86),(R (R Z5196 u27 27) u91 91),(R u87 Z1606 87)⟩⟩,⟨⟨(R u14 Z466 14),Z2060,(R Z3102 u92 92),Z5792⟩,⟨Z989,(R u109 Z2315 109),Z3465,Z989⟩,⟨Z1316,(R u113 Z2602 113),Z3868,Z1316⟩,⟨(R Z1672 u92 92),Z2840,(R (R Z5252 u27 27) u91 91),(R Z1672 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1731,(R Z2865 u64 64),Z5263⟩,⟨(R u76 Z489 76),Z2083,(R u45 Z3111 45),(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨Z1008,(R u109 Z2322 109),Z3521,Z1008⟩,⟨(R Z1329 u30 30),(R u113 Z2616 113),Z3878,(R Z1329 u30 30)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1833 u97 97),Z2965,(R (R Z5587 u27 27) u91 91)⟩,⟨(R u76 Z613 76),Z2201,(R (R Z3181 u30 30) u64 64),(R (R Z7367 u16 16) u30 30)⟩,⟨(R u86 Z1125 86),(R u45 (R u14 Z2338 14) 45),Z3614,(R u86 Z1125 86)⟩,⟨(R (R Z1437 u12 12) u27 27),Z2675,(R (R (R (R Z4826 u8 8) u27 27) u72 72) u91 91),(R (R Z1437 u12 12) u27 27)⟩⟩,⟨⟨(R u1 Z200 1),(R u109 Z1924 109),Z2992,(R (R Z5660 u27 27) u91 91)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R u107 Z2230 107),Z3252,(R Z7655 u30 30)⟩,⟨(R u87 Z1196 87),Z2435,Z3713,(R u87 Z1196 87)⟩,⟨(R u86 Z1560 86),Z2734,(R (R (R (R Z4848 u8 8) u27 27) u72 72) u91 91),(R u86 Z1560 86)⟩⟩,⟨⟨(R u87 Z340 87),Z2021,(R Z3047 u91 91),(R (R Z5700 u27 27) u91 91)⟩,⟨(R u86 Z920 86),(R u107 Z2274 107),Z3388,(R u86 Z920 86)⟩,⟨(R (R Z1278 u17 17) u27 27),(R u49 Z2527 49),Z3774,(R (R Z1278 u17 17) u27 27)⟩,⟨Z1614,Z2795,Z5238,Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1771,(R u113 Z2924 113),Z5301⟩,⟨Z512,(R Z2100 u72 72),(R u109 Z3134 109),(R (R Z6839 u30 30) u92 92)⟩,⟨(R Z1036 u92 92),(R u109 Z2326 109),Z3547,(R Z1036 u92 92)⟩,⟨Z1343,Z2646,Z3882,Z1343⟩⟩,⟨⟨(R u65 Z126 65),Z1875,Z2978,(R (R Z5593 u27 27) u91 91)⟩,⟨(R (R u76 Z617 76) u92 92),Z2205,(R Z3205 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨(R u86 Z1144 86),(R u109 Z2358 109),Z3619,(R u86 Z1144 86)⟩,⟨Z1513,(R u49 Z2682 49),(R (R Z4836 u8 8) u72 72),Z1513⟩⟩,⟨⟨(R u65 Z221 65),Z1943,Z2997,(R (R Z5667 u27 27) u91 91)⟩,⟨(R Z748 u16 16),(R u107 Z2241 107),(R Z3262 u128 128),(R (R Z7732 u64 64) u128 128)⟩,⟨Z1201,(R (R Z2460 u16 16) u64 64),Z3756,Z1201⟩,⟨Z1575,Z2762,(R (R Z4873 u8 8) u72 72),Z1575⟩⟩,⟨⟨(R u87 Z346 87),Z2047,(R Z3075 u64 64),(R (R Z5707 u27 27) u91 91)⟩,⟨(R u86 Z927 86),(R u107 (R u76 Z2278 76) 107),Z3451,(R u86 Z927 86)⟩,⟨(R (R Z1302 u81 81) u91 91),(R u113 Z2551 113),Z3854,(R (R Z1302 u81 81) u91 91)⟩,⟨Z1630,(R u87 Z2820 87),Z5243,Z1630⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1778 u97 97),Z2946,(R (R Z5355 u27 27) u91 91)⟩,⟨(R u107 (R u76 Z545 76) 107),(R u109 (R u107 Z2140 107) 109),(R u109 Z3143 109),(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨Z1042,(R u45 Z2330 45),Z3563,Z1042⟩,⟨(R Z1355 u92 92),Z2664,(R (R (R (R Z4772 u8 8) u27 27) u72 72) u91 91),(R Z1355 u92 92)⟩⟩,⟨⟨Z141,Z1887,Z2984,Z5611⟩,⟨(R u45 Z634 45),(R u43 Z2216 43),Z3209,(R (R (R Z7452 u64 64) u92 92) u128 128)⟩,⟨(R u87 Z1184 87),(R u45 (R u43 Z2383 43) 45),Z3656,(R u87 Z1184 87)⟩,⟨Z1546,(R u49 Z2700 49),(R (R (R (R Z4840 u8 8) u27 27) u72 72) u91 91),Z1546⟩⟩,⟨⟨Z247,Z1981,(R u43 Z3007 43),(R (R Z5677 u27 27) u91 91)⟩,⟨Z775,(R u43 Z2247 43),Z3322,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128)⟩,⟨(R u87 (R u86 Z1229 86) 87),(R Z2486 u128 128),Z3761,(R u87 (R u86 Z1229 86) 87)⟩,⟨(R u87 Z1600 87),Z2771,(R (R Z4891 u8 8) u72 72),(R u87 Z1600 87)⟩⟩,⟨⟨(R u65 Z440 65),Z2054,(R Z3099 u128 128),Z5777⟩,⟨(R u87 Z969 87),(R u45 Z2310 45),Z3458,(R u87 Z969 87)⟩,⟨Z1309,(R u113 Z2556 113),Z3862,Z1309⟩,⟨(R (R Z1650 u16 16) u64 64),(R u87 Z2831 87),(R (R Z5248 u27 27) u91 91),(R (R Z1650 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u43 Z1789 43),Z2958,Z5369⟩,⟨(R u76 Z602 76),Z2176,(R u109 Z3151 109),(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R u45 Z2334 45),Z3591,(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1424,Z2670,(R (R Z4786 u8 8) u72 72),Z1424⟩⟩,⟨⟨(R u76 Z181 76),(R u45 Z1904 45),Z2988,(R (R Z5655 u27 27) u91 91)⟩,⟨(R u109 Z663 109),(R u43 Z2223 43),(R Z3234 u64 64),(R (R (R Z7538 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1192 87),(R u109 (R u107 Z2409 107) 109),Z3684,(R u87 Z1192 87)⟩,⟨Z1552,(R u113 Z2718 113),(R (R (R (R Z4844 u8 8) u27 27) u72 72) u91 91),Z1552⟩⟩,⟨⟨Z300,Z1994,(R u107 Z3031 107),(R (R Z5695 u27 27) u91 91)⟩,⟨(R u76 Z822 76),(R u107 Z2270 107),Z3372,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1236 87),(R u113 Z2508 113),Z3765,(R u87 Z1236 87)⟩,⟨(R u87 Z1607 87),(R u86 Z2779 86),Z5197,(R u87 Z1607 87)⟩⟩,⟨⟨(R u14 Z477 14),Z2061,(R (R Z3103 u92 92) u128 128),Z5798⟩,⟨Z994,(R u109 Z2316 109),Z3496,Z994⟩,⟨Z1317,(R u113 Z2603 113),Z3873,Z1317⟩,⟨(R (R Z1673 u92 92) u128 128),Z2844,(R (R Z5253 u27 27) u91 91),(R (R Z1673 u92 92) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13702 ok13702)
