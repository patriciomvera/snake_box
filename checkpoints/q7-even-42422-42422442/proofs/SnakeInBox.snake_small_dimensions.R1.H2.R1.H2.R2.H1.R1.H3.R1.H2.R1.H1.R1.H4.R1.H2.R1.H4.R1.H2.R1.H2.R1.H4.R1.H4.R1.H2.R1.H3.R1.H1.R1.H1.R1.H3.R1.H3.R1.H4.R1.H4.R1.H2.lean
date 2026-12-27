import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s22181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774702701744455704) (lf 57349) (lf 57349)) (node (lf 59927477723179) (lf 116553870327884) (lf 59927477723179) (lf 59927477723179)) (node (lf 761931) (lf 134149546344456) (lf 761931) (lf 761931)) (lf 3244301)) (node (node (lf 11476787339) (lf 86866519113756) (lf 11476787339) (lf 11476787339)) (node (lf 12684927125) (lf 1004393985764278284) (lf 12684927125) (lf 12684927125)) (node (lf 8929278100447367282850) (lf 1062940782262845478) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 1253527) (lf 9150341752166807830558) (lf 1253527) (lf 1253527)) (node (lf 16980091053) (lf 1004403882979688484) (lf 16980091053) (lf 16980091053)) (node (lf 16980484331) (lf 6936768498711723900970) (lf 16980484331) (lf 16980484331)) (lf 711652308504789016)) (node (node (lf 15369314469) (lf 1116985074618466344) (lf 15369314469) (lf 15369314469)) (node (lf 61028197556295) (lf 14161477688) (lf 61028197556295) (lf 61028197556295)) (lf 66528306077753) (lf 94563235029036))) (node (node (node (lf 7158066364012550996100) (lf 9371657641756916432920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 138546787385422) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728715) (lf 10738565132) (lf 1728715) (lf 1728715)) (lf 3408159)) (node (node (lf 86871016292486) (lf 1144006672784883740) (lf 86871016292486) (lf 86871016292486)) (node (lf 135252682408086) (lf 1004396184921784334) (lf 135252682408086) (lf 135252682408086)) (node (lf 15906676933) (lf 882802294725836848) (lf 15906676933) (lf 15906676933)) (lf 3539297)) (node (node (lf 7969822186296669536392) (lf 9371810767442782191646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356260913) (lf 116009617211430) (lf 35738356260913) (lf 35738356260913)) (node (lf 1958065) (lf 127555160834096) (lf 1958065) (lf 1958065)) (lf 10939383836)) (node (node (lf 26940786663433) (lf 1116987273641558060) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 14966833214) (lf 119311307415701) (lf 119311307415701)) (lf 17114833147) (lf 954868685058244672))) (node (node (node (lf 11074117765) (lf 864774696439644184) (lf 11074117765) (lf 11074117765)) (node (lf 4228259879) (lf 1004379691844468744) (lf 4228259879) (lf 4228259879)) (node (lf 8389369885) (lf 103363488743436) (lf 8389369885) (lf 8389369885)) (lf 3309867)) (node (node (lf 1319049) (lf 1144019866924613660) (lf 1319049) (lf 1319049)) (node (lf 16711622809) (lf 950350790772703252) (lf 16711622809) (lf 16711622809)) (node (lf 1908841) (lf 1062952876890751036) (lf 1908841) (lf 1908841)) (lf 3342701)) (node (node (lf 10478164998020038606860) (lf 9298275992726942973982) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 581699) (lf 14161362986) (lf 581699) (lf 581699)) (node (lf 68727329300565) (lf 134153036005436) (lf 68727329300565) (lf 68727329300565)) (lf 107212987531294)) (node (node (lf 97318121824421) (lf 9372080991117006307372) (lf 97318121824421) (lf 97318121824421)) (node (lf 581655) (lf 15839518828) (lf 581655) (lf 581655)) (lf 139104664527069) (lf 136352529055820))) (node (node (node (lf 9740205152082650513412) (lf 1116976278525296664) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879686313) (lf 950367282642059272) (lf 11879686313) (lf 11879686313)) (node (lf 876645) (lf 10738630676) (lf 876645) (lf 876645)) (lf 3408193)) (node (node (lf 10182981046451145187346) (lf 139646433083420) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1548349) (lf 122607358967856) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 6936741473815424745508) (lf 1925227) (lf 1925227)) (lf 3219847)) (node (node (lf 319523) (lf 864783493874843688) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 127558314950706) (lf 5302198343) (lf 5302198343)) (lf 9298276040563618513108) (lf 878307491728326696)) (node (node (lf 8560118009301034107016) (lf 1116998268757852224) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 2023575) (lf 10738532360) (lf 2023575) (lf 2023575)) (lf 1148553160883421374) (lf 136350381572192)))) (node (node (node (node (lf 155655) (lf 954846689523630104) (lf 155655) (lf 155655)) (node (lf 59926672416805) (lf 1117009263874179148) (lf 59926672416805) (lf 59926672416805)) (node (lf 679963) (lf 81373255860236) (lf 679963) (lf 679963)) (lf 3277077)) (node (node (lf 9887652997285959254020) (lf 1116979577059786780) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103366442385556) (lf 950362884863918092) (lf 103366442385556) (lf 103366442385556)) (node (lf 7047258149) (lf 93469226188842) (lf 7047258149) (lf 7047258149)) (lf 3424597)) (node (node (lf 1253401) (lf 774706002561171486) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 950367284521107492) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980484269) (lf 8707709972986590625834) (lf 16980484269) (lf 16980484269)) (lf 107212584894488)) (node (node (lf 1368103) (lf 9372080988917983051816) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 1004410481660166204) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 13872496543862660726840) (lf 1135001675037114412))) (node (node (node (lf 2483101701) (lf 7822176175558769311768) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 1144052852273938510) (lf 130304007577765) (lf 130304007577765)) (node (lf 2056347) (lf 8707601870102859120652) (lf 2056347) (lf 2056347)) (lf 3522847)) (node (node (lf 10805698697) (lf 954857684640038940) (lf 10805698697) (lf 10805698697)) (node (lf 66524816023593) (lf 950360685974847502) (lf 66524816023593) (lf 66524816023593)) (node (lf 15369543845) (lf 1098975076840013872) (lf 15369543845) (lf 15369543845)) (lf 3260771)) (node (node (lf 2080595987) (lf 86867861667870) (lf 2080595987) (lf 2080595987)) (node (lf 11806208975238779568176) (lf 1004406082137194534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908913) (lf 12616958002) (lf 1908913) (lf 1908913)) (lf 13087014940)) (node (node (lf 57727112241161) (lf 1116987273641574444) (lf 57727112241161) (lf 57727112241161)) (node (lf 9003002018649834406036) (lf 1071972722945146948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816747) (lf 1116999922857476160))) (node (node (node (lf 13221798021) (lf 9150449835259330035736) (lf 13221798021) (lf 13221798021)) (node (lf 7449600049) (lf 122606285029384) (lf 7449600049) (lf 7449600049)) (node (lf 794719) (lf 129751768203276) (lf 794719) (lf 794719)) (lf 3162419)) (node (node (lf 1204243) (lf 6443040796) (lf 1204243) (lf 1204243)) (node (lf 12416524441) (lf 950362885400789012) (lf 12416524441) (lf 12416524441)) (node (lf 13282196222757368004680) (lf 12751994942) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195253)) (node (node (lf 10551960982613777399830) (lf 774711499716657192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 950362887279837232) (lf 1613893) (lf 1613893)) (lf 13724936101522781798484) (lf 954849988058832926)) (node (node (lf 128104984289447) (lf 105559559307328) (lf 128104984289447) (lf 128104984289447)) (node (lf 1827033) (lf 16376389748) (lf 1827033) (lf 1827033)) (lf 1139548160517701820) (lf 139651063988300))) (node (node (node (lf 10268778631) (lf 9298113859841822457880) (lf 10268778631) (lf 10268778631)) (node (lf 1450157) (lf 1062972116733624328) (lf 1450157) (lf 1450157)) (node (lf 942187) (lf 828752502127525924) (lf 942187) (lf 942187)) (lf 3547567)) (node (node (lf 14295408787) (lf 1144030862041055260) (lf 14295408787) (lf 14295408787)) (node (lf 68723570745373) (lf 116011631378500) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742763) (lf 8560081973902582349860) (lf 7315742763) (lf 7315742763)) (lf 3441021)) (node (node (lf 1368227) (lf 92365419773992) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534404) (lf 1728562) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 8523800691) (lf 954855485616750627)) (node (node (lf 15772000427) (lf 9150539929242110165056) (lf 15772000427) (lf 15772000427)) (node (lf 5973385289) (lf 90169080578056) (lf 5973385289) (lf 5973385289)) (lf 3252619) (lf 139646433230883)))) (node (node (node (node (lf 1138821) (lf 1143997876691763224) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 138546787385420) (lf 33538124849165) (lf 33538124849165)) (node (lf 104576584825608356753915930) (lf 87970325872652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408153)) (node (node (lf 11610988683) (lf 864783491727163420) (lf 11610988683) (lf 11610988683)) (node (lf 134153036398740) (lf 1071979316256817164) (lf 134153036398740) (lf 134153036398740)) (node (lf 7852564549) (lf 1044928582776586282) (lf 7852564549) (lf 7852564549)) (lf 3391835)) (node (node (lf 10330573011789929414664) (lf 9371720695450234617886) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 1062972118612672548) (lf 12953575583) (lf 12953575583)) (node (lf 8523735143) (lf 11811569712) (lf 8523735143) (lf 8523735143)) (lf 1144021517937393688)) (node (node (lf 15503515783) (lf 7822284272944942678060) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 1062972120223285308) (lf 1728707) (lf 1728707)) (lf 9187586568371679461560) (lf 105557948653632))) (node (node (node (lf 4630618117) (lf 7084324427007554584600) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 9298276022413756923988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510321741) (lf 8707628891700623392780) (lf 6510321741) (lf 6510321741)) (lf 3260709)) (node (node (lf 1450127) (lf 1144008871808172060) (lf 1450127) (lf 1450127)) (node (lf 1581241) (lf 950367283044712462) (lf 1581241) (lf 1581241)) (node (lf 7449927719) (lf 127554087092274) (lf 7449927719) (lf 7449927719)) (lf 3211625)) (node (node (lf 1302683) (lf 1116979577060179998) (lf 1302683) (lf 1302683)) (node (lf 1441187618913452080) (lf 1071972720931880998) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852679219) (lf 107764488110136) (lf 7852679219) (lf 7852679219)) (lf 139651063988252)) (node (node (lf 31338833158153) (lf 9150539918246993887276) (lf 31338833158153) (lf 31338833158153)) (node (lf 974937) (lf 1062977070374420584) (lf 974937) (lf 974937)) (lf 2072701) (lf 13086867528))) (node (node (node (lf 9597689991) (lf 954846689523990552) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567661961254) (lf 1004396184519131144) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 2089183) (lf 1071944681774759950) (lf 2089183) (lf 2089183)) (lf 3326259)) (node (node (lf 3422773267) (lf 116553870311452) (lf 3422773267) (lf 3422773267)) (node (lf 136901614182553) (lf 1062972117538930708) (lf 136901614182553) (lf 136901614182553)) (node (lf 13282196222757367775272) (lf 1099005863165591656) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 774711501327269928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681079912863791333380) (lf 1071979318672736304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443662549) (lf 86867861594142)) (node (node (lf 97318121808009) (lf 105558351380544) (lf 97318121808009) (lf 97318121808009)) (node (lf 1728711) (lf 747685508200841224) (lf 1728711) (lf 1728711)) (lf 14093884496544902529118) (lf 138551552344142))) (node (node (node (lf 92919001325701) (lf 1143997876692320280) (lf 92919001325701) (lf 92919001325701)) (node (lf 168232929878050) (lf 14161084424) (lf 168232929878050) (lf 168232929878050)) (node (lf 1925349) (lf 1062939682751217700) (lf 1925349) (lf 1925349)) (lf 3293509)) (node (node (lf 954846693886673028) (lf 1135043453861691420) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581245) (lf 1826976) (lf 1581245) (lf 1581245)) (node (lf 16040943787) (lf 103365099356196) (lf 16040943787) (lf 16040943787)) (lf 3408255)) (node (node (lf 10773348923201055662114) (lf 1144006672785178664) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5302231115) (lf 950363987328352312) (lf 5302231115) (lf 5302231115)) (lf 16712130791) (lf 1134999473396146216)) (node (node (lf 26941055131685) (lf 1144019866924875840) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120967257) (lf 6789194527430081380360) (lf 8120967257) (lf 8120967257)) (lf 3318163) (lf 1135043453861691427)))) (node (node (node (node (lf 1597575) (lf 7822131139562495524888) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 116554675683406) (lf 97318390292645) (lf 97318390292645)) (node (lf 2056413) (lf 1044923083876270092) (lf 2056413) (lf 2056413)) (lf 3440925)) (node (node (lf 2080497675) (lf 954855485616750620) (lf 2080497675) (lf 2080497675)) (node (lf 16577405095) (lf 950340894765252622) (lf 16577405095) (lf 16577405095)) (node (lf 16443580645) (lf 96767761072176) (lf 16443580645) (lf 16443580645)) (lf 3440993)) (node (node (lf 88520954912905) (lf 7822284265248361283614) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 14161313828) (lf 17114325151) (lf 17114325151)) (node (lf 139654017663206) (lf 8707709976285125509168) (lf 139654017663206) (lf 139654017663206)) (lf 105557613084700)) (node (node (lf 31338833174565) (lf 9371810775139363586092) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327135043605) (lf 14161510460) (lf 64327135043605) (lf 64327135043605)) (lf 8523849851) (lf 105558217089088))) (node (node (node (lf 10000343173) (lf 9150359763266782461976) (lf 10000343173) (lf 10000343173)) (node (lf 3288686631) (lf 1144050653250650208) (lf 3288686631) (lf 3288686631)) (node (lf 8389369941) (lf 96766418878476) (lf 8389369941) (lf 8389369941)) (lf 3424553)) (node (node (lf 11879587981) (lf 954868679756480540) (lf 11879587981) (lf 11879587981)) (node (lf 12953526425) (lf 14161133582) (lf 12953526425) (lf 12953526425)) (node (lf 16040911015) (lf 1071957877122252856) (lf 16040911015) (lf 16040911015)) (lf 3195245)) (node (node (lf 33537050976269) (lf 9371900839435329765406) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194305118368) (lf 14966636582) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528306159701) (lf 107764756545596) (lf 66528306159701) (lf 66528306159701)) (lf 774706000279396382)) (node (node (lf 57728186064937) (lf 1135001672419639340) (lf 57728186064937) (lf 57728186064937)) (node (lf 679959) (lf 1071986467847127148) (lf 679959) (lf 679959)) (lf 14020088513050675347516) (lf 138551552344136))) (node (node (node (lf 7305658333200028598407) (lf 83569326784536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477609) (lf 1004403881100640264) (lf 4362477609) (lf 4362477609)) (node (lf 1585320401457348696) (lf 765699907515662356) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244349)) (node (node (lf 46731190509587) (lf 116553870327836) (lf 46731190509587) (lf 46731190509587)) (node (lf 104466222497946) (lf 14966489108) (lf 104466222497946) (lf 104466222497946)) (node (lf 16712016101) (lf 16375873652) (lf 16712016101) (lf 16712016101)) (lf 3449251)) (node (node (lf 12953329823) (lf 864783492264230952) (lf 12953329823) (lf 12953329823)) (node (lf 116561454579844) (lf 122607894986802) (lf 116561454579844) (lf 116561454579844)) (lf 16712114389) (lf 1116999920575774750)) (node (node (lf 128104447385737) (lf 1135012667535753280) (lf 128104447385737) (lf 128104447385737)) (node (lf 2023647) (lf 846764700003172360) (lf 2023647) (lf 2023647)) (lf 115457101795695841518534718) (lf 116561319559252))) (node (node (node (lf 2885787659) (lf 756691601501437980) (lf 2885787659) (lf 2885787659)) (node (lf 16443220153) (lf 116009215295500) (lf 16443220153) (lf 16443220153)) (node (lf 1990887) (lf 91270202933286) (lf 1990887) (lf 1990887)) (lf 3457353)) (node (node (lf 2080563207) (lf 7084306415907579953182) (lf 2080563207) (lf 2080563207)) (node (lf 2072765) (lf 950356289404665892) (lf 2072765) (lf 2072765)) (node (lf 1941613) (lf 6789194543922755797030) (lf 1941613) (lf 1941613)) (lf 3539327)) (node (node (lf 11611218085) (lf 954855486422417448) (lf 11611218085) (lf 11611218085)) (node (lf 12249052438445024641036) (lf 1062965522885083192) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17114783975) (lf 864785697394393132)) (node (node (lf 33538124898341) (lf 139646433067080) (lf 33538124898341) (lf 33538124898341)) (node (lf 8120901657) (lf 8560117987306438590472) (lf 8120901657) (lf 8120901657)) (lf 3227913) (lf 1144052852273938499))))) (node (node (node (node (node (lf 90117) (lf 864774695634042904) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 6443089996) (lf 59926403964941) (lf 59926403964941)) (node (lf 1007709) (lf 720654015100207116) (lf 1007709) (lf 1007709)) (lf 3293453)) (node (node (lf 13624500363) (lf 86866653331484) (lf 13624500363) (lf 13624500363)) (node (lf 16443220133) (lf 1004396184787566604) (lf 16443220133) (lf 16443220133)) (node (lf 7315726437) (lf 1098969579281874982) (lf 7315726437) (lf 7315726437)) (lf 3457359)) (node (node (lf 1237139) (lf 9297915704756752678942) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 950362886474530852) (lf 1564735) (lf 1564735)) (node (lf 15906726061) (lf 8707655929791062081578) (lf 15906726061) (lf 15906726061)) (lf 756688302966595608)) (node (node (lf 11611185285) (lf 1134999473396383784) (lf 11611185285) (lf 11611185285)) (node (lf 12322920488879339946054) (lf 14966784056) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 13872496543863466164312) (lf 107213927071788))) (node (node (node (lf 1089541) (lf 6346436649659320827928) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 139646433230926) (lf 130303739125925) (lf 130303739125925)) (node (lf 2056403) (lf 6272631652368769122316) (lf 2056403) (lf 2056403)) (lf 3440927)) (node (node (lf 9597722761) (lf 864785690750451740) (lf 9597722761) (lf 9597722761)) (node (lf 135252279607446) (lf 1004399483456716814) (lf 135252279607446) (lf 135252279607446)) (node (lf 15906676901) (lf 1044931881311469616) (lf 15906676901) (lf 15906676901)) (lf 3162467)) (node (node (lf 7969822190145161576584) (lf 86867861635102) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356228145) (lf 950360687585460262) (lf 35738356228145) (lf 35738356228145)) (node (lf 1941737) (lf 129754184122416) (lf 1941737) (lf 1941737)) (lf 13086867484)) (node (node (lf 57727649128487) (lf 1144008871808434220) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704470204565) (lf 1044951125180874820) (lf 134704470204565) (lf 134704470204565)) (lf 16980599027) (lf 954870336271843392))) (node (node (node (lf 13221601413) (lf 864774696573861912) (lf 13221601413) (lf 13221601413)) (node (lf 3288653839) (lf 950337595827666952) (lf 3288653839) (lf 3288653839)) (node (lf 16980353237) (lf 104463000387596) (lf 16980353237) (lf 16980353237)) (lf 3359023)) (node (node (lf 1450121) (lf 5100863516) (lf 1450121) (lf 1450121)) (node (lf 12953526441) (lf 1004399483859370004) (lf 12953526441) (lf 12953526441)) (node (lf 66527500755017) (lf 1098981673909780540) (lf 66527500755017) (lf 66527500755017)) (lf 3285391)) (node (node (lf 10478164998020038557708) (lf 9372062969021915398174) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1614019) (lf 14966669354) (lf 1614019) (lf 1614019)) (node (lf 13724936103172250681444) (lf 129755123646526) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212987547678)) (node (node (lf 92919941079177) (lf 105558217130048) (lf 92919941079177) (lf 92919941079177)) (node (lf 974871) (lf 1099009165123027054) (lf 974871) (lf 974871)) (lf 1139548161054703836) (lf 139646433067043))) (node (node (node (lf 79791760605869319544422404) (lf 1134990677303214104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686313) (lf 1044951121154342920) (lf 11879686313) (lf 11879686313)) (node (lf 942181) (lf 747687708834709540) (lf 942181) (lf 942181)) (lf 3440961)) (node (node (lf 10182981044251920580612) (lf 116554675683356) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738221912093) (lf 116010826072120) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449976939) (lf 8707628904894762926116) (lf 7449976939) (lf 7449976939)) (lf 3375485)) (node (node (lf 352291) (lf 9298023796645367906344) (lf 352291) (lf 352291)) (node (lf 4899528711) (lf 129756532932658) (lf 4899528711) (lf 4899528711)) (lf 2023543) (lf 92364077334563)) (node (node (lf 1400875) (lf 1135012667535769664) (lf 1400875) (lf 1400875)) (node (lf 9076798002143725928598) (lf 6125057697579801018376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3162371) (lf 136347495694403)))) (node (node (node (node (lf 155659) (lf 83569326391320) (lf 155659) (lf 155659)) (node (lf 33538393350157) (lf 1135023662652096588) (lf 33538393350157) (lf 33538393350157)) (node (lf 1007691) (lf 747685508469276684) (lf 1007691) (lf 1007691)) (lf 3293461)) (node (node (lf 9887797121270128132100) (lf 1134993975837704220) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134153036562596) (lf 1004406080392364044) (lf 134153036562596) (lf 134153036562596)) (node (lf 7852630117) (lf 828755800662409258) (lf 7852630117) (lf 7852630117)) (lf 3473749)) (node (node (lf 13745439023113) (lf 774706003769131038) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341855) (lf 1044951123033391140) (lf 8523341855) (lf 8523341855)) (node (lf 1135037413930598572) (lf 103365502009386) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 107212585041944)) (node (node (lf 10847144904496058220550) (lf 864785691287486508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100949364644899552838074382) (lf 1044951124644003900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13872496542763149099064) (lf 1135014320024813612))) (node (node (node (lf 4630585349) (lf 756688306724732952) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 1117009263874277460) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956932425629850) (lf 90169349013516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178789)) (node (node (lf 1171593) (lf 94564442800156) (lf 1171593) (lf 1171593)) (node (lf 66524816023577) (lf 1004403881503293454) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 11812470832) (lf 1892455) (lf 1892455)) (lf 3309923)) (node (node (lf 2080595979) (lf 1144001175227039774) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047702584) (lf 1044951123167608870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 130857723297968) (lf 12751192114) (lf 130857723297968) (lf 130857723297968)) (lf 136350381572124)) (node (node (lf 31339370061861) (lf 1135001672419491884) (lf 31339370061861) (lf 31339370061861)) (node (lf 9002984002601856041108) (lf 1098994320709419076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089211) (lf 1135014321366990912))) (node (node (node (lf 1105927) (lf 9298023787849274884120) (lf 1105927) (lf 1105927)) (node (lf 7449485327) (lf 950349690455752712) (lf 7449485327) (lf 7449485327)) (node (lf 778319) (lf 134149814779916) (lf 778319) (lf 778319)) (lf 3227955)) (node (node (lf 1543675923) (lf 136347495497756) (lf 1543675923) (lf 1543675923)) (node (lf 16711622825) (lf 950367283447365652) (lf 16711622825) (lf 16711622825)) (node (lf 13282196222757368004648) (lf 13154648132) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3277173)) (node (node (lf 10551960982613777399822) (lf 774711499985092648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 1004406082808283184) (lf 46734412161093) (lf 46734412161093)) (lf 13724936103172250566740) (lf 954870333990141982)) (node (node (lf 128105521160359) (lf 1116998268757803072) (lf 128105521160359) (lf 128105521160359)) (node (lf 1777863) (lf 720652915320127496) (lf 1777863) (lf 1777863)) (lf 9335178535360133824700) (lf 116561319460942))) (node (node (node (lf 11342520455) (lf 9371900836136794882072) (lf 11342520455) (lf 11342520455)) (node (lf 1450153) (lf 1071972718918615048) (lf 1450153) (lf 1450153)) (node (lf 876611) (lf 846766900637040676) (lf 876611) (lf 876611)) (lf 3178821)) (node (node (lf 10268876933) (lf 136347495694364) (lf 10268876933) (lf 10268876933)) (node (lf 1423172670715166748) (lf 127558315409512) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 7449960523) (lf 8707655926492527198244) (lf 7449960523) (lf 7449960523)) (lf 3506557)) (node (node (lf 1400995) (lf 1134999473396187176) (lf 1400995) (lf 1400995)) (node (lf 12101460469257547055112) (lf 1826866) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 8523800679) (lf 954855485616971816)) (node (node (lf 15771984011) (lf 9298113881832055013440) (lf 15771984011) (lf 15771984011)) (node (lf 8120901717) (lf 6494001586253917896712) (lf 8120901717) (lf 8120901717)) (lf 3260675) (lf 139648916504672)))) (node (node (node (node (lf 1597573) (lf 6198817661073102192664) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 139646433230924) (lf 59927477723173) (lf 59927477723173)) (node (lf 1827037) (lf 828750301762093068) (lf 1827037) (lf 1827037)) (lf 3424537)) (node (node (lf 11610988677) (lf 92363808899100) (lf 11610988677) (lf 11610988677)) (node (lf 1098981675520786580) (lf 1098994316951322636) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 7852564517) (lf 1062942981286101034) (lf 7852564517) (lf 7852564517)) (lf 3318163)) (node (node (lf 10330573028832560988180) (lf 864777994706092062) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114341567) (lf 1071972720797663268) (lf 17114341567) (lf 17114341567)) (node (lf 8523735119) (lf 8560118009296671146032) (lf 8523735119) (lf 8523735119)) (lf 107212987154460)) (node (node (lf 1035920284480454790) (lf 864785692898099244) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1990867) (lf 1071972722408276028) (lf 1990867) (lf 1990867)) (lf 1121531562716496056) (lf 107215269199936))) (node (node (node (lf 2483200005) (lf 774702704026288152) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 9372062998708729348180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8389402717) (lf 93467883945996) (lf 8389402717) (lf 8389402717)) (lf 3309861)) (node (node (lf 10805682313) (lf 105557948629020) (lf 10805682313) (lf 10805682313)) (node (lf 1515689) (lf 1071972719321268238) (lf 1515689) (lf 1515689)) (node (lf 16040927463) (lf 1310770) (lf 16040927463) (lf 16040927463)) (lf 3309929)) (node (node (lf 1269907) (lf 954849988864278558) (lf 1269907) (lf 1269907)) (node (lf 106115691323553) (lf 1071979318001647654) (lf 106115691323553) (lf 106115691323553)) (node (lf 8255332403) (lf 127555697705016) (lf 8255332403) (lf 8255332403)) (lf 756691601501478942)) (node (node (lf 57728185999397) (lf 9298113870836938735660) (lf 57728185999397) (lf 57728185999397)) (node (lf 729111) (lf 1071984268823871592) (lf 729111) (lf 729111)) (lf 68727732084797) (lf 116561319460936))) (node (node (node (lf 11208302727) (lf 83569326751768) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567661928462) (lf 1004399483054063624) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1826975) (lf 10738581518) (lf 1826975) (lf 1826975)) (lf 3178809)) (node (node (lf 10403094675) (lf 6443073564) (lf 10403094675) (lf 10403094675)) (node (lf 12819341483) (lf 1071972719723921428) (lf 12819341483) (lf 12819341483)) (node (lf 13282196222757233557544) (lf 15570567272) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375481)) (node (node (lf 8191210140627843104910) (lf 9150359772062875484200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115941660810297348) (lf 14161412144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104933028053) (lf 107212987695134)) (node (node (lf 128104984289445) (lf 954868679756578880) (lf 128104984289445) (lf 128104984289445)) (node (lf 2023635) (lf 765699906710355976) (lf 2023635) (lf 2023635)) (lf 14093884496544902398014) (lf 139651063988302))) (node (node (node (lf 11342651529) (lf 9298275989428408090648) (lf 11342651529) (lf 11342651529)) (node (lf 1378164161560985618) (lf 14966390792) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1876163) (lf 11007164452) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 1237015) (lf 1144050653250650140) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 950350791846445092) (lf 12953559213) (lf 12953559213)) (node (lf 16846250155) (lf 127554355527716) (lf 16846250155) (lf 16846250155)) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 92365419823144) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 950367285863284792) (lf 42336231399437) (lf 42336231399437)) (lf 2040055) (lf 1144006672784883747)) (node (node (lf 33538393350187) (lf 9298276011418640646208) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510288921) (lf 8560081958509419560968) (lf 6510288921) (lf 6510288921)) (lf 3350935) (lf 1135043453861691459)))) (node (node (node (node (lf 1204363) (lf 711652310450946072) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1117009263874179150) (lf 97318390292621) (lf 97318390292621)) (node (lf 1810587) (lf 1062937482385784844) (lf 1810587) (lf 1810587)) (lf 3473693)) (node (node (lf 2080497671) (lf 92365419511836) (lf 2080497671) (lf 2080497671)) (node (lf 16577454247) (lf 950349690858405902) (lf 16577454247) (lf 16577454247)) (node (lf 15638241477) (lf 828759099197292592) (lf 15638241477) (lf 15638241477)) (lf 3473761)) (node (node (lf 119307817394325) (lf 864777996316704798) (lf 119307817394325) (lf 119307817394325)) (node (lf 17114325151) (lf 14966620196) (lf 17114325151) (lf 17114325151)) (node (lf 16040960233) (lf 103365904662576) (lf 16040960233) (lf 16040960233)) (lf 107215269134364)) (node (node (lf 22542605918217) (lf 94564443029548) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632900) (lf 14966816828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615723) (lf 107215269232704))) (node (node (node (lf 11074084997) (lf 9297933715856727310360) (lf 11074084997) (lf 11074084997)) (node (lf 4228259883) (lf 1144052852273938528) (lf 4228259883) (lf 4228259883)) (node (lf 6241820701) (lf 9395650572) (lf 6241820701) (lf 6241820701)) (lf 3162411)) (node (node (lf 1319053) (lf 105559559241756) (lf 1319053) (lf 1319053)) (node (lf 16711688377) (lf 14966439950) (lf 16711688377) (lf 16711688377)) (node (lf 16577781927) (lf 12349341752) (lf 16577781927) (lf 16577781927)) (lf 3244397)) (node (node (lf 10478020865789331144716) (lf 1116979577060327454) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 869299194036617376) (lf 1004399485335765034) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 68727329415253) (lf 127555966140476) (lf 68727329415253) (lf 68727329415253)) (lf 774708756708950046)) (node (node (lf 57727649128457) (lf 1144008871808598060) (lf 57727649128457) (lf 57727649128457)) (node (lf 778311) (lf 1099008065611399276) (lf 778311) (lf 778311)) (lf 14020088513050675216444) (lf 139651063988296))) (node (node (node (lf 1122313) (lf 1143997876692156440) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 950362884595482632) (lf 35737416605737) (lf 35737416605737)) (node (lf 193520556818524) (lf 792721505279934484) (lf 193520556818524) (lf 193520556818524)) (lf 3277117)) (node (node (lf 46731190542357) (lf 6443089948) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451705696426) (lf 122606687879206) (lf 137451705696426) (lf 137451705696426)) (node (lf 136904835899561) (lf 6494001601647080685604) (lf 136904835899561) (lf 136904835899561)) (lf 3506553)) (node (node (lf 12953329817) (lf 864783492532666408) (lf 12953329817) (lf 12953329817)) (node (lf 125357547602052) (lf 116011093688370) (lf 125357547602052) (lf 125357547602052)) (lf 16980549861) (lf 1144003926154002462)) (node (node (lf 6789194545579406164104) (lf 1144019866924712000) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1826967) (lf 1044923083607834632) (lf 1826967) (lf 1826967)) (lf 1148555360443678942) (lf 1117009263874179107))) (node (node (node (lf 2885804043) (lf 774706000279355420) (lf 2885804043) (lf 2885804043)) (node (lf 12416491669) (lf 122606285062156) (lf 12416491669) (lf 12416491669)) (node (lf 1892547) (lf 828753601639153702) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 10268893331) (lf 756691603917439006) (lf 10268893331) (lf 10268893331)) (node (lf 16980091053) (lf 1004399484933111844) (lf 16980091053) (lf 16980091053)) (node (lf 68726792233005) (lf 8560081975002093977638) (lf 68726792233005) (lf 68726792233005)) (lf 13086867491)) (node (node (lf 95119098552453) (lf 9150539916047970631720) (lf 95119098552453) (lf 95119098552453)) (node (lf 12249124504285601153036) (lf 1071972722139840568) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2089207) (lf 864785690951942188)) (node (node (lf 24741897609229) (lf 116554675683400) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885013) (lf 101164197019656) (lf 16711885013) (lf 16711885013)) (lf 3293449) (lf 1144052856904466556))))) (node (node (node (node (node (lf 155653) (lf 83567984214040) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 139646433083468) (lf 33538393350181) (lf 33538393350181)) (node (lf 761883) (lf 6493893502061884063756) (lf 761883) (lf 761883)) (lf 3178773)) (node (node (lf 1155085) (lf 954849988058529820) (lf 1155085) (lf 1155085)) (node (lf 16443220117) (lf 950356287794053132) (lf 16443220117) (lf 16443220117)) (node (lf 7852597349) (lf 11141382182) (lf 7852597349) (lf 7852597349)) (lf 3375445)) (node (node (lf 1302679) (lf 9371702681051725103134) (lf 1302679) (lf 1302679)) (node (lf 4362592287) (lf 1004406082002976804) (lf 4362592287) (lf 4362592287)) (node (lf 16980484325) (lf 96768432144426) (lf 16980484325) (lf 16980484325)) (lf 756688304778575896)) (node (node (lf 15369347237) (lf 1144006672785342504) (lf 15369347237) (lf 15369347237)) (node (lf 12322848423038629232654) (lf 950363987596787772) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 13872496543863466164280) (lf 107213927219244))) (node (node (node (lf 872488965) (lf 7084306412609045069848) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1135043453861691470) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728667) (lf 6493992581253686394892) (lf 1728667) (lf 1728667)) (lf 3473695)) (node (node (lf 10805698701) (lf 94563100622876) (lf 10805698701) (lf 10805698701)) (node (lf 1515577) (lf 116008006598670) (lf 1515577) (lf 1515577)) (node (lf 16443547845) (lf 1062946279820984368) (lf 16443547845) (lf 16443547845)) (lf 3195235)) (node (node (lf 7969822190145161560200) (lf 1134993975838048286) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738222010417) (lf 1004403883113906214) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906709681) (lf 134152230699056) (lf 15906709681) (lf 15906709681)) (lf 116561319460892)) (node (node (lf 31338833174537) (lf 954857684640317484) (lf 31338833174537) (lf 31338833174537)) (node (lf 9003002018649834406084) (lf 1062965523690389572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2072827) (lf 105564055797824))) (node (node (node (lf 11074183301) (lf 7822284261949826400280) (lf 11074183301) (lf 11074183301)) (node (lf 7449485351) (lf 1004380791356112904) (lf 7449485351) (lf 7449485351)) (node (lf 16913244372) (lf 107761535320076) (lf 16913244372) (lf 16913244372)) (lf 3211569)) (node (node (lf 1450145) (lf 5235081244) (lf 1450145) (lf 1450145)) (node (lf 12953526425) (lf 116008409251860) (lf 12953526425) (lf 12953526425)) (node (lf 66527500738633) (lf 12617777212) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)) (node (node (lf 1302559) (lf 9372080983420424912926) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 122607358066736) (lf 1630403) (lf 1630403)) (lf 13724936103172250681428) (lf 954849988058570782)) (node (node (lf 128104447402149) (lf 105558351347776) (lf 128104447402149) (lf 128104447402149)) (node (lf 103367511432038938879508502) (lf 15973736558) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1139548161054703804) (lf 139648916504652))) (node (node (node (lf 9740205152083657170950) (lf 954846690329395224) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12953460909) (lf 1044957718224109576) (lf 12953460909) (lf 12953460909)) (node (lf 876647) (lf 765702107344224292) (lf 876647) (lf 876647)) (lf 3506497)) (node (node (lf 10182981046450943836164) (lf 1117009263874179100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311917) (lf 116011094507580) (lf 68723839311917) (lf 68723839311917)) (node (lf 8255283307) (lf 93469494558756) (lf 8255283307) (lf 8255283307)) (lf 3391869)) (node (node (lf 417827) (lf 9371810772940340330536) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 130856849883186) (lf 57729259986953) (lf 57729259986953)) (lf 8523817079) (lf 92364077555752)) (node (node (lf 10994736873683535806474) (lf 1144019866924728384) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (lf 3187075) (lf 136352529055840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278524887064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 1144030862041055308) (lf 59927477755949) (lf 59927477755949)) (node (lf 614427) (lf 765699906978791436) (lf 614427) (lf 614427)) (lf 3326229)) (node (node (lf 9887797121271134789642) (lf 1144001175226662940) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134153036562580) (lf 950367282910494732) (lf 134153036562580) (lf 134153036562580)) (node (lf 7315693637) (lf 846770199171924010) (lf 7315693637) (lf 7315693637)) (lf 3424599)) (node (node (lf 31337759285257) (lf 9150359766565317345310) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 1044957720103157796) (lf 1581247) (lf 1581247)) (node (lf 1957999) (lf 107763548586026) (lf 1957999) (lf 1957999)) (lf 1116999920173121560)) (node (node (lf 11342766215) (lf 864785691555921964) (lf 11342766215) (lf 11342766215)) (node (lf 696403) (lf 1044957721713770556) (lf 696403) (lf 696403)) (lf 1121531563521933496) (lf 105557948629027))) (node (node (node (lf 1409392645) (lf 9297915701458217795608) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 1135023662652194900) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810525) (lf 6494019602851450667020) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 11879587983) (lf 1116987273641295900) (lf 11879587983) (lf 11879587983)) (node (lf 66524279021593) (lf 950362884998135822) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449944167) (lf 101165807632434) (lf 7449944167) (lf 7449944167)) (lf 3342691)) (node (node (lf 10671579283) (lf 954849988058923038) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047702576) (lf 1044957720237375526) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990771) (lf 103366441533496) (lf 1990771) (lf 1990771)) (lf 136352529055772)) (node (node (lf 26940786647049) (lf 1144008871808450604) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002017000365523092) (lf 14161576004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056435) (lf 1144021520621748288))) (node (node (node (lf 1006706695) (lf 9371810764144247308312) (lf 1006706695) (lf 1006706695)) (node (lf 7449436175) (lf 1004392885984198664) (lf 7449436175) (lf 7449436175)) (node (lf 1040479) (lf 828750301896310798) (lf 1040479) (lf 1040479)) (lf 3277107)) (node (node (lf 3422724115) (lf 139646433034268) (lf 3422724115) (lf 3422724115)) (node (lf 16711622809) (lf 1044951121959649300) (lf 16711622809) (lf 16711622809)) (node (lf 13282128667113555558440) (lf 1062977066146562152) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309941)) (node (node (lf 10551960982613777367054) (lf 774711500119310376) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734143692805) (lf 1044957720908464176) (lf 46734143692805) (lf 46734143692805)) (lf 16712114419) (lf 86867861331998)) (node (node (lf 128104447402121) (lf 1135012667535720512) (lf 128104447402121) (lf 128104447402121)) (node (lf 2023641) (lf 76974940848136) (lf 2023641) (lf 2023641)) (lf 1139544861982818492) (lf 13087014990))) (node (node (node (lf 92919001325703) (lf 1116976278525444120) (lf 92919001325703) (lf 92919001325703)) (node (lf 1581233) (lf 1071979315988381704) (lf 1581233) (lf 1581233)) (node (lf 106994141370981130044981282) (lf 855774099891798052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 14295441557) (lf 138546787385372) (lf 14295441557) (lf 14295441557)) (node (lf 1423205656265465900) (lf 129757338665068) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16040960235) (lf 96768029491236) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 1351717) (lf 1144006672785145896) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534344) (lf 950362887816708152) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16712130803) (lf 107213658783784)) (node (node (lf 1053936882281627786) (lf 9371900858127027437632) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5973385241) (lf 6789149491433807593480) (lf 5973385241) (lf 5973385241)) (lf 3285391) (lf 139646433230915)))) (node (node (node (node (lf 1138823) (lf 6346391613663047041048) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 1144050653250650188) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810643) (lf 846764700271607820) (lf 1810643) (lf 1810643)) (lf 3375389)) (node (node (lf 94567463469188) (lf 92364077334556) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819308711) (lf 14161117196) (lf 12819308711) (lf 12819308711)) (node (lf 6778560549) (lf 1098971778305130538) (lf 6778560549) (lf 6778560549)) (lf 3375457)) (node (node (lf 10330573028832560988168) (lf 864777994974527518) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564831) (lf 1071979317867429924) (lf 1564831) (lf 1564831)) (node (lf 17114718443) (lf 8707691961886615994416) (lf 17114718443) (lf 17114718443)) (lf 105557411520540)) (node (node (lf 1384489) (lf 9150449846254446313516) (lf 1384489) (lf 1384489)) (node (lf 1728659) (lf 1071979319478042684) (lf 1728659) (lf 1728659)) (lf 1121530463204868280) (lf 105558217064483))) (node (node (node (lf 4630683653) (lf 7822194189957278826520) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 9372081013107238862932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510321693) (lf 6936768482219049484300) (lf 6510321693) (lf 6510321693)) (lf 3326245)) (node (node (lf 11879424137) (lf 105558217064476) (lf 11879424137) (lf 11879424137)) (node (lf 1515673) (lf 1071979316391034894) (lf 1515673) (lf 1515673)) (node (lf 16577798375) (lf 882806692772347960) (lf 16577798375) (lf 16577798375)) (lf 3342697)) (node (node (lf 1269899) (lf 9150539910550412492830) (lf 1269899) (lf 1269899)) (node (lf 7121298999747529801888) (lf 1098994318696153126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1126035163149394130) (lf 129754720993336) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 756694358199435294)) (node (node (lf 57727112224777) (lf 9371900847131911159852) (lf 57727112224777) (lf 57727112224777)) (node (lf 680007) (lf 1099005866588143720) (lf 680007) (lf 680007)) (lf 68727329366077) (lf 10939531336))) (node (node (node (lf 11208351879) (lf 1143997876692123672) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 116007603945480) (lf 1450033) (lf 1450033)) (node (lf 1585320401457348696) (lf 103363622961166) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277113)) (node (node (lf 945840594210685075) (lf 138546787221532) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12819194011) (lf 1098994317488193556) (lf 12819194011) (lf 12819194011)) (node (lf 16712016103) (lf 15839002732) (lf 16712016103) (lf 16712016103)) (lf 3408249)) (node (node (lf 8191210140077751713934) (lf 9297933724652820332584) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 14966718512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16980582645) (lf 1116979577059827742)) (node (node (lf 101716168319113) (lf 105559559340096) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728663) (lf 792721504474628104) (lf 1728663) (lf 1728663)) (lf 14093884496544365527102) (lf 116554675683363))) (node (node (node (lf 756688309476966532) (lf 9372062965723380514840) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1378164161560985618) (lf 1004380791624548364) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1876131) (lf 765703206855852070) (lf 1876131) (lf 1876131)) (lf 3408201)) (node (node (lf 2080579607) (lf 1144052852273938460) (lf 2080579607) (lf 2080579607)) (node (lf 16980123837) (lf 1004393987374891044) (lf 16980123837) (lf 16980123837)) (node (lf 15772246187) (lf 129753378816036) (lf 15772246187) (lf 15772246187)) (lf 3473791)) (node (node (lf 10773348921001831055364) (lf 1134999473396236328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710733) (lf 1044951124375568440) (lf 59928551710733) (lf 59928551710733)) (lf 17114783987) (lf 1144006672785104936)) (node (node (lf 26941055131661) (lf 9372062987713613070400) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120901705) (lf 96766150443016) (lf 8120901705) (lf 8120901705)) (lf 3178761) (lf 1144050657881211000)))) (node (node (node (node (lf 1597579) (lf 9150296712871999160344) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 1135023662652096590) (lf 130304007577771) (lf 130304007577771)) (node (lf 2056415) (lf 1071944681640542220) (lf 2056415) (lf 2056415)) (lf 3490077)) (node (node (lf 5301854223) (lf 1116985074618007580) (lf 5301854223) (lf 5301854223)) (node (lf 104465954029718) (lf 950350790370050062) (lf 104465954029718) (lf 104465954029718)) (node (lf 15638241445) (lf 846773497706807344) (lf 15638241445) (lf 15638241445)) (lf 3490145)) (node (node (lf 6789122479188201341064) (lf 9150449838557864919070) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 1004396186532397094) (lf 1581121) (lf 1581121)) (node (lf 1958125) (lf 104465416306736) (lf 1958125) (lf 1958125)) (lf 13086818332)) (node (node (lf 57727112241189) (lf 1135001672419442732) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762089264516544363790356) (lf 1044951124778221630) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523833459) (lf 105564055650368))) (node (node (node (lf 13221568645) (lf 9371720692151699734552) (lf 13221568645) (lf 13221568645)) (node (lf 3288686607) (lf 9372081032898448162936) (lf 3288686607) (lf 3288686607)) (node (lf 8389369933) (lf 101164465455116) (lf 8389369933) (lf 8389369933)) (lf 3244331)) (node (node (lf 1450125) (lf 1116998268757737500) (lf 1450125) (lf 1450125)) (node (lf 12416524441) (lf 116009215361044) (lf 12416524441) (lf 12416524441)) (node (lf 15503777959) (lf 882808891795603516) (lf 15503777959) (lf 15503777959)) (lf 3260781)) (node (node (lf 10478164980977407000588) (lf 1134993975838244894) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1004406082405629994) (lf 1597507) (lf 1597507)) (node (lf 68727597867093) (lf 129754989428796) (lf 68727597867093) (lf 68727597867093)) (lf 774706001822973982)) (node (node (lf 57728185999369) (lf 9298276000423524368428) (lf 57728185999369) (lf 57728185999369)) (node (lf 778263) (lf 1099008066416705644) (lf 778263) (lf 778263)) (lf 14020088513050138345532) (lf 13086867532))) (node (node (node (lf 40134926082057) (lf 954846689524039704) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381414440) (lf 1004406080123928584) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 193520556818520) (lf 828750302298963988) (lf 193520556818520) (lf 193520556818520)) (lf 3350935)) (node (node (lf 46731190509573) (lf 136347495546908) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451705696410) (lf 122606956314666) (lf 137451705696410) (lf 137451705696410)) (node (lf 16712016041) (lf 8560036937906308562980) (lf 16712016041) (lf 16712016041)) (lf 3539321)) (node (node (lf 105563922088088) (lf 864783492666884136) (lf 105563922088088) (lf 105563922088088)) (node (lf 1026937276495052932) (lf 116011630624818) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980549845) (lf 1144021518340046878)) (node (node (lf 8560081976655523119240) (lf 954868679756595264) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 2023623) (lf 1062937482117349384) (lf 2023623) (lf 2023623)) (lf 1148555360443547838) (lf 1117009263874179139))) (node (node (node (lf 9597722763) (lf 864777994168942620) (lf 9597722763) (lf 9597722763)) (node (lf 16443187365) (lf 950349690724188172) (lf 16443187365) (lf 16443187365)) (node (lf 1925315) (lf 846768000148668454) (lf 1925315) (lf 1925315)) (lf 3457357)) (node (node (lf 10671562903) (lf 756691604051656734) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 116009482993700) (lf 12953559213) (lf 12953559213)) (node (lf 13429788191944845590572) (lf 8560118003799113007142) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 89620398440472)) (node (node (lf 125905692598437) (lf 9298113868637915480104) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939107644646129676) (lf 1071979319209607224) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2023655) (lf 878307491996762156)) (node (node (lf 59926403964965) (lf 136347495694408) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564368537) (lf 103363220307976) (lf 14564368537) (lf 14564368537)) (lf 3326217) (lf 711652306021744664))))) (node (node (node (node (node (lf 90119) (lf 83568118431768) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 116554675683404) (lf 26941055082509) (lf 26941055082509)) (node (lf 1007699) (lf 720657313635139596) (lf 1007699) (lf 1007699)) (lf 3227925)) (node (node (lf 42334217805837) (lf 86867861291036) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443023509) (lf 1004399483322499084) (lf 16443023509) (lf 16443023509)) (node (lf 7047258181) (lf 792727003643379754) (lf 7047258181) (lf 7047258181)) (lf 3391829)) (node (node (lf 1237127) (lf 7084324430306089467934) (lf 1237127) (lf 1237127)) (node (lf 8523358271) (lf 950363985986175012) (lf 8523358271) (lf 8523358271)) (node (lf 15906676909) (lf 101166478721066) (lf 15906676909) (lf 15906676909)) (lf 774708756306296856)) (node (node (lf 8412490009117514285188) (lf 9372062974519473537064) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12322920488879339945998) (lf 950367286131720252) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13872496543863466033208) (lf 1116987273641484332))) (node (node (node (lf 1409359877) (lf 756688305114120216) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 1144050653250650190) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663131) (lf 6936714439023520940044) (lf 1663131) (lf 1663131)) (lf 3490079)) (node (node (lf 1171597) (lf 94563234840604) (lf 1171597) (lf 1171597)) (node (lf 35737953443865) (lf 122605076365326) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547813) (lf 1071953479075741744) (lf 16443547813) (lf 16443547813)) (lf 3228003)) (node (node (lf 2080612379) (lf 954849988058906654) (lf 2080612379) (lf 2080612379)) (node (lf 11806208975238779568176) (lf 950362886608748582) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941681) (lf 12348489778) (lf 1941681) (lf 1941681)) (lf 10939531292)) (node (node (lf 57728185999399) (lf 94564443078700) (lf 57728185999399) (lf 57728185999399)) (node (lf 8117540287063797563540) (lf 1062972120760156228) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816755) (lf 107215269396544))) (node (node (node (lf 13221666949) (lf 864774697781821464) (lf 13221666949) (lf 13221666949)) (node (lf 4228259855) (lf 950340894362599432) (lf 4228259855) (lf 4228259855)) (node (lf 1826911) (lf 127552744914956) (lf 1826911) (lf 1826911)) (lf 3260721)) (node (node (lf 792721504878035080) (lf 116553870278684) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16711688377) (lf 950360686377500692) (lf 16711688377) (lf 16711688377)) (node (lf 66527500509225) (lf 1044939577892864062) (lf 66527500509225) (lf 66527500509225)) (lf 3178869)) (node (node (lf 10551960965571011592206) (lf 7084324435803647606824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1004403883784994864) (lf 1663171) (lf 1663171)) (lf 13724918087124272316500) (lf 954852741804097566)) (node (node (lf 97318121824393) (lf 954868679756546112) (lf 97318121824393) (lf 97318121824393)) (node (lf 1777875) (lf 16376291444) (lf 1777875) (lf 1777875)) (lf 1139548161054572732) (lf 139646433067075))) (node (node (node (lf 9740205152083657170948) (lf 9150539907251877609496) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12953460909) (lf 1062965519663857672) (lf 12953460909) (lf 12953460909)) (node (lf 942183) (lf 792723705108496420) (lf 942183) (lf 942183)) (lf 3522881)) (node (node (lf 10268876947) (lf 1135023662652096540) (lf 10268876947) (lf 10268876947)) (node (lf 68723839311901) (lf 122608164274236) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742795) (lf 6936768495413189017636) (lf 7315742795) (lf 7315742795)) (lf 3416479)) (node (node (lf 1351843) (lf 92364211814440) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 134154579509298) (lf 57729259970569) (lf 57729259970569)) (lf 8121147495) (lf 107213658636328)) (node (node (lf 11611234443) (lf 954868680561950784) (lf 11611234443) (lf 11611234443)) (node (lf 6510288981) (lf 8560027915313891016712) (lf 6510288981) (lf 6510288981)) (lf 3227907) (lf 138551552344160)))) (node (node (node (node (lf 1106053) (lf 1134990677302804504) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 136347495694412) (lf 59926672416781) (lf 59926672416781)) (node (lf 1007643) (lf 792721504743063564) (lf 1007643) (lf 1007643)) (lf 3375385)) (node (node (lf 9887797121271134789636) (lf 774711497837576220) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134152767963284) (lf 1062972117002059788) (lf 134152767963284) (lf 134152767963284)) (node (lf 7315693605) (lf 882798996190953514) (lf 7315693605) (lf 7315693605)) (lf 3359067)) (node (node (lf 10330428896601853558792) (lf 9297933719155262193694) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114341567) (lf 1062965521542905892) (lf 17114341567) (lf 17114341567)) (node (lf 8523735147) (lf 129753781469226) (lf 8523735147) (lf 8523735147)) (lf 1135014318682636312)) (node (node (lf 15503532199) (lf 864785691690139692) (lf 15503532199) (lf 15503532199)) (node (lf 1745107) (lf 1062965523153518652) (lf 1745107) (lf 1745107)) (lf 1121531563521802424) (lf 105564055601216))) (node (node (node (lf 2483134469) (lf 9371702677753190219800) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 1144030862041153620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510321749) (lf 6936741460621285212172) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 1319055) (lf 1135001672419213340) (lf 1319055) (lf 1319055)) (node (lf 1405189058262794264) (lf 1004406080526581774) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 7047274535) (lf 103364830920754) (lf 7047274535) (lf 7047274535)) (lf 3178857)) (node (node (lf 10671579275) (lf 86867861684254) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 1062965521677123622) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8255348851) (lf 104465953177656) (lf 8255348851) (lf 8255348851)) (lf 138546787147804)) (node (node (lf 57727649128485) (lf 954857685445673004) (lf 57727649128485) (lf 57727649128485)) (node (lf 729159) (lf 1062977069569114216) (lf 729159) (lf 729159)) (lf 2056427) (lf 13086851144))) (node (node (node (lf 2617319431) (lf 83568118792216) (lf 2617319431) (lf 2617319431)) (node (lf 7449403407) (lf 1004393985495842824) (lf 7449403407) (lf 7449403407)) (node (lf 778271) (lf 1044923084010487822) (lf 778271) (lf 778271)) (lf 3309875)) (node (node (lf 3422740499) (lf 5235114012) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184537) (lf 1062965520469164052) (lf 136902151184537) (lf 136902151184537)) (node (lf 108807751456828358694338600) (lf 1071984265401319528) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342709)) (node (node (lf 8191075032088930599054) (lf 7822194198753371848744) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042021381) (lf 1062972119417978928) (lf 55531042021381) (lf 55531042021381)) (lf 16980549875) (lf 89620801650718)) (node (node (lf 101716705222821) (lf 1144019866924679232) (lf 101716705222821) (lf 101716705222821)) (node (lf 1777815) (lf 738678308946083848) (lf 1777815) (lf 1777815)) (lf 2089087) (lf 136352529055822))) (node (node (node (lf 10268778629) (lf 1134990677303361560) (lf 10268778629) (lf 10268778629)) (node (lf 168228701880338) (lf 1098994316682887176) (lf 168228701880338) (lf 168228701880338)) (node (lf 1892581) (lf 1044925284241702948) (lf 1892581) (lf 1892581)) (lf 3260741)) (node (node (lf 14295408773) (lf 139646433230876) (lf 14295408773) (lf 14295408773)) (node (lf 1423205656064000028) (lf 1310803) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 15906726059) (lf 8707709969688055742500) (lf 15906726059) (lf 15906726059)) (lf 3383707)) (node (node (lf 10773096719422698307588) (lf 92365419806760) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101532535098123517960) (lf 1004406083345154104) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 17114800375) (lf 1134999473395925027)) (node (node (lf 1417261) (lf 1135012667535917120) (lf 1417261) (lf 1417261)) (node (lf 6510288969) (lf 8560036922513145774088) (lf 6510288969) (lf 6510288969)) (lf 3293443) (lf 139651063988320)))) (node (node (node (node (lf 1204359) (lf 7084261376612771282968) (lf 1204359) (lf 1204359)) (node (lf 59927477723149) (lf 1144052852273938508) (lf 59927477723149) (lf 59927477723149)) (node (lf 1810635) (lf 882793497290637324) (lf 1810635) (lf 1810635)) (lf 3391773)) (node (node (lf 1171471) (lf 92364211552284) (lf 1171471) (lf 1171471)) (node (lf 12416508055) (lf 14966423564) (lf 12416508055) (lf 12416508055)) (node (lf 15906709733) (lf 11409817642) (lf 15906709733) (lf 15906709733)) (lf 3408225)) (node (node (lf 10330573028832560971784) (lf 864777995108745246) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2089151) (lf 1098994318561935396) (lf 2089151) (lf 2089151)) (node (lf 17114718439) (lf 101166881374256) (lf 17114718439) (lf 17114718439)) (lf 105564055535644)) (node (node (lf 26940786663461) (lf 9298023798844391161900) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 1098994320172548156) (lf 1744981) (lf 1744981)) (lf 2056315) (lf 105564055633984))) (node (node (node (lf 4630814725) (lf 774702705234247704) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 1135043453861691488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241820749) (lf 8707655913298387664908) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 1155209) (lf 105558351282204) (lf 1155209) (lf 1155209)) (node (lf 2039993) (lf 1098994317085540366) (lf 2039993) (lf 2039993)) (node (lf 15638257831) (lf 1044936279357980728) (lf 15638257831) (lf 15638257831)) (lf 3178861)) (node (node (lf 33537051025429) (lf 9298113863140357341214) (lf 33537051025429) (lf 33537051025429)) (node (lf 869299194305118384) (lf 14161330214) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007157) (lf 104466221613116) (lf 2007157) (lf 2007157)) (lf 878294296917508126)) (node (node (lf 31339370061833) (lf 1116987273641721900) (lf 31339370061833) (lf 31339370061833)) (node (lf 974931) (lf 15571083368) (lf 974931) (lf 974931)) (lf 14020088513050675347548) (lf 13087014984))) (node (node (node (lf 13356032135) (lf 954846689524023320) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 950360685572194312) (lf 4362477613) (lf 4362477613)) (node (lf 1585320401457348696) (lf 747685509006147604) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178813)) (node (node (lf 1220629) (lf 139646433067036) (lf 1220629) (lf 1220629)) (node (lf 16845889707) (lf 14161182740) (lf 16845889707) (lf 16845889707)) (node (lf 15638257833) (lf 15973220462) (lf 15638257833) (lf 15638257833)) (lf 3424633)) (node (node (lf 10805829785) (lf 9371720700947792756776) (lf 10805829785) (lf 10805829785)) (node (lf 125358554259650) (lf 116010825220146) (lf 125358554259650) (lf 125358554259650)) (lf 16712114405) (lf 1116979577060089886)) (node (node (lf 128105521160357) (lf 1116998268757835840) (lf 128105521160357) (lf 128105521160357)) (node (lf 1827015) (lf 828750301493657608) (lf 1827015) (lf 1827015)) (lf 14093884494345342271550) (lf 116554675683395))) (node (node (node (lf 1006739467) (lf 9372080980121890029592) (lf 1006739467) (lf 1006739467)) (node (lf 12685090981) (lf 950340894631034892) (lf 12685090981) (lf 12685090981)) (node (lf 1925351) (lf 792724804620124198) (lf 1925351) (lf 1925351)) (lf 3424585)) (node (node (lf 2080563219) (lf 6346436652957855711262) (lf 2080563219) (lf 2080563219)) (node (lf 1548461) (lf 1004396186398179364) (lf 1548461) (lf 1548461)) (node (lf 9224444023324234301610) (lf 6494019617145101828134) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506559)) (node (node (lf 10773348923200854310916) (lf 1144006672785195048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551661581) (lf 1044957721445335096) (lf 59928551661581) (lf 59928551661581)) (lf 2023667) (lf 864785690750451747)) (node (node (lf 59926672416811) (lf 9372081002112122585152) (lf 59926672416811) (lf 59926672416811)) (node (lf 5973286937) (lf 6936804508817045258248) (lf 5973286937) (lf 5973286937)) (lf 3211529) (lf 1144052852273938467)))) (node (node (node (node (lf 1597587) (lf 9297870665461944008728) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 136347495694414) (lf 103915460059301) (lf 103915460059301)) (node (lf 1826971) (lf 1098966279404814348) (lf 1826971) (lf 1826971)) (lf 3359007)) (node (node (lf 10671480971) (lf 1134999473395925020) (lf 10671480971) (lf 10671480971)) (node (lf 135252682408102) (lf 1004393985898496014) (lf 135252682408102) (lf 135252682408102)) (node (lf 16443613413) (lf 855780696961564720) (lf 16443613413) (lf 16443613413)) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 9298023791147809767454) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356260921) (lf 1004399485067329574) (lf 35738356260921) (lf 35738356260921)) (node (lf 1958121) (lf 107763951239216) (lf 1958121) (lf 1958121)) (lf 13086851100)) (node (node (lf 31339370061863) (lf 954857684640301100) (lf 31339370061863) (lf 31339370061863)) (node (lf 102762974726248130400632852) (lf 1071979319612260414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523833451) (lf 107215269249088))) (node (node (node (lf 10000375941) (lf 864774696171208728) (lf 10000375941) (lf 10000375941)) (node (lf 7449485355) (lf 122608163643452) (lf 7449485355) (lf 7449485355)) (node (lf 6241755165) (lf 8707709956493916209164) (lf 6241755165) (lf 6241755165)) (lf 3260715)) (node (node (lf 11879587977) (lf 1135012667535654940) (lf 11879587977) (lf 11879587977)) (node (lf 16711622825) (lf 950349691261059092) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266164902) (lf 1044938478381236284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309933)) (node (node (lf 10478164998020038606868) (lf 1144001175227203614) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 565315) (lf 1071979318270083114) (lf 565315) (lf 565315)) (node (lf 66528306045013) (lf 130854501072956) (lf 66528306045013) (lf 66528306045013)) (lf 107212987498526)) (node (node (lf 89464347790445215167578120) (lf 9372062976718496792620) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 974919) (lf 15839420524) (lf 974919) (lf 974919)) (lf 14020088509751603462204) (lf 13087014988))) (node (node (node (lf 9740061028098481635332) (lf 83569326800920) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751766697) (lf 950363984107126792) (lf 106114751766697) (lf 106114751766697)) (node (lf 843877) (lf 1044923084413141012) (lf 843877) (lf 843877)) (lf 3375425)) (node (node (lf 10182728842672787832836) (lf 138546787237916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 137451571331226) (lf 116010289201200) (lf 137451571331226) (lf 137451571331226)) (node (lf 1117020816129425576) (lf 6494019616045590200356) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3187075)) (node (node (lf 303139) (lf 7822284270745919422504) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 127557509644338) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443547861) (lf 774711505823563816)) (node (node (lf 8560118009301034123400) (lf 105559559356480) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630359) (lf 1098966279136378888) (lf 1630359) (lf 1630359)) (lf 1148555359906676926) (lf 136347495694371))) (node (node (node (lf 11476770955) (lf 86866250678300) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 1004392886252634124) (lf 16443187349) (lf 16443187349)) (node (lf 1990851) (lf 1044926383753330726) (lf 1990851) (lf 1990851)) (lf 3490125)) (node (node (lf 10268893319) (lf 756691605259616286) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472877) (lf 950360687451242532) (lf 139101174472877) (lf 139101174472877)) (node (lf 13429720636300764741676) (lf 103365233573926) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 711652306357305368)) (node (node (lf 11342749829) (lf 9371900844932887904296) (lf 11342749829) (lf 11342749829)) (node (lf 12249124504285601103884) (lf 1098994319904112696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2039929) (lf 94563234840611)) (node (node (lf 33538124898317) (lf 1144052852273938504) (lf 33538124898317) (lf 33538124898317)) (node (lf 16711884953) (lf 104462731952136) (lf 16711884953) (lf 16711884953)) (lf 3178765) (lf 756688302966538264))))))
set_option maxRecDepth 524288 in
private def p22181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23dc08e888f12a238d447b8127020237444a98449128e390434b86e70dca185c21a895505ce04fc06b8949023e0ff44a7853d1bea255c18b8db29293223c4a3895505ce254471a88f71ba2254c2248e5b1c81047608089470ebe252472f811d00de0be4146894b0511397e6e889530892390472d81010ebe0b8415a811d051a0a24037894b8ab6061a4a4c43501ae03b44a78949129538d608084531c69386e04b8e1a9cbb0c5c1504e5b8d3a1a7c33282a5060a0caa4a4c38d1ba2254c2248e410d2e1b9c34383f1073a0d2c4a446d589a21b5272cc06f00d2008272bc5651bb9372e22483f10866372a72ac38d06960e6a729cdfb0da539462ba85790901393e32b82ee9c0b38141974e4d8a6e161a334c6d90d321162333c6690ccd392e37a86838d8a1a0a724c5a10bb9391e2ae84430b8d391606b85370519390e06d81129c830fc421a84589bfb174c6fe84589c7f114c18c8150875303b41d44e3d872610aa712c2f51c49195632a846d0d861aa271dc3ef08ad38e622183a89c6f10d422a4e138cbe1994377869f0c3e1a7470981489c67127407581869c2b115407a86a1029218a633486289ba3254415b8dd11c66208c1f985730b1e0fec4a78e15129138d618a81509c670adc6e88e3187fe36fa717c4290b8d38b621a83f308aa044c715c6991c531b64309456d8ae215b42404dd38dde374a6dccdb90291389e17c85c69c4b16942e34e238cbe1994377869f0c3e1a740a4840508b136d66da86ec9c2f113421a8e169c1b383430f4e218b52169c240401b80360252701c3930b4e14d2313c6271c060cb270fc38f07513876224869508b5386e04280c6874b0e3c1d24e198d3e1a7270bc3f31c0e1162308c13f1b7a18426d6c12701ea36b40a44d559aaa044a70ac449085e0e34447894b01b60d2c1ce84d308a9372626c8dc89c270ecc22c4dd78a9a155c2404dd19bae37444ab4619871a1862708c5150a2e1202707c3ff023d382e2268e0a9c1b1bbc34a4dd3889a374a705c4590d2a1bbc6e9c61f0dda374a6fcc3ff1b8d379e2268de69bab11046ea412f825e027c0a74dd78ab2253c6f988f71bf2251c2aa8955111e0b9c6eb4ddb87da0e346ed4e099a9a381e1958e058d3a380e34f86649bf337e44474e0181ae0a226ffc30d067137f634a8dfb8dde1bb26fcc559129e14dc4a883e708760e346a686970dce1a1c1cf80db061a15cc15d88231bef04041504df585ce36ba6f9c3150ae604146f8c2b7054137b618a84531bd937be34a8d4c9bdb04140a84dd5861237526f5c5d30dda1bbc32f832a9bd30c242278de7886636bc6ee86e507621b9c34b84589bcb35742dd4de38dce1b9233ac36f0d0e1b9c33a46898db21a226ebc3091bad378621d8ddf871a0f9c1cf84d31a99377622685991b5e174c37286e70de1376e1cf81131bb31a1c37386109baf10ec29b81271baa15544aa4dd5889a16646d786e50dce18843788dd382920f0c2e94dd18b5615bc22883170bb90c3e2d5856f08a20c3c2ee4dcf8d0e1b9c3104619873e1a2436c8619027d373625985da9b9716ec22c8d5d9aba1b926e4c56f08a2135424085a90a2a176a6e3c101023d371629b85ba9b871a7c3134dc1860605226dfc5730b1d36f637386169b770f842c74db9865636de30f8db58dde197a6d9c1010af60a826d8c4510ade17726d7c5990b7536b609f8dab8c3e1bbc30a4da98ae60a8c2c88053096e064a6d3c0fd02a136962ac817387f6163a01bc03702e5368e15583f9022912ee25e84bb07c536862d58d9f8af617726cec6490c5536266c4862c8cb71b0c32d4d9b810207b26ccc33f06ee0d52338c6930ce10d4e19f839906a5359e0af849302e11b3e03b80888be7011c6b345958be61b3a2c6c58d079a16526cbc135026600822f1c5e30019365619f849107320d52303c6070da218026c9c6050c931b7c3244d918a920394366c5f10d99363e27184ad0d6f13f42f2c46d0d6e1b7c35145cd8bca19222e2c5c5083217321afc34306bd363619f83550a921b2e33786c30d95179636f865684e7033429881650cd6179432482729b1701540c94d898dc21912360c5f30d8118de36f86369b0f1adc27f46ad88da17cc3564d7d8382059c6c2818708de11c46be4d85801e00440c9847703d9360e32486df0d8d360627781ec8c9b033413745ed8bda1932329c6490dbe194a6bfc343009212a41ad435d86860124254835c8c17038c2f8c5f10c1518ee36f863a9afb064c00a81ec9af71afc301c6930c0519b6368866c9af3059c02484a9030d35de35d862f8da218ba353c48f006605da2f4c5e90d4e11b26bac4f103d935ce377861e98032fec2c08c009ae312e427685189adf15942c48d6d865e1b5c36c86628cf31b1433c4be78346065c5f344f389e607b26b5c2df1ad316bc2d684809acf0d0c1d184a506bd134e34b84d18dce1a1a22fc4d308be13426b2c43b073a04f46b1c6890db218626b0c435027a115c6afc6171abb1b9c34b437986e20de26adc2c901da04821dec3c3077a174a6acc5a50b95355e5f58bf1034e2fca6aac61f0dde183a6a9c2c107fe048a6a8c5d305b7189c34f86f6824b04941e7811c85b30b6c21482d882a304c40a84d4f859204826a6c44907ce10bc22c4d4b88920fcc22e4d498862351e224845587e611526a2c15f02e5) (ReplayFast.packedGroup 6 0x1b9c36c86870c260e7c0878537054a36fa3bcce6f1062041c4cb8599132619a44c584411d0214dc166877902ae241c093899b060615cc6fb4da98ae616423bcc779059a04046d481229d03041c4cb899307d2110422484590d2e1b9c343838d07360d2c4c64e438202048271fc56f059a163c2c9854d1b911a7622484550d3a1a6434f86d90db6184c71f4e37889238da71fc3f9055a01742638e429c6b03f471f499988921162334c9470cd11c1e185875e8cd303bc4ca8999089a15943348831132638dc1fc82ad0d3a1a7c36d8e808cd326544cc8565020e265c226844101de1c1c1f283fd132626444c5853d098e19a42c1470793261c1c4cc4db7856a03b46db4707932a0fc42b28107132e113422080ef1bfa1164181869d0d3e1b6c74182a502020a841e98e350e0e160a71ac5370a7a26440768e349d0715940778e818e0e162273fc44f01ea0522194cdb5065139ee32f832c9cd71b6433b4e5f9c56043a705c5051c150fde1fb81149c87115c08a4e0b8a0212026cfc5890da61bb6377844d0dda174a325c6d10c95266e70583b307621d7a39dc5730582164a1d4c3fd07510c6e229831b1b3d0e761c6839c8cd319a436b4707898e262a372c25901dd187e22786e48aa7113c197865f0cc61bbc36c861f0dae052422bc3c30b11045e6de8660820f1cec0778457020e397c08b8837054e03d4383861f0dde183c2a983f713351c1e093844f02920c244a389ba8aa7390c08989af01ae0fec2a941179cbe115c38383e707e620d422181168e0f03bc39d8457020e397c22789470e0e20f417c8555056e0a9c07a828d01ae38b2383c573086a049c22785a50612116473e86950e0e1bbc17c8555056e187c145828d029201140798187054611bc25181930b96005c22180f08c3310ec30c4e5f88ae37ae1ff85550ae60b042c7482382ce0a2a3bec34b06d1041e22b873b089e03bc3be89930ef210d46f5883101ea0fcc22a8e7d0d320c0c36c861310460a942b982f90aaa389c099813505420a2c146810701d238ce02280f09bd71de422b82f91c6526c61458e6b0519115e4a380ef0e76115c4d889b71bd626ea4a6c3090aca0aa422780f507f2397c4a64deb8612049c2278deb0dde187c0a5809d134d39ce32785ef801a1a4c2f74949862e25224d8ce731362251c4df49b19ce610d439d8457024e113c1848e7d107226c434a86ef0c3e39ec0a54e7d886a049c70ac44f1c2939ee04e89a8936311646a683e513620ea62ae83a89cf30b6409a8d7582d635d273bc497090139d607a81129b83113c6e04e718d3a1a7c3328e709ce71cec22b8dbb01dd37062b183c31b820a826ddc2a9060a36ea738c2a91c7139be4a389989cdb0e3406b839e88af115c4c94e6b808a061a4c7c3031c4d1a0608083e288af265439d83f1086a113c4c58457131e263434a836106e21bbc340809d070939a637786809c4f169417c82dc9b0305ac6c041178b4a1554713410f822e0ecc0874db385f236ca39dc2f90e75399e2078403027d154e1c785529cb70aa472d4da188a60c546d04e658d42199c1984e5b88923904702c69d0d3e19947024dbb84b235426dcc3cf1b751cee4a3873a9aa3112472d4823822a01744c5473b8b4a1cec6a889108e77208c077844d1b7236cc486890b086a1cec40a82a708aa1a7434f86651c730964183832e8e771cec719c3ff058215cc2aa828d051638cc2c845538aa638e2731c3ed1c850ea61c784430751374607e845302ae053c091811f013e37426abccfb037a355a6e8c0e71cb1208e2d280ef104626644dd89110552112472081310d3a1a7c3328dd105b9381612c83309ba30c0c6e8482381de36e47028823060e11344858e410d3a1a7c3328e6185523742411c5a51045397e377865f0da6183c197858903760452702c0ef0552113418183151216390412c8e049cb738147204deb8552197c6e8c259065d36e62d289071aa304c46a84db3826216946a8c31505b9255e06d813e92ab03d44a9c30512a3113c6dc4949856a36ca47bc5650b320c1c08e475f889a354214fc6d50b0d04762268dea81df03bc178829e81df0a7c0778957062611446d040ef9ba2254c4a8811d12aa0fc42b2875f1bf903a607780e90041223e2298105026205523afc30305b21d7c18588f708a6041409882dd02aa0204279411d911e04742d2829f061a0c2c4a4411d9ba2254c4a8844907e210d422c86950dde0a7c2d2830d023a252647b882382620b7208ecdd112a615944a88449053e04744a680f502b6208a14fc29f12ae251e2288948853f37444a9856512a2251c1f8829f1cb538d671a828e853f0be414f4e359af20eaa14fc29f08a238d46d0429f9ba2254c4ab856512a2251c1f8829f1cb725541838dfc853f251c2d283071c6a0b74098829e9c9303ac0104e3586060c5414f4dfd889210cc2cc8dfc929b187c3768149081e174a14fc8f71ba2254c4a88449111e390409386950dde187c0a5809d12990a7614e83e1053d187630e869f0dd535466a88148867315ec19c4db782020ff408f433988a2392208ec11d061a0bc41588338929f106420d82dc92970e3429e839e92930c5c6d046e5829236dc19746179b6a0cb208ec88f128e37444a989510892390434a86ef0c3e04744118ded11ee049c07a83050291047644789511c6a)) (q (ReplayFast.packedGroup 6 0xc441788e9a9da33b442e24ed380fe07b2768c5250b190d1e1a3842a9d9f0b44766c2b104da0c3417883369d97129c2b04ec9813a051a27ac4db0b19020e27a808303d938ce1e783cd061a0a82069ce27051a0a2c0698e329d8f15942c34ec5893e13b627684809d871a7c16c4ec18b560b7275dc1ad1a2d3a06093814886ff0e6c740837e9d730e6c36ac6d50b0539061e286f29c7f3acc0a34d879ae6052a2f4c5e90cb132d617c828c874f03b41d349959abe2662418c6db08ab38644cc42d185a220c44ca80ed08a92656080883088ab1154159883105a20ff44c9c073024126466de8de31c7d2636205837a9317049c09f46778a0a19da483c371082119a60218358823f0f8408f445986c23662168c98b13260b444c880d7131a0d8e21783e706963902168c98b1326264421783e710620d8c4c6834b13321a5c34c84d11cd60e6c16889951d82049402d836f098e1604077807106b232d2168c991131626341a58993085e0f9c4cc869709a20e6c29b86991cd60d8c418866905a21162451c0731d710d8e1b189928ef71a446c3477789ce104222ac45910610d8e41881571146241c75d89951322353434b84d108aa065409386991cd61a546b9898b085e0f9c41881090ef61ddc761898d06960e741b7836901ba03641e08363028e017c2fa80990bc53b0e41882c904d601cc34b84d11316264426081e102fe06041af898d06960e6c2c08d3088b311644514ec1856a20c275fc07302493aee418845500e63aea75ec07302453aee418810107fe0b440904eb98592049275bc4a906bd3ad61f081228d371a0c34d4eb387820e12758c4dd0b1919d61a584370cea0e7214fc29f073d3abe021835a9d333a6437a4ead89ba0b2c2c64dc99b920e7a755c2b3197519f60c7857d097d186e33e861a9d5316942e1431986323a9a2c7c2cb0b1d3a9e2d585dc9d4b1a0c3124e6d8a6e39b2751c3c30b0d3a7e7348dfb1d3d3a862bb85349d3f0e0c2e8c40b0ba13a7620785d29d3704c42d7c88f05ba0b642d78d7c8d47138c24184cd09fe1a8c3584e998d060e1a74bc5990aca1742081c10301a93a560408d749d2715942e94e918a26175a747c34b1d093a362b28dfc9d170d841c2468d89961a343584e899b860532743c30b1cf93a16217853d09a73534269839a9d0710d44cc81270d2a35cc0a34e818cfa1a2a737c3891c961752720c39d09a238ee34b89989b1b15946b0c5990ba520c64188d8d1c76264c6b089071b1a37b271fce670b75358645188311a961a546b981271ac138ee07a8ded120d38b62ae83ac9c470d841c44d899b120972709c3710709380e217853d1bf32664269839e9beb15741d24ddf8bde1a3a6eccd9d04e937566bf828e9b9b126c1ad44579c521a4c1fc84571cc537266ec81108e0f15942cc87069b7f178c3024dad8b42176a6ccc371070536360ae8d85815e223a6b2c5e7011535860a4830b1cdd179e2f386009ab715641d5466987fe19a25f3c3ff1c7d11262248e2c8ddf112471146e7889e36b2370c4491c251b7e2488d8c8db30e346b246d788923582368c42f1bbd1b261738dd4806f125401b46c5888237d2361c4491c811ae62468d988d6b06845f3464d82ca1932355c16b1b091a9e0af86a68d530ff46ad414b889e052a22ec44908b909c60b2827084eb059413a426f82ca09ba0f2c16303c90d4619f835086ab0cfc1aa417182be05c20bbc15f02ed0e162258384873f0e341cf439b871a0e6a22dc44908b5174e22685d2828f113c0a3414d889e05322eac44d0ba9174622685d08bb311342ec438b88960e2a1c4c44b07110e0e2258382870f112c1c3417582be05d20b7c15f02dd179e36885e68bf31b442fc468d8dc21a32352c6e10d9118b6370862c8d471b8435c467d8d8a19f21e2c6d9078918e636c86388d271b6436b45eb8dce17aa33dc6e70cf5104637784108c871bbc321465d8cba1ad2339c65d0ce517ee34985fa8c131b0c30446918dbe1a422f1c6df0bc511b6354846c8d231a8c236468f8d5611b2346c6a508d9104634784108bd71a4420843c58d1a0f12006c5eb0019179e2f3800c831705840c54da7889238ea0a4c44f0291175e22685d68d0f1144343473b87fe1cea6cdc2c11bf136562298da69b1700d46ca4d7d82d6366a6a9c1691b1513ce0b584f286af0d0c1ab4535872614d206ac39501a9061e0b38186832705a40c943ad871e0eb21d3c38f074d0eae1c783aa86b30d0c1ac435b86860d6a0f6c16b03d9176e22885da8bbf11442ef49978202354a0a7c453029d0546229815082a7114c0a945dd88a217722f0c4510bc1223e18a888e867316846d8431386260ce23bcc5751c051a7e10c8d7c8b4f16a42d385171b92375c2c6415588a60552343c5791b990c6e2d0831a8cef140472844b5896a137a334c11f024a0f8402d859109820dba22cc99313161a1c1f784490cd211541fd838f020e265c22084590d321b6433b855901da163c2c683ab07c213041a4812100b60dba343c2c10cd104be229812e8c270c5408282a088ab26443348107132e1104077898b07d21a1c1e683cf07fe20c44c980db00ba112422a86990db2184c0878111054a03d4483831505411a1e34389908cff1bac34f867e8d0f262c4c9877901de017406d844907d20e343348107132e110422a86970d32) (q (ReplayFast.packedGroup 6 0x67458f400981a2099c18e81ef14a2002432d864704b90026068831d03de0bac0688267149e0c740f78009050e2f241768267149e0bdc20f841d0b6a29d45e04009801204e456c4a7584460b7a133c26701a1293e068831d149e0022536caf5048a2c5212ec25d16a929a620e841f05b9294617b8b9a844b0b240ae40d1844a0bdc004808501a22944134896112ba11444b2845311f20c2c2898f0112c6256c2cc843306e23cac2ea4a5181a200241128261149f07bc5aa8b1b1b123d0a51fc2c91d7914ce2988542888f3c1404440d196d6114c5788f5d01a10dce298862b0c9209c2068c2f71e962bc4112800903de111c1ec83db05120a2c15180d71e82293c5828a3f155e00bc7a180770c5618cc324860304e209bc04580890a66034421f813f0be618541b98b88949f0314322cb83064a2d52112c453044a0ad4322422585ee3d2c1128a4587b20f6c1514225883a089417b81e703d205e40c2818302ce0f64229828d0a6a0e8c23d81910042039c322c15d15e10e8e0c980190901089611282f7001207bc20f841d07b20f6c13e828705be08641518f411e8e0e8c3228b4b04962aba322c645168a2b0c55180cd04de00b409c8a4180ee193c30180888c8b0c941258aaa87472e545a8832516f908960bc82f7083e10741ec845107b6114c47c896512ba089413e82df013a144c1518f411e8e2ad2112c17912c2224421a845311f2049c228896505ee107c20e841305be0b7411183030b96258c0c5c5991335057e0c882a2814702a409040558212057201bc4b9032500ce298827080130bdc0f78a69006e00247ac802902de18ac31b8f4d0066114402a84f11e8e14642558b3900fb013c0c54055806e2f12019c255046208bc229803300fa028402a80a515b608e456e4009806e29a412a8f4d08a60024118822f006601f405180a114a2015411c8a4e806711440198d7102be2a8411c8a9e82bf08f458e4033967e08f455a4009806e29a400482251522290422884531ae22a041218a750102057a004c03714d209547ac8f4d03de08dc03f80330c5618b431b86490c8a0e8c0048a6d15a22ad4121824716662e7c12e8325052a2df2004c07f1e8e00245278243148a0294524400989e2114428c84ab1e8e2b4459c8243154e062c004826e95a3114c0af43a388a62e5452e8f471652090c557815f80a2028201bca6917622b42019c15f006e05bc0b88d670066122424783a29763092c0538aba974f12b426643a387462ec2568ca6904aa3d34117824504962a047a08a7494d32d547a5821b152d04a60298020819f14cc06781290ebd0e8e5348ad1177a2e9c1d1849a9ebb0ad40ae4f5b856a048a7accf4d16353d1e22884f11e8d3d5e22884f1096614627aac54f1d413d367a68221152d3d4e093843502793d461408f4e9e9b3d3454b4f4f82420572793c2b70ab23c9a7a6c22b1e97107c20e82de9e9308f45a14f478972146258ec24316393d162da889e9e8700bc0b74f4188a63cfe040805501413cf679e8b77168e06bc580459387fe164a79ecf3d169a06cc57d4f3d835606e4586407587fe01d279dc1f1005235126bbc48f1e7235dc27f4f39805e3512339cd7f06b600f40f045fd8ce617f279bc5130ba9126e24d8f35807a0d7a793c3ff01da3c9c1d5437f87d20dfa799c3ef1e293cc61f7845c9b1f120c6c74e9f87de0d84289845d1d3e1a52797c2f71d8138361d783c1133238340a44f2d8d360e0a795c6f50dee1a0c70c8383075e2662794cc3519ce085468c44db89b61642793c573020216440908f25807a37325f5c221008202525f1c4a1094a17120a1c143035e068c0dd8be28287050c0da819d17d52f967928f271a35050e0a18be49e4f33b41088c389e4b3c94678820718813c96102820b185500e601c80749e3b3c9478e8c2f03fa309a78ec2031e393c9661f8cef03f63422132c26503fe08446714265986207e46144017863a0994767400f801e005c0784f2383023c862ad828a9e3f00ec161c4a3030d097e161825f066d3c7610a8ce09abf357c0a04cdb80da00820a1c1a919b504ee09d840502853c6e1f8899888030e1c20089989b7f10c44cc434182d2059c0ee412b804e39fc0a68409024e04ac094804d078a03941a08dbe9e3302ec61c4f17860639f2778cef10d2d3c5621989989e2705ac16c4f1186c20f1271dc3f902250de61a5842f06f219ec71d41538262054a787c0f51db137e62178df89e1b17ec3594f0b86e20e1a784c5090b9131462898c509e0f049c73f437f886e0d2c1bf4f058c5e1802781c4fb0b793c0628482369df73bec7818f011a0208446164f0383e2081c1028c2e9e0307e40fd8c349df73bec6738c2503fe337a77dcefb1846082c6704eff83e208241028d089dfb07e40fe8d189df707d40f98c269df314241184d5581ea355473f4e538bae394c2c44ef78806266277ac437073d3bce217839e9de319ec1bd4e9b89323a6a777c1f9040a341276dcedb13313bb65e085b517913bae1a5839c89e70b7427982d8802300440f64ee9844a3602773c1e909013b961b38cca9dc70fc436b4ee1886a1b0c6af898a9dbf156c2e24ed585ea3b5276ec30d05e2253a76dc6ed0d293b6606d84489daf14f42c345a784da0cda208c56f0bba169c2f0437386e6104276ac30d066d3a6e24b85c48623) (ReplayFast.packedGroup 6 0xd141c883e281f70244049802081ab03ec06a40ff879a047a02cc0ff00b11ad60b482a280cf040435a812280cb14fc29c82750bda11b2000c0650002019a2c5c1011eb516162c283b10b1528fe0808a3e954f10dc77543a382d20e8a551c2151aed19d61f78e8e85fb0fa433a425f85fa097a550c1ad1e752a7e18b8f2e952307c477e4a8f87ce3a12545c3171d81262e21a898a8d93049c3644a8780fe2faa53fc2b11c651ae601886b88bbf169417c8e468af31664184899a8827189c0a5417f830205fc20945758af215d47108e110bbd0e0e1b08382825f15ec72e40fd82ae03f4091812f1cb129ee1b88e8a94e715542e246b5879a0a8a1d3c34307fa0e9a0e8c1d1030d066e21485c88287050c0cd86b519ba06b45f74a6d8ba629261e18148948b004c00e80948d0305b478e821304c9196616a842a8c8b10c41b88ef11a99171e28483010b89066e0a18bf319d2066c67d45bf885e357c6a645b983a607ea20fc3ff07220d142b9868088270a740c6818f1b2e35a416e43d985ee05e414543c98b72100c2df427f87e2380a0c5c1270315099e31486f91d210896201840f1c29002613f800900aa0b441128aa704ce2d2c57d81f904262cec1918b4e84cf09fc004805505a208945538267160a07cc1068af706462c42133c27f001201541688225154e08140f883c906462cf2112c45304ce104c112826708260f6432c8a6c87b33d2c1ec841d050e14d4133818102ce002402a82d10b8e107c2778645003a12040c78a448c8b00246c045c78176104e004805505a209fc5708ae7082607cc1068add06462bb2133c0091492099c322818708e2002402a82d104fe07b403f85c68c8b0024133805505a209fc02085c79522104a133c00900aa0b4413f8267030e0104022803b14da104e5708ae7041629ea133c41d0826128c253849d0b8e099c32289629493002402a82d104fe2d545a181f3173509fe13f8f4a88a326a428989be866727d428989e084ff29a42298af1066609fc7ae8a4484ff2bc4199800900aa0b447a0869f1e8e2a0405c80bf04fe09ac228852514911146228845312ba23e44b28a59813a144c55a46479382144c4d5441f952e2e6c10b8bc084ff29645458a7f04262a3a02acaf100aa2a7c062827e87b705ac16f432380fe3ba202ac055064602e4578432380aa0c8c1698af116aa2d0c052823d15750c8e54f832287932e445a5820916090b0e02082c286e711c40c341fb893a028e020818680ab015455d864715e20dcc54f831d0646107c20e81fb15460f6c22983c90502028c0ae4647950e2bc21b9caf1150e2a8454f8055157602a418e83db08a60f240ae812105020a143238a7316362a5c5b58bc9004a0dcc0b74aa1953e01545438aa1083e1074551c2df1e822912550caab155e0c945514a8780aa02b455d4a838a6209d20fdca83154207ec57d81f505a62bda0fdc20703f60b4c59d4a83950e29fc10281f115160b4c5414aa795422a1c545820514fd2a865508afb04162c12550c20704222d2a02ac055153f2bc418e8a9188a63d7202acaf1152209fc02a8b5505a63d22548c0c515e119163228b548cb3114c32c437987ea0de2532c49d14c929b61ed845307923d3a532c1d914bb00ec0c34a5994ba08541088b909493292452c8b0080ab2a5c02a832397422d541918b828cb301cc0ae4055817e19645328b83005e0c7453981b1009a015402f85f70c5a3d0c0ba821509122f042928bb680ab114c02a46598cb22e82532cb1b063a0f6c22983c91ea1296652c81b516ed297658282171621294e1cc88e694a3124c0684a4d819a14c46ec465997060c7c5cd46478c8e196457d81b114a519660db81ab1499191e5a38b01035a2962322cb8303722eda296c44702ed09fe3228b9a84bb24641a58912843b0a5414741998a62033413a400985ee0022068c531019a03266ec81768013002453280c90562095452840c994ca002412c825d033203440c2818302ce299412a821d001206540f786471e96079c0f48f4705da196432580c903220e8c296827f04e2153c52e8b64819306540c9847b096e0084064826f16b206e45b0425d9502066652282b504ba2bc2068ca6504aa002406881991522065c5364a918012299459c819984aa0664540c29514d129961348b5494bb1144527c9f70a26278a323cb4b149e29745b7427f883a0f6429a421d843a29a212ec45302b908760048f4b0c8e0a5412e821d16722d540cb8b1a843b3d2c323825d03de08741338b1b04fe2dac5e08ad90d4e3674326464797063d2c12e8646949329240de81b11619292653281b31499191e7a5800914920f6c1ec82a3032a2c6c0d981b10c8d2926004825d033202fc53981b11635191e524864715d5066679e8a9f15222d1c0cc81b115012a7e79e819515f62c040cf81b715ea191c5264a91832a065c0d581ad164a191c52c4a81832a3cf458f864714a529d6029819294bb067c5944a51832a2d545c181b70372067c5398bb70c8e2ce212ec0090446086412e8b3904ce09f45aa8b83032a06dc0dc8a7300a6064c25b8bb6949f06545a58b6f036e06e452e8b8d0c8f014c25b819284cf3bb45cd425d97362d540cf8eed04fa2e0a068c25d04623d5c7a380d084bb114428d8d7101a3034412e8af5035e2cb212ec1a3032e2c32068cafb169a)))) (q (q (ReplayFast.packedGroup 6 0x19d44224771907e3c3c4e3476f916a1b5e45c8675116515464a388c083930a941f880650aa2035c0e48803108220fc09386d7010a0fc478a86991c5239ac34986951ae60a9415987f88ec3091c655455180ca20b4152843307e20acc3b789990d2a1a5c34c8d731bf636f43498e6b1c5225f40938aa10ff21dc429b855f0aa209e42c2858705b2131c2b1856502d61d844b28e110bc11fe60938ae1104a131c2c483c3077e051c3fc836c95c3049c07a8115028e1fe602d80970ff12a8618183171cfa3634426497d91221a74401482d854a10cc1f888b3107e270c09380f51cfa38dc18186950d2e1a646b98dbd0d2638a40a38115012e016c3fc808502820ba416882a5056625643b8853704fa09e42c282d9037606d410d8c668ff3031c293826919f60b423b8c08502820b84174829105b20884168476f90821a744ad461f84d2031c04b8a7b13b9181e70c8da6839310cc570412b87d63b5a08bc32d022e0502032c0650256187c15582b30c0e0c242b28cc91966033c32786490bf618ac3b78cab032a01cc5f08067000207240e08cd318e6131401481748edf0c9466282d3192e228c039828505022f8466c8c7309262a82095c065025609ac655412b81be187c1558325198a0bdc095461f9d5601921a7c53707b104ce77b8e9281ab04cc06a406581be187c15482ab105a36dc4be83eb0ee21dbc30383090aca260c6a6842f0d2a1a5c6b98dfb156a134474985d7081e167c2ce8cb30292033c04c809b0a2203dc32786510bde0194356834f0735187e3fc86070612037c197861f0cbe19941d980f51bf638647498403133225544374b059bf62ad44ffc24b0bad1fe63fc82a9064a331412b82f701dd1fe630380df19760ad412c8983178220b2067c26f019e09c23fbc07101d60492348c6910d8d19fe21f80870281181e06f8607128e28ea1b9c04100fe08841b981ec8c17096444f460787e2037c303894913fe36dc51a8d4d0d2e134434a8d73085e1fdc3fc8cb311ea049c1828149029603dc07c826f0c9e02642f780dd069a0e72303c0df0c0e251c2b388768c0f037c4a388f48257095c41d40df81be2bbc0958b430df2199c37b8dc30de2378c6de85990612113c09382e70d9211040a08b9f029239fc0a585eb065a14f42de802d00ee083c07b837507cb038c303808a82572d0c37b8e19176e1bc4268812b021236dc3058ce918c20f944718cb3087214f46a7839a8c17035c5d888e282572d0c37b8e19176e32cc0b2812b1015133633f832a81bf037c2668db7056a182c5178cbb07d614f4154898511de049c1738619151f035c451460b92921332070c64d019a182a06fc3f11e2a1a8433386951ae613346db82b50202252465980df024e0b9c7708cc501ae03fc150830305a6052c196823d192d037e1f88f150d2e1344219810901be2c1447440df8c9a033432785f101c2037c01a8a8e92ab0ad465d4567860a39f2266cd6712aa0aac1fc80f51ada3c5434c86931c5239d408a8027197632cc066864d0c9e19442f8865d01ca14f45478cd90b0a161c243827d06ce159c63981b5099935b64a388ee92ab25546b3c94710e2359c4084d4f806a353a6b3c3f11e2a1a5c6de8433024e0b9c0a08cc505ee20f4043885a9abf12240bb4d4f819a09bc6c980de99f713ec0438c1a99d30ad46e34cdd84ea118c0bb4beb8c9a0334013860b8c16193a5f1c2b3025d2f261598d5292a7049c1738952978b0acc0c94b2d86962cb422c46278c4e05225e0c3f10612159407a8ac3044a2ef634a8ba10ebd2ede1f88f14973f049c1738b9e976310e45824ba1880a26625cfc441027d2e6e20583611e592e566c3865e97230ecc751467f8cfe25425c6c09d14f52e26182814a970732ac5f081ad18e519fe33183b30cfd2df60938b77860a052256dc25915b5255609382e705562552596cb2d16ed2d161848b4496ef0fac21b839a968b159430f83b316892dbe0bc828896d715ec5b2c3170bc12d860808d4e96b310f41728f0296a3156c2a78480969f3d542404b4d87ea10dc1a5839b0b020da25a5c3eb1d712d1e26085370b052d166b6858696870c246c6467f8d263a8a1bec67f06f90f161b283c4967f0acc1464b3d86162aea568c56515a12cee0f88cf080d70acc0bc826100d52ce60bc8f0095bb0c2c6c646dd8612159436986dd1ae637ec33385d71d260cbc1258adc82570aac07a83f9089e159418485990ba62aec37986f70da6183c6e185871b46044c29e812a957735cc6fd8aba966716847844b2d8d061a2a14fc3eb053d2ca66fd85d6964b14742ed4b1f97c60d5a58ec20519e901ae0358b15831a076a588c16702d608ba586c3cd079e0a8a582c3eb12952bd61e683cf054117361e783cd05461ad457a40a3894e089c05142eb8b9a0baa580c3eb07ea27ea57dc3710a263cac2eb433b84da0cea573c56506162b9a57bcd0b1a0a08146724af5831a0082269c34b09a52bc6158830d066e0a74761828895db131c1b74aeb82ce0a22573c2250ba52b8673a8e2b1a8d2b76207814a95b70c2430f83b31add2b667528384958735cc6fd8ac295a30c244a8840f02392636201898c8c3f1594184832f0c3e197c20786ec95870c2455dce93081e39fa55acd731bf6052c2078e92955f0fe41558588955733ac5488d02868b0acc0bc81da823f) (q (ReplayFast.packedGroup 6 0x14240bc8cc102e231aa307c1c9000a101c261894706ca0aac18281270d861a546b9814901ee0f0c17c8cc505c60c941358c9904de19243158589107a3a7c4194589832a14240bc8ca518ce05c6247817086cb251c2618407000a0fd40e48589060a0d94438826b0aca0acc64d86dd04ae161c1a7883686cb049c1fa80f506ca35544a880d701b60b84517855d167d162609386c30d2a1a643508d731bf61a4c33383051cfa3544195876f02920b8c1e18b910a6e0acc1ec89ff1079102617c8cc4878b019c195436581ea0fd4227856506122b0c1e286d30c1e102420783650b11178617c857b8af6178236dc6e10659196e17c855289870724203865b04d6169417c84c30e52154a261c40704d6130c0e482f90b4a196c1d48005054a3afc06b85530e4a0d8c38f465b8392101c13584c30556196a35eccab064a331232dccab064a331418082571001154e06a82c90fee01cc51f85cd026a0b7c040807f018d13162c381338da604cc36d43659b463a4c1b28e4089873aac203446d8c92393a231c65b0d79101e2a98463080e00140e4846d0e0a0ea417c8979054a25bc1a584c3197a0b8c192810704d23282261cd7f1e420d5a236c553024e1b0c34a8d73039200141fa840708c610d438282a50d2e134434c8e6b128e2094184814901ee0f044cd859d0b3e15941d482f90ffe131426187690eca1d8c2364769969a1da43b5846d88da17b413a8cb2904b25c41d482f912fe0d8c72284d28e0b25542034553839200142038463060a154c44d87051e621a5434b86991bf613447358e93081e100c70683a911322d3444a47058aa60c1444d80670aca0cbc7988b050d291c0e1b08f310daf1a547348d988aa7251c45044638aa6049c1548005098e0fd42314623898e334a2a9c623000a0aa4263855315b623ba2a9c3050552131c1fa82590aa62094197445588aa1992343c5650d0e162420188308d0f15946cf462383920014263857f0b42334c17c86871d36137a231c30504b2154a203c4070dae049c4a380050392188c4158705105e1c0c21a86c30aca0c244cd86950b3e16746fd8ab50bae0be423187ff098a130c23685ed019e32ca3ffc2a50d861a64349800507ea07242c18537051a035c77082e30b8e041a311c407128e001426382a90c462b6c43846239b761b5a203c0050dae049c1e289470ace1ffc4c243c5855603d41fa844f0aca2b0c184875f0da6183c73f84070b12368c1e286228fff001436b82ab01ea049c1fa805d022a183c3dacd7316ed1b5e36b89470f6a1ffc40588110612019c71c47b5928e00143da889b178222823dac94d11de0fd407a805d022a38a434c894d1a92235a36bc2a905561ffa316c2591a2d17de0508519013a314206ac0e701a9019e1f885f6800b07242d286d7000a1ed43db82f9056a18b44b4807311461fdc791806701ce06340c780211b2e35ac0f58b4e8c5b0aa465d400583921b5c0028073128e0ea431686c30d2a0ad465d82a912da0c2455a809d12cd18b646388cd112639c46a645f78cbe1994099cdfb1c3204ca231c24b1aa105d63338e38800b1b5c08482b5024a2f8465d8cb3055200042fa85f70c9218b4138826f08c614c4002817519b20a1c639482d8cc236f473348258cca101422a47f981ba377a3b7cd73156a052c09388108daf1b5c3b787f910a62324155812701b60c146aa47f99a9a1a543fc894710aa0c2c55a809d109d1fe66a686991c5203d41558bc11cc6251c466476f83921dbc2ef89fa8edf15444288567118d1c1e171867e8daf0fc41fc88528ceb03d45be45518bbe072603285510392212c33a89eb13de353434c8e6b056a27344ec83eb06c60d2c06b88a3024a258c02d8aec8ceb154403281c91b6e212a30dc30b02950dae1b0836a8aa31c1c032861b13ce275403289c907d614f42a8844100ca0724423834b07361a146fd894915ba27c230dc76f08660fc438380650202186c45a89d3024e14f478a86950d2e1a6415a8d7309a21a4c4a58dc11386035c2c18ebf098e256a30dc3f100ca1b5c0938f150d32186c34987f88c370fc478a869709a210cc30d867512962a3c4ac461b87e23c5434a8e69138e257c45180730c36035c1688ee3010a187a3fcc3f100ca040415a86d71e2a1a546b98127032a1fe44aa8dc119b2160c0d981b9037a31cc6558be1094e00ec13481868ff3049c032853d138e131c30d82d105ee331466985b50a4633523b7c7070392019442088450cea20fa3b0c7791c211c1e38381c900ca36dc42383f11e2a1a546fd8761154221341858cc88ec301946db88410ede211a383c1c900ca36dc40141c98e0e01940e489ee8bc30c5c5458e790bc1186e174808709f6187433f861b13191876220861c8e0f01940e48761024e03d44a3870713e1187617484fb0cfe18742de47618392154603288ba839307242a88e370d2a37ec0328760839304240e4455180ca154445f4761928e2b9c4fb455187f2154478a41c98ff2072407a8e7d19760ab409383f11e2a1a546b981470d3201942278aef128e2094416826b0ec120b64b2895d0aca3c42412c30b139d1fe603284331006351c2a8c6951bf6019457385508edf0fc478a86951bf639a4550857b0bc21434421869d813a3c2a0e4c2a5086601940e4876f0ee21fe407a869d1db20acc4af47f99082) (ReplayFast.packedGroup 6 0xc624a8c56f16c91b7632f86dd0dc237ec1d88e9c929b1594155811c929734f467881fd1a1519062f78640920f0c243828e7a8193118423480c88d9712dc6a9464b87320d4c36585468c7b18f4317864b19b9228e27481e490ab301c2a48c1090a7088c53242659e3a099410b820118451b3606680e28aa30274182814b1c1a2b62115c22b03f5152606683990a62038c366854886ab038c2a883548dbf0e6429886de90a32ff41b38d38909f10bc218843511a11ffe21f8441142117f61f88e82836706cc3ff43518c6e192403e846704e900062438367000217f41a847a19a42160469246d58f421b5241fc13901c91bb62cc8309024e0b9c313832d07861bb2419ce691bf60e1a418c43905ce1b9a416c015032502260168139011120960d78f388fff319c63481b918dd1fde09c88a48f431e843fb8205040e30fa3fbc7a1186e084479447a1842608541048c348dab1e8436a8c25042e3ca236ac20d0da91e866758c29041633ba0d9c1b3035e06ac65b41b3994606cc64d47978496313a3c8c30114e5112e2258431120d0ed618e800487030ed41c085ea870f0e241c383bf0ba117660a6814b07820f0c206840f0716392c2ec412d804a120c1bb836706a103f61668dd1025a03f23c7c4ef1af9162606d8d54838f1624146412382460cd402981c703251e3621a89988dcf036c37343bd86120ef235ac1010ae60b0435a43bd9bf635cc1de4771829a052c1d98ba086d718941b58683075e0e2222dc43308b51dbe1f38ef288030f9c200476b87e22c023b4c3e9154d05fe0b3817e8af310cc2bc476587da37223b1c0d71bf11c961848dd2877b052c0a6840f07790dbe04e836e8ddb1bb432f47059ae637ec2ea85d7081e292236ec3090cbe19943778dfb1c323bdc1de46d5841e309a088ce2b02211a6e2cc85bc8d170c2c34545438d22150a345c5991e6e19e437b83b31c323c5233ccf370dee0274744466f8b3217521c2c69b070904ce1f88132844b089407a83f10aca2aec5de465b9a620d9c6994639860a39822f4c9a302f225c21a3c391068d17760ff8d048bb7095c19643cd879a1bda2c4cecb051115d659486948aa735742de45518c1219ba200c42f07350f3670c845c873f39a46b9840f081638fa1b7c5db0bba1434181836b0296101420689990d360e1a1b6c4811ad238f21b5c6251ae61a0c34a840086d310d44ca8f52869b1b541cf42fd8132377a0e4c43115f506fe34d8998800b00142a88553037e27541a6800501a601cc4b084c700b607241d489e706d2035c17e436981a60ad400281c90752279c21b834b13e215940398961098e2d2c29b8cb4869b00142a981bf13e215444ea80d303920ea44f3834b0f4e0fd415a812501ae2a9c342868b1bf619e41a6896104d60c2c74985970cb50d361fa84c706d20d844ef41bf8aa615441fa80d303920ea4002834d00b601bc034807306d61e6c3cb89d313b6256c2b28d4d098e1a5434c82f91b2e0ad46fd86930c72389c2c183030a6e2ad42eb828b049e092c0b681be86d7034c0e483a9069a01bc039806900b60fd4002843113321a6473583cd024e0dac1a5836c86d70fd41b7836b098e25721b6c3f513321a6473587a30f42257c263836d1b2e263c70643cd87ea10c44cc86991cd601cc02d83a911720d2c2c4836e869b034c0e483a9000a17a44ed856513a610bc3ca879907ea040415a8125079a035c2ba81271a9a1a5434b8d731bf613441cf839d054214fc29c834d0606052455a899b0bae03e407b80990b3e187e2888dde8bd30fd421889990d2e36f434a8e6901a607241d480050bd20d8c06b82b5024917a615a812501ae15d47a98085010e187c16843cd879a3ad22c4c4c7112115d606b88b506c622e22a8c5530aa2034c0e483a9000a16c44e189c9138e273c3c9878f1a9a159434a85a501aa0be46fd857500de01a472c8d971c4e0b7c18181e700fe2ad42eb82d10496021c0618c0e8aeb353434b84d11b7a1a546fd83f1056a04042b2843f0f221e342c58125079a035c150898b1ea60e7c18180870a7214fc76d85d705da167c28885e88aa725240694551800a22ca1a7c0db073d034e00280d3108e251c41f8005109a159474f884281a70d3c00283f9128e15442ba80d313aa27c44f3843f0696036c1ce8b3d0d09034e1fc80f5069e00140e484351c6e39f434b830309a2154c76c80db01a60e7a2bac00513920d3c2a88005039238dc34b84d11cfa0c0c1fc89c3138e1dc406d8ef501a70a9417c853701a5154e18589ec869f00144a388c1116a0d3c40144c38aea1772203c4a106bd0d3e45d8d490d2a37ec573417198e6065c64240cf823a20b41954005880e09ac067840709860b240b882e3060a0b842c488a301ae07241d48073000a16942a9834f0fde1f643c28565087605e41ec81e10a6e13045a5860f86961efa1a7c1270d861a5434b8d731b7a052c70d8f5282e300142618407019e228c06b81c907ea3b8445180d700e60d3c12a830502e10d3e45180d705920ea40398127060a05c42d282f90aa61f6412b8619069e1e122c4c949019d0d9635e8cba82e3049c19684130cc2025c6de813b010a09ac06340cf928e130c20381c906ca0aac182860f10e209ac2b2817105c60c9441b8c990b123674067417185f206546578c9d019e095c32488370c56))) (q (ReplayFast.packedGroup 6 0x2c46338283050209dc6548c5b006a326a058c0b1004d00d62c080348163080c05e80b1180609342908c1c814707f4639407d80fa009a01ac035091a018c325867108ce1acc264407d84023312031c03506a501260668350804f07f4632855f17a60384051819503a607040e78c9118ea322c24184af00c6323c254804906be0e5c0138c950b0204b41408c8d0b6a152c03e86370d8d04b60138c950b0231640868c89021703343294027809212a41af83970be631646448027021a033436683510c09018e07081fd18ca028c0e98c91038231d4257855f17a6013c24181cf191606540158367021632340968c95050e3164644810d019a018c1a885f4825b0d9c24185810b6a133c35886a50a663222085cbd306ce00ac140828318b232540858352814707f463284f903de35e464780a3192212740fd818709ca3034022828306ee316464a810b1b15028e2af8bd303fa31940f78d79191e13e41b380a3050e3254140827b191a322c2da81bd0b8a25aa051c55f17a607f463281ef1af2323c1b3802b01c213e462c80a309ca3034096810b850609cc64a40a39af2323c24680a3192a09cc1a940e18abe2f4c0fe8c6509f207bc0858c8701c2083464681d7045635e46488c8f050209dc1b381bb18b2322c092810d104d075e0fe8c65190e08346468281032a07f463284f9021603840208c87041a32341418c950916157c5e98c59004e075c6478eb7072e09dc6448c8b019a14c408680e30c0a18341a8859518ea151c0e283ac83af07f46328c87041a32341418c9503ae09ce1398c8883af009c0fe8c65190e08346468283192a122c1a98d8b06ce13ec64881d7191604342a48c888abf13e42af810b016e03822afc1fd18ca07bc27c81d1094e12a464a8c8f016a139460682810abd07f60fe8c9689cb139460a8c0d0402306a2c2cc6518e20804635455f98b232241cc82730d71074601d81d089cb139464981ff1981139610b820319190eb62c08c908737308465581f5192d05fe1cc803502ab03342988d908217042c1078203190d042e64981f5194903866078c1b03ee3032000c8d70216216c070892b024e000450b87c90f861f1c0aa8a0d07d6284c36186950d3235cc3498101056a0e6c77080d705f23704144828d0a6e161c154897102fe27e418189fa8737042c42d80e1125605545068a130d860ad4350866707d60b8417189a3060a39844b885e907b20a2429b876282ab042c42d80010752285a085c0e11256042418e80d281c300046d98a168003235c2d880e10b6215fc18e80011256042c509411585ee05e415982dd0516165c6e2410b942a042c0ab885a8217285c4ed88d705ce0424155897d10b6276c46b8a17073625c4182892b111e37b40548a0502160aac1d6410b93b60c14495888f012e38dc35086670d2e36f434a8e6905ce10d419882570492268c08a83c10716103409f810b05ee0acc5fb41159c6e1a6471483f3022a398c5068df302aa28521e4c12705ce10d436d439b942e276c46b839b1256049c173843507921b8412c832c8793276c1cd830512550e6e46b89db142e0b9c1cd885b1c6e0a9c70243ad9be628521cdc9db142e0e6c50a87c90f8a03f21cdc2e71cb505564ed86c305561a84333839b0836110c50b895301c20b9c495832b020a0c0c057815487370acc4ed86c305561a64714869313f209ac1cd8e3b01ae0eb429b855f0b0a1304339865a875b0acc6ea83ac873727e4159805b13b60aac36186990d260f0c55784c103c235fc32d40e180ca37b4495400180021ed450940018b62254c09382e70882000450986c31dc21a5434b86991ae636f43498141005a0382000c2a912e20a941e183b3142e0b9c4a9885b0202049c2208a130d863b8403986970d321aa46de84d11bc61a4c4fc8a0d028214f41cd80dd1b960f242c18349000213945518c0110a20a0c5f447b5824e1b0c3da869481c3216c08082b51b82349c09580e092a7285c07a82ab12a6235a56dc3090e090bfe17f8f08932b0c244ca4ad98a2639ba0dfc1bf14f50e0e2b283828b47168c75045d188820ba478143839b4e144c34a8e691bf617441c14ac381b60e72069c15d01a52aee1848e7c8aeb15d471b4aa78ade3a9a550c0f5024e0c243af4a9192c6103c5ac434f88760d3a547c2e706612a2e093857885fb160c20084ad090e0bf251fc3ff059a048230fc3e7086a37841b4839d006201dc248861e81fb0ffc07e4615824e0c2417381410c2a35cc6fd8e8107863582508c071024127fe36182a91cc927ee09386c30d2a35cc0a580991d0203e407b83c10d3239ac34b84d11b7a10d43708ee106560cb40a080dd169a095c6b249d9860e07220bac1750df1271e2b285d693870c1c28985651ca510e621c853d1cad26562cc82e50c2e3a4a4c7ce5f13310cd6186829d05b20a2c34f8334931b1554756497d9c0e38da296c215091e14b2033c067065906fe21881be92f325e477f8a911a0125e66738cef03ee33824b7cd410b0234ea282c5051dbd25b60ab8e348ca70abc3298a8292d3079c010496786160892167c573061a0b3c6fb496385d219fa3c8c5090f21257e1f88e8c88ab1154196494d860e1a462cc843307e625344cc8dfd0d2a1a5c2b585691bf6378c2ea85bd0b76143c24586910a8d256e2b98df092ab015c0c943198ade) (q (ReplayFast.packedGroup 6 0x2d6222fc013067611244a8846707de117c6df86951cd22e3222fc36b0f910dbe22f847907de1c0c1b5836e88f32544233c36b0f751126009850d0892117e3a087030e7d112622487af07de004c23e847b06de173c28c436f8f9215bc2d5836e8893004c23e847b08920c3c28c44498a1a1c0c218837108be11243c9445f8e061c721b5c09d0a260c2c1b585d88893049c2a8442981e6256a20ec5b31ccd0fde08082c107fe366c1d6c0c102410eae04e861a874b04044ad431f8d2e36f476c831f068d0d7e173869a86771f94396835f038e1d6409380130f820d7c0e3875908620dc42a887a90573056c18682b906750d7e009870d0fca1cb471b86951ae60d7c1d583a486bf1c3400987e50e5a38dc34a8d7306be05643ac83ab81ea049c764435f8e1a1f0400987e50e5a38dc34a8e6902ba223c04b835f1e150e966f6875886bf14345b585130fe90d1e21a8956867b14f43ec43198c1e1f6217ecd0b1a3607dc69e426587ce134a12fc68104c9048e21485c2823f3b94669401f8c2239d2009c01f0e12004c3cf87cd07e6097c3e981230fa23c5434c8693023e1f2c17e8743063237cc3e743198556159409542fd84be1f4c009879f003e1c2417e87cc823f097c3e9801f0e12004c3cf87cd023e1d0c17ecabb0e45047e009879f00aa097c3e981230fa2007c38487cd07e63c5434a8dfb0b32041408f87cf04ff0c1c749411f87f615cc08f412384be1f4c00f870900261e7c3e687231576048a12fc25f0636007c38487cd07e6004c3cf87d11e2a1a5c6f18dbd04be1c8c09887bd15222a7c3c1425f84be1f3c3e6801f00261e7c3a1827f00cb0574032427f803e1c2407a8723003e1c24009879f05560d0c76c84490f96035c2218e2c84bf1f3400f870906321d0c12f87d106723c5c391425f8e861c8c00f870907e6004c3cf8f150d2e36f41a182e71316035c06d87cb07f6356a00fc01f0f9903c62ac80a2803f007c3e780130f3e015420f401f8e461b0c34a8dfb003e03c43a181c782ae37b2078c7d100261e7c5a189490fa5007e009879f0e461b0c34b84d10d2a35cc37d833d0b4a007c0788743024e040417c83a912920ad43e58dc10fa60c241de872515b63a042ce859f01f203dc30f86c30d321a4c34b84d107e21bec19e80d701ba0a3429b82fc81e3114c0988346803f1c8c36186a10cce1a5c6de841b0f7a007c06b80f1024736cc3a140f185f2004c3cf81270e0e1e0c15a8e2705120c0c0bc8e610ecd007e39186c30d2e134422187cb0f7a1da43d84013803e1f441a18edd14fe37d400f87d101e20bd400940f1803e1f4417a847b058a0c3453f8101053a056c091401f803e11fc23985b101e20a940e387cb0ac209fc178828c838f097c0e3870884bf3b741d341c781e20bc400f87cf08fa00741568767061a0b6412f81ec81e30e9434c869301e21f2c0e3853714fe0d0c1af43a58e46007c3e786c30f99071e00f87cf0f9a0fc42c38565128e1f4a078c723003e16c423f839704fe03c406d870905e20b140e340f1803e03c43e7427f803e1f3c3e683f101ae380a078c27f0f99028e1fe80a2803f0bc400f830d14d2107a00fc2f1074a004e009801f01e22bc21d2c34307f615641afcedd0749062e185818a86ab108c20e83e28337106c0cd4353890a0d9c0314351808a061a19acf1507623582193c82313610c4637a868308b10a062a785a28457169416f40fd869e2b0c04fc4910a8500fe4dc822b007e20ec04f890f115e39f407e89bd061e0c2c4e0422b915e00fc41d809f121e39f418282d0813f00fc41d88af1c6e1a843338105062a223c0988df3137a0c4416882ab013e13cc170897d06620c1c12c89c117c603ba0fec5770541028e07683aa807f08ac01f8db7136500fe0fe8537020200fc16882b913722674115839705021a5c268876f01ae383c75f89bd0146188c07742819a9a26e20fec03f05a208ac0fe427395b637ba115c15b05a200fe01f88ae81fb243c4dc822b138209cc07e815c84e703f4002422b92ce20ea07ec2f10af500fe07e803f137103f64dc88af086a38743c5878901fa243c18288af024e35cc115403f937a1b0c34a8d73007e055c4878127060a08ae0a5809d135500fe36186951bf60c74002890f12da36544e083030c8e271a00dc03f003603c20fec2b105e20cd20ebc30501610706093898b1b560522096c5551da1042e28a84f681c301741fb40b598c606bc63f40b1824e0fb42c440a38932158423c84de80fb2e54193403588761b9a015c04d06ce0184786845e804f07f4639802b199601f401a802703ee32ac0f784a91af206541418281040607440e980bd1796304c60c8c1f180e30442c0810d021500d6015802703ee08040fe84f903de00d42c28cbd193a073c6bc402b83fa01f4015803584ee31ca015c1fd18e6028c01a807d01620a041418cd1196e00ac62f810d19620e6424680b48163028c015807d091a009c10181f7050203846098c07021a0a0c60f8c110732215406680b081c307bc140802b091a07ec14181d31936316c6548c99021a0e6405ac0cd0a9202c627d8354814700d4013820303ee07bc05180b117aa2f2c2dc8bda816307bc5328ca3016a306201ac03506ce009c10180b1017a030c5e540b1806a0d9c013820303ee303c05b8bd4806b01f401381f703fa) (ReplayFast.packedGroup 6 0x109421182dc848300cc5a0855f048215ec5b642418abe15445b880331682082c1908ecf02d613c41c98391030a120425c8241164515460198b4102d613c42af8393072215440c2848109722c8c1218aa9015e2b8a2a8c2d309e205ac1c983911d2a2aa4121828d1646129c2a844b387260e44259849d0901157e15280331682157c2bdc3d307aa152a2afc55f054a00cc5a084f102d60e4c1c8857b09721204253828c8af70a94239c3d508e515de1218aac8ae3090c54c456f959e0ddc565455f854a00cc5a083d307aa0a242a5c2d3054113ce103820b160513862da8bc689970bdc16844939abe05dc2498bb4805f00bc0168abe88d712242428b16806700cc5b4446596fe0e645b941e3895a132a019c1e3084a108c01982e105bd11861c983911d89058e0e18a748193068c58540338066058c064846109e609dc11c8b2688c308e457940c9806607d403c816d005e03240668461158d058e01981f500f2058c2328ac715fe00b406680c888cb058c0fa807908c200b406680c9047a2a6c232823f1625119625c8bc88193032431e81e488c307d403c8ac9157e09e40178ad5092605dc232862a82c700cc0b18ac704ee2b220b1c16d006607d403c802d019a193411d816304ee0a545c24163847e058c5bd428f94ae09dc52d403383ea01e4152846108ca18ac2a58033005a0334326816382c6193c2f6863f11460794270846b047217bc0258b3707260e440b484b9032612040c0828f093e2c3a019c1f500f21184232862b0a960e4c1c88ac9157e059c14180330bda18fc45181e5159e138411c84a31582154625c8480806700cc56a44658c7619240f2846904e1118611f81f500f22b4c5c980cd08c22c4c2a5862b0c7619240f2846904e911860fa807907260e440b382831786066432885ed0cba18fc45181e51772138423084650472128c2408b31096e2ecc265c1b90b02132a2a5c02f035605ba2a4cb27166a0a0c5794533871e0e6441a899f021a0ddc5bc452d871e299c2768a4689e708e459142eb85d61932203c03d080d134e25984d289db0e641bb899e89a70e4c1c8849709d912a60f98c3e88ff11fc2548c2d040230d2254c2170406340223fcc371a0607fc68c447d840e083c587447b830a0a2a23cc2e71bb9000600089da87d30fa472a447785ce049c209400180022852239c3d30545112e16b865887eb0c2436e43bb805e14b21c0c3bb07010e9e016883e86ff0fc4343437b87ce12a21afc44106bd05fe248817e821716a4085434f87da2b0a1a6c20710490996218826486870fb41a740638922018a161c4350ffd08b611682c28627354c23b8d7c85ff0fac1a641a58ae212dc2c94155995632ec0cf8c84828f16b475040658b6a055200ec01d00ca355c0dc81b717dd019600e8bed19f206ec67e401d803a01940d081a317f1019600e8bf10352344a00ec19f034e06945f9401986d200c41ce4013802600640a382ff0626049c00e80650d861a546b9834306321eaa1a1c0130032051c189801d00ca1b0c34a8d73128e0d0c34587ac8687049c18cc09d17110b3e12d89fe858b0b244c940658032051c17f801d058a051403287a6858b00640a382ff062600741a187a70fce25243f786c90a6e028c18c401d803215fc17f82cf058a0bc423e847f003a11ec239830d053a3b741d382d90ac20e8c1ec81ec859f004c00c814705fe0c4c4a382cf0e161c3c345871086f3166430e42cf81ea0b3c26987ef0b320cf61858678859f1f9c3fd82cf0f710c6619e87e686271ca400c83f100261c7c6df86951cd2051c04e847885ff051c00984f306f20c6427985a5028e0064009837b05ea0c4c1bf87bf0fde1e1428482ff0b8a110c29b87d90a262cb43db437f802600640a384f306f610d41f88313024e266434a809d06d617f41cf87c90772112a1bdc7a70f360fc41b88dbf0d2a39a404e8eb30bf90c6627981470032004c18c83798e360c4c394836b0e610c6618c879b04db09b41588ed48633021c0f78a45024e0d0c1bc826d06fe110c3b5853306f61f6418c86d9182e036c0ad870a86f7021c21f83711b7e1a5c6de867b0cfe0fd41bd4533810e1edc3d985bf0c8a0fd61068c3886ff0bd4043843f06e2169471285c90a6e13e41bd867b0d2e0dfc3db83f11b7d0dfe1fa837f1b7e391c3ec43798f4e1e4c1bc85df0f4513ce0a380190026251c27983f10a6615941848549080a103c76d45498032004c0a3894709e614cc2a1c56509c914ce3988001086a049c28cc3710aa113ce3f785650e52049c272c3ab05b60dba26fc6ad0ca209c2269c0f5013a17f2267c513106513261cc8c08895f05646f644a981b637e20a3c147093336146f644798e3a29ec38f4449860e257a1b7c513060e175a0a3c019028e004a19dc5131d2d051e0a3873f0ea61c4c167c4350705051e4a3875c8143049c0a5401986de00643f7831706de0cec00c8aa70fdd0066009851306de006438584490ea61ca400987b7013a03d409381470c4a1a0c711401986de00643d382cf0675006605085cf06de11243a9801308fa007423d80190bed02861b784490ea60c742e7833b002611f400e847b0032057420f80a10a32296222fc027194911266f9833a86df0cec6f9836e876310c41d883bf0dae26621b7c33b002611241b7845f12a2144c3ae44678b32))))) (q (q (q (ReplayFast.packedGroup 6 0x9140458ac100ee071425b8d531531017e44a81791149001e5c78a5b15922e4c5c3820f004a12341bb80510d761afc33685f90c061ae4045808f000e036c02f404d802a00cc5a083d107a6013403181a100ca02041208223097e2994538408180c6065c58c406580ca018c0d08197033e005412a8085071e020455f80c915fe2c4c5258b0f09362c24246837700a21aec3368d8b162e09e411b87f716050206031819f002a02041228b7a810302040328063002a09f420a835308460b842e58bbf02c203445698acb158a2b5425884e3067e123402885310bc9034609c80d1048a2f0a068c1610b6a122c39788d506ee2ea45ae84b109c614c435b408180c6068c0d0819f02c200540198b41051e02045648b6d171e2e4c13e84e309620d4c5ad8b97170e14c42458399067e1a3c33886b88103087c13b8a6516e90196031819f0416083c032847d171e09dc5bc4065841607bc03181a1032e067c0ca803316820e3c032802f157e032457f8a4b09e609e457e8b170936125c2778b0902521b7c2d8850a80cb3c7c1474063809a2cda028c4e306ee13fa026c195002a00cc5a0838f010200b4026806500c61b2c25b805108fa08740d581ad02fe126c06886a705d618cc5598ba90c0601dc1bb808a81a32de45d28279092a2d8c0688bba85d70e3c24d848f0d4e138c31a86c109fe0ddc0608ae882ff05fc535421d832a1b2c589816384962a6a028c16b07260e44028412986ee148c587406380ca0134040812902c6081c23e8b0b03722bfc13c8afd162e11ac06685311506193c32886710b2a018c58484a10439018e0318399098e151a10ec38f1e69058e0268065010200b400a8163035606bc5ba827916be124c5268bb482ef1924541416396262c2c0dc8aff04f208741248b0680cb013404084f300ca12dc0bb813902c505de58181af1715058e0bb8b0b03722bfc14a8afd02c62c1a0bbc1ab035e2dd414a8b5f173a058e19082ea825304a40d781ad14c504a652581bb161501960268195002a29d40948065052a0a22094c12904922c4a094c1ad049229aa032cb07035a297a026c17702c601940198b4102ee09040ca8129009a296c5338a6f043e083c6bc852d14c10136032812900662d040bb8241010206541ea83c7036e06ec026821f04ee35e45bf812116f22dcc1078532809b00b45c78b9717161b2c1a98b5b155a2e1c0b280cd00ee013419f83990bc619ac35c4129850609f452d81b716d901960198b4102ee02040ca801500ca05ac416812914d6354c0bfc24b148504a61c88395007604a2032c241032a06dc0dd80650272082c016827d16ae2dd40b280cd0d960d4c554817f16e5019609c820b005a01945da86cb06a62d9c55b8bab02ca03340bfc077009a1b3c19f85e680cb105421182e10b9604e40bf86cb06a604e41c7806516c62d742da8a5280cb04e40168165019a0e9c1cc849100ca2efa1d3c20b174a2ac42da8077009a1b3c39785e686a70e3c1ae417f871e2ebc2da8b5f02fe0d745d1424182d60e4c1c884ef094612020bbc081032a00540198b41071e12ac25b8177036e06ec5ba8bb304fa09dc5af8bb517160594298820b027209041118d791152090e1cc8ba284832e2c5da8423082a172c5d784e30b6a122c27e872f0bc905de25b8081032a00540198b41084610540bb8a6b14c606e41478a5705c2082c09c827d14aa29bc0b285310482088c53385cb0b6a1cbc6c74241871e35e4454839914c105de0ca8033168211bc01d818707220e540b5805312d1020600a8033168205ac1c8839515a605dc12184b7159a06ec523803b00a600840408240848700cc5a08177002a2b4c0ca8163148e06ec56686cb0483092c54c4177832a05ac1c98391071e00bc55f8207035e06b45668a470d9612dc24d8a99159601dc24a81770c66180c045856f00a313bc73b401595ae014400a40c9832e0322028c05100662d0474a8255010a0bdc28e8236802b014412082e1027216141218195002a2a6c54e81ad097229d4521401580a200cc5a08255010a01dc1a982370512005457983bb165d0d4e0b584d30522118425c8af3035e2caa121c58504160b84028802f0abe00cc5a084f102d60954042839307220d4c36786010c5e3d0c57f824315e50d4e17084f102d609541c9839115522a74121c4b9002a120411b849f052109062c2824100a200cc5a08255010a0bdc0b58b27046e12e4230829084830144017855f00662d04120824316da005459342438af609e400a8b3516422bcc1038a50802b12e46ba801517890906028802f0abe00cc5a08b8102d60e3c12081970342068c5818b0b149609e4269849b162e11f458784ed161109062bb827904862a6c5528ab7040e29340b740518abe00cc5a0824104fa09dc2a88295074e2d6c5cb8ac9164e15dc0b584f109662e2c1c8838f072a020474a818300420664028864f051e19c41a9835d170d0e9e1208033168211b41d38571015e2af21d3c27704fa0e9c2c2c24315710e9e0b584f10966108c20a8e95044605e42e58bc702720e9c5af8b6303463d121d3c13904160e3c06681990c9e19242f88657074e0bbc1cc85b506ba2e92236c20b0482154414a8033168209f459a8ac1164204e42c28e9504462cbc0cc85b508d9161609c820b005a2cd45908a9d148206622a8c24104ee) (q (ReplayFast.packedGroup 6 0x14dc190426d81ea049c73e831f1c6d089615b8dd7028e136c24041c985f20a045a88e0b1ab104564a381c9044a0454136410b9ca207a408541c9928e089408a801702ba001449c8307127215944998939125a07240ac4115850604544338a2b1c6e1a547348159111e2dac04b850d1e16286a141c115044a219c51587db14660c1c6d98282822b089408a886502b21b0c34a8e69051e21ac4478b6b012e1434785885c851f0c1c4af8db310d104564a38db3044a04545168a3502b215944ec8a1c822b0aac09882e7062a23dc08a8a2e844b005c4f4828f128e005c422891913da0c2c11289e6851f251c00b884513ce38dc34a8dfb1b66005c147427786022ce2136c867145624d455d8a32847f0f645a381e083870bdc5b740178572005a0c0c1270c39005e0c0801705ea0c3415d85a68303005c6d98180802f12bc00b880911c60fcc11f86971bc6239c0ac8431061a251c474859903020aec2d382e105e616f427d88a88303005c44288e3128e070c474401784da12bc00b82770301005e4a38181002e24dc7438a34802f05640c08e370d2e0c3c18682f10562005c19b430f9bc636f44b1840f0ba106064328933024e28b40ac830d030228ac18782bb145e166430e89af05e6169a0c0c0f5024e28b44a38a2f0aca16640c0875e86430b04718407180e2076a175c30701010b3e17182ce858f1274253859085430b8c2ed41f784b20f220b2cbe5064607da08ace370d42199c34b8de3086a059451a8a3305ce0aac547825704b226d408a897e82cb38dc34a8dfb060e34ac0b282830aca257c1b78a1c850728c43ee8282851f27ac4f489dd067627b2141c2e70d2109e634b878c84ef21a440c818b128e21aa0c5c4350315056e1f083cf0b1d056613b8a09140e0fc40ac823f0d2a37ec141815b13a609e415c885684f3281c4a38a0d04ee2b9c504427782b209e44e98277050737b4493427985e20b1c6ff815982b2274c0adc277124e251c5068a071b6637cc50584491411056650388d1128e28340ac815b124e3a1c42b427791a2281c4a38a0d1516282c55d885704ee37ac5044277940e251c50681270d861a546b983ab1401090e30386f684830c2c04e8ad88407310469e82031a1508fe4278998847b0fcc4c741ab835633cc5f481bb19d9087e16f821d8026365a0d8c7a11a2d05c60b88d1b0bba30e20b8c1711a16082c61941ab83622fec0d58bf4836306c475d41f795ee07dc59d8d1a83ef3bbc0f98cec83eb25e40fa81f703e6083467141f799d6080466f41f592f23bfc1098aaa83db15742e241e3910e027446d40118022061a0ecc43707d107160998ec6838723944b3880883030c2c517417f8686373c7834177947223cc519837b10e905c60fa81f3188105be23f816f02e207d4254417182de34241058c3082df083410781f7185d05b664b8cab047a314a0b1c171195505860138c9282530f541e982a0821b122c3bd402b861235842b4856b076e16642268441024e1b24376802b0c2a18846f185eb06be139c245820f06ea1dea015c127005503462438dde819316ac261408b8b361ddc2de4081865a197c33280639bf6386419a405f83da020c09a842a80a30b24508404d88822642024cd630ed100ce24481b51a8900c611f8c96805f0574662402b861229246b04015856a0482003c04d000e00bc00a802b02de18ac3248ad70c9a2da2015c00716310056103800700662d0423e81ef002a2c4c3c78162800f00ac003801500662d041e8805100bd00ae00a804d000e00c40248033168203241e883d303de082c0458d7915922e2c2518241170e00b40c384bf00760c4c52d802b155901260188007002a00cc5a083d107a6012403181ef0102022a064c25501de088c295406380662d04026804901de088c02fc007002a095429540498062017c0458179009200fc20a84230b910126159803100be06042bf800707260e3c2d8856100c61384024408b8416083c5c7406397162db42c08b968063001c0198b41043e0a0c13b803100c6012427784a305f2142a024c049175d018e01883c7000e0a0c1e982770b2200cc5a0821f009a00541c783d100c635e44bd80650103128c12081870d5612fa032cacf17760e645d24063806209dc1418007002a017c5d78acf17722d8c5dd8b79019a12140f181770d5d017e0038033168200541e880518cfa0902024cbbb0b022de2018c38f06ba083c27c83c7000e0a0c1e982770b2200cc5a0821f05c2013400a803100920ddc5d48ba316ba2eac5b984e3095a120c0b285310b021e1c346404981de0f1c1e9859102da0e3c4cf89a108ca01245e18bb5175612b4351836714de070c1228548809316041214031878e0f4c2c88acd0ade2b5456385811341001e02680331682148c003821f050609dc5328031041e03bc0e2847280630f1c1ea812106a60e3c5678a67174a2d8c5dd8b79005a0e6408686cd105218140e28049165d001e5cc800703b2148c1a9804d006215bc09c8bad071e22641a58892806329940f7852306a6013400a805f02722b4c5678acb157a123402880310d7e180c04580a900ee2a62003c52306a6013400a80070416018c5238a6114ce04e41bb805e80c7148c1a98063175a0ddc5df40638416148c1a9804d002a017c09c8ad3159e018c565848d00a1018e01286bf0c06) (ReplayFast.packedGroup 6 0xb7409b85970bd6174c2ea84eb0ac615ac2b4861301fa0ad4439417f9a9a1a5c26886951bf60f9c007843b04e6175c2ea875705ea20720bbc34b051504a616c829d15ea04a40f484bb0745056e04582e1001e0b8c4db82e7146e05fc43682b501f60354080828102b624ec09385a50fc21f9421d850904d205dc3108dbd09a20c340c1815f05be106c7548a0f0a6e0fa44fe415f83d2079c24080210afa057a0d2c2d9129e0a7457a812903d212ec0e440fb8ab611ea035c26900d605e407d8f0082ff022c007815b1276043c18382e3136e075c0bf82a7054a14dc1ec898082b7003c04582e71b6628da045c10f02b6003c04583071c120a9421d83e708aa353434b84d10d2a0694112c25904ae24041a1890c811736cc007815b021e353434b8dbd0d2a0f9c21d822504b605041838455011606960d2827281170c1c6f18dfb089a0e343aa8757128216642dd85bd0116358412b85eb0a760d5212dcd4d0d2a37ec007840f024e0c1c79b8930844b056c0878d4d0d2e36f400781c7062a08942078599068e21ca112cd4d0d2a37ec1f3800f08760c1c22a8d371e6e095c17b89a882ef049c18c8a1e82b7003c087815b12760c2401a886d056a03540bb89070a26287a0bbc7e10fca095412c8257130226dc0bc82f707b201ac29b80fb0d923c0451b415b821e003c6f68315111e02b41838d1d1a6e095c17b89b6821f003c4a38a39021e0b9c0ad8a3c821f043c4a3800f1472056e4a3800f1b66250c0938d4d0d2a35cc18c8a26821f251c0078a391a9a1a5c2688a3d07ce10ec08782b502b626fc13482f70686346c12c898682b7251c00781c712860f9c21d813b860a0eda087ca391a9a1a5c6f184d11b7a10ec1cb887502ee036c1a7841d027616f41bb8a14807301cc5b0400f801e37ac06a82cd00aa00e41ff8df3021e15cc35a8101083e0a8c058833708461094190815b05c20e5416f81e903ce375c0c8802103d703ac0c1828882b70b3402a841f016204041ff857305460cdc1908537024e10ec0f58d4d02b61b4434b80d71b7a001c0a041eb864214dc3648deb1306096448385131441043e1668055083e02c41ff81010ae60a8c19b83210aae14dc21284230842105435a8deb01aa043c17082e7072a0b7c49e81e903ce1b441b680d7032228fc0378020821f0154166841f01620ffc080857305460cdc19083f7050a2e6201cc00f1be6251c6f582cd020215cc1518055083e00e409383ff01620cdc0878a3b1a9a1a546b983191451056e1f3810112b60c0c21d8454821f04044ad830305ce056c4c28259021e0bdc1348b4882b70b9c093843b07ce3c541e486971b7a262c0a080d7000d043e080895b0606096c23b810d813a288a058c1010ae60a8c06a86b507fe1374028818d031e01242c88d9700420894142855703d635aa024c3ff058900e621d894505ce04044ad8303127e0f9c78a84550d2e096412b84d1120a0d0c488400f856e37cc18e800f02ba0c743c8898d05f2041c1718cc4803f15543c882f90a0a0c9a007cdf3128e012400f800f1a9a1a546b98039024e2a2c55d831910c500e601c881f10260b9c17540399a9a1a6471480db00720c7c492890300ba043a01cc43b1a9a1a5c268834f067e0dec06d8de31b7a1a546fd83e705ce166434d853b02760ddc01c83031c2e02046fe85d5054e083c2b584e30e66043201cc039054e23ea01cc4291db1003e4a38df30092007c0078309007221bc41582590dd900e641880b1054e260a007c31d02ba0e5c40d88ff01b60a9c62e800f124600e402e8bd6803f007c0ad833504da20bc18281f682b72514410890505ce0a9c76c897d01e60c0c4ad401f8876261449f8a3b10e20a9c09382e701b60fb400f40498092251c6f9815b032a0c1c15d82af151609cc2898862855f353434b8de30d2a37ec1f3843b103e1c0437f82e71c1237f42cc8daf0d3614ec2a082af0ad6175427186548577353434b8de309a236f434a8dfb07ce10ec06d8abb06f60d3c29b83d9072a115409d8e670baa174c2b5856905e60d7c15d42f3867e138c1bb820f0e7204320adc15b07ce10ec6a683350d2e0b9c268845505e60d0e17b835285e70bcc12b883c85e7353434b8de31b7a0b9c21d80db04da04ec73382f31221056e181895b02b614dc1bd8305104101264a38df307760c1c1a1853707b20e541bc89291036242c491808701b601221bcc127006a21bc42c8379106d0d0e1a1881b0d9221ba1a1c3430d0a1a246b986e91e0e1b1449e43bb927e0c1449f8a3b106221c21dbc25708a904de6a686951bf610ec20781370baa174c28785110ad2027a175c25905d50e9e30b836e8093012409d439d854e38e21aac37506a90e5617182e7007d096e4dd825b13090e4e1258ada87230cdc151429381d60c040c1829286ab15ac086435382f20f641a5ce6d05110cde1f184bb12a9027e6a6869709a20f9c368809f07390cd643b8a3b04da25120b4c16902ce076a191cd9702020354151802114ea079c25e835505bd0c7e40f82a712050bd62b585690b3e03f20d2c24b0779066e0d28a7482170bd418085a100262ccc2848505082e066c708810b16c90c3611b80851c0204f217ac54f0ef10bce10785bc8577095c01f405181d6014215ccd8304e10ac663b8ca303522f520cdc19b07b50a3e6f28f148507))) (q (ReplayFast.packedGroup 6 0x57a086c0e702160ea402c8127001e00342b284e51431039e03e800d00b201dc007810b13060e541548269056a18b203ec00f00fa0aa4006856500b2049c067c4e512e501f6085800d00b201f40078309024e159406784cd01ae14dc15a8cb480fb003c184807713060aa415a832b1a5e34b432f82d315b62ad41268d0680b30abc073893d0502042c03e82bd02021d4c3a785a501aa0be4791810d05c6242c0e1805901d617340af813505bd043603e82af01ce24f4085800d060e1d4c3a7806b1216095c0078565074e24ba035c0d500d5039e085807d020200341578307001e0b9c21c893300e61aa203ec2af001a0c1c47f807d127a003c08582b505f20aec1718259055205d415a890b127a14241348d15075224cc1f583070ea21d3474989c70b3a363c6b740e38a1e167426f407d801e0b9c12d400d928e003c00682e71476042c06a82e313761fbc3f580e3024e01f4035898480fb0c14730865f1ae60c64511400d928e042c00680e300fa0af43f787eb021a095c4dd806b060205e4073410d81c60c14093810d082501f64c2800f0552049c1828259021a01f2071c2af058500360858949055e042c007893f14760c140938101056a003412b8259137626140bc80730d5228bc3b5853d0c32035c17b8288801b0abc49f8a3b0882049c3f687e9001e11dc08b832d0c4e026404d86610cc60f0c07b8dbd0d2604fc01685e3001a18142f680e30c9a04ac68882a904d62612161c947127d0afe17d85091ab10aee1548d2c80e305e4180850904c608dc77c807f02f20ad4038818d1c920a22095c12b147501c60bc82b500e20d12157c1c70215013615a84d100f6070c1a1853701ae03b40268a3480e301c466d410b801e0c74085849902ba0abc1da881b102a075c350866705730c1c15042af8932003c18e815d000a251c410410b863a0abc0ae800f02160ae421a81d70d2a1a5c3508dfb1b7a199c0028269060e39844af8e931026207c20782b302f20bec284830c85730abc18e815d001e001440d42af8262042c157831503ae1a546fd800f0aca0c1c1b7895f1c4e218a157c131001e042c2b28307062a217c1b786f90cce3984415807b1c4e14dc43782c308f1042e085800f063a0a7e0a280d284f30ddc69e410b84f236cc0858820844b0964112427984f20b9c43b8da1103d09e64a382f71042361466240e781ce0a22136c43b087e0562129c43b04a6003a12dc2a904b20ca46c6425381b60aac6ed83c3053d0946093854281f70c0407d422593fe003a10fcd51001d00ce014803283ef16b429a41ed89120d320edc0171171075e361800e800f15fc00341c18a2e1454065c013090101de17385990882003c1848d8d0de2378c2de81c1089e049c2b2875f077217ac1ba86ed0dee370c0a58dbd027e00b410780771542032c21c83e48383110430a4015820200520adc51306220dba092c43f010e095c08b402b83121a52007c02b02b6001c0078125145624d40ac8435024e146450d4125838e00ae0038947093200ac436881d10ea2a2c18481c1001e001c2ef81148057075c24c800f000e04540158abb024a0b8417182e704b6250428481ec824b001c24c831d02ba003c08a81db0b62157417c8cc3195e14c415c812483b700ac0eb800709322aec3aa8757001e25344a0402b83ae12640078007022a1f8c3ef893b024e03d41848e810c4218a46de86f9005628dc221855d1d5214245078707136d075e24c8947000e250c2b38a3880d70c0403541c190e639f44a0415b82020ff40768db7056a0eb2092c5310a89001e003801f931a0adc00f40ff859a0ffc2ac80ed01e2049407f815a83130e4c1de40078116001a0bfc4fb010e18742e8840d06f902c64c58dbd0d2e1e3418283b3038101264c581c11b7a0ecc13c40079be6003c15b8055128e001c21a81590092040420f80b112b60c0c190853702fe24dc0938519143905fe1738de7127207dc4bf4049809224dc4348abb146901260248a8b0ace21aa024c2e70e8a1d2449c894d1031001e15b857300aa24cc51687d70faa28bc09382e708821854376802b06121bc437b8dbd1b8604fc73f814901ae21940798049000e0ffc1c8404d85ce01320b9c3f308a9056e7928590826f15cc15f8172821f144c1d889d881fb15cc15b8590811715cc15b8da480b3040415a82f701aa05e4028815f05be365c036818d0b16076c15180ad07ba016203dc2b307b1012e20d8e2e801f056c0878d4d0d2e134434a83e701160b9c17182e1001e10ec18381d7026e0a042d280fd02020ad406a817702ce012c286851300f614241a180fb030624c41de824b049a093c04fc2690026057c16f821f19ee109c0c884f7074501ee007894708a1012e21d8d4d0d2e13441f3817702ce169414083070d2a37ec321800f04e6175c2ea87590eaa1d5c48682250ac615ac2b4859f01f6060c151809f02be062406e80d905be094c1288d9700f60794025864081fb003c087808b05ce056c18381d71a9a1a5c26886951bf605fc28785130a2203f455d886081fb0f9c21d87550eae20741bd80fd0a5e15a42e9425b921a2aec41c417f801e09cc3aa817e826f003c087808b05ce056c18381d71a9a1a546b987f10fe6250409b83191449075e6a6869709a21a546fd83e705c2113421d838d1b660c5409887f10fe6) (q (ReplayFast.packedGroup 6 0x154c5db40ef800e132a075c2a3039a066a073c8f1000e27ca071c8df000e278a06ec91f000e222a069c919000e2212068c913000e21fa067cca90b02328a058c817000a2122050cbd5194606d4633409f8582390a047c2ab000e23d444580f515a10236479851311b9016614b8058802313bc11184a3002101f639380070f49017e277805e80ef2c0c5a482071511017e2d2805e80e319dc6d6404f842a3102012c04f004901862a681c080070234001808e804b0094030406b972e2e1c1cc8ac880cf086427880108067086c76940298052111c019405985320f8a02ac4a304520742028c4a11d5d01364288d3a809734e413c8c4080730014406403593e6001448f402f84ba245200cc0271981003e1858267075500361858034800f001c007831d001a042414f4007800e00642f0803903ae1a84333800f001a001c15583950662095c0078039001a0aac003839512fa075c350866706620064084831d09320574112823b048e03bc5b582b30a2a322c6be8c4c803300e40eb86990d261a546fd800f001a042418e849902ba001c1fc82ab009600bc17189110e7a1ce400c81070aca3b1c1bf85751d260acc65684850a22038a017c03903ae1a84333800f001a126400382ab005d012e01c81d70d42199c007800d0932001c1558395005f25f40178330807300e4003849912160b8c0068109063a05742044039800e126448582e3001a003c155893d11ee0b0a017c25700330c1c48840078032075c34a8d73001a19d44a38007005e003c00c80390602012c0eb86951bf61a6421a804d001a0aac08485df00f6389c08a83031db2036c22b821f078608f40dd806b1209006600c800f063a0034084804d01a500660178019009a1d443a6800d02120c740ae802f0b6207bc00783f90556001c028893f0aca177c2848269022a094c29c853700f623fc12c8e391ade329432f8d8f165101461828307127d01366d9802f928e00bc18e804d03ae1a8433386951ae6003c00682ab021212640ae8cbb056601445e0830700b101460068675128900be006810905ce00ba026c31d001e0034084802f05ce1264026402f863a0bdc24c802e809b0574002893c8073003408480070a6e15741bd811480331684180800d0212001c2e38e470a6e094c08a400d8072013402a810b0592003409381d70d2a35cc1828149078601441d480a1013203e407b80f30d42199c00782a106321a5c268843507e204bc17c877f0f0226944d6872515b6167c2ce851100ce14dc29f8b3f1bbe035c00c406783ae1a64349869709a2003c1f88de10b06100406e80d080ab042c02682c9001a075c34a8d7300720c14093814901e61a8433382a10632015401f8579025e26b202ac10b009a0b2400681d70d2a35cc01c8305024e05241e186990d26003c1f8817904c601cc11f405182160b2400681d70d2e36f40bc826304ee0c040428e011ea5013600681d70d42199c01c8305001e0a8431c80ef009a1424180828102160ad434a8d730142049c0a480f306321a5c6de843501aa16940f580fb00a22b6c0c4850d049a093c134809f02ce0c32028c12f12ed013608582b5001a075c3508667060a003c150863901de1a546b98127029203cc18c812f05ee013403b8974809b00340eb86951ae60c140508099024e052407c80f7001e1a8433386390d2e36f421a89890ee61dd417380b1028234a40168e7304dd00e60268039060e0034007895f00a2042c157800f001a0fc421a81d70d2e134402a86951bf61594350866706de0ae4484405585920be479182810752040406a817904c60d0c0f58ef90e961d1c0af405182160b2400681d70d42199c34b84d1086a003c1f882af057200fc1a181c301da24da026c03902160b2400681d70d42199c34b8de31b7a0abc08089490eba1d6c026891105420c0c14e8af5031a01446cb8e27128a2a44495404d8216252406a800d03ae1a5c007843507e201c4026403980720c1c00780390aca00340eb86a10cce1a546fd82af063a257c02a82e105c601640838067055201ae1b788fc80cf042c15a80fb0a12003c00681d70d2a37ec749840f0202035435086670d321a4c34b8dbd086a0fc4763832f0a6e09540a3828d0516035c0758167027a021408b823280b339844814055801e003401c81d70d2a37ec749840f12be042c15a810101aa1a8433386971b7a10d4157831d0656019c0a082a904aa021448187370e6a0ae417c8281020e142407d81eb02be08ca01cc055001a075c3508667001e0abc0858101056a25243ae875b120a0b3c730822512220c0c17082e7034a251200ec3fd00710036007800d00b2049c2b2801d00fa0b8c035407d803a003402c807d0612049c06781251405033e128800e80fb049c007856500d713944d3401d803a042c006805900fa0ea403982c9001e15940bc826100f6070c0f081690a6e09b406b84c100d60bfc3ec407d80ee049c007856509ca288200ec059024e003c0068565003a0aa4067401d863a01f417180e7020e042c170805500b2003c006800701aa16940028101056a0a0407d8129021a04ac12a813f0a6e0a2c149804b051a0afc0b382df0236046420a815f07221db414d84b5003904fe1f583091d8e1b4c56d824b156904ae15a80fb050204042d280d5168a14dc14582930096059c16f81178026) (ReplayFast.packedGroup 6 0xa266b986950c4a1a0c6df83af1c25079e0f3802080eb01d46d4428584362d92018c03119ad0a0e292873a84f3001c4084277800e232a136c2ef000e0bb2134ca9504162d4a133c00d02e1081e07a8764829710340a541298aca0fc42624027804e04a20f7c1ef040d04d609a81288027004c094413f827e04a202fc1ef00bd098e0f78a5c803707bc00d40fd81fa04a2047c08f025101ee03d812881f703ec094426183de0c4a041c1ef0105097e2e3812884bb07bc53241fb83de07ea12dcf01025104560f7811484a707bc6bc417b82f604a20c1c1830251094617d8128844308840944227844e04a2111c2230251086610c812883d307a4094417982f204a20c3c1ef030d09362818128848f09a4094424183de142a04ac1ef012908de11b812882fb05f4094423f8a0e04a20c2c185025108be1178128847b09840944091812204a2049c0930251079e0f3812884770d0c0944235846a04a20bbc3cb07be0f741c8402782f20acc013416982d2330463582091939004e0098176827f004c09f4071802601c2047c013011d08d600983228393004c0e4423380261d82118c0130ad9032600980c88453004c208422580262f9a10fc0131bad03a600980e88437004c7284215802635a2010c0130041081e163835083fb2454003888083f30ffc2c841f596362a5c1038b5483d7312c2648c44809f013c6788c2b042e33d2027c1eb009e34f20f5c213042231220ebc509025107460e886fc838b0fc418481c483a31ad439541cd82d6059c5888efb0251071e11881f50251070e1838d8c8383003469e41b5842633b20cdc00d02dd05860b0801882df05bc11981288293066c17e8d050402348a08dc23504be04a2030cead12a2046c03041298252001c767412991560524094836b114d04a6094887a835b0b6c2ec41a584820f0419e419b85fa07cc1068d0e8303252c0c08cf5040233920c0c1f90426343a0bfc9d5000e234a02cc007119d015e02b805882ef05ac773417591f2001c43c417391820c2c43e4015961a00520b0c45f03e605820b4c169040a084c652416998ce0834638415f842e348a0a4c9471161050664d81bb17ad04d609a81e7045504fe08081fd01e6035407d80fd011d04f60d38c76825b0fcc1fc88ea814302840968bcf037631ba09dcc570346317a097c1a317a104b605081af035a2f6a088c3f301ea04446a3412b801a331206cc0d90ff104a618a8131001a16ba08ecc47187a1604625411992de34b208ac00d064d041e2418ba681fb00340f540f9801a04b2069c01701a503ce00682d881e3003428240ef801a0a42075c00d0519037e006828a818300345754009801a0022047c16b02bd00fe00682de805700340bb40278512003617c8027001a041a013c027001a251c1788124804f00341708027063a0bdc01f802b01ba0c242ed8049861204a2013c00d05e222fc015891f024e009c0738565001e038a013c0c1004d00ae0e380278092001c18e800d128e0b8440783f3004e0374047830901ea1bbc073832b065a0a9c44f84dd021a239c0158d4c804f0034024800705c2203c1838df3004e0aac1e24049801a0bc442588bf1d0e126448f4027801a0bc4073400d801a251c013812f001a009c4a382f113e100360068599004e0b8417884990092037c4758887117615941848439023a238c154810107fa03b4162889a8093009c17880070932246c0038599009203ba006c0c10019012645d818113a900360068027101637cc44380f50b320cf446d400d85e2001c01388471be6042c09582e10019009e4a382e10866126401380f30092001c07582f7116223cc1f8813a81d7251c0248499004e03cc00382e1086603c417b88b1000e3c9c47483e7027501264a3802705ee0bc416888c1009227d409f8bb6818304040754049928e126401380f305e203c41ff88c105c20e94181804901ae33a4060801481e70bc404040f1804e1264219894705c20bdc178808101e2001c4088119116103c64a382f1004e0502040c88d000e2482013c49905c2009c17b82f101e20b44003887b061237a4040895f0a6e22b41ff80fd09ba1b92078c2e1027a0bc42cc843305c203cc07880f9117903c60c580f081e7009c078818b0b320b84793811503b503c6170813d05e2009c2cc849908660b84078891d01e613ec48a40f185e221f42cc843305c203c4069811587ce0a0c08a40f181e224541a4817e804f126421982e1004e001c17b8149100221ec6a383090d2a0624040414985c204f2013c49908660b8401382f705e20b440ae80b107e63c5434b8de30d3613ec48a829f13ad009e2cc849908660b8417b82f105a205740a488031a8e0fcc34b8115056e15cc6f185370d36009c6dc854a82931264178814905ee0bc41688e370d2e0c3c0c589148293062c40b4141909a230417b82d11c6e04fe34b830f13b504f6183813c80c71b8c03186ea827b095c040410785e2041a097c00711dd037e0ae80df11d504ae04589e68217246c003888681df03bc08540eb859a0c8439d8573050a03ac51f41298cbe0fd46b98dfb080a100c536412593ee001c47a411b8596155c27a4119860a095c0b941178732328208ac433051d04362ac83fb01f9042e17b88aa820f27bc00388ec81f303cc27d88b481bf22ec06f888681ef06e40cf8c7e81e7)))) (q (q (ReplayFast.packedGroup 6 0x279212fcecd10850966766891684a33b344ef42439d9a279a11ececd13dd08ee76689ea842b3b3442042139d9a212a102cecd1099080e76688ba83e33b3445a41df9d9a200a0eececd117d071e76688c0838b3b3438c41b19d9a1c520d6cecd10f90696766891a831f3b3448c418d9d9a247a0bececd13e1050e0a181dd022d046608e81b1023102361218f36809301241ce406582fa0194003818d128e0234479800f834a103c007418d80ca001c24c888883070fbc1288b9b08b90196766806509322472032cecd128e0ccc4fa817d117a049c007c09d034a0eac007840b0c4a0efc032417d9d9a237400389e082f705ec0628f1882f732ac05e8c2082b7169416440059d9a00120a3c183046d03460bd8ecd02b622cc24c80d1086a05f413b8947139e3c6c34a8d73024e0eac0a3417d9d9a251c4e7815b116612640688ecd0316007c4e6417989ba0b2c0bc81f082f7251c0ad8007028e05ec08788c282f7001c4664175813a06b20adcecd042627220a3cecd051904de2ac8136822f3b340a38007022e05d40e38895029a225a08bcdb31d9a051c003894711420c1c0e3889f12be045a0a3c9471d9a224424c88f9038e25947668127086a051c34a899907de25620a3cecd1ae60eac4ae41179be62272073cca9022e316a019c24d0065037e7668a4e8027173c76688ef0aca22ec46988db02b62322006c2571d9a001406f800d04aa05e405d825a801b001c009800d11dd037e00980070405004e766829f07e2004c06f8125176e10cc34b86a109a2199c0808007056a18e445080730d5208ec47440df9d9a000421880de80270954009800c81bf0fc44cc86a10cce1a5c26883a9000e23a415a823b0c722282006c5650612001c00681470552226c1f8895f0266039c1028582801b3b3400380050612130406f895f02f60c9415480e705ba075c2ae889501760b4c006417b8612037c4af81c50a6e097c13840df9d9a037a0a3cecd06120dfc06fc259038d004e766829f061204cc2b283f101be07141bf8537098201cc1a082bd03be07c40c6818f02f605f40a38215043a004c01f40df80e60a940bc80df168e07c2107c2690589080e47688ef11b616640d24181830202e402741b582ca083c0da8203047906d60da8b1c841f0a8c0da8d22841b08b40b041cf841e30e2025c1cf04190036006804a844f00341134033801a00ca170c00d06c90b7e0068a7282d700340b5406b801a01aa137c00d04dd0136006804c84b7003412d41cd801a073208cc00d023100660068018845f0034117422b801a08aa16ec00d12dd08de006823685b7003435e42d9801a3c4a169c00d163d0b460068a8082e300340b842cf801a253a166c00d1a710b2600685c8858f003469f411b801a046a162c00d17310b0e00682dc857f003463e42bb801a327215cc00d17b10abe0068d3a841b00346964209801a3152101c209038106d610681b483ff00340ff8202855b350c10b8c4285170a2c45e82ad10050a2e003828a84db118c1364165801a05920f9cd1f03e63432153c00d17f90a8e0068d1a8543003467f423d801a33c2109c007119107ee0fd82208403003465f4161801a05820fcc2cd03f105260068148830f00342e24181801a084a022c0450b1905a6006818081d700340b4404589ba01140fd80de808b003426c84dd04de061c02280ea809f003402741ff83fe343c10b8c3283ff07fc100415f801a057a0f8c23d03c105be64b8c7303e232aa019c03302dd07de0fb80ca82bf083c0af429d8416311a11ccd1f04163112091c41b024507560ea8262844f29e456f820b15c9086611c8c90800712341bb84ff1af6000a090c121017e383a107c219041e082c0e0421998920834108c00d1881071e4b08007113505ae0b3816b038d081629b825e839f34d410b8c3c804b0d9c35985fb004901de03f809480d7081403b820b04222be2032c683071500ce278852a802f109421180170d3e00fa00bc473002e073c00682270082061c2388425084600cc16f4017839e1094211800d04f609f400b801105bd005e212838f06ba108c00b821905bd005e21184150b96005c14e806b00ca0a8c10b8a92853b0e3c0ac88e703b613ec1728b8e802f108c20a85cb071e0a74151801705420562151c06b00ca085c53b839915190a861c78007010e27ac1748a88853b2b545498139172d06c610581b0840b01dc542820514f90a6e0068be4853310fc21e88ec8513020c225424189de128c1204201840231220afcd1b02be30e2137c5290a4608da109ccc519aa084c63940e1854e0382031c06308cd05361b88305013a0a240a6877107820e12128c3cd1e6d02a644780a91bd908d61f7877c82ef0f5c0bb413f856a04fa00ac2b5002907be13d81ee82e709bc0b9413584a204d2117c2b5046905c60b8822e8527056446c8459118d0a4620d8419007d0a3e2938d1e846f1b5411b40e7800e0c7407382a9113d0a364e28007118909de13b89ca835b0c2c28981ad0bad01b615a823d02f201b458a428b85520a9c406407b800e0c7403d808084e3001c305403980721ff203dc07b111109be18e8305060e02020f2c63b0c9209bc138800b08d207920e1cc2119aa083c655407b8b9e0aac1fc800711160c740408565038623dc14586f305ca21e43498e4d00f50a2e71c8db50385) (q (ReplayFast.packedGroup 6 0x5f428980d108b21a0c37a8db300360cec6f9806480a3007c0328007093205f4040843507e2049c3c686950d2e0bb4169404f801e069201fc49903f900be027801a801f144c00740158b6a006a009c0090aca0ad414081010d861a643498695000a075c1f885a5027e0354181813501f603f4382808f0a1a0a4401f8ea9084a109c29b801309ee160c06080270196130401081770afa064425f4013800a075c06b8369010a0a1c08d4009838e09dc2b28174800b0154002802f002a00240e68051005e015400480130369002605d800880a3140426b81c8802b002405d8055002a0014035802e802b0054017800902ba114c02e401581a200bc2518055075201641ae801900a208e41b3801480a3348414e82ae802b2fd41058bcc8013015400a8161002a002402a8a8701d5005600480b70012014400a80d0801301540e18055000a00241cd822700bd017602a8005041e017c133405980e6098a02ac0050b4a149c164404d80b20b2a017c00502b5004e0088266800b00bc0628005005e030c00c821700263352017c005002602140af4013800a02142e0804d002600bc02a84a304ba098c0ea8eb102320192026c005010a110c1ae802f8a4e0a6a009c0050032082c1478523000a0064105852717ea34841b380d0800b0134002841b0176029c082814e800b013400980bb017a02dc0028a870369001600c84430cd207cc0178005009f007c032404d809e073c22185c10536148c1ae84a3188e311400f806501a204741b381d51799004e0098001036a013454385c1029101360008443036a061c1ae80d1017602dc00ac5230069004e00081cd002601742e0815e802710b42218007003e019400a801313321a54734801f00ca00040038443085a0344030804d11d20a4c28988d880c3001c46b8383119d01361b1826501ae14dc02640138002007c03280070026221c0028257015e078c602405d830e14740384013803e0194009831b11dd013e12a817a809b110c14d835d03d5012602480d100363ccc34a8d731cd20134173809d14f60b4a026c949000205140ae829f00ca32ac026809d06c20e247458249029501360a2815d009a097a024c0d10036062c21985990616023413b401b8092001c4a38125047a126406e830b01a20fbc00d878c803b03b400e40498092019402e80dd009e0ed40ee404980ba03740ee8947024a23b402488e704e6144c071404980c2203c0248137022d01260ee805d01ba251c092804911d9018602780fe80bb37b4027c0e3009e23b44a3812502ae0dac06e404f901e057444780e3012e23b4177894702490136071804d05c609dc73e830300ba0a94114804e80bb09dc1f98f151cfa0c0c34c8e2901ea044c73180d704e20fec2ac8e1f083236c4027ce8704d101361f98f150d3238a400080f5009a045c07080d0809b0fcc78a86950d42199c16d80070e420c14197818900c20b9a025c1b50482057a022c185046d00e610f823103ed00d608f8be0802f07840d58116802b0fc41f588e28003251c123826b002e0404000857305060b041ff812103de0602000c2470002006405f812a8003005412382e900ca001c0268001031a08f409286c30616006e34a80df0e09000600a824700ca005c0848007009a0ea40008243031e05641f88005010e02fc05c836918762fac5e64001802a10ec03283eb002e091c07882b5000e0134135801b03fa05fc15182bd0002049c6a6830b0aca266c34a869702662ad4382859f0b3a0454268809b0132144429b876f0802036424385828037091c12a808702f5005e00a800704d6045c026824702ba04ac1748017006a0194003804d048e02c400285df01a60b1406d808718c2006c6104017800e0adc04580f901a2011411d818d047a084c29b842f00ba05c200ac527017a030c123804f048e0064026817304d6005c00a82df03fe0ab4004808b088a0a2200ac01704a600640b9806503fe0ab4041869f05ae0b54004842b002a061c22280a302ba00e414f807b0359005608b828704fa0054145804a809b37b4056888e804b0aec15c81bb040100660fa80bd05ea07d4293807700ce07d429081c100320a9c0d4804d059a0abc10882a1058e0094083406783fe00640fa849d03a6019c15082c7049e09b4104401983ea1a7c17880c5003101de17881f504d6094c17b804300ee05a217bc1f504d6094c17ac04f05e3149c0fac2f105ea01440fa425184a2001c46d41f585ea07d406842f585e20bce0da8a8702910bc60af80d1036a35fc0fa41a9855e0a9c0d482a0809b35fc026426d815a04aa106c2b917a62f7c5ee820789d209b20b7c20d02dd07d6291804c82e3036c103406b82e207d4035805e85df133c34a8d4a84db122c2da826d09f9096612c800711050bb6734809d0d3a384c1cf838085d7042473e829f06060ce40324215900a001c10a42e791c2001c134428b9d9a0a2a092cecd024900e6766803883fb3b340fe410b9d9a042a03ececd00f905fe766817e82e73b340b940819d9a0202071cecd01c50a7e766829e81bb3b3406e40b19d9a02c201acecd006900be766802e80033b3400040099d9a0022171cecd0f390b76766871682bb3b340ae42d39d9a276a165cecd13a10b167668914857b3b343cc42a39d9a1e52146cecd13a909de76688b684e33b344ee42699d9a) (ReplayFast.packedGroup 6 0x37f438285410a760efc2b5850f01a21a3411a4007800a007c6f680310022018400a8001000e01ac04a81170012016c0bc40098222035c01340078ae6022c4cb807300d201bc1ff822e800b0034003800501660294008888f02ba002403d80d101ae0d8c79380788013001c00280a5111e00c44a3800900c900160128001000a00740108007015e223c009c01300c900960028001003a005c0e68007001a37cc01c84d5021a00a42b9801102ba009429b81f88053001c03c4021862e01c2002c0010052001400082f2800b0004002802100ce02ec13340218002059200cc0050032006a003c02b020200040038065001a00f40ab894700ea257c00d805102d6001406a82b5005a015401f8021045601b409181170a6e0aa4094403d928e00ac0ab800d001e0b9a015c0d1001a0574098800700ca0fc44478315012e251c0158f310d2a37ec13f8597058500ae17381bf009d003e040814d009d001e01e800d128e003c003802b02ae010c0a6808080870034007810f000d00ae0878048800f00f40158157000d00ae0ae8045001a007c00d80430d2e13444a3843301a20fbc793802b00fd0116007815d128e01d42bf803d0126003400f801b00c60ffc2b9804500e601a4037822e808b0034068807b01ae0d8c79380868087116c006400f807a251c10a804f02ae07f4007804c807b04246f9815c8053012c133401d847e011200bc1e9049a066a006c02900ca005c0ae810b02fe00540008949056a010401e801b1686003437889951a2e13441548117004e034400e80d70ed2021201ec01702ba0ad406a810100020014028828100ba03f404780bb033500a600b815d00fa089402080238216003c12840179be6251c020801502ae020c03282ab011a0004054831504a2270c1838d2f17fe347415981bb022d002e00b8d7f008e008c021803d04de000411b84a106ae0e5c6558c2118c231cc6698be103da00a4318800b0c120222023c0171afe0d6c25280ee802f005c02380991afe02440008236802f011c6e680991afe000411b80b7002e050c1688d7f0002005c0a1804706b611d41ac83a1071e015c074409989420d6a04ac15d0005004e018800980260022049c01303a10236009812c8053004c014408b80260b72044c01301c9021e00988d8810b004c47140838026202a03fc01311d101e600981da80d7004c0ef40538026071a020c01311dd00ee00981c4806f004c0d84031802606b2016c093028d00966a6869709a2076406840158026080a008c01303e1000e00881630006009428d8015006232aa012c195002a01ac0958c9719aa009413e820719b1005600a8be1002232140d08caa802b00540088162802b0054012c01102a90056001827d10a6061c00d812b19aa16d466c40118006005400184b7032a354c00180c7002206540fd816c802b12dc0ca8a748023065400184b714ea2e0a001c011002a009400180b4804b068c0cb8c6e800700540508003052a02ac0ca80150142014c0418153006d00560018195002a009411684a3005a01ac13081d5018d00b6111803a804b00b400a8003004a088401dc29501e500960128003005a00540cd80530076059c0f380530076059c10e827b0205009601680150022000c01280410336031c6f68f3e8083088413e820d037633346688207192100b60ca806b038601fc0208094802b000c008802d04fa021400a8087034601e46404087999a01e62da8187003500b6016827d010a00540ca822d094609ec0ea813b044601e40d1821880f331e46058c750a62033403c82750c9e180c04440859906068c668402d805a06ec097402d98fe06845ed4015857e068c10040118006328c00a82b118ee0674633827d19520aec0ca8011045a303c13d8c5b1932033401681390332193c2f880e5072e101c0734011832a06746338011190e01ac13e8ca90576081c652401180220dcc607827d19520aec65285b500363aa4221835d19420ddc0ac827b01cd00560018195052a0a5c0798c9f02a20b3c00a80a100a600de01b8b6b00eb004c0b9401585760044652827d19523aa400a4003832a06cc04380851946326c0de8bd500a6000c11684a3181e098c1118c8700f200ec15d8075050e326462d81e50bfe022203acc9b019e01d40324087810e03dc65b81a318f5021e651813d1935000e0428ca3193606f45ea8003016e070a001c0851946326c0de8bd5032a069c63b8053036600dc05b8c0f194a329c2718d7f1942004c0014085832a02140dc81a3028231ec0298037197202ac1258c4c810b32dc0db819f17b631fc02981930972333c05587968107331c63681af193d00be4e3866f005d01ee1ff809e8097001402540778a26060a006c00d00c901c616c80c880d705bc1cd40678482088a030c4310531017e002825a80bb001407d405980a2061a02ac0050269014600281d6800f097c0038806809f0b4c00388d6809309e4102401985ca006201fc281000a03ec04740138026126401f825880570ad41fb802b050e0c82009c03f000e0944009801b03160122009c03f04a2001c027825f128e0b9c00f801300c9013e01f8251000e3a1c17582688093251c134403f928e001c0278499007e01440248080807f013c21a80d11b4e1a546fd8e6906c2144c1c38d99013a00fa027c00702fa013c003828d000e))) (q (ReplayFast.packedGroup 3 0x2dc02f400381a2001c00c800b00060014665400b800a002a001c349000a000c01a851f19ad000e00280010006045c1a48035000200140038cab05c2072c1228c84801300240bf8041001a025c003825106e20c1c2898e99005d00360048041111e008c004c009009a013c003830700ee0342004c499001209641738001000a001c0688f310d2a06246554009800e1264087800e800f00146f689470026001400f801b002a00440008ded000e13ec00480d11b36035c1b18db700f1002600f801b128e014c2cc80310022018400a857f007600dc035809507e6352408b86950d2e1a6426e8de31cd6043403a85b700f2) (q (ReplayFast.packedGroup 1 0x4ac003800500020b84005801b05ca00242d58003000202dc0e6801d001a005c13e8233050900360e6826f006608dc10d8b248017000c000805904fa) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22181 : (runProg 6 (evenMask 217) (s22181,get4 s22181 0) p22181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [29] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h64 h72 h78 h87 h90 h91 h93 h104 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u104 (R u72 Z2085 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2091 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2094 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2095 72) 104) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4906 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1104,(R (R Z5817 u102 102) u103 103),Z1104,Z1104⟩,⟨(R u45 Z2299 45),(R (R Z6883 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3375⟩,⟨⟨(R u65 Z232 65),(R (R Z5065 u78 78) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1350 90),Z6048,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u113 Z2521 113),(R Z7316 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z5205,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u90 Z1563 90),Z6312,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u120 Z2762 120),Z7569,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4055⟩,⟨⟨(R u90 Z924 90),(R Z5409 u112 112),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2008,(R (R Z6566 u64 64) u128 128),Z2008,Z2008⟩,Z3067,(R Z4343 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4936,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z5845 u103 103) u112 112),Z1127,Z1127⟩,⟨(R u109 Z2322 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3462⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z5087 u78 78),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u91 (R Z1409 u89 89) 91),Z6120,(R u91 (R Z1409 u89 89) 91),(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u113 Z2554 113),(R Z7336 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3764⟩,⟨⟨Z615,Z5276,Z615,Z615⟩,⟨Z1627,(R Z6358 u89 89),Z1627,Z1627⟩,⟨(R u120 (R u104 Z2876 104) 120),(R (R Z7681 u64 64) u128 128),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩,(R (R Z4162 u78 78) u103 103)⟩,⟨⟨Z995,(R Z5485 u102 102),Z995,Z995⟩,⟨Z2196,(R (R Z6628 u64 64) u128 128),Z2196,Z2196⟩,(R u109 Z3134 109),Z4566⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5013 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1153 23),Z5956,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u45 Z2339 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3524⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R Z5156 u78 78),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u91 Z1449 91),Z6178,(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨Z2628,(R Z7366 u16 16),Z2628,Z2628⟩,Z3817⟩,⟨⟨(R Z695 u16 16),Z5310,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6446 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2963,(R (R Z7796 u64 64) u128 128),Z2963,Z2963⟩,(R Z4224 u102 102)⟩,⟨⟨Z1016,Z5508,Z1016,Z1016⟩,⟨(R u43 Z2223 43),(R (R Z6700 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3201,(R Z4640 u102 102)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5039 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1239 72),Z6002,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u49 Z2491 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3615⟩,⟨⟨(R Z482 u26 26),(R (R Z5177 u78 78) u103 103),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1519,(R Z6248 u16 16),Z1519,Z1519⟩,⟨Z2681,Z7414,Z2681,Z2681⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5377 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6516 u89 89),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2993,Z4276⟩,⟨⟨Z1041,(R Z5771 u103 103),Z1041,Z1041⟩,⟨(R u107 Z2240 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3262 u128 128),(R Z4698 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4915 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,(R Z5825 u102 102),Z1108,Z1108⟩,⟨(R u45 Z2308 45),(R (R Z6916 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3417⟩,⟨⟨(R Z268 u8 8),(R Z5070 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u90 (R Z1354 u89 89) 90),Z6066,(R u90 (R Z1354 u89 89) 90),(R u90 (R Z1354 u89 89) 90)⟩,⟨(R u49 Z2526 49),(R (R Z7321 u16 16) u89 89),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3710⟩,⟨⟨Z565,(R Z5215 u103 103),Z565,Z565⟩,⟨Z1582,Z6322,Z1582,Z1582⟩,⟨(R u120 Z2775 120),Z7601,(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R Z4096 u103 103)⟩,⟨⟨Z936,Z5417,Z936,Z936⟩,⟨(R Z2021 u40 40),Z6576,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R Z3077 u64 64),Z4362⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4946,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1134,(R Z5852 u103 103),Z1134,Z1134⟩,⟨(R u109 Z2327 109),Z6942,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3467⟩,⟨⟨(R u72 Z384 72),(R Z5096 u78 78),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1431,Z6130,Z1431,Z1431⟩,⟨(R u113 Z2558 113),(R Z7341 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3771⟩,⟨⟨(R u45 Z631 45),(R (R Z5287 u102 102) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1647 u64 64),Z6368,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u120 (R u104 Z2885 104) 120),(R (R (R Z7704 u64 64) u89 89) u128 128),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z999,(R Z5491 u103 103),Z999,Z999⟩,⟨Z2204,Z6642,Z2204,Z2204⟩,(R u109 Z3145 109),Z4580⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5018,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1157 23),(R Z5968 u16 16),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3553⟩,⟨⟨Z406,(R (R (R Z5160 u78 78) u100 100) u112 112),Z406,Z406⟩,⟨(R u90 Z1453 90),Z6198,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R Z2649 u56 56),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3843⟩,⟨⟨(R Z747 u16 16),(R Z5318 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,Z6458,Z1731,Z1731⟩,(R Z2971 u26 26),Z4231⟩,⟨⟨Z1022,(R (R Z5756 u100 100) u112 112),Z1022,Z1022⟩,⟨(R u107 Z2227 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3208 u128 128),(R Z4648 u102 102)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5045,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z6016,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u49 Z2499 49),(R Z7297 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3620⟩,⟨⟨(R u90 Z495 90),(R Z5182 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1539,(R Z6266 u16 16),Z1539,Z1539⟩,⟨(R u49 Z2688 49),Z7429,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5385 u100 100) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1858 u40 40),(R (R (R Z6530 u64 64) u89 89) u128 128),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u43 Z3011 43),Z4289⟩,⟨⟨(R u93 Z1077 93),Z5776,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u43 Z2244 43),(R (R Z6792 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3322,(R Z4705 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4920 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R Z5830 u102 102) u112 112),Z1112,Z1112⟩,⟨(R u45 Z2312 45),(R (R Z6921 u16 16) u89 89),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3433⟩,⟨⟨(R u72 Z276 72),(R Z5078 u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u90 (R Z1358 u89 89) 90),Z6092,(R u90 (R Z1358 u89 89) 90),(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u49 Z2530 49),(R Z7327 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3735⟩,⟨⟨(R Z587 u16 16),Z5221,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1604 91),Z6336,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u23 Z2805 23),(R (R (R Z7642 u64 64) u89 89) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z4120⟩,⟨⟨(R u91 Z982 91),Z5467,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6588,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3102,(R Z4555 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4956,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,Z5860,Z1143,Z1143⟩,⟨(R u45 Z2331 45),Z6967,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3493⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z5101 u78 78),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u91 (R u90 Z1440 90) 91),Z6142,(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u49 Z2588 49),(R (R Z7348 u16 16) u89 89),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5295 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6390,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2902 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4188 u78 78)⟩,⟨⟨Z1003,Z5496,Z1003,Z1003⟩,⟨(R u43 Z2213 43),Z6676,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3158,(R (R Z4596 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5023 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1170 23),Z5980,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7065 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3561⟩,⟨⟨(R u1 Z423 1),(R (R Z5166 u78 78) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1459,Z6220,Z1459,Z1459⟩,⟨(R Z2653 u56 56),(R Z7390 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3854⟩,⟨⟨Z773,(R Z5322 u112 112),Z773,Z773⟩,⟨Z1754,Z6484,Z1754,Z1754⟩,(R u90 Z2982 90),(R Z4235 u112 112)⟩,⟨⟨Z1027,(R (R Z5761 u102 102) u103 103),Z1027,Z1027⟩,⟨(R u107 Z2232 107),(R Z6765 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3232 u64 64),(R Z4668 u103 103)⟩⟩,⟨⟨⟨Z181,(R Z5050 u112 112),Z181,Z181⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z6026 u64 64) u128 128),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u113 Z2507 113),(R Z7303 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩,⟨⟨(R Z507 u78 78),(R Z5190 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2720 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3882⟩,⟨⟨(R Z905 u26 26),(R Z5396 u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u45 Z1892 45),Z6538,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3033 107),Z4307⟩,⟨⟨Z1096,(R Z5782 u112 112),Z1096,Z1096⟩,⟨(R u43 Z2248 43),Z6819,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3326,Z4721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,(R (R Z5838 u103 103) u112 112),Z1122,Z1122⟩,⟨(R u109 Z2316 109),(R Z6927 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3454⟩,⟨⟨(R u23 Z314 23),(R Z5082 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u91 Z1395 91),Z6102,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u113 Z2550 113),(R (R Z7332 u16 16) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3760⟩,⟨⟨Z602,Z5271,Z602,Z602⟩,⟨(R u93 Z1614 93),(R (R Z6346 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2839 u87 87) u103 103),Z7656,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,(R Z4151 u78 78)⟩,⟨⟨Z991,Z5472,Z991,Z991⟩,⟨Z2175,(R (R Z6598 u64 64) u128 128),Z2175,Z2175⟩,(R u45 Z3108 45),(R Z4559 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4963,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1149 23),(R Z5867 u112 112),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u45 Z2335 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3510⟩,⟨⟨(R u72 Z393 72),(R Z5151 u78 78),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u91 Z1445 91),(R (R Z6166 u64 64) u128 128),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u113 Z2614 113),(R Z7359 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3811⟩,⟨⟨Z688,Z5302,Z688,Z688⟩,⟨(R Z1674 u128 128),(R (R Z6400 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨Z2949,(R (R Z7781 u64 64) u128 128),Z2949,Z2949⟩,Z4193⟩,⟨⟨Z1007,(R Z5501 u112 112),Z1007,Z1007⟩,⟨(R u43 Z2218 43),Z6690,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3180 u64 64),(R Z4616 u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5031 u102 102) u112 112),Z139,Z139⟩,⟨(R u23 Z1206 23),Z5992,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7175 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3601⟩,⟨⟨Z466,(R (R Z5172 u78 78) u103 103),Z466,Z466⟩,⟨(R u93 (R Z1513 u89 89) 93),(R (R Z6232 u64 64) u128 128),(R u93 (R Z1513 u89 89) 93),(R u93 (R Z1513 u89 89) 93)⟩,⟨(R u120 Z2665 120),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3861⟩,⟨⟨(R u72 Z811 72),(R Z5373 u100 100),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1779 u100 100) u102 102),(R Z6496 u89 89),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,(R u90 Z2988 90),Z4244⟩,⟨⟨Z1031,(R Z5766 u102 102),Z1031,Z1031⟩,⟨(R u107 Z2236 107),(R Z6770 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3237,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5057 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1346 90),(R Z6038 u16 16),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u113 Z2512 113),(R (R Z7309 u16 16) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩,⟨⟨(R u43 Z530 43),Z5198,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z6302,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨Z2734,Z7502,Z2734,Z2734⟩,Z3886⟩,⟨⟨(R u90 Z920 90),(R Z5403 u112 112),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R Z1965 u40 40),Z6554,(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u107 Z3042 107),Z4330⟩,⟨⟨Z1100,(R (R Z5795 u100 100) u102 102),Z1100,Z1100⟩,⟨(R u43 Z2252 43),Z6843,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3353,Z4731⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4911 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R (R (R Z5818 u102 102) u103 103) u112 112),Z1105,Z1105⟩,⟨(R u45 Z2300 45),(R Z6885 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3378⟩,⟨⟨(R u65 Z239 65),(R (R Z5066 u78 78) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1351 90),Z6052,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u49 Z2523 49),(R Z7318 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5206,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1572,Z6314,Z1572,Z1572⟩,⟨(R u120 Z2764 120),Z7574,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4057⟩,⟨⟨(R u90 Z926 90),(R Z5410 u112 112),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z2017 u40 40),(R (R Z6568 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R Z3073 u64 64),(R Z4344 u103 103)⟩⟩,⟨⟨⟨Z35,Z4937,Z35,Z35⟩,⟨Z1128,(R (R Z5846 u103 103) u112 112),Z1128,Z1128⟩,⟨(R u109 Z2323 109),Z6933,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3463⟩,⟨⟨(R u72 Z380 72),(R Z5092 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 (R Z1410 u89 89) 91),Z6124,(R u91 (R Z1410 u89 89) 91),(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u113 Z2555 113),(R Z7338 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3765⟩,⟨⟨Z616,(R (R Z5280 u100 100) u112 112),Z616,Z616⟩,⟨Z1630,Z6362,Z1630,Z1630⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z7684 u64 64) u128 128),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R (R Z4164 u78 78) u103 103)⟩,⟨⟨Z996,(R Z5487 u102 102),Z996,Z996⟩,⟨Z2201,Z6634,Z2201,Z2201⟩,(R u109 Z3137 109),Z4568⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5014 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1154 23),Z5958,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 Z2361 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3536⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R (R Z5157 u78 78) u100 100) u102 102),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u90 Z1450 90),Z6188,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2636,(R Z7368 u16 16),Z2636,Z2636⟩,Z3823⟩,⟨⟨(R Z697 u16 16),Z5311,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6448 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2968 u26 26),(R (R Z7814 u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩,(R Z4228 u103 103)⟩,⟨⟨Z1018,(R (R Z5753 u100 100) u102 102),Z1018,Z1018⟩,⟨(R u43 Z2224 43),Z6702,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3205 u128 128),(R Z4645 u102 102)⟩⟩,⟨⟨⟨Z165,(R Z5040 u103 103),Z165,Z165⟩,⟨(R u120 Z1240 120),Z6010,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u49 Z2492 49),(R Z7293 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3616⟩,⟨⟨(R Z483 u26 26),(R (R Z5178 u78 78) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1533,(R Z6254 u16 16),Z1533,Z1533⟩,⟨(R u49 Z2682 49),Z7419,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5380,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1793 43),(R Z6518 u89 89),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2999,(R Z4281 u102 102)⟩,⟨⟨Z1042,(R Z5772 u103 103),Z1042,Z1042⟩,⟨(R u107 Z2241 107),Z6779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3317,(R Z4699 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4916 u78 78) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1109,(R Z5826 u102 102),Z1109,Z1109⟩,⟨(R u45 Z2309 45),(R Z6918 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3418⟩,⟨⟨(R Z270 u8 8),(R Z5071 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u90 (R Z1355 u89 89) 90),Z6068,(R u90 (R Z1355 u89 89) 90),(R u90 (R Z1355 u89 89) 90)⟩,⟨(R u49 Z2527 49),(R Z7322 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3712⟩,⟨⟨Z567,(R Z5217 u112 112),Z567,Z567⟩,⟨(R u23 Z1592 23),Z6330,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2785 u102 102),(R (R Z7604 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,(R Z4104 u112 112)⟩,⟨⟨(R Z960 u27 27),(R Z5464 u100 100),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2022,Z6582,Z2022,Z2022⟩,(R Z3078 u64 64),Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4947 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R Z5854 u112 112),Z1138,Z1138⟩,⟨(R u109 Z2328 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3488⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z5097 u78 78) u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1432,Z6132,Z1432,Z1432⟩,⟨Z2575,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2575,Z2575⟩,Z3773⟩,⟨⟨(R u45 Z633 45),(R Z5291 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6382,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R (R Z7711 u64 64) u89 89) u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,(R Z4178 u78 78)⟩,⟨⟨Z1000,(R Z5492 u103 103),Z1000,Z1000⟩,⟨Z2205,Z6646,Z2205,Z2205⟩,(R u109 (R u93 Z3147 93) 109),Z4584⟩⟩,⟨⟨⟨Z88,Z5019,Z88,Z88⟩,⟨(R u23 Z1158 23),Z5970,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3557⟩,⟨⟨(R u1 Z408 1),(R (R Z5162 u78 78) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1454 90),Z6206,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R Z2650 u56 56),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3847⟩,⟨⟨(R Z748 u16 16),(R Z5319 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,Z6460,Z1742,Z1742⟩,(R Z2972 u26 26),Z4232⟩,⟨⟨Z1024,(R Z5758 u100 100),Z1024,Z1024⟩,⟨(R u107 Z2228 107),(R Z6715 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3209,(R Z4652 u103 103)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5046,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z6018,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R u49 Z2500 49),(R Z7298 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3632⟩,⟨⟨(R u90 Z499 90),(R (R Z5184 u78 78) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1540 u26 26) u29 29),(R Z6276 u16 16),(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u49 Z2693 49),Z7430,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5388 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1859 u40 40),(R (R (R Z6532 u64 64) u89 89) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u43 Z3016 43),Z4291⟩,⟨⟨(R u93 Z1088 93),Z5777,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u43 Z2245 43),Z6794,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3323,(R Z4706 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4921,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R (R Z5831 u102 102) u112 112),Z1113,Z1113⟩,⟨(R u109 Z2313 109),(R Z6922 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3434⟩,⟨⟨(R u72 Z285 72),(R (R Z5079 u78 78) u100 100),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u90 Z1359 90),Z6094,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u49 Z2531 49),(R Z7328 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3756⟩,⟨⟨(R Z588 u16 16),(R Z5268 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1605 91),Z6338,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u23 Z2807 23),Z7647,(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R Z4124 u78 78)⟩,⟨⟨(R Z985 u87 87),(R Z5468 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6590,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3103 u128 128),(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4959 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1145,Z5861,Z1145,Z1145⟩,⟨(R u45 Z2332 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩,⟨⟨(R u72 Z390 72),(R (R Z5148 u78 78) u100 100),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 (R u90 Z1441 90) 91),Z6158,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7352 u16 16) u64 64) u89 89) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5298 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1659,Z6392,Z1659,Z1659⟩,⟨(R u49 Z2911 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z4189⟩,⟨⟨Z1004,Z5497,Z1004,Z1004⟩,⟨(R u43 Z2214 43),Z6678,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3165,(R Z4600 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5024 u100 100) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1173 23),Z5984,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3581⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5167 u78 78) u102 102) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1494 93),Z6222,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2654 u56 56),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3858⟩,⟨⟨Z774,Z5324,Z774,Z774⟩,⟨Z1755,(R (R Z6490 u64 64) u128 128),Z1755,Z1755⟩,Z2984,(R Z4236 u112 112)⟩,⟨⟨Z1028,(R Z5762 u102 102),Z1028,Z1028⟩,⟨(R u107 Z2233 107),(R Z6766 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3234 u64 64),(R Z4672 u103 103)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5054,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z6028 u64 64) u128 128),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u113 Z2509 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩,⟨⟨Z512,(R Z5191 u78 78),Z512,Z512⟩,⟨(R u93 Z1547 93),Z6294,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2725 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3883⟩,⟨⟨Z906,(R (R Z5398 u103 103) u112 112),Z906,Z906⟩,⟨Z1950,Z6542,Z1950,Z1950⟩,(R u107 (R u91 Z3035 91) 107),Z4309⟩,⟨⟨Z1097,Z5786,Z1097,Z1097⟩,⟨(R u43 Z2249 43),Z6824,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3328,Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4932 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R Z5840 u103 103),Z1124,Z1124⟩,⟨(R u109 Z2317 109),(R Z6928 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3455⟩,⟨⟨(R u23 Z317 23),(R (R Z5083 u78 78) u112 112),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u91 Z1404 91),Z6110,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u113 Z2551 113),(R Z7333 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3761⟩,⟨⟨Z604,(R Z5272 u112 112),Z604,Z604⟩,⟨(R u91 Z1617 91),(R (R Z6348 u64 64) u128 128),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u120 Z2867 120),(R (R Z7659 u64 64) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4152 u78 78)⟩,⟨⟨Z992,(R (R Z5476 u100 100) u112 112),Z992,Z992⟩,⟨Z2176,(R (R Z6600 u64 64) u128 128),Z2176,Z2176⟩,(R u45 Z3113 45),(R Z4560 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4964,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1150 23),(R Z5868 u112 112),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u45 Z2336 45),(R (R (R Z6991 u64 64) u89 89) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3517⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R (R Z5152 u78 78) u112 112),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u91 Z1446 91),(R (R Z6168 u64 64) u128 128),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u113 Z2616 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3813⟩,⟨⟨(R Z692 u16 16),(R Z5304 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1676 u128 128),Z6404,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨Z2952,(R (R Z7790 u64 64) u128 128),Z2952,Z2952⟩,Z4194⟩,⟨⟨Z1008,(R Z5502 u112 112),Z1008,Z1008⟩,⟨(R u43 Z2219 43),Z6694,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R Z3181 u64 64),(R Z4620 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5035 u102 102),Z141,Z141⟩,⟨Z1212,Z5994,Z1212,Z1212⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7176 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3602⟩,⟨⟨Z472,(R (R (R Z5173 u78 78) u103 103) u112 112),Z472,Z472⟩,⟨(R u93 (R Z1514 u89 89) 93),(R Z6240 u16 16),(R u93 (R Z1514 u89 89) 93),(R u93 (R Z1514 u89 89) 93)⟩,⟨Z2669,Z7399,Z2669,Z2669⟩,Z3863⟩,⟨⟨(R u72 Z820 72),(R Z5374 u102 102),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1780 u100 100) u102 102),(R Z6498 u89 89),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,(R u90 Z2990 90),Z4250⟩,⟨⟨Z1036,(R Z5767 u102 102),Z1036,Z1036⟩,⟨(R u107 Z2237 107),(R Z6774 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3258 u128 128),Z4681⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5058 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1347 90),(R Z6040 u16 16),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u113 Z2513 113),(R Z7310 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3672⟩,⟨⟨(R u107 Z542 107),(R Z5200 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1554 93),Z6304,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2754,Z7507,Z2754,Z2754⟩,(R Z3946 u103 103)⟩,⟨⟨Z921,Z5405,Z921,Z921⟩,⟨(R Z1967 u40 40),Z6558,(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u107 (R u91 Z3044 91) 107),Z4331⟩,⟨⟨Z1101,(R (R Z5802 u100 100) u112 112),Z1101,Z1101⟩,⟨(R u107 Z2271 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3357,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4913 u78 78) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,(R (R Z5822 u102 102) u103 103),Z1106,Z1106⟩,⟨(R u45 Z2301 45),Z6889,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3412⟩,⟨⟨Z247,(R Z5067 u78 78),Z247,Z247⟩,⟨(R u90 Z1352 90),Z6054,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u49 Z2524 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3707⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z5207,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u23 Z1580 23),Z6316,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u120 Z2771 120),(R (R Z7577 u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4059⟩,⟨⟨(R u90 Z927 90),(R Z5411 u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z2018 u40 40),Z6570,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R Z3074 u64 64),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4942,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,(R Z5850 u103 103),Z1131,Z1131⟩,⟨(R u109 Z2324 109),Z6934,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3464⟩,⟨⟨(R u72 Z381 72),(R (R Z5094 u78 78) u102 102),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1413,(R Z6126 u89 89),Z1413,Z1413⟩,⟨(R u113 Z2556 113),(R Z7339 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3767⟩,⟨⟨Z617,(R Z5283 u100 100),Z617,Z617⟩,⟨Z1636,Z6364,Z1636,Z1636⟩,⟨(R u120 Z2879 120),(R (R Z7687 u64 64) u128 128),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(R Z4168 u78 78)⟩,⟨⟨Z997,(R Z5488 u103 103),Z997,Z997⟩,⟨Z2202,Z6638,Z2202,Z2202⟩,(R u109 (R u93 Z3141 93) 109),(R Z4570 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5015,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1155 23),Z5960,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R Z7021 u64 64) u128 128),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,Z3546⟩,⟨⟨(R u104 (R u72 Z399 72) 104),(R (R (R Z5158 u78 78) u100 100) u103 103),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨(R u90 Z1451 90),(R Z6190 u89 89),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2642,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2642,Z2642⟩,Z3830⟩,⟨⟨Z724,Z5312,Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6452 u89 89),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2969 u26 26),Z4229⟩,⟨⟨Z1019,(R (R Z5754 u100 100) u103 103),Z1019,Z1019⟩,⟨(R u43 Z2225 43),(R (R Z6708 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3206 u128 128),(R Z4646 u102 102)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5042 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u72 Z1241 72),Z6012,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u49 Z2495 49),(R Z7294 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩,⟨⟨(R Z484 u26 26),(R Z5180 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1534,(R Z6258 u16 16),Z1534,Z1534⟩,⟨(R u49 Z2686 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5381,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R Z6524 u89 89),Z1847,Z1847⟩,(R u43 Z3005 43),(R Z4283 u102 102)⟩,⟨⟨(R Z1067 u29 29),(R Z5773 u103 103),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2242,Z6781,Z2242,Z2242⟩,Z3318,(R Z4700 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4918 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,(R Z5827 u102 102),Z1110,Z1110⟩,⟨(R u45 Z2310 45),(R Z6919 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3420⟩,⟨⟨(R Z271 u8 8),(R Z5072 u78 78),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u90 (R Z1356 u89 89) 90),Z6074,(R u90 (R Z1356 u89 89) 90),(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u49 Z2528 49),(R Z7323 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩,⟨⟨Z579,Z5219,Z579,Z579⟩,⟨(R u93 (R u91 Z1599 91) 93),Z6332,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨Z2787,(R (R Z7617 u64 64) u128 128),Z2787,Z2787⟩,Z4112⟩,⟨⟨(R u91 Z970 91),(R Z5465 u102 102),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6584,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3100 u128 128),(R Z4553 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4950,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R Z5855 u112 112),Z1140,Z1140⟩,⟨Z2329,Z6959,Z2329,Z2329⟩,Z3489⟩,⟨⟨(R u72 Z387 72),(R Z5099 u78 78),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1433,Z6134,Z1433,Z1433⟩,⟨(R u49 Z2576 49),(R (R Z7343 u16 16) u89 89),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3774⟩,⟨⟨(R u109 Z657 109),(R Z5292 u103 103),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6384,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2893,(R (R Z7740 u64 64) u128 128),Z2893,Z2893⟩,(R Z4180 u78 78)⟩,⟨⟨Z1001,(R Z5493 u103 103),Z1001,Z1001⟩,⟨Z2206,(R (R Z6650 u64 64) u128 128),Z2206,Z2206⟩,(R u109 (R u93 Z3150 93) 109),Z4588⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5020,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1164 23),Z5972,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7058 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3559⟩,⟨⟨(R u1 Z414 1),(R (R Z5164 u78 78) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1455 90),Z6214,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R Z2651 u56 56),(R Z7388 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3848⟩,⟨⟨(R Z749 u16 16),(R Z5320 u103 103),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1746,Z6476,Z1746,Z1746⟩,(R u90 Z2976 90),(R Z4233 u112 112)⟩,⟨⟨Z1025,(R Z5759 u100 100),Z1025,Z1025⟩,⟨(R u107 Z2229 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3210 u128 128),(R (R Z4656 u103 103) u112 112)⟩⟩,⟨⟨⟨Z175,(R Z5048 u112 112),Z175,Z175⟩,⟨(R u120 (R u72 Z1247 72) 120),Z6020,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R u49 Z2505 49),(R Z7299 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩,⟨⟨(R u90 Z501 90),(R (R Z5185 u78 78) u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z6280 u16 16),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u113 Z2708 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩,⟨⟨Z883,(R Z5389 u100 100),Z883,Z883⟩,⟨(R Z1862 u40 40),Z6534,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u107 Z3028 107),(R Z4296 u112 112)⟩,⟨⟨(R Z1091 u87 87),Z5778,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2246 43),Z6796,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3324,(R Z4707 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4922,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R Z5836 u102 102),Z1114,Z1114⟩,⟨(R u109 Z2314 109),(R Z6923 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5080 u78 78) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u91 Z1391 91),(R (R Z6098 u64 64) u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u49 Z2532 49),(R Z7330 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3758⟩,⟨⟨(R Z590 u16 16),(R Z5269 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 (R u91 Z1610 91) 93),Z6340,(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u120 Z2815 120),Z7648,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4149 u78 78)⟩,⟨⟨Z989,Z5470,Z989,Z989⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6592,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3104 u128 128),(R Z4557 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4960,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,Z5862,Z1146,Z1146⟩,⟨(R u45 Z2333 45),Z6973,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3496⟩,⟨⟨(R u72 Z391 72),(R (R Z5149 u78 78) u102 102),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 (R u90 Z1442 90) 91),Z6160,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u113 Z2603 113),(R Z7355 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3800⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5300,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1672,Z6394,Z1672,Z1672⟩,⟨(R Z2942 u89 89),(R (R Z7765 u64 64) u128 128),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4190⟩,⟨⟨Z1005,Z5498,Z1005,Z1005⟩,⟨(R u43 Z2216 43),Z6682,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3176,(R (R Z4602 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5028 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R Z5986 u89 89),Z1201,Z1201⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7144 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3585⟩,⟨⟨(R Z455 u89 89),(R (R Z5170 u78 78) u102 102),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u93 Z1506 93),Z6226,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u120 Z2659 120),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3859⟩,⟨⟨Z776,Z5325,Z776,Z776⟩,⟨Z1756,(R (R Z6492 u64 64) u128 128),Z1756,Z1756⟩,(R u90 Z2985 90),Z4241⟩,⟨⟨Z1029,(R (R Z5763 u102 102) u112 112),Z1029,Z1029⟩,⟨(R u107 Z2234 107),(R Z6767 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3235 u64 64),(R Z4673 u112 112)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5055,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1279 u26 26) u29 29),Z6032,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u113 Z2510 113),(R Z7307 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3653⟩,⟨⟨(R u43 Z519 43),(R Z5192 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1549 93),Z6296,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2726 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3884⟩,⟨⟨(R Z907 u26 26),(R Z5401 u103 103),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1953,Z6550,Z1953,Z1953⟩,(R u107 Z3037 107),Z4311⟩,⟨⟨Z1098,Z5787,Z1098,Z1098⟩,⟨(R u43 Z2250 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3351,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4934,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R Z5841 u103 103),Z1125,Z1125⟩,⟨(R u109 Z2320 109),(R Z6929 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3456⟩,⟨⟨(R u23 Z320 23),(R Z5085 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u91 (R Z1407 u89 89) 91),Z6114,(R u91 (R Z1407 u89 89) 91),(R u91 (R Z1407 u89 89) 91)⟩,⟨(R u113 Z2552 113),(R Z7334 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3762⟩,⟨⟨Z612,Z5274,Z612,Z612⟩,⟨Z1625,Z6352,Z1625,Z1625⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z7666 u64 64) u128 128),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,(R (R Z4156 u78 78) u100 100)⟩,⟨⟨Z993,(R Z5479 u100 100),Z993,Z993⟩,⟨Z2177,Z6610,Z2177,Z2177⟩,(R u45 Z3117 45),(R Z4562 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4965,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1151 23),Z5872,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u45 Z2337 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3521⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z5154 u78 78),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u91 Z1447 91),(R Z6170 u16 16),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u113 Z2617 113),(R Z7363 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3814⟩,⟨⟨(R Z693 u16 16),(R Z5305 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1678,Z6416,Z1678,Z1678⟩,⟨Z2958,(R (R Z7793 u64 64) u128 128),Z2958,Z2958⟩,Z4195⟩,⟨⟨Z1009,Z5506,Z1009,Z1009⟩,⟨(R u43 Z2221 43),Z6696,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3182 u64 64),(R (R Z4624 u102 102) u103 103)⟩⟩,⟨⟨⟨Z161,(R Z5036 u103 103),Z161,Z161⟩,⟨(R (R Z1227 u8 8) u56 56),Z5996,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7178 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3613⟩,⟨⟨Z477,(R (R Z5175 u78 78) u103 103),Z477,Z477⟩,⟨(R u93 (R Z1515 u89 89) 93),(R Z6244 u16 16),(R u93 (R Z1515 u89 89) 93),(R u93 (R Z1515 u89 89) 93)⟩,⟨(R u120 Z2672 120),Z7406,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3864⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R Z5375 u103 103),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R Z1781 u100 100),(R Z6506 u89 89),(R Z1781 u100 100),(R Z1781 u100 100)⟩,(R u90 Z2991 90),Z4252⟩,⟨⟨Z1038,(R Z5768 u103 103),Z1038,Z1038⟩,⟨(R u107 Z2238 107),(R Z6775 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3260 u128 128),Z4683⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5063 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1348 90),Z6042,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u113 Z2516 113),(R Z7311 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3675⟩,⟨⟨(R u107 Z545 107),(R Z5201 u103 103),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1556 90),(R Z6306 u89 89),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R Z2756 u56 56),Z7526,(R Z2756 u56 56),(R Z2756 u56 56)⟩,(R Z4050 u78 78)⟩,⟨⟨Z922,Z5406,Z922,Z922⟩,⟨Z1968,Z6560,Z1968,Z1968⟩,(R u107 (R u91 Z3045 91) 107),Z4332⟩,⟨⟨Z1102,(R (R Z5808 u100 100) u112 112),Z1102,Z1102⟩,⟨(R u107 Z2272 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3359,(R Z4904 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4914 u78 78) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,(R (R Z5823 u102 102) u112 112),Z1107,Z1107⟩,⟨(R u45 Z2307 45),(R Z6901 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3415⟩,⟨⟨Z267,(R (R Z5068 u78 78) u112 112),Z267,Z267⟩,⟨(R u90 Z1353 90),Z6056,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u49 Z2525 49),(R Z7320 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3708⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5212,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u23 Z1581 23),Z6318,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u120 Z2773 120),(R (R Z7596 u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4062⟩,⟨⟨Z932,Z5416,Z932,Z932⟩,⟨(R Z2020 u40 40),Z6574,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R Z3075 u64 64),Z4359⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4943 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1133,(R Z5851 u103 103),Z1133,Z1133⟩,⟨(R u109 Z2326 109),Z6937,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3465⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5095 u78 78) u103 103),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1430,(R Z6128 u89 89),Z1430,Z1430⟩,⟨(R u113 Z2557 113),(R Z7340 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3769⟩,⟨⟨(R u45 Z622 45),(R Z5286 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1646 u16 16),Z6366,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u120 (R u104 Z2882 104) 120),(R (R (R Z7696 u64 64) u89 89) u128 128),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z998,(R (R Z5489 u103 103) u112 112),Z998,Z998⟩,⟨Z2203,Z6640,Z2203,Z2203⟩,(R u109 Z3143 109),(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5016 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1156 23),Z5962,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2382,(R (R Z7030 u64 64) u128 128),Z2382,Z2382⟩,Z3548⟩,⟨⟨(R u72 Z400 72),(R (R Z5159 u78 78) u100 100),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u90 Z1452 90),Z6194,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2648,(R Z7372 u16 16),Z2648,Z2648⟩,Z3842⟩,⟨⟨(R Z746 u16 16),Z5317,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6456,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2970 u26 26),Z4230⟩,⟨⟨Z1021,(R Z5755 u100 100),Z1021,Z1021⟩,⟨(R u107 Z2226 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3207 u128 128),(R Z4647 u102 102)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5044,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u120 Z1242 120),Z6014,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u49 Z2496 49),(R Z7295 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3619⟩,⟨⟨(R u90 Z488 90),(R Z5181 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1535,(R Z6260 u16 16),Z1535,Z1535⟩,⟨(R u49 Z2687 49),Z7425,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5383 u100 100) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,(R Z6526 u89 89),Z1853,Z1853⟩,(R u43 Z3007 43),(R Z4288 u103 103)⟩,⟨⟨(R u93 Z1076 93),(R Z5774 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u43 Z2243 43),Z6788,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3321,(R Z4704 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4919 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R (R Z5829 u102 102) u112 112),Z1111,Z1111⟩,⟨(R u45 Z2311 45),(R Z6920 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3432⟩,⟨⟨(R Z273 u8 8),(R Z5073 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u90 (R Z1357 u89 89) 90),Z6088,(R u90 (R Z1357 u89 89) 90),(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u49 Z2529 49),(R Z7325 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3733⟩,⟨⟨(R Z586 u16 16),Z5220,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1602 93),Z6334,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u23 Z2802 23),(R (R Z7629 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z4116⟩,⟨⟨(R u91 Z971 91),(R Z5466 u103 103),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6586,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3101 u128 128),(R Z4554 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4951,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R Z5856 u112 112),Z1142,Z1142⟩,⟨(R u45 Z2330 45),Z6962,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R Z5100 u78 78),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R (R Z1437 u26 26) u27 27),Z6136,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u49 Z2579 49),(R (R Z7344 u16 16) u89 89),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩,⟨⟨(R u109 Z659 109),(R (R Z5293 u103 103) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6386,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2898 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩,(R Z4183 u78 78)⟩,⟨⟨Z1002,(R Z5494 u112 112),Z1002,Z1002⟩,⟨(R u43 Z2212 43),Z6674,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4592 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5022 u100 100) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1167 23),Z5976,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7063 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3560⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5165 u78 78) u102 102) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1458,Z6218,Z1458,Z1458⟩,⟨Z2652,(R Z7389 u16 16),Z2652,Z2652⟩,Z3849⟩,⟨⟨Z772,Z5321,Z772,Z772⟩,⟨Z1751,Z6480,Z1751,Z1751⟩,(R u90 Z2979 90),(R Z4234 u112 112)⟩,⟨⟨Z1026,(R Z5760 u100 100),Z1026,Z1026⟩,⟨(R u107 Z2230 107),(R Z6764 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211,(R Z4664 u103 103)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5049 u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z6022,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u113 Z2506 113),(R Z7302 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3637⟩,⟨⟨(R u90 Z505 90),(R (R Z5186 u78 78) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1544 u26 26) u29 29),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u113 Z2714 113),Z7457,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩,⟨⟨(R Z904 u26 26),(R (R Z5392 u102 102) u112 112),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R Z1863 u40 40),Z6536,(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u107 Z3031 107),Z4305⟩,⟨⟨Z1095,(R Z5781 u112 112),Z1095,Z1095⟩,⟨(R u43 Z2247 43),Z6801,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3325,(R Z4708 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z5837 u102 102),Z1115,Z1115⟩,⟨(R u109 Z2315 109),(R Z6925 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3452⟩,⟨⟨Z300,(R (R Z5081 u78 78) u103 103),Z300,Z300⟩,⟨(R u91 Z1394 91),(R (R Z6100 u64 64) u128 128),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u113 Z2549 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3759⟩,⟨⟨(R Z591 u16 16),(R Z5270 u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z6342,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u120 Z2818 120),(R (R Z7651 u64 64) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4150 u78 78)⟩,⟨⟨Z990,Z5471,Z990,Z990⟩,⟨Z2155,Z6594,Z2155,Z2155⟩,Z3105,(R Z4558 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4961 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1147,(R Z5866 u112 112),Z1147,Z1147⟩,⟨(R u45 Z2334 45),Z6978,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5150 u78 78) u103 103),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 (R u90 Z1443 90) 91),Z6162,(R u91 (R u90 Z1443 90) 91),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R u113 Z2605 113),(R Z7357 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3810⟩,⟨⟨Z677,Z5301,Z677,Z677⟩,⟨(R Z1673 u128 128),(R (R Z6398 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨Z2946,(R (R Z7775 u64 64) u128 128),Z2946,Z2946⟩,Z4192⟩,⟨⟨Z1006,(R Z5500 u112 112),Z1006,Z1006⟩,⟨(R u43 Z2217 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3179 u64 64),(R (R Z4604 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5030 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1203 23),Z5990,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7174 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3598⟩,⟨⟨Z459,(R (R Z5171 u78 78) u102 102),Z459,Z459⟩,⟨(R u93 Z1507 93),(R (R Z6230 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u120 Z2661 120),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3860⟩,⟨⟨(R u72 Z808 72),Z5326,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1778 u100 100) u102 102),(R Z6494 u89 89),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,(R u90 Z2987 90),Z4243⟩,⟨⟨Z1030,(R Z5765 u102 102),Z1030,Z1030⟩,⟨(R u107 Z2235 107),(R Z6769 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3236 u64 64),(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5056,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1344 90),Z6034,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u113 Z2511 113),(R Z7308 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3654⟩,⟨⟨(R u43 Z525 43),Z5193,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z6300,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨Z2731,Z7489,Z2731,Z2731⟩,Z3885⟩,⟨⟨(R Z908 u26 26),(R Z5402 u103 103),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1962,Z6552,Z1962,Z1962⟩,(R u107 (R u91 Z3041 91) 107),Z4329⟩,⟨⟨Z1099,Z5788,Z1099,Z1099⟩,⟨(R u43 Z2251 43),Z6839,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3352,Z4729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4935,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R (R Z5844 u103 103) u112 112),Z1126,Z1126⟩,⟨(R u109 Z2321 109),(R Z6930 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3460⟩,⟨⟨(R u72 Z328 72),(R Z5086 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u91 (R Z1408 u89 89) 91),Z6116,(R u91 (R Z1408 u89 89) 91),(R u91 (R Z1408 u89 89) 91)⟩,⟨(R u113 Z2553 113),(R Z7335 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3763⟩,⟨⟨Z614,Z5275,Z614,Z614⟩,⟨Z1626,Z6356,Z1626,Z1626⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z7672 u64 64) u128 128),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨Z994,(R Z5482 u102 102),Z994,Z994⟩,⟨Z2178,Z6620,Z2178,Z2178⟩,(R u45 Z3119 45),(R Z4564 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5012 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1152 23),Z5918,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 Z2338 45),Z7005,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3522⟩,⟨⟨(R u72 Z396 72),(R Z5155 u78 78),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u91 Z1448 91),Z6174,(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨Z2626,(R Z7365 u16 16),Z2626,Z2626⟩,Z3816⟩,⟨⟨(R Z694 u16 16),(R Z5306 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6440,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2960,(R (R Z7795 u64 64) u128 128),Z2960,Z2960⟩,(R Z4220 u100 100)⟩,⟨⟨Z1012,Z5507,Z1012,Z1012⟩,⟨(R u43 Z2222 43),(R (R Z6698 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3184 u64 64),(R (R Z4632 u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5037 u103 103) u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1238,Z5998,Z1238,Z1238⟩,⟨(R u49 Z2490 49),(R Z7183 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩,⟨⟨(R Z480 u26 26),(R (R Z5176 u78 78) u103 103),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 (R Z1517 u89 89) 93),(R Z6246 u16 16),(R u93 (R Z1517 u89 89) 93),(R u93 (R Z1517 u89 89) 93)⟩,⟨(R Z2678 u100 100),Z7411,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5376,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1782 u102 102),(R Z6514 u89 89),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u90 Z2992 90),Z4254⟩,⟨⟨Z1040,(R (R Z5769 u103 103) u112 112),Z1040,Z1040⟩,⟨(R u107 Z2239 107),(R Z6777 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3261 u128 128),(R Z4697 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5064 u78 78) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1349 90),Z6044,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u113 Z2518 113),(R Z7315 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3677⟩,⟨⟨(R u107 Z547 107),(R Z5203 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1560,Z6310,Z1560,Z1560⟩,⟨(R Z2757 u56 56),(R (R Z7538 u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4053⟩,⟨⟨(R u90 Z923 90),Z5407,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1969 u40 40),Z6562,(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z3052,(R Z4341 u103 103)⟩,⟨⟨Z1103,(R Z5816 u100 100),Z1103,Z1103⟩,⟨(R u107 Z2278 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3372,(R Z4905 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22181 ok22181)
