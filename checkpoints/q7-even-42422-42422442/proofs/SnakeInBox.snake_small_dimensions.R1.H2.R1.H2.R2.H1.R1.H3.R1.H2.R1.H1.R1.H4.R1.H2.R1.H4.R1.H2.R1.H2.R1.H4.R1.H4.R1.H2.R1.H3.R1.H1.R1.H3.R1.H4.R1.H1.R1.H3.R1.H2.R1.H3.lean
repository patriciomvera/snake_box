import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s25174 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 1144013272942362676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 936839992696242214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856929871)) (node (node (lf 92918464454791) (lf 918841536971112478) (lf 92918464454791) (lf 92918464454791)) (node (lf 104465014505614) (lf 9298023804341949300790) (lf 104465014505614) (lf 104465014505614)) (node (lf 64327135043605) (lf 8560226089090658467876) (lf 64327135043605) (lf 64327135043605)) (lf 16980549813)) (node (node (lf 44531361898509) (lf 1135020368882270286) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986125593821334) (lf 1152998479547695112) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832771233) (lf 1153061709118619886)) (node (node (lf 1269787) (lf 1144008873956327454) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 140746883989516) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 3244331))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 918844286689706056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 130852622024752) (lf 1695823) (lf 1695823)) (lf 9372026984762366017742)) (node (node (lf 5033287691) (lf 105564659540032) (lf 5033287691) (lf 5033287691)) (node (lf 11289920813158069854242) (lf 7600959383852160712768) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 581655) (lf 1062963868517138480) (lf 581655) (lf 581655)) (lf 17114783987)) (node (node (lf 114908697059465) (lf 7084306408210998558736) (lf 114908697059465) (lf 114908697059465)) (node (lf 137451705614506) (lf 1071944681372106760) (lf 137451705614506) (lf 137451705614506)) (lf 1925349) (lf 17249050817)) (node (node (lf 10551960982613777367054) (lf 8855301933377975222302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 7674584203072756809742) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 3277117))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1144030865128407124) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 1044942876427747396) (lf 44535523155985) (lf 44535523155985)) (lf 141303419363565)) (node (node (lf 112711552835723) (lf 954870335600754742) (lf 112711552835723) (lf 112711552835723)) (node (lf 3557187621) (lf 9298239982621621616704) (lf 3557187621) (lf 3557187621)) (node (lf 1007691) (lf 8781695128555888640080) (lf 1007691) (lf 1007691)) (lf 8523833451)) (node (node (lf 12013723795) (lf 9297969740255699828752) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 1044909887320358920) (lf 12953575607) (lf 12953575607)) (lf 7047258149) (lf 3195149)) (node (node (lf 1368227) (lf 864785697729937448) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 1098966279941685268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091) (lf 3457353))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 9298059832039456702516) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 747687701855387684) (lf 14027432137) (lf 14027432137)) (lf 16846315699)) (node (node (lf 9731956871) (lf 1080969471201902627) (lf 9731956871) (lf 9731956871)) (node (lf 134152566636692) (lf 9372081028500401651824) (lf 134152566636692) (lf 134152566636692)) (lf 6241820749) (lf 9445872513900345131228)) (node (node (lf 3691241495) (lf 9371900831738748370960) (lf 3691241495) (lf 3691241495)) (node (lf 4362592313) (lf 1153055654153191432) (lf 4362592313) (lf 4362592313)) (lf 15369543845) (lf 3359007)) (node (node (lf 8412526040113757855906) (lf 7822284270745919422504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302231115) (lf 8707800032884510294036) (lf 5302231115) (lf 5302231115)) (lf 132507057823917) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3260771) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 927841590339813430) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 140748629737510) (lf 130306155323589) (lf 130306155323589)) (lf 69826438324303)) (node (node (lf 110510650499205) (lf 1134996726899245086) (lf 110510650499205) (lf 110510650499205)) (node (lf 130854635749518) (lf 7822338321638029361206) (lf 130854635749518) (lf 130854635749518)) (node (lf 102762974726246480931749908) (lf 91263223595046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104664461525)) (node (node (lf 26939175837705) (lf 1135039055815114787) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655861) (lf 666607515399782408) (lf 3825655861) (lf 3825655861)) (lf 14765654176) (lf 1148555360443678910)) (node (node (lf 2080595987) (lf 7822230222052832739358) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 1153029266142167052) (lf 117111747322053) (lf 117111747322053)) (lf 62129453998121) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 1144024268058640456) (lf 57727649128457) (lf 57727649128457)) (node (lf 100948774286038799349235726) (lf 1098976176351641650) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856946225)) (node (node (lf 13624254603) (lf 116561320181844) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 7600977398250670227520) (lf 100617462112403) (lf 100617462112403)) (node (lf 2023623) (lf 1071984262045827120) (lf 2023623) (lf 2023623)) (lf 16577781943)) (node (node (lf 114909770817677) (lf 819749699845537808) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126004372394033306) (lf 738665108900970504) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1925351) (lf 17248952513)) (node (node (lf 855771900802187406) (lf 9298059819944828796958) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15503794375) (lf 8781587005880947834894) (lf 15503794375) (lf 15503794375)) (lf 16175145129) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 1342130965958639626) (lf 7084369478396991160372) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843418185) (lf 1044949473497514064) (lf 62127843418185) (lf 62127843418185)) (lf 132507057856721)) (node (node (lf 112711552835717) (lf 1135014320695902262) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639445) (lf 9298113886230101524552) (lf 3825639445) (lf 3825639445)) (node (lf 1810643) (lf 1153052360450097232) (lf 1810643) (lf 1810643)) (lf 2072827)) (node (node (lf 696341) (lf 9297978747454954586128) (lf 696341) (lf 696341)) (node (lf 12953575607) (lf 1044909887320424456) (lf 12953575607) (lf 12953575607)) (lf 7852564549) (lf 3440913)) (node (node (lf 10773348927599102173218) (lf 1135001675372658728) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455614601) (lf 1153011674492731412) (lf 114912455614601) (lf 114912455614601)) (lf 16040943787) (lf 3391821))) (node (node (node (lf 11208417415) (lf 954870333050617872) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 9298086853637220974644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579089) (lf 1153014974101405732) (lf 132505178579089) (lf 132505178579089)) (lf 68727329300565)) (node (node (lf 13892722831) (lf 1135012670153392192) (lf 13892722831) (lf 13892722831)) (node (lf 34638441930791) (lf 950373879711924232) (lf 34638441930791) (lf 34638441930791)) (lf 761933) (lf 1139548161054703836)) (node (node (lf 12282224791) (lf 6715371534432717832222) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047669808) (lf 7231790286609372577804) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047274535) (lf 3490079)) (node (node (lf 1368103) (lf 7822320299542938452008) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 747687708834709540) (lf 15772262603) (lf 15772262603)) (lf 139104127590605) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1144014372453990454) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 1071950180540858410) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735783)) (node (node (lf 900799099506311300) (lf 864783498371137576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695639569) (lf 9298086854736732602422) (lf 62125695639569) (lf 62125695639569)) (node (lf 990909030104334484) (lf 140748628885542) (lf 990909030104334484) (lf 990909030104334484)) (lf 9298262528114529304756)) (node (node (lf 10035389073414974177288) (lf 1144046259834699888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543157) (lf 738678308946083848) (lf 4362543157) (lf 4362543157)) (lf 843877) (lf 2105599)) (node (node (lf 1269907) (lf 7527091324072197799966) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 1153002877996924942) (lf 117111478853765) (lf 117111478853765)) (lf 13282160193960214593576) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3277173) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 1135019267827138636) (lf 128104447402121) (lf 128104447402121)) (node (lf 1071971074416656582) (lf 127554087092280) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129722695761)) (node (node (lf 7453250302387237781643) (lf 864790095440904244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602810945683) (lf 9371864829330008408128) (lf 133602810945683) (lf 133602810945683)) (node (lf 5973385289) (lf 1098976173398360114) (lf 5973385289) (lf 5973385289)) (lf 17248985321)) (node (node (lf 936836693155233932) (lf 927836090902626320) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1024053) (lf 1153011673687425032) (lf 1024053) (lf 1024053)) (lf 1990891) (lf 3285391)) (node (node (lf 12953329823) (lf 9298086841542593069086) (lf 12953329823) (lf 12953329823)) (node (lf 8486430125394151096454) (lf 87970862727188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1925227) (lf 3178821))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 7379562419573154644020) (lf 15772000427) (lf 15772000427)) (node (lf 114912858317001) (lf 140751448309840) (lf 114912858317001) (lf 114912858317001)) (lf 1085498367919587536)) (node (node (lf 918828891447050372) (lf 918839888039215168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852171285) (lf 8855392030659290234956) (lf 7852171285) (lf 7852171285)) (node (lf 1728715) (lf 1153052362329145452) (lf 1728715) (lf 1728715)) (lf 2056435)) (node (node (lf 98966046916740) (lf 7822284257551779889168) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 8560226073697495678984) (lf 17114325175) (lf 17114325175)) (lf 16443580645) (lf 3424537)) (node (node (lf 99517413531813) (lf 8855247895680004816936) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 1153019371074240532) (lf 128106595131529) (lf 128106595131529)) (lf 13429734148749317144652) (lf 3539277))) (node (node (node (lf 4899020807) (lf 1135014318145765392) (lf 4899020807) (lf 4899020807)) (node (lf 16040419495) (lf 9298239976024551850036) (lf 16040419495) (lf 16040419495)) (node (lf 16174948497) (lf 140748494602276) (lf 16174948497) (lf 16174948497)) (lf 13724936101521842143284)) (node (node (lf 10671480967) (lf 918844288233209928) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 116009618112550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2072797) (lf 69826975227967)) (node (node (lf 3825377289) (lf 819749700785061918) (lf 3825377289) (lf 3825377289)) (node (lf 140750441922720) (lf 87970325856268) (lf 140750441922720) (lf 140750441922720)) (lf 6912794663) (lf 3227941)) (node (node (lf 12282306727) (lf 9298086847040151207976) (lf 12282306727) (lf 12282306727)) (node (lf 8634004080183119200394) (lf 90170691354660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9298240007368016167116) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 954868685662224448) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707800064226900869260) (lf 107762877497392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718443)) (node (node (lf 900812294115631236) (lf 100067102187574) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1369155863667154960) (lf 9298239977124063477814) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 974937) (lf 127550328602672) (lf 974937) (lf 974937)) (lf 2023667)) (node (node (lf 79724190736521) (lf 7084261372214724771856) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819259563) (lf 87970057486344) (lf 12819259563) (lf 12819259563)) (lf 942183) (lf 2105597)) (node (node (lf 1279072873453092876) (lf 7379562407478526738462) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 7822338331541218279556) (lf 1044923084010487822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257865) (lf 3211577))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 1135020367338766414) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071970524325265550) (lf 17181179960) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13577312605488510992464)) (node (node (lf 5167521805) (lf 1144021519816441908) (lf 5167521805) (lf 5167521805)) (node (lf 8929043885775664726162) (lf 9371873836529263165504) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778315) (lf 140753326932024) (lf 778315) (lf 778315)) (lf 17181884648)) (node (node (lf 3422773267) (lf 1144008873016803344) (lf 3422773267) (lf 3422773267)) (node (lf 69823350956087) (lf 1153012773199069192) (lf 69823350956087) (lf 69823350956087)) (lf 1990819) (lf 3514795)) (node (node (lf 319523) (lf 9298239963929923944478) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 936836693356052500) (lf 57729259970569) (lf 57729259970569)) (lf 7449960523) (lf 3293511))) (node (node (node (lf 4765048839) (lf 810727101253836816) (lf 4765048839) (lf 4765048839)) (node (lf 1925291) (lf 8855301945472603127860) (lf 1925291) (lf 1925291)) (node (lf 114912858284177) (lf 1071986464424575084) (lf 114912858284177) (lf 114912858284177)) (lf 1990771)) (node (node (lf 9961593089371192508422) (lf 927847081589628992) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702322458773) (lf 9298113889528636407886) (lf 134702322458773) (lf 134702322458773)) (lf 1663131) (lf 8389615725)) (node (node (lf 116560313360516) (lf 7822320286348798918672) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819292319) (lf 1153035862943596552) (lf 12819292319) (lf 12819292319)) (lf 15906676933) (lf 3391773)) (node (node (lf 125906229469349) (lf 9297978760649094119464) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044945627757707400) (lf 140747420925972) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127639757) (lf 3457359))) (node (node (node (lf 4899086345) (lf 878300893987373086) (lf 4899086345) (lf 4899086345)) (node (lf 12819161231) (lf 7527136373262611120182) (lf 12819161231) (lf 12819161231)) (node (lf 1728707) (lf 1044925280483213348) (lf 1728707) (lf 1728707)) (lf 139104664576213)) (node (node (lf 7600770206283894702214) (lf 954875282128011340) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135801968418983) (lf 720652915320127496) (lf 135801968418983) (lf 135801968418983)) (lf 778319) (lf 14093884494345342271550)) (node (node (lf 1261056277933637652) (lf 927836091842150430) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1614019) (lf 1044923083876270092) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 3211559)) (node (node (lf 12282290311) (lf 864790096044884020) (lf 12282290311) (lf 12282290311)) (node (lf 44535388872717) (lf 1098968479770247204) (lf 44535388872717) (lf 44535388872717)) (lf 9298226494919463764140) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 864791195556511798) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 1044926383753330726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826572574823)) (node (node (lf 110510650499207) (lf 954870333990141982) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782310) (lf 9371810780636921724982) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762974726248130400632900) (lf 1153049058962374692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547861)) (node (node (lf 26939175854089) (lf 1080980471888609364) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220062870) (lf 720654014831771656) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 17248788641) (lf 1153061709118619838)) (node (node (lf 253979) (lf 7084360459103108497438) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 936825693676175372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959) (lf 3260715))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 954873083708735560) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806791) (lf 134151156957232) (lf 61028331806791) (lf 61028331806791)) (lf 1974385)) (node (node (lf 9597722763) (lf 107215270019136) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 8855337980866691924032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974871) (lf 1071971067906097200) (lf 974871) (lf 974871)) (lf 16577880247)) (node (node (lf 114909770817679) (lf 7822176171160722800656) (lf 114909770817679) (lf 114909770817679)) (node (lf 137451705614490) (lf 1098966279136378888) (lf 137451705614490) (lf 137451705614490)) (lf 1990885) (lf 2105585)) (node (node (lf 88521357582479) (lf 9298023791147809767454) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302198343) (lf 936826793187737614) (lf 5302198343) (lf 5302198343)) (lf 15638241449) (lf 3326269))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 163830118498314) (lf 1135039059036438640) (lf 163830118498314) (lf 163830118498314)) (node (lf 62127843434569) (lf 1062957274937262148) (lf 62127843434569) (lf 62127843434569)) (lf 141303419363561)) (node (node (lf 95117487743109) (lf 1080963977066709046) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557187605) (lf 9372026958916594040896) (lf 3557187605) (lf 3557187605)) (node (lf 614427) (lf 1153049061915164752) (lf 614427) (lf 614427)) (lf 17114833147)) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 140746615554056) (lf 1581247) (lf 1581247)) (lf 7852630117) (lf 3244301)) (node (node (lf 1400995) (lf 918828893258481704) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 738671706507608084) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726059) (lf 3539273))) (node (node (node (lf 10134610055) (lf 900827137522073616) (lf 10134610055) (lf 10134610055)) (node (lf 95119165653132) (lf 7822338320538517733428) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724066449) (lf 8560036937906308562980) (lf 114912724066449) (lf 114912724066449)) (lf 9224480056519836713138)) (node (node (lf 113809185431687) (lf 1080969474624847936) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 630578720192692232) (lf 1499191) (lf 1499191)) (lf 8389369941) (lf 1153060609606975724)) (node (node (lf 10671546515) (lf 9298239956233342550032) (lf 10671546515) (lf 10671546515)) (node (lf 4362592305) (lf 720654015100207116) (lf 4362592305) (lf 4362592305)) (lf 9003074085041038983332) (lf 3408159)) (node (node (lf 8412490009117514285188) (lf 8855301938875533361192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7181279307) (lf 8781587009179482718228) (lf 7181279307) (lf 7181279307)) (lf 139104396091597) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 954863188104085558) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 93469226172458) (lf 114912724033677) (lf 114912724033677)) (lf 69826438291535)) (node (node (lf 110512261111941) (lf 1134993975838007326) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176328683662) (lf 8855355989767643299894) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 134705007206549) (lf 1044926379994775590) (lf 134705007206549) (lf 134705007206549)) (lf 139104664461493)) (node (node (lf 44531361882121) (lf 1135039058432458864) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558569) (lf 7231790284410349322248) (lf 35737953558569) (lf 35737953558569)) (lf 17181671584) (lf 17249067261)) (node (node (lf 10671579283) (lf 9297969747952281223198) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 8707800028486463782924) (lf 125907840344261) (lf 125907840344261)) (lf 13282160193960349040680) (lf 3162419))) (node (node (node (lf 1089541) (lf 3178869) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 927853684967718988) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 104464342564920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856913489)) (node (node (lf 10403045515) (lf 131952939393136) (lf 10403045515) (lf 10403045515)) (node (lf 133602945179827) (lf 7822338327135587500096) (lf 133602945179827) (lf 133602945179827)) (node (lf 1630359) (lf 140753058463792) (lf 1630359) (lf 1630359)) (lf 17249001717)) (node (node (lf 114909770817673) (lf 864785696119324688) (lf 114909770817673) (lf 114909770817673)) (node (lf 532533) (lf 738665109437841416) (lf 532533) (lf 532533)) (lf 1990887) (lf 3187075)) (node (node (lf 855771900802154638) (lf 7822338308443889827870) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512007) (lf 1153051256509267982) (lf 13490512007) (lf 13490512007)) (lf 132506789159081) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 1342130965958639626) (lf 7822239241346715402292) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535388905489) (lf 1062963872007028816) (lf 44535388905489) (lf 44535388905489)) (lf 141303419347153)) (node (node (lf 774698310208405636) (lf 1144021519950659638) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852204085) (lf 9372081006510169096264) (lf 7852204085) (lf 7852204085)) (node (lf 1810635) (lf 1153055658985029712) (lf 1810635) (lf 1810635)) (lf 17114816755)) (node (node (lf 5704687637) (lf 7379562399781945344016) (lf 5704687637) (lf 5704687637)) (node (lf 140200686117047) (lf 140746615619592) (lf 140200686117047) (lf 140200686117047)) (lf 7852564517) (lf 3457297)) (node (node (lf 10773348921001831055364) (lf 1144008874627416104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147913) (lf 855765297221992468) (lf 128106595147913) (lf 128106595147913)) (lf 9224444023324234301610) (lf 3440973))) (node (node (node (lf 13356032135) (lf 1080971122617221136) (lf 13356032135) (lf 13356032135)) (node (lf 129753983254668) (lf 8855392017465150701620) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174948553) (lf 90163711967268) (lf 16174948553) (lf 16174948553)) (lf 68727329169461)) (node (node (lf 10671480971) (lf 1135014321366990912) (lf 10671480971) (lf 10671480971)) (node (lf 65425170178103) (lf 936823495659749384) (lf 65425170178103) (lf 65425170178103)) (lf 1024093) (lf 1153060609204256988)) (node (node (lf 12282159239) (lf 7084306415907579953182) (lf 12282159239) (lf 12282159239)) (node (lf 141300197744801) (lf 7674512144379207122956) (lf 141300197744801) (lf 141300197744801)) (lf 7449927751) (lf 3522847)) (node (node (lf 10846928731713944436742) (lf 9298059825442386935848) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13758980235) (lf 765702107344224292) (lf 13758980235) (lf 13758980235)) (lf 139104127590573) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 900825490133680192) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 97867272699952) (lf 130306960629901) (lf 130306960629901)) (lf 16175194343)) (node (node (lf 7379454313395251101828) (lf 878307491728326696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446929) (lf 8855392018564662329398) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098999269653364884) (lf 936842186350526506) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023543)) (node (node (lf 10035389090457605750796) (lf 1144052854756982908) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825639465) (lf 747685508200841224) (lf 3825639465) (lf 3825639465)) (lf 876645) (lf 17249067201)) (node (node (lf 1269899) (lf 7822239229252087496734) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 87970460073998) (lf 125908377247941) (lf 125908377247941)) (lf 16175145191) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3342709) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 1144026467081896012) (lf 128104447385737) (lf 128104447385737)) (node (lf 936862535504150670) (lf 129753110380600) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129722695729)) (node (node (lf 1155085) (lf 878307492533633076) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 7822347334334842257472) (lf 12282388627) (lf 12282388627)) (node (lf 729173) (lf 140749434191922) (lf 729173) (lf 729173)) (lf 140753999134952)) (node (node (lf 936836693155233928) (lf 954857688666898448) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 173731159212084) (lf 747672308155727880) (lf 173731159212084) (lf 173731159212084)) (lf 1925315) (lf 3293443)) (node (node (lf 12953329809) (lf 8855392005370522796062) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 801728704534691860) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 3227973))) (node (node (node (lf 2617319431) (lf 878288798419763216) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 7527136372163099492404) (lf 11611234443) (lf 11611234443)) (node (lf 14027448525) (lf 1062977066146562152) (lf 14027448525) (lf 14027448525)) (lf 1153054011731837136)) (node (node (lf 918828891648401540) (lf 918841539252813888) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 9298113888429124780108) (lf 99517816152213) (lf 99517816152213)) (lf 2056403) (lf 2056427)) (node (node (lf 116558232961156) (lf 8855301925681393827856) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564831) (lf 8707800026287440527368) (lf 1564831) (lf 1564831)) (lf 15638241477) (lf 3473689)) (node (node (lf 95119098552453) (lf 9297969753449839362088) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 882786895388934164) (lf 128107132035209) (lf 128107132035209)) (lf 13429788191944845590604) (lf 3359055))) (node (node (node (lf 1140924421) (lf 1144021517400522768) (lf 1140924421) (lf 1140924421)) (node (lf 12819193999) (lf 9372026952319524274228) (lf 12819193999) (lf 12819193999)) (node (lf 8855378520966094717072) (lf 801730897383931940) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980549875)) (node (node (lf 113810124955783) (lf 954873085252239432) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104703966975552176150) (lf 14161281072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14832804045) (lf 14093884496544902529118)) (node (node (lf 5973155861) (lf 864785697058848798) (lf 5973155861) (lf 5973155861)) (node (lf 17181450400) (lf 87970325921804) (lf 17181450400) (lf 17181450400)) (lf 16040927463) (lf 3260709)) (node (node (lf 11342766215) (lf 9298113868637915480104) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 936838893184614436) (lf 1679437) (lf 1679437)) (lf 9298240007368016167084) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 1080969475228827712) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 114359947362352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943823)) (node (node (lf 1138699) (lf 107214598930486) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333628944) (lf 9372026953419035902006) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 729111) (lf 17180327984) (lf 729111) (lf 729111)) (lf 2089207)) (node (node (lf 88520417992845) (lf 7822131135164449013776) (lf 88520417992845) (lf 88520417992845)) (node (lf 12013887643) (lf 936836692550746120) (lf 12013887643) (lf 12013887643)) (lf 942187) (lf 17249050817)) (node (node (lf 1302559) (lf 7527136360068471586846) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1062937482520002574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257833) (lf 3178813))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 1144027566593523790) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 936853186835775550) (lf 1712209) (lf 1712209)) (lf 13577312605488510795824)) (node (node (lf 9887797105876965343236) (lf 878307492667850806) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 8855392024062220468288) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 8707800059272789360708) (lf 680011) (lf 680011)) (lf 17181868264)) (node (node (lf 10134659219) (lf 7084360451406527102992) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 7674611221371986198536) (lf 69823350956063) (lf 69823350956063)) (lf 8929278100447367282850) (lf 3547567)) (node (node (lf 352291) (lf 9372080983420424912926) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 1044923084413141012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449960491) (lf 3375433))) (node (node (node (lf 9597689991) (lf 878300893047848976) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 9298023803242437673012) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948559) (lf 140753327358060) (lf 16174948559) (lf 16174948559)) (lf 7852679219)) (node (node (lf 87420906365067) (lf 927848738507571264) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517749035156) (lf 9372081009808703979598) (lf 99517749035156) (lf 99517749035156)) (lf 2056347) (lf 8389566573)) (node (node (lf 1237015) (lf 9298077826646756917264) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 8707908112678497615880) (lf 17114325175) (lf 17114325175)) (lf 15906676901) (lf 3440925)) (node (node (lf 99517413499013) (lf 7379562412976084877352) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044949476249747592) (lf 1153025968144105492) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104127639725) (lf 3490127))) (node (node (node (lf 40134926016521) (lf 864780749256523806) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583335) (lf 7600923349557583544374) (lf 16040583335) (lf 16040583335)) (node (lf 1990867) (lf 1098968476816965668) (lf 1990867) (lf 1990867)) (lf 139104664576181)) (node (node (lf 1187857) (lf 954875284275494988) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 630578718380752904) (lf 855784546461073558) (lf 855784546461073558)) (lf 1040479) (lf 115457101795695841518534718)) (node (node (lf 10330573028832359645192) (lf 954857689606422558) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1630403) (lf 1062937482385784844) (lf 1630403) (lf 1630403)) (lf 16577847527) (lf 3227943)) (node (node (lf 15503646887) (lf 954862088592457780) (lf 15503646887) (lf 15503646887)) (node (lf 59928551661581) (lf 140748495519780) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007367613317292) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 900819992575541302) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886871749) (lf 1062940782262845478) (lf 130305886871749) (lf 130305886871749)) (lf 62129856897103)) (node (node (lf 110512261111943) (lf 1080971123556745246) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853293572238) (lf 8855337975369133785142) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762089264516544363790356) (lf 1153052357497307172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443547829)) (node (node (lf 44531361898505) (lf 1135023667417153620) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 7674485120582419595272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 17248690337) (lf 1153061709118554302)) (node (node (lf 221203) (lf 7379508364282998194206) (lf 221203) (lf 221203)) (node (lf 97926681115941660810297348) (lf 140746884055052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 3178801))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 1080973873275338824) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028197523471) (lf 17181179952) (lf 61028197523471) (lf 61028197523471)) (lf 62129856946281)) (node (node (lf 10403029131) (lf 113261241720910) (lf 10403029131) (lf 10403029131)) (node (lf 11289920812058490978322) (lf 9298059838636526469184) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 103367511432038938879508502) (lf 140751447654448) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783975)) (node (node (lf 88520417976457) (lf 9297915697060171284496) (lf 88520417976457) (lf 88520417976457)) (node (lf 137451705548954) (lf 140748226887688) (lf 137451705548954) (lf 137451705548954)) (lf 1876163) (lf 17248952513)) (node (node (lf 720663361889681550) (lf 9371810767442782191646) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217785703672605851654) (lf 1153029266276384782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108474212521) (lf 3211583))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 163834346430498) (lf 1144046258291196016) (lf 163834346430498) (lf 163834346430498)) (node (lf 44535523123217) (lf 1071964474192019524) (lf 44535523123217) (lf 44535523123217)) (lf 132507192074449)) (node (node (lf 112709673787525) (lf 1080971125167358006) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171315) (lf 9372081002112122585152) (lf 7852171315) (lf 7852171315)) (node (lf 1007643) (lf 8781713142954398154832) (lf 1007643) (lf 1007643)) (lf 16980599027)) (node (node (lf 1220629) (lf 7822239221555506102288) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 7674647250169005228040) (lf 12953575583) (lf 12953575583)) (lf 7315693637) (lf 3162383)) (node (node (lf 1466531) (lf 954857690277511208) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 7231862348601457147924) (lf 128106595147973) (lf 128106595147973)) (lf 16846282987) (lf 3244363))) (node (node (node (lf 11208351879) (lf 918841536031588368) (lf 11208351879) (lf 11208351879)) (node (lf 129753983303844) (lf 9298077846437966217268) (lf 129753983303844) (lf 129753983303844)) (node (lf 16174948557) (lf 1153012775078117412) (lf 16174948557) (lf 16174948557)) (lf 2007157)) (node (node (lf 10671497359) (lf 1080969471201927232) (lf 10671497359) (lf 10671497359)) (node (lf 34638441930803) (lf 116009215262728) (lf 34638441930803) (lf 34638441930803)) (lf 761941) (lf 1153060609606975708)) (node (node (lf 12282159251) (lf 9372080975723843518480) (lf 12282159251) (lf 12282159251)) (node (lf 35738356228145) (lf 1152999579327774732) (lf 35738356228145) (lf 35738356228145)) (lf 1892455) (lf 3440927)) (node (node (lf 8412526037914533249156) (lf 9298023796645367906344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291179273090748661770) (lf 1153052356423565332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104396091565) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 31339370061863) (lf 1080963977670688822) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323533) (lf 93469226237994) (lf 130306155323533) (lf 130306155323533)) (lf 140203907735787)) (node (node (lf 110512261177481) (lf 1135014319085289502) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416572945) (lf 9298077847537477845046) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 140748628820006) (lf 134704470204565) (lf 134704470204565)) (lf 139104664330421)) (node (node (lf 44533509398541) (lf 1135039055815114819) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543159) (lf 7674512142180183867400) (lf 4362543159) (lf 4362543159)) (lf 140752254009504) (lf 17249067261)) (node (node (lf 10671579275) (lf 7084369466302363254814) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 1153035863212032012) (lf 112713432342661) (lf 112713432342661)) (lf 108807456308923179341512744) (lf 3195187))) (node (node (node (lf 872488965) (lf 3195253) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 954875282731991116) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 107762877497400) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856913457)) (node (node (lf 11476787339) (lf 139649520787582) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 8855355995265201438784) (lf 12148170899) (lf 12148170899)) (node (lf 2023575) (lf 1071986461069115440) (lf 2023575) (lf 2023575)) (lf 16577896681)) (node (node (lf 720655664502898824) (lf 900814493138354192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8389140533) (lf 7674584199774221926408) (lf 8389140533) (lf 8389140533)) (lf 1892547) (lf 3219847)) (node (node (lf 855771350710796430) (lf 9298077834343338311710) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503843527) (lf 1153052356020912142) (lf 15503843527) (lf 15503843527)) (lf 15638012073) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 1417387) (lf 8855256909476329340980) (lf 1417387) (lf 1417387)) (node (lf 62127843418129) (lf 1071971071261786192) (lf 62127843418129) (lf 62127843418129)) (lf 141303419314385)) (node (node (lf 918813498284261508) (lf 900825489529700416) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557072917) (lf 7822347340931912024140) (lf 3557072917) (lf 3557072917)) (node (lf 2056413) (lf 8781713156148537688168) (lf 2056413) (lf 2056413)) (lf 17114816747)) (node (node (lf 117110136283283) (lf 7527136352371890192400) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564855) (lf 7674701293364533772296) (lf 1564855) (lf 1564855)) (lf 6778560549) (lf 3375385)) (node (node (lf 88255274414891845003001860) (lf 7084360464600666636328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 936830091722620948) (lf 128107132035269) (lf 128107132035269)) (lf 1941613) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 1134986279256350736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819194023) (lf 9298113875234985246772) (lf 12819194023) (lf 12819194023)) (node (lf 14027399313) (lf 936838887815643172) (lf 14027399313) (lf 14027399313)) (lf 13724936101522781798452)) (node (node (lf 113810124955787) (lf 1144019869408149568) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772698647) (lf 936830091924209684) (lf 31339772698647) (lf 31339772698647)) (lf 1810645) (lf 2089087)) (node (node (lf 819742003734659206) (lf 9297915704756752678942) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953567392) (lf 1153002877862707212) (lf 12953567392) (lf 12953567392)) (lf 7449927719) (lf 3178789)) (node (node (lf 10847144912192706764834) (lf 7822338313941447966760) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13893197963) (lf 90170691289124) (lf 13893197963) (lf 13893197963)) (lf 130307497500845) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 918839888643194944) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 10737877040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114734831)) (node (node (lf 900812293645844612) (lf 1135014319756378152) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369129474381381648) (lf 9298113876334496874550) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1098995421161226388) (lf 104457765847088) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523800631)) (node (node (lf 10035389090457605750792) (lf 1144052856904466556) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543145) (lf 765699906710355976) (lf 4362543145) (lf 4362543145)) (lf 942181) (lf 17249067201)) (node (node (lf 221197) (lf 8855256897381701435422) (lf 221197) (lf 221197)) (node (lf 117111747289221) (lf 87970460139534) (lf 117111747289221) (lf 117111747289221)) (lf 132506789404873) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 954876382243618894) (lf 92919873962120) (lf 92919873962120)) (node (lf 1071971074416656526) (lf 130852622024760) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 62129722499121)) (node (node (lf 5167489035) (lf 927848737702264884) (lf 5167489035) (lf 5167489035)) (node (lf 16308953267) (lf 8855365002464456196160) (lf 16308953267) (lf 16308953267)) (node (lf 729161) (lf 140750239547448) (lf 729161) (lf 729161)) (lf 17181884660)) (node (node (lf 936836693155217544) (lf 1080958478233501712) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1564735) (lf 7674593206973476683784) (lf 1564735) (lf 1564735)) (lf 1925283) (lf 3350935)) (node (node (lf 105563922088080) (lf 9298113863140357341214) (lf 105563922088080) (lf 105563922088080)) (node (lf 40136939708425) (lf 87970862792724) (lf 40136939708425) (lf 40136939708425)) (lf 7315742763) (lf 3260741))) (node (node (node (lf 4764803079) (lf 94568939913232) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 7600923348458071916596) (lf 15772000427) (lf 15772000427)) (node (lf 114912858316945) (lf 1071984265401319528) (lf 114912858316945) (lf 114912858316945)) (lf 1153054011731804368)) (node (node (lf 1171471) (lf 927847081589604387) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 9371900864724097204300) (lf 134702322573477) (lf 134702322573477)) (lf 1728667) (lf 2072701)) (node (node (lf 116560313360530) (lf 9298023783451228373008) (lf 116560313360530) (lf 116560313360530)) (node (lf 2089151) (lf 8781587002582412951560) (lf 2089151) (lf 2089151)) (lf 15638241445) (lf 3522841)) (node (node (lf 125905692598437) (lf 7084369471799921393704) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747652) (lf 936830091722686484) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13429788193594314358860) (lf 3408207))) (node (node (node (lf 4899020805) (lf 94568940027934) (lf 4899020805) (lf 4899020805)) (node (lf 16040583339) (lf 9372080995515052818484) (lf 16040583339) (lf 16040583339)) (node (lf 696403) (lf 9002812838871671652388) (lf 696403) (lf 696403)) (lf 16443662549)) (node (node (lf 13892706439) (lf 1135017070347386952) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 14161281080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16980353237) (lf 14093884496544902398014)) (node (node (lf 1261038683465875464) (lf 900814494077878302) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 565315) (lf 855771899526365196) (lf 565315) (lf 565315)) (lf 16577798375) (lf 3326245)) (node (node (lf 15503532199) (lf 9298239969427482083368) (lf 15503532199) (lf 15503532199)) (node (lf 42336231399437) (lf 1044925284241702948) (lf 42336231399437) (lf 42336231399437)) (lf 8855504637150434525356) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 1135012670757371968) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 127554087092272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718439)) (node (node (lf 2885787659) (lf 105564659515427) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9372080996614564446262) (lf 1466419) (lf 1466419)) (node (lf 974931) (lf 140750642249776) (lf 974931) (lf 974931)) (lf 2023655)) (node (node (lf 114908697059469) (lf 9297870661063897497616) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845791403) (lf 1044923083607834632) (lf 16845791403) (lf 16845791403)) (lf 106994141370981130044981282) (lf 17249050865)) (node (node (lf 10551960965571011592206) (lf 7600923336363444011038) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 1071944681774759950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608430249) (lf 3195197))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 1080980470345105492) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523156041) (lf 140750240350270) (lf 44535523156041) (lf 44535523156041)) (lf 13577312605488242360368)) (node (node (lf 95117487743115) (lf 900827140072210486) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825639475) (lf 9298113881832055013440) (lf 3825639475) (lf 3825639475)) (node (lf 1007699) (lf 1153035866970128452) (lf 1007699) (lf 1007699)) (lf 2056315)) (node (node (lf 10403094675) (lf 7822230214356251344912) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672799) (lf 74770549178376) (lf 69823216672799) (lf 69823216672799)) (lf 7852597349) (lf 3178761)) (node (node (lf 417827) (lf 810742502201393192) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 1062937482922655764) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960235) (lf 3408201))) (node (node (node (lf 10134560903) (lf 878301992559493136) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 9371810779537410097204) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448465) (lf 140753461575790) (lf 14027448465) (lf 14027448465)) (lf 8255365235)) (node (node (lf 9731956875) (lf 954868685058244672) (lf 9731956875) (lf 9731956875)) (node (lf 134152566751396) (lf 9298239993616737894484) (lf 134152566751396) (lf 134152566751396)) (lf 1126020867216195738) (lf 14020088513050675347548)) (node (node (lf 253975) (lf 9298086833846011674640) (lf 253975) (lf 253975)) (node (lf 17114325151) (lf 8781695088973470040072) (lf 17114325151) (lf 17114325151)) (lf 16443547845) (lf 3473693)) (node (node (lf 125906229502117) (lf 7527136365566029725736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249731208) (lf 7674728321559367811092) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 130307900154029) (lf 3539279))) (node (node (node (lf 4899282953) (lf 878307491057238046) (lf 4899282953) (lf 4899282953)) (node (lf 16040386703) (lf 7822284278442500816950) (lf 16040386703) (lf 16040386703)) (node (lf 1728659) (lf 140748494667812) (lf 1728659) (lf 1728659)) (lf 16980549861)) (node (node (lf 9346855575561) (lf 1135019269370642508) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161190) (lf 7231754255613330292744) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 778271) (lf 141304358887615)) (node (node (lf 1261056277933637640) (lf 1080958479173025822) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1663171) (lf 140748226920460) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 3162411)) (node (node (lf 15503515783) (lf 1080962878159061044) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947140) (lf 91270202916902) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999) (lf 3539291))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 918834391085056054) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871693) (lf 1071947981517602854) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574799)) (node (node (lf 92918464454789) (lf 1134993975837745182) (lf 92918464454789) (lf 92918464454789)) (node (lf 130854635782286) (lf 9298059833138968330294) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762974726248130400632852) (lf 1153055656032239652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443416757)) (node (node (lf 44533509398543) (lf 1144030866671910996) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953558581) (lf 1152999579059339272) (lf 35737953558581) (lf 35737953558581)) (lf 17181671632) (lf 1153061708850118846)) (node (node (lf 221195) (lf 7527082316872943042590) (lf 221195) (lf 221195)) (node (lf 97926681115943859833552900) (lf 1153025967607234572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129454227529) (lf 3211569))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 57728186064937) (lf 1135017068803883080) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465414) (lf 97867272749106) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946257)) (node (node (lf 11476770955) (lf 116559776604244) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 9371846814931498893376) (lf 12282405043) (lf 12282405043)) (node (lf 2023635) (lf 1062977062656868400) (lf 2023635) (lf 2023635)) (lf 17114783927)) (node (node (lf 114908697043081) (lf 810742500590780432) (lf 114908697043081) (lf 114908697043081)) (node (lf 137450900242586) (lf 6125057697579801018376) (lf 137450900242586) (lf 137450900242586)) (lf 1876131) (lf 2105537)) (node (node (lf 855771900802187414) (lf 7822320294045380313118) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13893181639) (lf 8707800029585975410702) (lf 13893181639) (lf 13893181639)) (lf 16175145161) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1342130965958639626) (lf 1144052855360962684) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434513) (lf 140750643003460) (lf 62127843434513) (lf 62127843434513)) (lf 141303419347177)) (node (node (lf 112711552868493) (lf 1135007172595253302) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639461) (lf 7822338331533634011208) (lf 3825639461) (lf 3825639461)) (node (lf 104576584825608356753915930) (lf 1153051260938453072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980599019)) (node (node (lf 434197) (lf 8855256889685120040976) (lf 434197) (lf 434197)) (node (lf 17114341567) (lf 936823494652919816) (lf 17114341567) (lf 17114341567)) (lf 7315693605) (lf 3375377)) (node (node (lf 10773132748219717271556) (lf 1080958479844114472) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035271) (lf 9002749779680795328532) (lf 128107132035271) (lf 128107132035271)) (lf 16040943819) (lf 3375437))) (node (node (node (lf 13355835527) (lf 954852740864573456) (lf 13355835527) (lf 13355835527)) (node (lf 129753983303820) (lf 7822347327737772490804) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027432081) (lf 7674611236765148987428) (lf 14027432081) (lf 14027432081)) (lf 68727329415253)) (node (node (lf 113810124972175) (lf 1080971125838446656) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772796967) (lf 936823494854443016) (lf 31339772796967) (lf 31339772796967)) (lf 8389369933) (lf 1153060609606910172)) (node (node (lf 10671546503) (lf 774711505487986718) (lf 10671546503) (lf 10671546503)) (node (lf 4362543153) (lf 720657313635139596) (lf 4362543153) (lf 4362543153)) (lf 7449944167) (lf 3473695)) (node (node (lf 8412526040113556504708) (lf 9371810772940340330536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 1153055654958497812) (lf 13893214411) (lf 13893214411)) (lf 132507057627309) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1135007173199233078) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306960629957) (lf 936842191719497770) (lf 130306960629957) (lf 130306960629957)) (lf 16175194347)) (node (node (lf 756683911430455428) (lf 1144021518340046878) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446953) (lf 8855364996966898057270) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098999269653364932) (lf 1044926379994841126) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 134705544077493)) (node (node (lf 44533509398537) (lf 1135039060579942512) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655849) (lf 8781316786604770230280) (lf 3825655849) (lf 3825655849)) (lf 17181573280) (lf 17249067249)) (node (node (lf 1302683) (lf 7379517371482252951582) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 1153051256375050252) (lf 125908377215173) (lf 125908377215173)) (lf 13282160193960348811304) (lf 3227955))) (node (node (node (lf 2483101701) (lf 3228021) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 1080976072298594380) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 114359947362360) (lf 131405532717199) (lf 131405532717199)) (lf 62129856716849)) (node (node (lf 13624270987) (lf 139651064365182) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 9298077853035035983936) (lf 16308936883) (lf 16308936883)) (node (lf 135254024700054) (lf 140753461166128) (lf 135254024700054) (lf 135254024700054)) (lf 17249001705)) (node (node (lf 936828446616682632) (lf 918828891647868944) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1024065) (lf 8560027915313891016712) (lf 1024065) (lf 1024065)) (lf 1892515) (lf 3252619)) (node (node (lf 10805829777) (lf 7822347315643144585246) (lf 10805829777) (lf 10805829777)) (node (lf 13893165191) (lf 738678309751390228) (lf 13893165191) (lf 13893165191)) (lf 8855486620552901755048) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 9297978767246163886132) (lf 11611234443) (lf 11611234443)) (node (lf 62127843385361) (lf 1098992669026058320) (lf 62127843385361) (lf 62127843385361)) (lf 1153054011731837160)) (node (node (lf 918828891648401546) (lf 900827140743299136) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852171301) (lf 9298086866831360507980) (lf 7852171301) (lf 7852171301)) (node (lf 1810587) (lf 1153052362060709992) (lf 1810587) (lf 1810587)) (lf 2089211)) (node (node (lf 117110136283269) (lf 7600923328666862616592) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292319) (lf 7674728314962298044424) (lf 12819292319) (lf 12819292319)) (lf 15906709733) (lf 3408153)) (node (node (lf 10773348927598900822020) (lf 7600869298665473605672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 140747420860436) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930637) (lf 3490125))) (node (node (node (lf 1122313) (lf 1134986279256612880) (lf 1122313) (lf 1122313)) (node (lf 11476983951) (lf 9371900851529957670964) (lf 11476983951) (lf 11476983951)) (node (lf 132505178546321) (lf 1044925280483147812) (lf 132505178546321) (lf 132505178546321)) (lf 112434676543674628493180980)) (node (node (lf 13892706443) (lf 1144021520621748288) (lf 13892706443) (lf 13892706443)) (node (lf 34638307680295) (lf 140751649538068) (lf 34638307680295) (lf 34638307680295)) (lf 1810637) (lf 69827243728959)) (node (node (lf 3825393673) (lf 810742501530304542) (lf 3825393673) (lf 3825393673)) (node (lf 17181450430) (lf 747685508469276684) (lf 17181450430) (lf 17181450430)) (lf 7986798631) (lf 3195173)) (node (node (lf 10847144904496058220550) (lf 9298077839840896450600) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772246155) (lf 801730904363253796) (lf 15772246155) (lf 15772246155)) (lf 139104127393965) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 927847087897952320) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 104464342564912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194319)) (node (node (lf 900812294115631238) (lf 1144021519011135528) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1369155863667154984) (lf 9371900852629469298742) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9003002017000365523092) (lf 114354578456624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798732086116386390070)) (node (node (lf 10035389090457605734408) (lf 774706006990241808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11511056563710617616424) (lf 87970057420808) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 876647) (lf 17249050865)) (node (node (lf 172045) (lf 9297978755151535980574) (lf 172045) (lf 172045)) (node (lf 8412670172896167502018) (lf 936836692953399310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789404841) (lf 3178809))) (node (node (node (lf 4630683653) (lf 3277175) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580068) (lf 1080977171810222158) (lf 127554691580068) (lf 127554691580068)) (node (lf 1071971074416623758) (lf 134151156957240) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129454063665)) (node (node (lf 1140957189) (lf 1080971125033140276) (lf 1140957189) (lf 1140957189)) (node (lf 133602945163411) (lf 9298086860234290741312) (lf 133602945163411) (lf 133602945163411)) (node (lf 1007709) (lf 1062963868517138488) (lf 1007709) (lf 1007709)) (lf 16510779624)) (node (node (lf 3422724115) (lf 1135001673762045968) (lf 3422724115) (lf 3422724115)) (node (lf 35738356211743) (lf 8560036922513145774088) (lf 35738356211743) (lf 35738356211743)) (lf 1990851) (lf 3449251)) (node (node (lf 303139) (lf 9371900839435329765406) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 882793497827508244) (lf 44535120437257) (lf 44535120437257)) (lf 8255299691) (lf 3293509))) (node (node (node (lf 2617368583) (lf 107213927612432) (lf 2617368583) (lf 2617368583)) (node (lf 1400971) (lf 7822284277342989189172) (lf 1400971) (lf 1400971)) (node (lf 14027448521) (lf 140753058922600) (lf 14027448521) (lf 14027448521)) (lf 1153054011597586640)) (node (node (lf 43432789811215) (lf 927847087293972544) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573461) (lf 9372081008709192351820) (lf 134702322573461) (lf 134702322573461)) (lf 2056395) (lf 8389615733)) (node (node (lf 954862087049461892) (lf 9371810759746200797200) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325151) (lf 9002947931467330224136) (lf 17114325151) (lf 17114325151)) (lf 16443613413) (lf 3375389)) (node (node (lf 99517145063557) (lf 8855256902879259574312) (lf 99517145063557) (lf 99517145063557)) (node (lf 936859236700815496) (lf 1098959680723943444) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507057873069) (lf 3440975))) (node (node (node (lf 2751602697) (lf 107213927727134) (lf 2751602697) (lf 2751602697)) (node (lf 16040419471) (lf 7379562420672666271798) (lf 16040419471) (lf 16040419471)) (node (lf 1745107) (lf 1153019372147982372) (lf 1745107) (lf 1745107)) (lf 16443662517)) (node (node (lf 13892837519) (lf 1144024269602144328) (lf 13892837519) (lf 13892837519)) (node (lf 100617327796375) (lf 17181597744) (lf 100617327796375) (lf 100617327796375)) (lf 16980353229) (lf 14093884496544365527102)) (node (node (lf 1261056275651919880) (lf 918828892587393054) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 614467) (lf 936836692819181580) (lf 614467) (lf 614467)) (lf 15638257863) (lf 3162407)) (node (node (lf 100616656707719) (lf 9372080988917983051816) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 1071946882005975076) (lf 59928820162629) (lf 59928820162629)) (lf 9298240007368015970476) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 1144019870012129344) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898083468) (lf 129753110380592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040911055)) (node (node (lf 2885804043) (lf 105564660326464) (lf 2885804043) (lf 2885804043)) (node (lf 11289650596080848748562) (lf 7527172407557188288576) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 974919) (lf 1044949469739221040) (lf 974919) (lf 974919)) (lf 2023607)) (node (node (lf 88520417992841) (lf 774711504548462608) (lf 88520417992841) (lf 88520417992841)) (node (lf 104465551409306) (lf 1062937482117349384) (lf 104465551409306) (lf 104465551409306)) (lf 1892581) (lf 141304224686273)) (node (node (lf 10551960982613777399830) (lf 7822284265248361283614) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 140748226936846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175145189) (lf 3244349))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 127554691563656) (lf 1135023665873649748) (lf 127554691563656) (lf 127554691563656)) (node (lf 62127843434573) (lf 936856485370658884) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107241)) (node (node (lf 112709673787531) (lf 918841538581725238) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864371) (lf 9371900858127027437632) (lf 64325255864371) (lf 64325255864371)) (node (lf 679963) (lf 8707908152260916215888) (lf 679963) (lf 679963)) (lf 8523849851)) (node (node (lf 12013707411) (lf 8855247882485865283600) (lf 12013707411) (lf 12013707411)) (node (lf 1432213955031851062) (lf 936823494652854280) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 7047258181) (lf 3178765)) (node (node (lf 1351843) (lf 819749701456150568) (lf 1351843) (lf 1351843)) (node (lf 99135754527523827993837576) (lf 1071944682177413140) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16846266603) (lf 3424585))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 7822320306140008218676) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595473) (lf 747687701318516772) (lf 132505178595473) (lf 132505178595473)) (lf 16443662515)) (node (node (lf 113809185431691) (lf 954870336271843392) (lf 113809185431691) (lf 113809185431691)) (node (lf 134152566751380) (lf 9372081013107238862932) (lf 134152566751380) (lf 134152566751380)) (lf 1810525) (lf 141304224719085)) (node (node (lf 450583) (lf 9298113855443775946768) (lf 450583) (lf 450583)) (node (lf 1581121) (lf 1153051256106614792) (lf 1581121) (lf 1581121)) (lf 16443547813) (lf 3522845)) (node (node (lf 125905692565637) (lf 7600923341861002149928) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1153029266679037972) (lf 1663051) (lf 1663051)) (lf 139104396091621) (lf 3375445))) (node (node (node (lf 79791760605864921497911300) (lf 900827138461597726) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583311) (lf 8855301946572114755638) (lf 16040583311) (lf 16040583311)) (node (lf 1744981) (lf 1153029267752779812) (lf 1744981) (lf 1744981)) (lf 16980549845)) (node (node (lf 26939175854093) (lf 1144026468625399884) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974220161174) (lf 7674476113383164837896) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 17248788689) (lf 140204578824383)) (node (node (lf 1261056277933621256) (lf 1135001674701570078) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1613893) (lf 1062926485121531916) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 3195179)) (node (node (lf 127005875298439) (lf 1135006073687605300) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 91270202982438) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826572574827) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p25174 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cfc582812f01fe249a18dc1370a6e08bc59a8b4704062cfc1b2831a8a6f0bbc5a381371a762cfc5a8823d04da09c45a68b5506ca18b44fc89fd0e4a1952209c36b16b1101e29b86d100520c760c88322854306e417382a085df2cfc5a3836704ba04dc10182ef04ee09bc1398cd7166a2d3418dc2971a820e1a177cb3f168e0d9c12d8aff026e074412e82031a762c1409780ff10b20a543c2872b0eee000c59a822f04e2335c328893e80070e1c02b8b4d000607ba14dc1b903da07bc1778057169a09cc58240038ada1752000cae9014e170c4e38b4f0a9206fc02281e7026e080c69d80010e561ddc3c58003168a0b4c18e831b055a0c645868b4d103a0e1c59a81f3053600a4408837d0e5a137441684130ce21b542fc438783720ba40f681eb0ada015c5aa827716090a6e09b8203167e08bc1388b5116aa159c316858a800706f432d88310541000659f836715d2029c2e189c7169e15241ba81bf008a079c000813704061e143d880cb01a203ec1f98413080e0a6c39d83870c462c3423f85f30d92137409e8152800304dc1018d3b0002000c01b8b0d05b20b4c5ab8b450a92196c152878b0e56203c415866d13a31b542f98b590c4619043238b551a462d424e3c04508220342418c2e505ce2d34417c26d1669207623f8481169e206e1bc87b588220e7a39dc3750a9212041c3440f881e101426e473190761e2a375c17d0dc71cec3aa45d584ea2d5209bc137168d090637184cd0dd504de09b80490ba904de09b8b5716b209042ad89d115fe2cfc1b38d3b037e2ba44e381e504ba2cec0dd85d505a62d1432d8d390efa1e04395872f0f0a1e3c15082e305ca0b9c5a68b350e622d44113829501fe09e458247318af20804034806b0d5e12ba2eac9d11a55145603384ae878b0de41cf424980d612ba120c7311a9e01341bc8b3f06ce04dc5ab8b530db6092428a854313a22bfc69d824116760f141f9839f08fe107c1698b450cb619bc417872f0f3e0cca1e2c7311a9e274457f83c5168a0b4c20f43c58e622cfc1b3813716ae2d4c36d82490a2a150c69d829d0cb60f1440d872f105e19b21e2c379026e2d5c5a986db0a862cfc0df8ae90ba617542d886230c66335c5a885730a7616bc34c83c50cc6135c365862104ee10ca398cb3f06ce04dc5ab8b530db6092428a854313a22bfc0df8b4f06ea00cc1fd8197161a01240f282d3168a196c3da8383076620c4398881d0baa188c3198cd716a215cc2d7483193a22bfc5a9813716ae150c59f83670db6092428a8d3b032e2c340df804903ca0b4c5a2865b10611ed609b8b5716a61b6c2a18d3b0f6a1cc4418c8310cd934a63da8d21903e20c2124c9d1138e01246954241826e2d5c5a9854313a209041338d290491274659f8367026e2d5c69d8045138e096c1308b3b16a606ec36d8d391a660cca40ccd45103114565a98d3b167e15540ee8b510c66089c4e889cd0a2a274a4e3cb3f06ce04dc5ab81bf03c615542ad8b5116a618cc11386db138e27044e485158e3e195a124cb4f15fe2cfc5a9841907f609244e18d2119ae083413e8b34849316d40dd8248826f04dc12685149a8b20f43c345158abe06fc28a41378abe06fc09b851583c2078c16c80451a550a7e0cb8afe826f2cec0dd855f1a762cfc0df8d5316a635142da8267008a34e40f2877d0f020b6416a872b0e5e2c345a38b450f0a205c3c7813706ce0a6414f82a5052e03ec17182e70a2a089c59a85d116a20fcc2bc80cd002e08026a9c26115fe354c16c841e9aa7098457f855f037e0794024841e849302741fd82490ba1354613f8b049a9f06fc026856103c935165a98d45167d34ee69d8b45057a2d1a6a6c64116b11dee397877a901b147439a880c9a9716d41224d3b9a762c3409f8049057605426a4c5f11a8f16fc2e084dc9a8b18cc5a886b116b1350e14b8d418eee20ec3c241ff8a7600a40ff853b00521aa469fc16b060534f60df855f0cbe079c00882b89a770b245a34d399a72091457f85b504c22d4a69cc09d048534de3bc8d35907a1dfa14fc137053d34ce151879a9a630de40268561073534be1bc804d0ac20e72696c1b903d934ae57f841f832e2c32151c83b0ef9001e00382a28833107c26584188f6720d43d94249902e1cac3be82489a5306fc026856103c5349e41a87709a4b1cbc403851c9a47159c2c54d2195fe2c1409780ff125d17ee27685088bef17dc29085fa9a3f06ec02b81ee9a3b211c3b047c1904e1f0268dc46d0a11346623b84ae9a2f1c8c2854d1588a60f9c2194d13878a12ba688cd050c41343e1938d0d8da61b4429d4d0b8bd206b4684c18d0051341e1bc848d0aba0e7a682c5c70b8a13722c8c8410fc1163e2c885110b1d340e0c680b09a031394242819919ff1f8c67ec8390eb533ee1f083fe8fb71a7434c86c70a7508ee0df81c104751ce639c87da88a30e9c1f38451086533e6126828699ef1b2467ac24d064933ce22b8cf1874e10da677c3a719db115c21947058d9e1c12675c46119d313bc2834ce784ee0c92672c17d19c71d84423874c99c31bd4190c7691002213a18fc32109b60c7a2f4c163031606b22ecc5d90bd214ea66dc4fd0306336a66fc5db0bd614ea66ec18f034d336e19b8cd982c2067a66bcb5516a618a459f40a9814a02a426e4cd583760912669c13f0571) (q (ReplayFast.packedGroup 6 0x2d1c59a8003169a0ba469d8b3f06ca000459d81bb02e607b419f877680072d1c59f836700a205cc0038001166a2cec09b82031a762cfc00481d705a60b54586800316a616d418d872b015500261a189f8800706fc09b823d0aaa000c2b985bd0c7e01442f9829f0bea13dc004871b0dc90a7e26b86c50dfe14ec310837b04fe10ca004c051026e08f400185550b7a34ec2b981bf13f2228c157853a800701440b98137168e001c0008b351676080c69d8b3f16aa16ec14f831b0e561e1414a80fb000627e40eb82d300122c3218dc1bb0eee1df40f78005048d0a7e1b38b3e80a305cc5a38001166a2cec0dd813704062cfc14f8b550b760c6c0f7800500a2091c3be872b0f0a0d9c09b81d103a6001c1018d3b167e06fc14b8cd704c22d6457f8b1b06d622cc014813f083d0c6e0008b3b16aa16ec0dd813704062cfc3bb87790e561cb43c2877f048e027457f826119ae0d9c14b429f80022cec0dd829f1a710bb641e8740853f04dc0b98001166a2cec101877f0e5a1de468f8d5082e72d1c59a8b3f0a2e15b45aa840705d22d3414f877d0e561e141b38172853f000459d81bb063505ce5a38b35080e0ba45a682e7168a0bb41718137053e07442b68b550ade15c428b8001167606ec1018d3b167e06fc5758ae7052a09fc582809f01fe091c57f8b1b0efa09843958b530f362d6437e836b14ba1be442587370fde12940b982b90cbe0ccc36d8b5682e72d1c09f81731619101e09b829f166a000459d81bb0406104c002840703d5104e09b8b350ada2d5428b8001167606ec10182470efe1cb43bc81eb00ae2c1413f8b4d00022cec0dd81370406145c123877d0e561e5c5a38d3b167e0d9418b429f966a15b45aa8517026e2d1c0008b3b0376080c69d8b3f053e01140eb8aff0baa027413f8247169a1df41b282e9067d0a7e28b8001167606ec1228b3f168e0d9c14f8137040634ec3be833f8e561e5c18b429f80022d1c28b8b350ada2d541748b4d167606ec14f872b0efa0c6e123809f1aa10a7e59f8b47037e04dc11e855503ce2cd41b3831b161a001c10180ab8f0a0a5407d8009832e032c57f4007815614640038b450012003c59a813704062cfc0df8b47047a15540f382d305aa2c345ab8367067e1df43958785101e205c415829501f614dc05585110ada2d5414f8b0501fe2bfc06983f308262d4c36d85d2882704dc1018d3b0b7a20744e8866e8157001c5a2800f037e002409b823d0aaa079c000820305a62c340558b3508262cea29bc00f037e002409b823d0aaa079c0038b4505a62c340558001166a2cec10185170827347c582829f81460a7a19fc09b00022cec139c1bb048502ae0038b450012026c0078001167606ec09b82031a7606fc3bb87790e561cb4407882b0efe091c289851b0b6216d45a9855b03ce0b4c16a8b0d16ae274414f881d0cdd001e04d8001167606ec00387790e5a1dfc12140078136001c0008272800f000459a8b3b037604dc1018d3b0a2e1464123877f0f021cb43978b470ef21e3c003400980022cd459d81bb026e080c69d8009168a02ac3bf87810e5a1cbc3bc878f067e14645a3800785ce001c0f5433f800200245a280ab0efe1cb43bc8273966a2cec0dd8137040609cc0f640ab80022cec0dd8d388013026c0008b35167606ec09b8203067e00245a982670b6a028c1238b050f021dec68f4009867e04dc0e881d50136008c00f800f00022cd459d81bb040606fc574841303da07bc68f82e300122c1415c80af01561b4419285310cb2197c26e824304fe2d5c3c08b550e5e16ec403851d0a7a15245a88b4f081e34c41cf85ab09ea17c2209c001167606ec203c7790e5a1dfc69c433f8136000459a8b3b037604dc1018b3f0a2e15942b6824716aa1df43bf872b0e5a2d1c3c287a506ce0a5c14a8623080e2d4c13085bd15fe03fc58280ef04fe18845a686ed05d20cfa203c1370406000459d81bb0136145c123877d0e561e1459f8b4706ce0a5c3cd81d11a7617341338b59014603041408b1b06d6294c2e78332870f16ec5aa431b85a62d14139c2e7168d000e2098b1a80032cfc5a3836700022d3441781b900022d345a3813704062cfc13a8273160a000c3bb872b0f0a1e6c14b86230a6e335a000cb47026e080c39d872b0eee0004177c38716690006203800105de04dc18d8137045e2d443c58b3e863707c45064001826e08bc5a88407066a0c6c0ec82ef168e2cfc1728b4505aa2d5c137879d00022d4c31986db1436290c38d836e8f3b2bfc09b822f16a20bbc59f8b05025e03fc49a878b84e218b45aa440784ae1cec39587770f16188c19a8137063607640eb82ef168e080c69d8b3f037e0e1c14b8b350f0e1e2411781f303e209c40fa872d0e5e2d44328879d1026101c1728b4505aa2d5c199853d13a1101e44d80290a760ab4203478b968e04dc10185c30b922d54328822f166a06e4174856d03d91cee09b8203167e1e1439d8623052d1cee3c2873b026e080c59f80a7015a2bfc58280ff05291cee3cd85370f0a04dc18d81d705de080c59f8297052a335c07d827701962c1407f8afe8a6f04dc18d81d905de170c39d431b85de2d1c09b8203167e06fc29b822f0aaa2cd40f380450baa09dc1398b4d06ca0e1c18d87770c46335c39585c30f361cee2f986d51a760cca2eacaff1a76) (ReplayFast.packedGroup 6 0x5da3b0c24701a6272c27d83411382259c0c187270e5a142c1b286b5138a137c27789c90d3e11d40a484b313861afc4df833d19b21d843b1884710821d5c3ef87f703321dfc24249c780f205da4e0c247068226f639389bd0d6920b635f882d19b126f6256834519b924fe27a8492903b03a422844db899e136c374424793822074123440788ee101a40ec71910391dae3d7876a923f13bc2338508903b27041a0881c90b330e41b38c24906b1d94178879390721e4a419c8390ea120c63358546905f1a7434c853a905b0c8439d481d865e2724409c4f1101f1b243724807817212d403c83a315c605f43dbc4a50e9a211c3f542e585ca2112366c6cd0d9614ea3cdc01f01a1034e06983471381034e3cd80d2892b11dc24a47098d9e0d5c38447b588ee13cc24947b188ee124a3d2c389091d1e8e6158367182d1e8623b848e81a70d0434d86b3065e272436786e504821c0427b85bd0c7e034a3cfc36b0e9d1e7667181788f371c2c123409986ba18543834097812e003404c479786ba1c0a3c7c4f10dc914662cf85188ee3161435c434186821dc44e0461d8cea1a0c30c861d0a751e3603c83bc8f1719dc342853a8ef309c418f460d8e1e1a6c339867d0d8618321a0c341068e272a395c6b90aa21a42308c2a7063d1836380860d0c2214ea0c6c18d01b606921a0c34113821cac4de8681048d151e25984750a8d1cd629e84868e570d0419589c08913169c35c437186860dc21a0c72b12ce1cd44e2847509f6199427281830ef20d9439381491392142c35f84ef13860dc419a8341137e33643b08763108e21043ab87df0fee0664244877f87ea131a3bec84710891de639589670e6a271433284fb0306139423a81b30292247c259815d090e1f843f1884110721d8c3a7875b033a05dc3bbc0fd03311cae3958771036227023b8c32f13921a0419589bc8e830a9c17f473d89f61a5419c86f48e571cac39e8cdd02d226fc3a089c10edf1c9c1b84741861a0ce4615473d868a0cbc4e0473b89f61a5419e86f48e6f096429d47358cfe2724343833113791cbe1a7816919b91cb627686fc8e570d944e446ff874e0f6a37ec7270a15175605c807915f116c62fb80b90b9e2dea2c1c3c30b031f842b7c8410f79152e41c87e28a8f121c0bc853d8fc221043a7453786aa1c0a1a3c6cf0d361c4c1a387028a371f8442087628a331a6c2c9853b0d9a1834380451788ee1a0c682853a8a2319cc33e853a883f20043b44387866a067a1b5c8410eb10d9627887190a150bbe3b082e5908e1ea214dc761108e1d5a123c32f1391091634d82438d0e1ad20f6c3a30779072e01c81ca83af13cc1c48490826f0fb4677407f80fe1ddc41d873c80af160c2c084ae80631b3c3538702800f07042c18006800b094429d4001968e015c5a68b3f06c60a7c0028b4500022cb4172821900621dbc41e8799062d034e2a785f480af015c00081371659015e0028b4500022cb40db8057166a09b413d827916762d5458282470f0220d43b880d280af00145a28001165a0b040eb8b3b00022cb401880570eda2c1441d827f03d9075e0028b4504ea2d542b6829b0eee20ec3b68005168a000459680d3858200c2055c2951a8a1dba002c001165a2cfc0028b3b06d61db441d8777168e034c5a6821905de001459d827100022cb459f800516760dac3b7883d0f0e2d1c0698b4d06ca086414b8623058e1dc441a879f06661b545aa8cd70c5a170c5a8854f03ad00165a38b3f00022cb410c81b7048a0dac3b6883b0efa00141218b35013e02aa122c001165a06dc5aa85bb048a1e0441a877106d72d1c0008b2d167e0864163803081a72d1c0008b2d167e08640db831916760b1c018876d10761df41b58b4700022cb459f8219058e2cec018876d107606dc13d80051669033e067800f01a50a7e5a38001058e2cb2123c5bb048d00c60008b2d036e00c202bc057036e0a7c0f785110a2e07241c38246853f06dc3bb8779107620f43b6877f0392144c123403183920a7c0e3854716ae00c45a94413903e1e82123c09f048d101e2768492870f0a8c3b643858ffe1eda1b5c38704890cfe0218150863715d429d42e7875600a20e7c37509020e1201ac1b7013e090c3c088350ee2073a018c55700022cb40158039006a00c45a78b0d15fe0de424687b4853f06dc2a582cf039107b65aa856d0b760c6a0ebc24d0be500163be8777048a090c28b800503dd05ce0db8242826f2cfc10c8b46800f01ac10040038096341a000cb3f026e080c0008b3b0376000c1178b4716a2001c1b38d390efa1cac3c28297052a18b43198b5516a6098457f80ff015709f4582400780022cec00385b516a6156c2dd8b550b62146c2898b471a762cfc1b38d4d0be62d6436a86df06662d5c3d1866d0e6a20ca028c8351025001e09b800703b22cfc0018b4706ce08bc5a88001167606ec1018d3b048a1df439587850f360a5c19986230c5a18cc36a8b5516a616f42f94009832606440144007967e2d1c1b380011a7627e40038343063d001e59f813700062d1c1b3822f16a2000459d81bb040634ec12281f10efa34f43958b570f0a1e6c407853d052e0ccc316863316aa2d4c2ad85bd13a1000e0008b35167606ec09b82031a762d1c0b98003168a0b9c0f687790e5a1dfc3c682a10a360912001c1370406))) (q (q (ReplayFast.packedGroup 6 0xea42574d8f942a17dc2e78b5e9b07067426184289acb0e9c22c83da9ac3173c62d4ae3942a285c2e783e107f91f9e1f3841a8fc704ac04b41e1877e13b40f04771874e12ba399c6650d6d123e27684770d621abc2478d190aa635921dfc17f143a227c0698a19077e0e7c50d87710e22287c27d86bf066227e46b085030a0a1f8c33287e714061a7c35b85a10e652116037837f07ad210e1e584ae8fcf1afc27d84b3061e057c34a8ae30e9a211c42289d10de625cc2fe860719e2285a3f1c4b3066227e40a4847509d6121c3ef87e70fc6211c40088390fea210c3ad86dd0b9a173c50a87e114061a7c1538d83030625cc1a7816905fd360e263819907be02cc20d47e1861e057c2a34771943205fc1df839f143a034c675877116fe06bc23689730a0e060c26684cf0fc2199435a869f0d36280c4168a1e8fc312cc0c1833113f2057427e814908ea13ac24385470fc20c3c4208a030ec60a9c0cf8335064536066c68a1c9ac305fc1df839f1436287459f8a150bee2dfc2e78d1b08da132c6c18c4a873f228c39185a7138a11ac35d86b909520f541ed855d00820e7a5bfca1b02fe2dfc0694b3f89de11842844771877e1d6450d817f01a633ac287846d16fd1d66391874188d6143a242c34f0e810efe50c8a13096211d40bf8a1d09d6034c0a4807d077e286c2c487711a9a21043ac87e10fee12141bf8381142a13bc6a987110a0a287c27d86bf1ac2060c4b981af1256025c148844f167d3586263819907be02cc20b4d5389de286c069850708ce24ac1488d529a9b1ef43a78177094205741e08973089e35323b8c0d31426286c2c4807d143228744518d61142a247c495809705222c5a1dfc723138a0efc1c08a14877f01f42588475090a1f8442087bd0e9e05d40bb830f0942280c1df869f0ee135861f985cf070217dc6298d8118851efe0c1882c8c7b18f46b087be8f9f20043e74d8d866227e26c5c6650d7515be1d18cfb077a15bc3e44d898aaa16ba6c3c69b0e1e14da28cc6b50d7219dc28c45378d9e14da2c0c581077536162768a1b02fe034c2fd8d1b08c22dfe495829116fd360e146843f142d2dfe4958a1b143a28542fb80cf0b9e02e45bf4d818aa60e5a6bfc3e709de114c20a4d7d89fa05740cf4ae78cfe2b9a672c4b500fa3392172c2e506d135ee36386c50a75355641c87be8f5f1c5c6aa86ba8eab1d541de87af0f851d7e3d7875e9a8b13c46a24d7989e235aa6bbc07d125935d634f86810d6935ce05c8b769ae302cc2004d6f8fa61eea6acc0c5005133c607b8cf09a6711d4242417f82fe066c2788d330e3233f46b580d3062a35641478c9a9adb123c3d2838f0be935ae28585071ad311c40da4d678292151a6b2c5770b5d0bbe27e82ee8d4316f43504d3389e205fc0cd80d302ba1c641b28cfd036a141c4fc846d08e20c4c5098a1b096a16246b283c91a6535962858507036a10ec236845d1426285c03e8d6387460f020f0c92b01a62cd46758a1b142a033c14881e096a713a45a94d619072208a185c30b051e0da26afc1bf05b9357638587358d361ad2399c2a705ba1cd416f400b80161ffc3994d5b840a30526acc32b13f90e1e27e83869aaf064c1f584dc870f1a4c251838705fd355631f82409a5724e405c8a329a4724a405c8a0699b313f419e8cd895ef1b2461547358092078a0bfc4f102fe25cc38c8cfd1a550f263e08752851b03a467741e181722e020bfc0d302fe0c54278871919fa0d940d7817f031e1b2439a834f16ae05a434f8d2301a60a3428380eb01ee2bdc26e84af06fa354c67583c707920fc46558b430a4214d411181e118e1354e069809700ee2d0a6a8c1750e9320cc3a44cb58e9a1f4e42387d28e6b1c641b281af02fe1b241a98d390e6a24a449c8339196933f636486810dc91cd6069828d1935126e147828d126905fe0c786c901a633f41b280d3035e24ac03b871909e21b2439a86e482eb05fc24d81748e6b1994340867f13f228640a3847509ca12cc39a817e9a9b06bc4954d458e3a2cd26a0c77d104124fe23b893e8f4b11dc3d241138172110408941d788ee075a412c827104934f634e85930d6534ee25786b30b4e0ec269cc70b0d361c0a699c179028a051c0a489f91432124e23b84f50d1a124a49fc67f127d34ae195896e9a470cac4934d1f8f520da2683c4b315c533f61a98323061e0c4c50182a713f1339e01f82e099c70cac5004ce181ee285a1a8c4fb06a133760bb8cd789d202e43a8c75119fa0662615c6650dc9305e0a7814d00512d5e0b48b55831e06b25a9c0b903310bf61f384dc85f70bec25682fc96a313940a4815d0a8d0d46670819e80630d4401842ef833e0bbc1b44b4d8e3e0dca5a3c38119f51e4642387908fd70e8c352c8470fd61292350c6a10d4a14ea5a2c4c50e792cee262873a966b11ac2834b2d85822fc2582c84d0fb3209c3ec4aeb80f205f2574c68d15cf13d43724ae3829205e24e5c0cf139302e45be482d89fa0cf441649c381722dea384cce70e111da63908768937f0d5c66e49678e1a1da6278850a8ec334341a68323064a0ad439b434180f20002123c69f0d69034e06989cb09f60d0412387610e4e06c435a89670d3e060c4df833d19b21da4400884f138627244e8c6bf0e75271627784650a0d270e1a0824713831c9c409477f8942) (ReplayFast.packedGroup 6 0xee465d431780960e6a176c0b5060201bc0f083bb142612d4176430189d6287438c880885db078405a806f0776284c03a84f3076a0fcc07d8203113e228c0d7880912e61c64388818302ba287450f882d14061a7c2c3874d0eae05e40cc8331016627e418b8687054e1e643da86b705ba0bb411780bb060204bc04d8063182d161e68e819f033a0cd406a81f1025e08d411e82fb018a155415381e687770e241f743b5828a051c5ae87b0816b286425984e5029202d41da83bb142a06bc2368973142605741c08177077f14f469943bb88ce0ed605a8a190292139425981e1076a28541df808d14260e0469987e50fd21f04371877f07790ed605a8a19029212cc0f084ef035e141c4b987190e22060c0ae8a1d143e05dc198882d0e9a27e45018d1d054e067c19a818983e20bea05aca190292139425984751142227403783b5142a0efc0d7846d08e211744b98a131436285c27e818302ba01c403a838107460f842a68d33016a1f7c3f287e91a3a1f4c3f886a50f821b8c213865d0776341c2c381888c0316b41ec84a90d6d0efe0a484e5096607841df8d330fbe1fa468e875f035e25cc0c1815d033a066406a80b3025d14763888030877f0dfc1c083ef14250ed6233806f1432052427284b308ea078427781af0a0e25cc38c87110e4613f40c1815d143a287c50d86bf077e0dfc1f78a13076a0ee428e8417082a02cc2e681990eae1d7468e86a5104a067c37886388a3b0f7c1f387f5142e1f64247c607084d0efe0c184e51a6615343ef80b31a3a0efc0ce43ef8b5a0f72175c553072d062630286070c02147434b87f905d6002c0c48d7c87871a7c35b43bf81aa04ba0f0c1e101a60f0c495807707de0efc235809708ca285406780b915f10efe0f080d3078624ac03b83bf14360a4458b8d85012d0fbe41b81e1878624ac1df81e1087620243918a1b16fe113c2238a13142e0e243d283a70d620f520f0c3bf078613b4069892b00ee05fc50e84eb07de14140f08a13096a123c232845b142a285c05c856f06fe207a247c3c303c2354c5bf43ef877e13b406983c3125601dc404872316fe000404b880b0712075c1ea803d00c2023a1e1cae308e22b8c24783ef142612d4069807d02fe287427583bf143616241e1837f08ce28542fb85cf18a613b428586b10f412b8e2478836903f207c3d0448f891e11c4247812b07de284c069807d02fe287450d850508ce363a1e1c43b07861ef43e4846708ba2b8a247c48f077e2fd6391880896bb1a1c4fc483d8742127c1d186f3142e17f421b448f81a60fbc509807d077e286c41e811f024a123c2218449142e285468a84f307ce01846cb8416891f0efc40483ef01a6284c03e883d077e2d74358848f012a00f40208494891f01742474b5d81a60fbc5098a1b0b1205fc50e83bf16ba13cc50a85f70b9e32fa5aec0d307de284c03e883d077e11dc0bf8a1d0e2206bc50f8973030620b4501869f108e02545adc03d00821242423c16b10830184257483d81a6284c50d8589077e05fc50e80010886112450b8a1509e606bc4b98183107a141c279889f11461c4450f882d14061ac424787a1095605ac0b283951a2a037c014483d89e62d04317863516ba2d6c2de85f30aae20ee1c987a087df11b41f78836907320e441d8bf5043230c241dc21d044e2fc241ccc1d17da088460a48378bf60efa413c5f70b9e312a1f7c46d07dd207e3438d8c87df0efc1f7880989da141a1f7c723077e11dc0bf8a1d01a6227c4518a1b07de047c09280830112201450a85f70b9e13b438881af143e25cc0c1882d14061a7c4058809087e285c09b8771102b059401448099942202465f480b8d620f443d04809844e32da402c4f307121e9420c84170aae0fa42f943ef943605fc50e84eb077e11dc44f88a309da1c440d78a1f12e6060c4168a030d3e200c2d085990d621ec43d083911a2605ac0b281510052343415381930cc613741f7853a90070f6c1ee8d6507420dfc1c48a17142a0f84303843f0b9e0ff421388018fa61f1a28bc6750a2d146638785188fff13e46c147fd88ee35b2247c723091d153623a8d00839715340e541bb8376352a0f5c1b903d50a960de82a483df06e40f7424b8376092a1c1c375070507260db81c8885313e4214448788ea121a241c47509051bd627d86f4833b13f40ce41a189fa068237bc4fb0ded1bce27d86f28df713ec37d442d89f210b2213c4f9084d10ae27c842a839b06dc0e641c7836e071a3e2c8010f891fde41e87f68f9b209c3e6474b904e1d2a3f6c8390fd91fbe42087ee8f9321043e447f1908e1fc23d3c7a710290e963ff83a48d2f207c34b47fb90761fea3a2c83b0e891a5e41b86968a3b202428e47fb900614723fcc80b0a391fde402851c898f1ff426347f58ff6131a3f9c7f9098d1fc63fa84c68fdf1fdc26344a58fe612923f6c7ef09491f163f884a48f731fb425243e58f8a0f921d2c7b9074936660b0819f89fa067a3d2c4f30f491be627d86f883cf06fc0f341e5837e07921cbc379072d0e761bc839c8cc711ec331414388fa050a0f1c1bf03c508060e08200892f11dc24b449188ee12421f8c37d07e10e661bc839887370de41cd43b186f60ec215cc1c50571334e0e28cd296af0d3c5ab4d398d8634e26cbc0410129365619a8d7c9b2717dc2e78c329b23)) (q (ReplayFast.packedGroup 6 0x1d723cbc6c30f2d20166a58d068e731ce46b2839f0a0a14040f08805143224fc33f87a100961aec576c5ad0b460e6a402c0b512561ce450a80b909d235941cf85050a02052440286b9094e280c3ad819903021b246c64a038966152c6c58486900b052425980b512561ce450a80b914360e7c21d81e10b0a16b450980790702354c6a647399aca0e7c28285010e72286433f87a10812090239cc739073e11845098453142e0e8c27c84b5016a24ac03c847515da1a4c34f8a0302be2012576c4e50e720e7c2308a13016a24ac03c850515da286a6cbc05b0121359650e839f0a0a286c05a892b1aca28542fb80cf1b07173c6cb4d659b36284c1cf8453142e0e8c25a80b5125601e450e85050a02286c21d8d831432360434382430f421a4c34d837f143e0ef435f86071ac9367e048801902a1360e6cd8a13073e114c50b83a309f21ce450e84eb096a02d449580790a0a286c23a8d83143e1afc3038aed0d261a7c3798a031096057c3f64aed896a1ad435c86650b0a2bb42434d839b060e7c282869b06bb0d746cec6cf0e05366e1cf8461142a287450d85cf0bee141405a892b019e365e05c8b8e9b271f643b34d8f8d9213726c6c6e70dca13742ab85c10be9361635f86f29b0702d40da439f91460e7a6b2c6f30efa1eea673c03d19cd354e274836b0f92066426183fe99c314f40ba4b8b87d214ea378c3590de12cee26086f28e67022c1c883d68a0734743be83ef967633621adc70d0d861a9c1ad8702873f02d449583ef0e66285405c80cf171613b42818b8d08960e7c5094b8b87760fba402c7b702ed1cce27783ba87df02d44958a1b036a1ccc1f78a1300f2113c402800095db16446a6480589de287405a87390a0e1c4450f86bf1716286423b8d53142612d405a892b00f2057c34a880502ee2bb43a6803d0efa024437a805d00b60cd45aa4b8b943a1afc50980b5125601e423a833113f220146b2483d807a0242402c4fb096a057c34a81770e9a1df435283a319c220f2399ca1b125628542268a1b143a24ac50a80cf0bee02e42e78b8a87df287405a81e119d61ce43888a1f0e6628641f7880503ae1e9406586871adb007c0a8473389d6078419889f90e66359650184858d3e05a42424733896611d427d85ad02be1a54399806f02ee1d343a786a50b220e84699837f07a91cce23a85ad0e660f6c3ef83a10d49354e501869f108e14326a5c6e310a10fbe045839107dd2ef601d84168fff1d943eb87fe913f0e8468a442f89420ef21f8cd05085e0fc2408cd3d1af61b923fbc58b0fee2042399c3ef07b60dfc2548733090514365ad8090818b0fa426e40b5816a10ec0628a15113e2ef42788d1b0a1a284c38e844914352ef605a843b113e2ef469fc7230a1d2ef650e80b50876227c2fd8a19018a28540f08a1b0bee112421f85cf1426285c04683a71aca0f5c2d283c50292012c5de489f816a10ec44f88a389e20e1a44fc8a3113e140c0f080c5016a10ec2d486550cae1aec2ab85bd0bf1228e0628a15016a078450d8449087e284c4138a16902b05ac40a40c5923e13bc062889f816a10ec1ddc7230a0d031627780b5087603141c3c7190a0d03161dd8a1707ce06bc4b984ef016a10ec44f88a3143a34fc059811b017e031468a843509560ebc2fe8507005213ac0c187390e22066450f87570d7e20b468e877d0de6280c15983869a7f0f9c277841b082e15642f985bd1a2703a421a43bb943606bc4b9818302ba02d42218a13077634fc06a819d0ec6164468943bb83c202340d78973030602d421d80b303c20eec39c83ef14320dfc259854c9a7f02d450d844314260784046843b025d344e67581e1011a02d421d83bb0e720fbc38c8a1906fe287425984e31a652d760ae818303392b8e30b843490530524699429b85360672413c08d0b5a359239cc149143213cc1da4697870234cc1fe85818f9a1f920c6c4e107021604699416f884e18e439c8828816b209c22e8a1708e2286c2338a1508da02d40f0889f11460d9450e85f70b9e344c5de869702b605744b9818d15c605bc5ae8081010e0484014813d03491a5e50d8365143a173c2738a13074612d41f08d4b0e2234fc50f81770c0e1a5c3a64d4b94360d946b08a1c9a7f0e8c1f08711143e181c21387d50fa61f2441083fd077218e2689c149143213b41da4d0182c600a265dc6bf0de92dfe2e7863a96bb285450e8a1b0bee173c58f4ae3942a286c6c98a1c904f02d41b2891f0a1e287450a8723104e286a450c55d07352276501872f12e520de3978a02903f0f9c218480b87c210a20a1c16302850efe27481491a0e0e041df48038aa60e6a3fac625084d1e6629e81768de307c418141f783ee34fa2c3c04d0ac2079a180c6c30e050bb61f08426816b078405a858705da02d40f0830109da06bc40483b512e61c6438887230306057450e8a1f143620b450186f1142612d40bb874d1a3a067c198833513f207c43bfc2a705f51bc604685ad10050bb605a81e105da161e276850508ce11b42c3865c8d2f1f4c213465d8d761e843d885a3062d18163d087b1029e0e6a2c3c6870cfe3602176c2ed142a02d418081e109da06bc40483b512e61c643888723030628742fb8a1f1436173c4168be114061a7c2c385ad0d62168c18b87a08b0f28542e7806f197e200c35b8a130006) (ReplayFast.packedGroup 6 0x1c4c3328547130221d443b85188a8f1ddc5c7439f829213941cf897f12e2151c4b7439f829213940ae8347073e291a389c72909661aec4e285e30b52169c51989811422034c514815d061e0efa383c1b1036624d44be87770cca1c1c4e08a428e0f1ddc33281830e4e091c2f18a0d105a29120acc07702e905560ac801102a91c0e03b8d768d9703dc22846a7930221d443b87ae8cd71cac05a45f58b4e0f522a3c15f0cd6151a1cfcdef106228021c3cd9506dd0c2605a839f0bea0c243898a0a86131c8427881b112f606cc49988a711520e1c33e8a411b721a5419e8765083e20cc42786f919fa181c4fd8a35028e0c2422b817500f2288a2fac1b112f60d1c5208183147e20b42fa8a0a86971c54353834b0e061b2c383439f816a17d41cf477782ba060c259814909ca1ce424387df0fd234743af8777033917d63938dbe873f0e7c2fa4a3b89621a5a1cfc1b10366188c1cf829b12e2052439084f109ca057c67e880f12de19942a3429b8966052439084f109ca060c0ae8a3b18560a6c502807915ee1ce2615c15d030612cc0a484e50d2a36e419e876306a2164435e8c2b090d28ee4948cd90ec616446d1880e873f06c41cf887510ee260433ec72109e219f214dc15d0306141c6f2845703320a6c504439f873e24e214dc0d705350e7e0ae81830966052439084f109ca06cc1c3839f147634ac51981990a9a0e043ab8a291a3a115c6e0819c873f34e41cf83350cca360e0cf851b090d24e639084f10366215442b867d12712e3e1a389388beb06c40d98b8f096611d439385a512fe25c435f85f509de33ac283897508a625e430383a30f8917d648b897f0c4617dc0678d8312ed1696259814909ca060c0ae8df10b4a06643ab875b1a3a20cc2a58cd902f205dc243807700f219942fa45a5830637c40ae80b91bca20b46dc8a310eca33ac41985a49bcb348c2778ceb0a0e281421d845300f237945044df1926e20b44944b8f896605240d881b30c461c9c1a38a471272260451d85f71a56033c5c78a32947713bc6758507145210ec2298079147637961d187fe8017002c6f240ad815a00a26f7ca01061228421cfc71b0d7609042a782410d861a6c372870109ee0e7a6f6c149090d37ae2a786ba9bd30f9c07b84389bcf173c2004de58bfe1fe22fac0d30bea28126f1c45b0c2e19526f0cd930859151e18485469bbf132c28347af8e3e1836361860d0d361ebc3804ddd861205e26edc041078937661be84dc9baf01ec08a4dd586fe105a6e6c7250e550c8619086f88cfb1b0c34d87011aba1ae4373867d0ce615cc6e647358e4e1cae1a1836e8e271c6c6df45a38b461aea383c7130d4e1c1c39587348e0f1a7c3898dcb06961ae438187070d0a15cc3664dd3895a06b23cac1f103ee0bec15980288f2707e401445a582ee01e451343ef8f2a1e4c20f808b90960fba042c085011600a22cec59d0b4a14ea6e8c1f30469373e2ab8dcd8b7a14ea6e5c7130e6937263fc8385070520de06b88370855371e2d686b89b8b09641924dc381ae04426e0c0d71475180606b819c8beb01bc0b885f50c0136fe1a4836e9b7b086c64d4dbb8ab20e6a6dcc18319b116060c1819e89070ec42574403890616042014801900210023e7c7cf109d27460b089d10d2a1fb442549f993f206726dbc3af01ea3452089c1130c5210026dac4f119f936ce2ae83968b5716ac23583da971f173c5c745e38e221cd22efc5e30bbe0e6a6d8c3a7086136be6bd86e09b5b1a643314dab808e0e626c5c3a305d92d1e2d486b8943f16a435d4a1d835a286e07580f10051146634d85188e171c2c3618a198d361c0250bc2b50cc5285634a8cba9427168c29d4a038ac20f124fcc4a1085125ce332837f0c0124ae303842d0856128441bc4c3033917d61bf8d32876b1df43e986bf0c0e1bcc24f842c873f16f42fa40b5873e0ed405a8a1d09e21c7428541e181720e042b740b5876a02d4495839f03c213ac41b8a190bf613b421d846b08ca116c2858a13142a033c50b864d00f212d405c856f15f20cc41bf8b5b13f21e84248809105b2227602f8236906f13ac41b8a1302920ed405a892b073e07842d48d171a7e1c8c277843b08b6280c50a8a170f9602e45a34837876a0e7c3ac43b5873e02d44958a1b076a113c2268a13167e28521dac39f06ca0ed22d8c36b03310ed650d839f143a16c42778b3f1426227450c85fb08a6285c1d1839f0a1612d405a892b00f20ed438887ff143e25cc35f883702ee1d343e9877d031e362a41bc39f02be20da44ec14908ea0e7c59f8a13096a02d4495807909de142428584530e22285c50f83a30c0e1afc3ff87c5113901ce03981109b5302e46a945b1943a286c05a892b073e285406785b09b4f1f6442686f88b070e0427085831a6536962fe86f29b4719942434da1808e0e6a6cdc66119a5362e1d18607085a1bdc06a833503511f1627d815f0d2a1f1442786f29b03109c58286f28fff057406b81770f3320cc3ff47398f32121a1cfc0b512560e7c21d87391b16284c03c84b51b021404232845b142a285c05c84e90ade0dfc1c08a191b1b19fc3d04d81873e02d450e850109d624ac6c58a1300f210ec25a873908b6285c2328a15017215bc1bf838114321e843438d809b171ce4235839e9acb01040484d4d8d060e3c3d04d4b8f9a)))) (q (q (ReplayFast.packedGroup 6 0x1d940454e79875e10e2689c45f0c2e344a73bc24d050539d607a80288f271e4c11f4e73950e01e44a4489d8bae14ea3c9c89d01210d261a4836c85130a243c982869ce301dc08b4e6f918623140144e6d870232f216dc1bf05b51bfe22b86fe8937126c0694e6b87c2035c0ce8d93085132e614780d2996f32dc6194c97992e141464d4cb79972141465b4e69869a1dfa180c70d0601399e0f88815049e0a02732c1d10469398e1bd8479095d398605e80c3005101b607081f9075601b272fc3db07ae39762a983c49cb7016c01d80929cb311d427087ee9caf2224446802890eb0d4c43a4e5588ae14226fac5cf12f906ae0b48359035535de22e85088f0f13843c3458d843a16321a5c15f06950636258818c83fb07040fe4b3d807a023a15fc22116790a8615f82a087cb0ddc1f24ae98d7e1cf23d1c4ef1be9072e3938246836f06dc0e544dd8d922ba2260c60709821bda1f8c437086a0ebc6bb40af89ba02bc1f843618f460d841b18c149ca71c6c392c68104810dce39283728f9f10fc3e74e5189da1e82660c37d06f611740748432997f0de41be84ef08ce105259bccbf193e18a46604217842e2cda727c6c90dcd360e2728d8296d302e45b445f586f20dec2fa4d838296060c6c14e4d83a208fa725c8d30702237a724c8ff11ee0e044834e4783a20b7206fc0df07da10ca722c70f14311a5e1d184e9096a0e040a48d33031a1f7c3e9869696ff11345bf4e438bfa16143274e4189da124271fc0b912ed38f60f8834d060538ee12681dd04c5284e2cd8a128b8b15cc2e2853a9037011c2ac881a9ba302046e84e398c26183c29d4e37838a070c1934e358b9614ea719c5bd050937e60228df883c71554119803f03c5389e1188e269c630a042bf86209c5f15fc1004e2d87a6024a0fec52d03fa00a2715c579040138a602f805b05091e4e12787929c4f15e4712c05f0401388e2da824a873f0e7c14c4e218c5a0a5a70fc0b30b4938760fa823683df014c0f74e1b813e092a70cc5bb049516362a0862d0ace16340e4456d81f603320f7c56d03dd385e2ee853a9c2b1ae435a85930f15384e19a83249c230a8c1394b3d843a088c59e4e0f879e34c2706c0f716ad382e32f82b89bcf00ec08c8de69c1316f42f84d8d89ea36326e1c4411b8533fe2438cff16a5100e25884029c0f153c2ab86b29c0b181c24786951b4d0a8632d82a09c0701042a983d10735380662c8c210c6631526ffc1250256105a59bcb3718f2318c1098b2e966f37fc103821f166d37fe5a48209191d2cce27a84f70789032e009802101952c9e2ac855d0481085e10b821d042208a45934217842e088c1058b32842f085c5944dfd802203326fdc00d0032054a6fcc55b03c537de05c81169beb114c2834217842e317a6f9c7a102ad37c6021815681e713b428540ed81e603b40144def808e379a5cfc103173d379e05180cc9bcb029c06644978092125a0dec049009a12420dcc1b9037a0bca2cbc5970c2619522d8c5b10ec537763b180b909d216c2260c4c1084d1f3e1f0860708021f3c3794da38f42368c3d84dc18f621e8409f8da3809605426cdc4cd099e0c926ccc24d04c90c8619e83211b71342e2f48d95035a342c26c83af086536562558167086635de1f680289acf10dc21a84ab09b206b269cc043008e124269ac3251b360c7a684c1f3050134060c581ab0352059c68447af81ba03840144087810e020401443e3808a1eba1d2c44d1bcd015625d83e107c61a943fc805507491e9e36d84008b1b16343d3877499b3135c20a4875831e06a2071c3af01c610ca0d3c1a7058621d20d3cbb3059a2fba0c5c18b02c6069a0a1c18b0285311e27b85ef0dcd30ae01d80cc975f0f842154b8f81720e045b44afb8bca1b9a57bc24d063d284636483229403181c37c49c183220ae249cc66105711fd60b38d00891f11241f083a3091d1a5e22483e10fea1a5a3cec1490966060c3ce47eb89f21faa48bc46d0a1d22be272815f1acd21de0c18d7c908b0e84422440389c20e04201487585822eba3cec1610f3a3662383c3a30e0d079e2af81e69063179413247ff82ba1e746be47e180960f12383c0790ffd0f1e1e384ae8aef15dc2ba84ae8d4f1c1c16286a68f5f156c13081e682f3057c0bc47078e0e30a23c3c3811a651c4e04f82728e0f0b045fc46a7859e2fba2d5c34319e9169612682628b070ee4623439f9a6a1e1a184cb63160604245c941e1816a0c240f0839e8a8f376c1ea439f873e1caa28cc0b917090e7e3928a3c8697051c6ee41e1816a06c40d983090e0e0d2c28c81e0853720cc68341e19a8a13c439484b3036206cc27283bb138a10ec22d829b122e25d44bb897900f2078214dc39f03660a6a1cfc4f10e5206c41dd86a712721ddc3328d3d0d76178c2cf8649115a22bc6d7434b816a0d2c1cf85198e5212cc0a482470d3e271433284890d7216142d480d30a32245c4bb897500ee112c2c1451989660524272815d0eee35dc39c439f89f612cc0a484e508ea0e7c33284870fbe14644b8891702be1a543f087390d4a034c0378079074216ac4ba45198292139425984870fbe34743bb8db912510e7e39489c5019e0e7c4b8891712ee02e435d85a90b4e034c04b830f00ee2bea1cfc7290b490d2e394839f048e19942a3898110ea21dc1a5439f873e) (q (ReplayFast.packedGroup 6 0x1b241af8ae703c1360e33f86e490271c644094c7383063b725e1c1c503860ca24c2c9850702262207ecb7101fa2c5a5bfc1c103860a125b2c0b916c92c2625a817892c30e8c27c84b508ea0524272873902ee19943a687530d4a1f043498d630b0a1aca4afc4b302ba060c0a587ff0596360a0bdc30f00ee05ea4a8cbc305a23a924a2c2cf18e524f61628c74924714ec6868677055e36b248dc607088e1afc5bf882110d31f4c3be82ed10cf127c379467389de3b3a1b8c6a112a221a4433872706e224f40aa81471236257c27886c9101e1b9c33989330bb6337c34e86b914261664491491b86e20cc449e43718d422544393837110ce21a4350895112b2257c1a389610e4e06c448d8183105a36fc4a249598e4e13c472986811c3615d2491c92312b2025c1898b089e73063c79d4d5d8bca1c5c3924a1983a2284c11b46a194323ce229bc69b0e2214da180cd5d09e21c3436486e70aae0c0435087049e7b031429d4f3b86a633da787c4531e1d286638c84f119fa0cac49e47978d361e5a30cc61914313ce6197895e8aeb1b9435d86b50aea35ea71ac4ed16b63a6270dc6851bd5372606080c9005134a61ba8dc8978311e423d84d109a638d24f4c9e9176a0b2c5e049e985920b4461b41cf8a92073a4acc9e900fa01dc4ac46718b6a386a0e7c481039e34a43384f378a5216ba79ac579000f001c1008069095d078e12e81e29e6704045b84f319bde379c1eb4179861a05e2797c46d0a0d2bae25a8aea9e5b1ca42874f2b8b9e0f8427586070d7e13ec1d1848f1b021f5424e87c90fde06542004ce199c21e1a784c7d31a3a060c7844bd788ba2f5a63bc20904363232160c2c117920b0c63b42c1859a0b045e84cd385ae334a6d3c43f1b4d3ca63038d769d3f06fc0e082349ba706bc68d427384e634dc6964cc3807e32ae2aa81e4994b330c655862b1949330e317862d198532c616c8e9e98f7305c20340af815e374a384c18f0d9e1c2263acc7b18ea0b1c6584c7b857a0b0463d4ee78d3e38f26bbc7d30efa10aa2e1c5c30b7e0c9259dc4910d21120e6358c790422318202bc05709050bd634a82f4885b38e4327413d827a0542215c42d0856127c59d4bd781ce35dc0d784cb099e10cc25581a482270f8422080d709d202e40c1819d1dce1d8c3b387c90e96044a5e1cbd7059e2f0a793c4711a7d3a46388850a9cb705243ff49c3819e270a250c7d31a3a128241dc683107535de0d78d76942f1a8c50b4405880a3a423c3c4b10f0d12e608c8e5a80ab12e402a4d3b9a7a34ea3cac34d0f2933fe2728cfe9b2b058c6ca49d189f627421dfc4b3077d1ce625987388adf10f42b74697887e1a5a792c5990d650f662d683d89e470b54790c65f0d2136961d0849f1b4a10e2123c71b0cfe091a789c1611e252a5e19b833b152d3b9e06b8ee708553c7e1d483d49e3b187c21c4e4580020ebc28646158c2a391278dc2671d1e098a78cca13047d27a6491807913d107fe15a81fe8ff71fec3364f178df2127c2604f1584ae02c2788c0771e213c4e34a83509e230c3c0be47f98cce19a43fc4dd988f2376216dc1c505b5115607484551e1f0f9c21a4f0d85262832785c395092124ae06b892a9ceb012411a4cc78db6331a41bc0ef1ce9128606b8837094210b2784c3e113f3035c4fc4f078252195a782c3ad095d369e3038da705d93c0e0a48a569e03004c012815087eb0fd472c47d78892123c30383e107461f5c6c084bd0fd93bfe2ac83c497f72fec1028c08894b0e8c25e84a49dfb0d3467c4835853a20d277dc24d05010c160e281c106093b561538ed49df318bc6174ef783b6098a0f7c20f03dd01b6041816b00d930f661e836318493bd60e281c3063d3bce1988a5c9de30e8c21e83bc9ddf0a1c776c06504013bae2ac85570f413ba602181529dcf1f743b5819c849f093c60b4ee583a23662771ce6104c53b861ca84169dbf02e41c0854c9dbb0cdc0b082ee8ff71fec4154cb99972290a522c5cf14893b6e22b8a8e9db313bc23285089daf173c5064ed5869a2bda769cd3901993ac61fe8eb10db93b461c88b5b1a7206f40274d8b887a362a6a5cd4b07fd3b3e229850887270e4c7284ecd82ba0672765cc25164a086c5fd495d81722572764c24d1b353b1e22b8aa29d8b1aa46c84ebd81ae0f8475e468b8ab20e5a33dc68b0cf614ea761c4570a0d35c613282630b9a35c275ec1a11b263af2760c44119f53afe0378eb89d7b11042144ebb8b9e24da75cc3a708ae0f5a173c37b05cd2bee38e8afa822b1d1c08a4ba9975214145ce4b3d83e239a23c6c44b0f191bfe69c8e988a8f115c1d385470dfd211e4238b3c9d6f1eb41b44eb583e208d257fcaff1602141457c4eb388ba038a758c37f0cca3942757c3e11cb139960f88e649d5b0a9c57b4eab8d1217ac3744ea980fa05f2753c0451cf53a961668c7a9d47015c1004e8b8a3e3a2a501c04d14053a863a481149d3f01240f24e9d811a08f274dc1d105c13a6620388a11c813a5e0df81c304c507fe0e282b303fd3a5607081f305093a4e0e8826299670b0c6594803879a200a748c5590b8217c2747c55b03c93a362e185f09d1714a42f84b9f964a2e7c6124e898d7a0c92743c1f304713a1602d808e9d0707e41814e8183e20a0273fc5230a6217c273ec0e907e139ee2af81e48117) (ReplayFast.packedGroup 6 0x1c6c4bf4d69835e3c9a1e6c67f1b1a1aec1e6865c8de305a434f86f09a670e8c30380d71bc2180267fca43147e289c34b8a3899db060c79f8b52891306d41af81e084932cd423585a7091213b435d84a90491271e25a89c699bb0e8c729479981ae11141d1815d0f322baa0f3c1bd03cd15760e081bf046d09261ea83db0aba376a02bc24900ad334e18688ae938703ec4e14ccb80263c0474c4cc79012101c72885530096200c1e684650b5d323e32f8cd2991313342e54b6b8d3a164c35c4a0d8cae373c32a47378e6e0a1a194c259065104f627a84771b1a19fc49f86bb0d6a0de42a9804b1e021a7434c813d0a7635ec5064b2d965a309a01ec03d1b3d1e7e3cf8d0695ff0074013816d1cc50876647821d19112a6e1c0856e8ebb086c5f4439980960e62180cd8d127e12343ae83008e831d0459a84ed03c12a660c184b31cb52a4e0af8f109023363433f84f5164e2042250c1471525045606b84a102292a4e0a489fa951f060c3ff4a8b81e635a44044a8580f23a845754a7f865627fa526ca2f08b628aa506cd470dc1275e27b8a0c932b154c6d0496789521aca4a3c3b3012123160238eb8918706bc397489f989631243128c4c88571dac42887670fb2035c303842a907b115c6ef8db08f3b1a7c6e3475d809604f23abc7570f0d125e0268496835703940d544f7866e0c343ce440f8fea12ba1a8c4f70bde393a180c4f508ee24fc33f8d8d0dc2012c2078dba833f067c0a28351029224fc549419f86a20404278819f0c0a29fa0cfc3510202067c54d8301132a06bc4b3430186a2067c54d88c3118a1d7419a83008ebb060c1a884f10202067c54d870d1e5e2a1425a87ff06222934399c6810bc5067e1a881010e6626540ae81830676067c3b18591114611b42338a8515161e1c7878a928e670404263c1af1d9d0d4639984ef1516133c26683511526052454c84eb0202131c7a08a7f0e4e245c2878a850876117454783e1147616ac76b47578fbe1f4c6c544c79532131c08047558e221a6c6ce47339532040479d860583661bf21a8ca9902020d44263c1b31e75123627686871ca20db4302435189da2a6437e8e9114fe2a6c080891f151617ec22e8a8f07c21afc27d84eb06a21274767899503060cec263876b1af90d4635f810106a23b3c4ca435182ba060c19d835088a3331c66543bd83a216920b8c4e51bd904060b8843b0202251c4518a99065e29fc39389bd101226543bb8a9282e30ef40b88f4914fd0ef60b88a7f1dba05c453f832f1b6a2a620ebc4b50d0e1e343d0814506fe1d520cec149096633fa0b8c17110262654228819d128e01e41de419d928e04043bb8a93033a1d943b38d5510661d2c0eb4451896a0ef6542872719d5075e0ae8177028a065c72081d702220dfc54280d501ae0ef444f8a8e833b251c0808777152613b40c1815d0c02067454780d508a611447228d1482e3251c0808813132a1ddc549818302ba2a2c05c8171150a12d403c8cdd09da051471a86ff15fd05c64098995128e2a2c0808777152613b40b881ed151e115c393850683db02e478487471b8505c6409899502e21d744a3807713ae01bc54581010eee2a4c0f680b903062d4c3ab8f09151e115c09b8eb9074e1ccc066848d16d51d764a38a8b10262654080877715261d740f64171928e2a2c05c84e902021ddc549818302ba03540ce87630ece0dac3e4874b16a604440a281711c820dfc6f78cfb1db62e0a409c1b106891ed60a78ed08f1b1a1c3da475d828e1a1c526454d8076024400bc017019904064a3878d00f22a14037810110262654332854d15162cfc7a98cea8a9b060c05c81ed15260524259854d1ea20dfc3ab8eb91e122a3a0f6c0b909d2060c0ae8e51080e0dfc0a28da916a61d8c3ae81ed033a1f3454780d507fe0f7c677478d8202204c4ca818302ba19944a38d33152620f454584e901723944203837f028a36a45a987630f7a1d3c3ae81ed033a05dc3e68a8f01aa12d41ff878d150a0f7c676483d928e204c4ca8d331526057433287a5150a12d441e8177028a3d3241ec947102626540808d33152619943d2818302ba1d3468e8601033a2a3c06a8d1508a6101c1d7883d000134ce0c1815d09ca052425981770e9a1d3c68e836b0b2218047a88b531a662a3c0598a8b06fe0f9c277810b88a6105a080c813132a060c0ae8665128e042c7aa8a93029212cc0bb874d0e9e34741b5819d02023d427aac813087613b428485071ea71c9c0da410b8306057403c810b020a2a140ce876306d63d4454987a515163d142034f5189ca05240cc4f4f8b5a0f6a4dec1b10e4e143a409c9bd14fe19944098f409bf737ec41e49bd836219944de4f4d8cca1ed23aac75502e93c3e197832b1532293426ec71909b91e361d083a7150a12d43c6475b89da11dc1c98f0f05fa34542be8d0c83db1d743e6875b1aaa3b0454587a5150a12d403c844503d93b0627480b91d813d2e34d871106b93d2638c8f409e8f305c3d84f45828a2d4a7a1ccdf048115de2bb85ae9e830cbc54c4f3f9e121d5a79dc32f14fd3b761958a4c9d9f039443a4eb790663ada1b6c5530d650d161a2836c870f060c1c34cb18abe32c275ec1c503820bea752c18f0d9e0d5c1924e538676057475e4e1b8bca1c5c7274ce18a9e17c2573c315029201f4670471b8e36))) (q (q (ReplayFast.packedGroup 6 0x249a0bfc489048e034427884dd016a0d940d7817f0e32228c38d84651132226c33f86e10cb911964948a0500f212d4505814909ca1ca4786846508b6281c6918a9b14111ca65e78dfb16851b866c6867f10761b84204859b1b5d1b866c6867f1076102435987db0dc11c6e38c80b506ca06bc4948d4519d63c3469180cf170109ce2b4827289bb12240cd80d11afa0d92244c0d109121c6c18043cd99fa27f2180c0d1048e122418084dd036a0f3438a80b509e20cac27b89fb0e3233f238ac4f10d921c646c143cd89e205fc38c88a31e5e119c22e8a05140e282434b83cd1415137618080d1048e02d438a89d7147a0cac26e89fc8e2b03442fbc4f10e3a35aa264cceb144a1194451417d80f212d41868eb702f90c0624483011afa06d2250c2930672132468f430181a213c418089750e323cba180c489048e25c40d980b5061a057c06883b30e3212844c086c311461a6c233897706020efc4bd44a1816a1c6427884a11ad625f2250c3391146119c22e89771c0a25e2244c36501a1091e068824709110b9e1ed83dd071a0b9a244c35b09e20d9438c84a1016a18140d88488894335d4671424781a2091c05a85f706220c5406987191aea04f4378896f0942055419d834d17b51c2638c8d748bef1c646ba813d094205545ec424786ca0d7c12381e08a333b143b0448986ca091c2444503840e326227fc171105215243fd449b8d3e072a24cc69f168d0fbe343849487330dfc7604349854e1de43bf434582c20fbc17a40d181a202d424d849883971c8c5a340df888e0682068c0d10e4e06c40d9897f091224dc0ae88090e2a037c51383490689037e21d8183096a271c383874f14720dac22989bc81a3034449b80df0e121c9c05a40d181a23c9c521891f146211241d984ff0e22291c0e58503147211742fd8a3f070230fc1cc8dab1772065c5bb45038746123c7028da70fba283c251876b0b021cbc4bf44ff923e28c479380d1076603cc287845d19fd037e07d80df14861c8c38440df81f6034422785030526188c1af84ff0e1225fc3888a470396068451c80df08a61d1c51880791bed13fe27f80b509320c3418a8a0f0de2034a27fc9370e4e06c427f44998a321c443918a47148612644bf87290e9a20cc3e987ad0bee24dc14981cb06d117de0d78bd7123e034451c848f1461126628c872314861c4452387150306057419d8a9906560bbc2c087ff147e27fc1498cb90ed6126425a8687126e214437c8a270f4a17f4316862f08da16b42fb8b368a331c5453f8c390a3206bc4bf818303962a643ff8a3f096a13b47978a268a331c545ec89370a3213bc67587a30a0e289c51c843b00f20e8c0eb8dfb1695146649b8a31019e1462394c71502ea01bc39481af126e01e403b8a2701a616b419589ff090a283c0af8d07147e1a1c35d86b70a0a12a47a747298e2a034425a81790e5e283a38ac145028e05244ff8a3f0a1b1a1c2034503926e14242778a31019e35ca06fc937148602d41498503141e037c1a68c9489931df43e98607088e3c5a0e5c3350eaa291c0e58727016a0cec19c871512fd072e26483350eaa291c49b87090e5225fc19d833d016a283c34f81cb03c211dc276868703ce27fc0a3872d0f3a07c40fb850d04691cb6069831300ee2f644238b4a8e530cd43aa8a470e1206c405a83390e2b283c2428a7e8e1324dc27fc50b09de272c51844c9866a1d5452384c91d9e25fc19d876f016913260d781b312fe02d419b833b141e1474523449b861a037c507434599d6290c22b8b751461037e18a831101be034a0f6c44103d90d0e3e384008353063c4df8357095a1c240d440d181a20d9451383430e290a3607b88748343057406b833b08560682068c345167e0d0c05a80d11a360d9419780cf0c4602d451889370172126c5b9830d0622283c06fcb3d13fd03461a28343167e13c438a80b50e5213fc39684ed147e05245188623051a034451c843f1772010c3cd815281a30e9c06f882701a232e40218bb0851b13c405a87150e521c4459f84ff0e5a28c427684df099613243a0843f051a28e23a0ca3f029212cc51886230bee312c5bb8bb907f620a461f87e90fc2012c371851f0a4216840a98179113e04ec50786210d3e1dc2396ca31019e24dc2268d728e532cfc5188917019e272449b4715865e02d224dc49b16e10d161a18759016a0d941978a4286871cb41a2834286930d7c394874086871da459f835f068624d44c08b7b0e2a0d2249ac76906be24d40ae8d610ed22cfc5be87290e2a17dc5198a4513852df659f80fb019e03cc5be80b9146628b43bb86651b9535863b48b3f06be291c51887150a1e1d041a4845714862dd60898a3886871da41af8343126b1c9c1a4cb3f0e82245c2fb8935125e3aec62d43438ed22cfc07d80cf16f60d246b08a31141e02e419e834316e935860c180fb019e20b45038d2316fa1ca42fb8ed713852dee07d80cf12fe38fc4bb8b7d0e5217dc6fa8b7a937b2d4c518472d86ca370c4968a27137a25d46b0872d144535860c187770cca372c0e58da9145126f66e18d611b8e26f437e84ef08e5371e4968ed90e52272c5104d619ac2289422d8f2c9ac3289c31189bd0e4e114c6b04dc386ca1c9c793891f144e28946b0c5f71ac228826d4c82d1409367e0ae81129b3b05243c34d7d8362) (ReplayFast.packedGroup 6 0x8c292801d0062188c29b84c101f221cc37080d7088e24542f988ff0be2173c5d38bab0a0a2e6a2f9c873002a00742f9846111ee024403c8b030a0a2c1a2f9c1b5172d130631185330a4a130447f8467197e209c45185f2898310fc260846d0e82188c3cd44c187e6188c00a8533004e149445189150be21d040a985cf0fb62f82018c379002a00743bc803112221d842fa849b11fe23dc44b8095087a0c5403e879910e611c44048e49169d0dce18080990e520cec260832f06e6243c3b787191aea257c45b437386be1c8c2fa849b0dee11c41b988a3101223d444a8ae712091bde2fa876106be1b8443888fd19ba23d2260c30106be026439480df09821b84438832d10b63b5442b46e1836a0d92260c72906760c04396815b09820cec2c0447986fa11e42788d8e8983181c1bc837d06f61d9c3b587d910a2280437b849f0d7e130421d843f0886228c47e88f5123e13bc349cdff07ad0c0604c8729002a009c011801d06021b84737853711960cec57f815d0d262804427841f0b011b863708d8711951b863b088bf0bea22f421e86e119ba2172370c5f5117a1d8445f872308e20de43a08e6d11810c0629b80990e520cbc18086e1122a1c642788cfd065622e2370ccdb0ed6214419b86950dc21c642788cfd14020cac45b46e19402243a180c35f06021a843a084f712091a862788e1a86e71d843918d7911f90406223842a81330dcc2638729002a009c370874102a61c3c350810101323d2c4884099802a008c3b085f5019a02641bc88ff1c921f6c5b441018dc21a8400a80270e82054c1bc80230e36040446087610bea052406688bf171e22f238dc6e10d421d04186815f0eaa240c683874d0efa2ba438d890e8eab057c18686950e8213e400a8023003a1d842fa80cd01221d5447d880711e51d560af830d0d2a13e423a84b31a0e1d343be86a515d20e8c38d88f48d431d0442e86a110d61da4186815f0bea0efc431470f8e1e1d043708373098e1ca4299852d0c463d2c31087550c0e204c42e86a106721a54186815f100a1be2409c607002a009c0a984470ff612840a488c08ff71fec5f24755865e245438dc4f10e351c3e1b984c706ca1c3c0d488468e1f1bb438783650dc21ca4299852d0eaa188c310881309422322409c293002a007448d8813167e02443038b2100f2128445e4813917e128618684a08eab0d94197890f11921c8c3b085f5061a057c07988fd11ea0efc482470f86ca0cbc4384373898e204c455837311ce1ca400a8533004e14b43a088df02a605241a9875511de188438748ab90c21ca41b988e7088e1b8445d8015004e008c3a0815302be237c0a488ab115a33ac06688d301722db2456c8e70e5214cc29687110a0a23bc310860717c522ae0a48861002a0074467809100f225842828b0c86e70de400a8023003a1d842fa80cd06e6218446988cf01721d0404880791c962bf21b9c1b106e522a611382211651229e44085cf111922962d6808e913f181c34a86f2913b16246b1489b82962f9243ec32f10f9226606383bc90cb13cc2484855829205e2423c32f12291f6e0a387db1171209e1bc837d08ce13bc20b481197ca2efc3fdc50517c517ce06385f28bab005400e8091004e03cc0a987fb06e2175447947fb86f205245db8b67070202e443147e382922e421ecc37906f601bc03c83d9119d1f8634387a48fb70de40a2814907de241a3e6c20105011eb663a8945059631d23d5c379002a009c011801d1106363472b479d870205245ef479b920e244434b88f68f2f1d0446f477f91a606cc43247798e221c8c488476f86f2240c6c6890e8beb11ac2fa476990ca21ac3b0c7231389160e2c18c568eb30de44838d8d12291c3e3038bbe81331a6c38780988e830de400a80271c82394434381508e5b1a7c731471b8d921c6a394c73511b61ca448084f10e320cac67e88b48e531cd419788da8e37063c6ec47038466330a370c69f02d2398a32ec1831bba1602306c4d3095d137627a87a08993178444e44c589e2141a252c7110d6512265ef8197171111962af8f22885303fc57c43ff87460e041f08ef11ade10a21e6c7cd07fd0e66408836386f23632123c21919190916303886882ff16a432b40d181a2122406981af06c9034e068848901a605fa0bec15f02f9034e1b281b1016a1c640698d4519d6228c22b84f1048e02d418680cf048a2e143cb8d2a848b0c3419c824506d20cac14983cc848b057c18687a90f561eb43be836b0f9220cc39e8d07098a09142508a3d145e0e646c64245946a28ac7a2893e81a70d940d880b511461c641868363048a034c3f18703169509166c683790cfe02d4451871909e21194122865d143e1e8c37088ad1156215425088a488cb363449f804b06f219fc451871909e23c043708dbb04810d8e1b281b1016a0c34451843b192e0d9438c88a3036202d4186815f06c624cc45488a714460a4c25a8aeb147a1d34371860d08b61df45208a3509f61a54252873c86c70d940d880b50e3213c42328247052601e408484c906a6033c1b18b8688cb057c1b281b1016a0c34451843b0e32119449683bf12c224bc3d1893088cb0d940d880b5061a057c683874f06d61d343be814911461c64149879708ca13245108a29168a2d4a232c43b077e258452689c50f4628da123c32b19fa)) (q (ReplayFast.packedGroup 6 0x20b4531849f15a5178e2f18a8906b61c7a2f1ccdb1a3a1ea419b87110d3623ec47c832b0616298c4f685e30d721c3c33b859b0d9a1864509471f865e2b4a362c6c515a61c241958a628d8b0cb45318ed514590b9639e830d05c919ee13582631dd63a32018cd31006112ee6c084bb0f89183630386bf09ce173c1f088690f8e20fc7584595896a01f444e436f89de0bf2164c04519550786267832682ff0dbc0f08831037e179413380c30e3e09045a681290d8a046c329859502fe39ec307867a82ff0dbc0f0871f0bca099c5a6812902fd0af615e82c917a115ee2bd860c8f571b24193459586fa1eaa288c7db05050dbe36a80d0848f14441b78e27048e326c1028c90848f081c123451198fa31c4112820d1662389c632443186de31f4638822516610dbe1b78b4b04322d0a1b7c21f1b7909d61bd837d0862008a0f0cb4d04ea0d7c1b781e0863b0ab418e445f8c26165432a436f83860e6213ac71f0bca09040e1836f04ea0944329864f08be008c28847e38ca615cc32b46c582523c1c2b986528cf313d436286790dc91eae1bd87ab00451f6e30b80231c711f5e009802502a60b6a3cfc18302ba1e7c7a8451b82e2146c43b44f989f23aba3d6cbfb18491eae22f84328f3b286c68045118b2614423cdc3e1068d0b2e3108112858b007c6fe42c385860af43cd82c705962fbc6588c288587309c59682c3058a2ed46588c368f37309c1648bb28f330c7c49c83248f2f1e5c16782cb17e11e5e61b82c717f10bee15381f905f5198e15786628eff13cc3d047798ef2087c1128c6e8ef3326410d8c788edf16440b847698292335c68347679b0a350431c47598c4e18bc60f475582aa0db416e40af894e02ba396c4a71a0a20ba18bce51062e101a087c2d51cf504160828107021e2c0a082cb17020a2e4a394cc1b163604245bb46ff99621bfa38dceeb0be1003e0078d6c8e2f154c34186b28aa7154c2a887a08e1f1a6c2f185510d711c1e79781b48dff353c2af8b3a8dfb012465546f7865e03422e8c723143d16ce1a98a1c87f718a42d983fb0ba11a4e04e8e108be7089c71045d58abe1ada2a5c0411dfd14ce1d980968a5b1d340ba452583ba09a2289c44b169d140e55283811579130649e87ac8497254416482c705962f1a0f5c513049506ee0f58d3703750c6e351831a86db04fc0a941cf872e36cc1b64037806e073a1ccc7170731026625a809884931c8c12444a5896620a224fc7191b69124634d84a482e312cc0b844879982008a241c2611bf10dde279883a80ab0ddc02a4479804634ea144cb7f05110e1e27d87d686e7111c495434789c228ea180c4f115f5088627686fe843b30e461282250416389c592420b984a30e41068c08836707ec18141818da2285a0adc4f31e15055e0ad81570906083410a8c6e82b7056c10e82190442322a0adcc6118be089c6314157840a082c28141139c02044c314862d18a5044e60f86251839035e62e8c510c4e316a04cc4450e0d00c63d082d90921008e0118dcd006202640118347111e1c9c39480150a66009c296801d110a188430380d709de33ac302887f0122214c3a0815300f2220c0a48b0e81af221439385330a4a220406b87270daa0d942788479101e1eac0d981810cca06744294023813200c439485330a5a008c29b8621111e008c442860706f20054013887d111a1eac6c687191b6a21e40ab889a81af17c44538cd080470de400a80270e461d842fa888110fe008c23888091106054c3ce40238ec222042fa8723002a008c06681b50ba900c6018830101ae14dc47740d7860200c439483470306044c0ad80d70ec217d447f837311ee0e8c735887303663c9a0adc3470e4e1b541b284f1101e1d640d986650eee21ca06bc301068e035c089c15b02c21cb446540d7868e0c0439380990e5200540138023003a044c30280f910e61d0406b87db02a62e42089c91512220de4299852509da13bc47f85f10b9e044c43981b3122e392462143018e6a0c021b9c72706f200541bd801d0876143c0d9837307aa22941eb437386e61dfc22288f086e7110421e886286030c0427780310e52234c1b9843f087a239c2fa88ce86e700c418084ed11be11d426f81830e5213e427888eb0d7e13bc46983e10fe6152c72c88490faa0dcc47385f5119e392c258882886e7181c176849f1b090c06376803101321ca429980230a5a007418083730e46239c3108607070e03e443080d7088e2ea21c3c38706f20df41bd843b087e110c28488d30d26233a1c3c6070f2e11fc00a80270292054c4084373860200c4394850706e6237c1c3847108da119c47388cf0d2e234a1c3c30106e61ca4018886101ae007404c802301f20de41c387610bea233c7258ba486e700c41b943878dda1ca4299852d11ce18843038bac86e70de472886871166363419888ea860302643948023003a1c9c302850701f21d0421d830106e2060c0ae83730ec233ac4818d3311e50dce06b8015004603345b288fa8603005439380270e82054c283843b0c0a1bf437680310e5214cc296830102920dcc3bf87690ec2181c31087fa86e718143938149096613940c184f907c20dcc3b1838686e7164472c84870d7e199440788708603005439380270e82054c00e80990046181407c872901ae1f8a018c37306020d7c04c87290a66) (ReplayFast.packedGroup 6 0x2fc3b08139049211fc2428155093605246b4876100ce19940b887e90dc60cbc0ac832b13a62b9c5304159837227bc4ad831102b1019e0a4869f0e462d5c0b48aef095e019c706847883730cbc5324139829202fc6b4876109ca04e43328cd302e21f943e0832f151a09244a484b31ce62a1c39c8381089610ba09cc0bf0e461d8429b852d077e06e4195832f0272293a0dcc0bf0576287c19781390ae22a1c57389d8827313ec259847519a6057c42a830d0d2a0ce429e874d0e9e20cc35283750a921e443be859105ea06e409c82f08ae30cbc54643bf865e0efc54e452d8ec2092227fc6090c162032244c32f15390c8634a8320883715f468841398ae204e220cc365102606d21cbc6950c0e0c8205fc0bf08fe0d7c364832b0e320d94451849f09e21bdc3738c47087605543728f390bd619940da8707072e04a4244841902922d441b38810883326144c342a59106106420d838b1715037e229881e817f1ffc29b82a5065e02fc570896301be06261958a7081bf12cc0a48485054e26e419d8a8f0eee0c5433286f71c8e27d205fc5370ffe0a94197847f06be05242c38189017e055427f81b50656211c19d815d01be1974534867314c913fe1958b5701aa0a4c70684ff14d20c5403b84470c0e35dc29640bf817e0a920c4c1890b2b0cac4a041898966052424282a7123a0cec5478877062a1bdc3b18189124913fe3788e0d139e111c40842a58a6e11d4197859515c22434484819f09f616da09cc65b096613ec272847509fe19b4360882b0df61cc42dc82a502721fca2dbc15f09661a5442a874d0d4a0ce4186879105ea15c466982f10cb61d3c2c8877d09ca0cac405873c8b2b1ffc19785370b2a16dc149832b0dee2174527829310ba12cc0a4847f049a170c4cb833b151e05743bb865d062a1994546875513b1170e149885d029211fc1a9888d15ee1b4c2e18a8d0e1a11344ec831500ee35446fb45c386a62bdc156888d09ae3b240c7824d0526217446488c70292139423f85c30192276420e831500ee17340ba874f0ea6164441284a506fe105c21d845310fe18ea42ec33910aa0c3475b45c395ee3b942e182af0d3a220a2e1caf7055e170a2dbc4fb09ca11d4437886d129212cc42a815f061a334c19c86950b6d165623f8a9d12ca21540af830d19a6222c14987530a7a19943e0874b06fe1bdc1958a75031e24544898353049a366c446831f09ae1b4c156885d0eaa03244fb84170876114c2308adb0b2a2b2a42ecad70e1a02e42268e7113ed032606080c90fea287220ec4ef04d2107420d84611a5d1d560e882e10cfa1d522e1cee50b86217244ac06f1e9d223e35e888d831e0d4c67a4887865629d243fc60715211ffe19788870a6e161c43f833b0306223419586f71daa274c0a484b3062a1ffa446c34d030611fc59e8155029212cc3ff8367179521fe44388c3069a1bdc75688468b0f0cac05f8a748313164443f8e46817f3b5437b4087869a062415a8ee702ca3af434f81f703e22cf42778467017e10ac3ca8087047a08d450981d30b0e0fa420b43bf95ae0efc565488b89ee26ea443c537065e223444384b30292131c4cb81830676257c54788770dee293c18a876313b20dac0e88e1f1ea121562598854910f131c27b86f58d2a0ce427d84e508ea221c44584b302be334c42a830d0b6f1d343a7832b0f221df4352859105ea0bc437a86f90ae2196c2db84fe911b2a7427b84c713750efe0af830d077d202e36084fe8fa70e8c21e87d3101522162588ede910717b470b48819dde39da0c6c3a3087a063243fc66502e11f9e27784530fcd14f62728d070a7a129243ec5e9057121e605887f48e431104390487384ca0b24133487184ca3a9c133486b92d2263c573899090c70f1c02b485d9426286435b81f50f15216e1958a4e834b133c0d2485788861652429c46719d1211e195832f131520ee19789b890631b5435080d090530ce40be4827849a3a22383c7070a15204e36a84c71e72034a408cbb1179e14145e6480f887e2eba375c59500fa1bac3e146a38d460bfa403cde504c90ca668683290a75005e00680168e5718cc6244721817213a41f08f0906851c7e21f8f2a822f1d2c08b470f86260562386c24d1dca07442f8855704c60b84021836c8e0b07446e88ee28d9b133426b8416848f091c0ab40bf817e0fac0c980dd1e2917562aa85d48d8b0cac53546c386622af221cc439004519f60648ef68c330cbc56f460586560cbc53645e3865e26d22d5c32b131109462ee825104cd13161978a94885702fc6ac440b88720d762558b548363102c135417f93260d2c4c440af815e1b140bf40af815e2b4c215835d135606c428584cd099e16ac516442b865e2aaa1aec5e315561cac2f1817f8e4e2aaa057c8fb11f218644d585e3155602bc5688d4502fe2b1c1b888a312b2116c5318acd028e0262057c6191356178c55584f1015e18141b840af8c3226ac2f18aab0e4205740578ad511f623e41ae8ac712b2298c0a389c70e9a34746dc8dbf15110d7630c89ab0bc62aac390815d015e2b542788ec3098a2b3421d818308561802057c8fb11f219f4361870d09e22aac2f189ab031e0d5c1ae80af0e091b1638f85e31356186679c8a2c8bc71c7c2f18ad10e46066c1af8d788bc718642f18ad48c331b1454481830656))))) (q (q (q (ReplayFast.packedGroup 6 0xcc453940d180fe0cbc42d8337065629d4068830d064231cc1a285fd0c0e0a4c0f48a69049a1654074828480ff1d04276835f0d361c443678e910e2e1c1c38081b510a6332c1b4402d827a060c0bf805706be1a1c1ad8339080e1c640a2807f033e0cdc66d832f0ec61d94570836b10660c340bc8f1318e60d140ba84b5096e083c0cc8109005901fe0bf8057027a1a1c203814506721c641af835b030613b406985fb036a01fc0be832f02ba2a74546833b09d216043b186f706d6066405981a105de27620d0c1d10cf505f603f8687080e05143a087a5065e2a744638a87067612d4547831513b2093c068407f81f61a1c203814f028a3944276833719b60cbc3b28d1d10661ea418580d1034205f416583b3005b336c3b1836b03060cdc78984b703320c843b28833061a31cc1a2817500a607bc016807e859700c46dd8d9882fb27dc0be8aed011a39320d0c33719b634743d4830b0d0e1e9466d876510660cbc0bc84b5113227aa0becb091595034e3438407029e051419c87191ca20d7c1ad843b0a0a0b2c069832f02ba2a744a4833b0342197454884531519034e0c184ed066e058466d876306d60cbc069817d06223c4c19084b70c0e066405984891caa25745674489873636ec12685248623259432e8ad682fb0cdc66d8d1d0f52034c18584610ce610240be83210c0e3b944f8417d92ca2b2c149817c859714143438407029e0b2a09ec17f00ae0c4438c833902790da630e83168623015c423817f00ae0ce4188883a86731a1c203814f1ca213b41af80f310121c1c0da8853025200c46dd826b0ded0c4602b817f06be0d6c3438407029a053c3a083110bf606d419786f7132e22244dd83390d2a0c3424483690f521df450086f9136217f473e448991120a3c127896c862313b4282848905260c441978997094220a44d88e5513510c461af835b062112261af835b065e265c4dd891d08ba11b423389b1135214044d642cb9ca211742368467062e36ec401851f0a420b2a1adc687080e053c72884ed0e223a442488809036a214c401417f80ae019c244817f0e320d94451870909e20d7c0da870710a6117405785ab0d8a0d6c1958a6f14ce297c0ae833b091e364c2c0417f80ce015c24484f10e3205fc67e86c482ff05fc1af8365036a228c22e849f0a6e0cac5258a6f072e299a0bfc71906be0d940da8853015e228c22e84f10e0e264c4d989a7135e057c25a817f136e1a541c3417f934e12d438587330bfa05fc65a8d8a8913019c24486f71daa1812244c067091214dc54b84c519b61dac19786f710a22b7456f830d0d2a0d141908c73140207a42fe824d05262b6414280e906e1122602b80670bc510be0ae82ef851e0c541774329854e39a41a681c106510efe3ed8736876309344404305865610ba178c31f13820c9202bc81300ad0b967a186f683af07146af405780ce131c02b416788b603dc6ef8ae280af0bc40eb832f05ca1d840b3872309da2cd466587410ae21bdc34186750fb613b41dd845b0e462cd468b876106a611dc0c7824d05060a1c03281a30762015a172c18f05ca38341a9869f02d20c143a084ed08ee0efc6a6851885cb059c2ca885b06720cac538829305ca223c37b41678e8213b40c78687080e053c0a684890e820d4c3438407029a053c24284ed031e161c27b86f71dea22341268ee5143616cc36884ad02ce1adc2a98e2b0b8a0a2a2c3c353031e1bdc77a888d049a032450d85b309ae21e202bc0570c9d0ec627683bb08b61c8c59a86ad0b260ec468c40579a8e20bc2fc80571ced15c639184ed166a1d8418b85530d750efe34f8477077d0bc619782f10ae22a52178c1d706721a542c3832f0ec20bc41248ac885e3057c186837115d61d343c882f1053a034c1a98af68b0f0dc40eb818f065e2b741498571152a0ce437b82e506a6209a2b8c4850c09157e22983e706bb0d4c07b835d0865075e2af81d71e9606e20ebc4ed0e82063c3438407029e05340eb84898ec21c8c59a848d062e12b429385b283af12142b88741031e3d2c24486871ca20dfc203814509da0c340af832f15c2075c56b84f7017211346a9874f02ea1bdc03b8ee513ed075e14989130d0e13b43d28acb00f2113c54281d701aa0e8c3ad8ada8afb33ac23083890f4a19d43588f1f09e515c67a5832f12c9157e7a586188a37063c1a9851a81e30d4c43a80eb01e23b247a3451b97862872279c47706ee13cc6868f3c818b1a744178d0d01890bf617e86d31a1a20bc782450186723812127c14d03a21c146e8824e89ef11dc7758d488937166435b4479809a0f72217c32f14e10ffe2198022877f015c18142818382070c14041a5834a14221bac4b1087a0ffa17ac0230f5d04e64178e14817f1a7434c84c880cf02fc033835f0bee14dc05f806705ea04e41ba869f0ec21c8c12486b50cca0efc19d851a877f0cbc4d4896d15ce26b21bac537017e019c17a81390ec209241ba833b065e13dc54c831513b10dd6435832f0de90c4619789ba827304e4197858685eb0bd405f85a90aba019c23f835f0e4617440e58d6b1bc62dac34c80230d2228342af85570a0208dc327827b18790bd605f85a90aba1c8c2e88de316d61a1433b80230fb6193c26486f683730cbc4434067817e019c35086f682b3112c03d8df682731d8429683be80cf) (q (ReplayFast.packedGroup 6 0x1d0475c8153119e2c2c2278e4b08a62c32360c267049b093405a426784ce02d2134c26901691aa61a686108cd7076430a42ef8c3e037a05ac02d016a1c9c016866a84af03dc70685e905dd059612b81648d371a6c35044f589ea3aaa351c02d11c518c62238445154518ae01688908c4f32946578ccf0c6e33222fbc5f7193e329c3138ca88bef17dc318862b195917de2fb8ca08d432cdc317863519991a6e316863719891a4660a82291631161e25a858687eb16441b58f5107ea06022d8c1830b6221da347c6870efd0bd607482f48ceb18f443b41ff83aa074c0ff451380f2144a0bdc15f02f50af615e8cb317b10dee1bd837907a919b6170813f05b9090e34382430d761a74663463d82ba1d9441984e68c03113c31e45778c0215da331c21517f9197609b8c2a8bb3176c66f882f1e490d8e23b84f50cfe363449f867906c609046d18f010096337c2f78dbb02761762010c021002606fc0e18e97019a179c132465b89b2133c20b826108290cee32e865b18ee0cea32ec65b1662081459c465b968631dc63841b1881206c2135cb230db62c7a002c26b04ce0774002463d8522375a30ec06f07ad18661988aae8c2b1a14170460d86622b02302c7571c860632300c6af108517e6403826a8bef189465145e39962353c0248df28bb31a746c844e19e7202d2253c2ab0d45091621f824483df083c0f740cf819e36521dfc0cf1a150df639a84e086e71a641be411982320dca1c9c41107250a0614083be818b129c0624289896a1baa026c04d0511174607b8023143517160ed82e10086098a2e1c6d31b8916e601689a4848f091c71284308b6f15fc32a45b3805a2b122d1c6850b4512062408c188b571a1c1e144e388ea138c3f7459d844e0834601459b8fa61f1a1e6c7e509860f32175cdb305d61aea2cacb5710f9161e1878ea88ae30c3c4a144918962124224cc49916ad0f26728840706fe05141e48ef08aa700b455b4545805a2b02292c02d1345147635f82fa87930f240ba451b9aca2ef2030c0611a290ffe27183fe8a332d6c28880908a2b38c4143451180ba018468c450192960bec4a744f394f20c3c4ee44e7896605240bb44e1805a267a26dc02d13311316016894a897737540c044b78b1218f442b44a5820236e2251c9a3067a2a02250c18b0f39126606a84471e5112462708a9a87ff139c05740cb99be032a1bec6750d65033e1bd837d07fd032e06585d9019d12262ab8dea87f7151431480ff07f6206414c4439805a254a217c095085701744204429805a278a1a2c1bf027103e61a2823e80c703e428a806301f107be6a181ee884f0ecc239439b87660e6a1e7c3d3079d08c602f823107e10f3e32283ce87e300ec0938e2c879f15cc1198d88872715646d0437380763a121adc3e106b50dbe01684e909d62aba1b4c3e10c0e10fc1afc4fb0fde1f544248867084d0d6e27e87ef0ec61f544fc434580761e4a19dc20f18c906ce35481b28673294c1c08a50866f2a8c1c08aac865f09341a68efb1d0207ec172432b867a3c4a054c477015105661488158865313b418b85530d6d0c56303880e86230404303860106e6128c3ec884d1b090c36185892100fa252a185c07900ee276a11ec23d16e507de68681f6861300f4182c00f16010bee22184b50d2a0bea180c43f0c190bee30383a309750bbe7058dc085cf02e44ee42e5869a093457b8cf7056a337c43884da8597063c2d9427589ca13a4057424f997a36ac5c6424983ea1442042c59d08c20214173423d8a0a2e0a110ced5033d07de002832483cf035443a403d807a38d2007c4ed1a72033400782208373110467641a184ea0fc20c4c6d10cc5060627284a482ff3a7c78c40fd861203f4081842882fb13b4135826502f3029c76940a981523b4a0b2c7f50a35056e3478392827b093474984111dc9034e156814280cf053c0ad405788ce13b423b83e706de3acc0c8842b1dc20022026c37b06fa10e2016c06700ae013401640d19af60c02026c35f0e462a2c3b085f701a2126402685e30676092419789f31592057443b831519c903461af87231ad6133430a84cf151617dc02685e3152e0cbc37b8a9502ba093466d8695061a20d4193404d86be1c8c6b584cd0c2a2a2c2fb8618805b015c0bf802d009a0344343867f0609034634f835f02ca1c642038e5100961d04276832f121606241e1855301a1013602b817f005a0cbc069867f0d0e04f40c1817906760134195842f13a501361af834d1d7a01320bcc6870a3a19fc0dc4165880e3944025817c81a705fc01684ed01a637041a68af70ded034e0bf84071ca2012c3a0802d09da0f0c2a9807f869a3af4068404d869a19d434387410d3e13b40f881f702ca3904026807f01a6079c11b407f8b3601fc576404d83e213b45ad804d04690596773816503e21a1c276815116b639d209ec32f027a05e433f884682f31a7c1af84071ca2012c0bc817d81e6202435981b508ce200a0bcc13d0e32211a09ec687080e053c276869f0d6e154c38488890e820342069c1f1047a0d3471e87951cce03746cb81b5079e17ea068c181069a39a417d81fb00120ca203fc00909e500b60bf84ed00ae0d7c3a0813d005a01fc38c83650cfe24fc6c68707036a3c0402588530736147c29182e480ff03440cf807f0312336c3b5885115d2) (ReplayFast.packedGroup 6 0x12e016804b13421d5403f884f083e36e43ad407f8eaa00b456086bf0096268439d875a809700b43aa86a300fe015428684770d0e3944025814d033e17b412680f10596135c25584ad0e12103c0608328833f1a8c21c8ac1031e1a1c728837f0a1a0534025814509da15f46a68aad0172067c42487c91aa63b0421d8ab5074e03b421b80cf0e1a34620cfc485033e063c50a83350bda170c3628711093501261538048890f34e413444398e3210e205ac487016913d627a80b483ff07fc05a42a5854a02d232dc65b0169008601080b48c3b1cb405a45f98bf202d20d8c1b1016917162e280b4865f0cbc05a42e585ca02d20fbc1f701690ec61d880b481a3034405a460b9df602d21dec3bd016905f60be80b4827b04f405a46099d2602d220ec41d016902fe05f80b48bdf1c9c05a40f181e202d2064c0c9016917b644680b48bd721cc05a45e990e202d2128c2510169179e33e80b48bc33a6c05a44c9899202d22eecd710169176e73b80b48baf3c6c05a45a59b3202d22b5c5a5016913fe77e80b4884b3b2405a44239dca02d2201ce650169013602680b487ff1c0405a43f59c7602d21c2ccf901690cde2f480b485bb177405a42638bb602d2130c2610169074e0e980b483b7076c05a425b84b602d212fc25f0169097612e80b484ab095405a40c1818202d20e8c1d10169094e2eb80b483bf179c05a41dd8bda02d20ecc5eb016907560ea80b4839b178405a419d83be02d20bbc1dd0169030e13180b4817b02f405a40b7818602d2039c2530169015602a873505ba01fc0ce85450e7203ec27787550a8a0cdc28481b50966239447083f308ea13ec242819f0d2a057c1fa8d850abe2ad4304860b02ee22bc683853d0cd21fe43a68753070a1a943f5874b0706108c21280b700e505de242819f0d2a13ec19b815f07ea32ec19a818f0b86157c55a8d850966052427784750d460c3c214817706a20abc15686f9039905de3ef87e90d4a1fac37183a1154622540bb41cd8c1618240c782bb11ca23840b881810cca19a4333837f0d6e13fc3fb84ad095203143ba82cb07aa07640158631039a32021fac4b3029211d4424884b0b2220cc3f68181138e05dc1d0837f0c3a2a8a1a8c24d063d0cde259814908ea114c2308ab5154602641d189a10bb212140cf42218bde02d20cec05502f702d438c835080ab01fc39a80550a8a00b455684f105ba02d436488a30e321b9437386650b9a100c79c89a080471c6401140558e6a0b741ff8221005a1cd403f87550e7226840a484b3090a067c0af80550e9a1f7c4e3817b09ce05c40c08aa3085201bc4b94055955a02e42598485033e057c34a818f016a238435f847509f61df43528a151b0a15ac19a85fd15ee170c1578055098606743a787c90b22060419b83f50cf31e9c0b843f5887611046788ab4833b057c259814902f6139c214806f03a205fa02ac4b3029211d40ce83f5110a1fc433486670e9e015427342218e6a1d540c18739016a20b41104403817210ec39084031d8e2ad2011c6810045176627d869502be1edc4e34439901213b449f867f1b1a19e421c878f0482012c36384091b7617643fe45d582d23b1221ccb270d1239420fdc1fb0de90d8e33d80b485bb00b455d407f8e6a10e4016836280930b7416f85d5009201fa1b1c73515861ddc1bc8147066202d456084f10e32228c797885306c6393c21d845d15462ab455d85cd0f362ad23bbc777093e2b023bbc741033e1efc26389a08977164425d475b8e82067a063c0c70169001600280b48eab00b456147419daa02d239ec34d1d051ce619883788e6f1c4435b41658b9214ea00ac01502c907fe00a81fe854b005415245d9802a1762002c01500091cce00a88368e5b00546e440ed802a03b2250c0150941032e00a80ca868b00541a24139802a04e2197c015065d0b9600a82e483ef00540fb407f802a01fa140c0150501034600a80d0810b00540424057802a015a05fc015017d1c9e00a888281e3005407840c9802a0322043c015010d15f600a857c818b005406242fd802a0bf238bc0151c291c4600a882e8e1b0054396470b802a2872165c01505950c6e00a831a899300542644709802a1fd2383c015124510b600a842c8e0b005463d417f802a05fa380c0151cc11bee00a88148df300545094009802a002237bc0151af51bd600a878a8dd7005460b4517802a145a362c0151a1917d600a8d0e8bd3005466f453b802a14ea014c0150051179612682688aeb067c54085cf14f1155e1d985ae8a2717a45ab8e0a881f0054257840f0346340a244c5571e41121e00a8b6b0991050e0a185d087df179405a40258e6a00b445881c3038a009443d833111d2063c3d54025805a0fbc39a88b1004a004c0a8833112be23a449f88dc87df070c0e28335063d0dee74b80b484cb099405a43798e6a00b452c40ad899a3362013c015038602b2011c015048212242788574802b121c00a401d87ea1d8a00ac37b002a007401385f501221cd401183790ec2116c3918809005a233c4698e4b0a250dee39a837a87b3357405a40278e6a0dec013814506f200b40a4814711be0fbc459437b805a2182013c01d002a0dec0478735005a239c4498077004d0dee0118015003a0f6404885ad08ae0dea1ecc735005a239c1ec80278e6a008c1bc8015004e))) (q (q (ReplayFast.packedGroup 6 0x1cd433d832d0d110f3612f84b905090f2612681e0877f0b3c1668be685a3321c1688bc884930d4c12682490bd90c6618c846509120992177c3ad05dd0ec639a802d13a90e7e2908f368607063c1a9832485530c0c154847a83770ba40dd40c18e6a14dc06043798aa212f215fc5070252142a111c223057d0dc61d988a0852f16d41138569052e3352183c39f0ce10a5e3c082a30ef61e146968307052d0d5e31a8c24867f114c1f384ef1a9e35fc1f184168653149c29a85f103850c76432877f0d0e0cfa15fcb49057e2caa186c30906f10b9e1738920802b063c1a9831d002a0c9217ec475032a0da2176c5d51a210bae36f848882d700940148e0b0d3e05aa171c7090e150b2e1f08607087e2004176428f817213a4442878707020f3212bc02d028e3c0a120c28f052203020e1c1bf03860992076c22d1c49033e3188ab5089e2a82060c0cf01821b8206fc7331cf200a2067c955066224ec26e895712aa1b94060c4e101820dc429b895712aa0cc449d848501be250a060c25701da250c37680cf04820b2c4a989550182177c37b40ed890a033e49d833110262552060c0c100ce033c4ab86cf06ae3a9418e8014819f0304033815b09da11dc42f824112aa1afc0c782e30a0a14342be814d12960bec4a782fd01da033a171c7a319d61402165c2e312aa0cc449d8761129a13b434387230776287c59a845b12420c344a5894f0ae20f2206fc955066224ec171885f08fe052416585711242037c4a987610e46287c2968b6b0b460bac2fb86f50d8a2f7c12a818f191e0c9a06fc2e308fe0b2c2b88921096611d44aa83311276057c19480df0b2205c433281d105c20d2e3368ee90779037e35f869509f621243dc8d85113e0e842fe80df129d0ca631186bf0d2a1bb44a686f3129e138c424889e85970dc44aa86bf05c61a5437684fb096611d40af88af1a0e19943a6877d0d4a361465d83a10bfa0cd41658953113e253c6f486f285971c8c69e8a1f0761030606082578a6e255a060c94d0182253c180871512a90306060871508ae13b442f8955066224ec1a980f70f6a0efa060c85f129612d4060884b10660d2c49d850d0d0e05340a782cb0651030634a84ed06a61c044aa824104ae0302380c0f706a636142fe840b09ae17b2379c94d12ae254c34a85cf0d7e0dc40af81490e021bcc65d85fd066a03dc2058cf31ace0f7c4a5843b068d1c061b8884910961644419818109ce0dfc75f85f68def25344ab89530d7e1bda271c5cf09d61afc27d830107c21f3c1b8819509c51bde397894312ae21d414680d5129e0c54582889e8bbf254c4aa83311276255c35f8673167e253c4a582fb09bb1d044a142418d1a124c26e85df029e09044a946e58f7e24622efc62310be10e2120cd450bbe090223cc03f08f1090638e82408947128c56246d98996322228dc51b12411a8e1a98d9a8d43025c18680008b9317242de82648d3700b447442cb895a0b2a144c313051111ee0fc861c869f1354269847b08fa0c94193834f057113061d7866d027e1304184468b845622a21d7c2e104960c2207ac3af01ea10ca30bc6db186d14e639a8a5686131cd418443398c921792184c723005a14e43b08a5301720c2422d8617101220f452b8a510672112c1274309805a2954184802d0ec2294c29c8b351a8a13342768a5b14ae11d41ad85ed13050d6e27481830e421b641ad4309805a294452a85390ec2294c05c80fb00f212441848a56803b060c00e88768a731a2c79385388d1714e439a802d08e206bc4c18d8711460eec52e8a5b0f7e292432fc24d069a366a29cc02d0e6a24ea124c2490d8914be1d0843681e309340784189869a3a020b0c5390311022e0b0808a8a3313b428c41d783ae1cda00ac1c300290926297824882d705ac39e459b81c234222c3c43d0f350d261a683488abb057c2c340a38382028a048c1c30121148e3eb802483af075c01242db85b60092191c34d1dea1b1419185c3056a14ea25ec1c50cbe14ea1e4c4b507910d16291834486b711041ad42e5804a0b92123c203048d12de22184b6865f1d0419741f79dea07da144c4430511040e3458a031b56179207fc441070203fc08481030b3633ea07fc37501fe1242045c08b097e12f4195408b89f61a543f6808a816b16a42d18a1f0cee157405a842c83c313340f0417d89da1d84238864b08d600c40be452b805a2a8228fc0fb005a0c32124c52b0a3e0922334c02d0cd101861f384ef00c11a260168aa481e30d3475e873d01e20c7a2dbc5790b6d1a065b086db16bd19f62b08e508cf70cc455246698662260a013c05b004d126e0a485b0820f126c0838b63021a2e4a083c1071e6504160828c1b172e040c58d460d9de62b120c4c6f503110fde60d8c1f07ee306228dc9db08962772102cb13162e081458840a381460194014416580120c9a048c57302c90186030851b0121018602d80608c0b0ecc04a45f786e2252c1c0894c845308645a042238ef208a41118c6a8b5b15cc2bc8282845308a43bc449b98362ddc07f8b96883f07c42d68e9c86670f841a385cd0c0900be01781c6833f00b419940f1856600a2060c18f06a6284203fc5f70d3618cc3504007800e0a1202ac6f7066e1ba2025c735005a012c52c860d005a1a8c02a404b805a1a8c025805588720152024c69f0091) (ReplayFast.packedGroup 6 0x38a096c30d05220a4c1df41078262041c06040fd825a03f4060456f8df63cd22b4c46f01690ee61dc80b48acf0e9c05a40c1805a03022adc17704c9154e13b80c288b700b421d43098a6e012a17fc3a71e621972077c24d01dd059e11c83c881df03bc0b3826481df03bc0b386c081df1d8422d83090996011457180ef05fd128e39a84a284831cd412042578e6a095a2a8c7350d35151639a86188a7f1cd42d9452b8e6a19a2293c7350c19149639a85748a3f1cd42dc451b8e6a1512281c7350aa5140639a852489e71cd427944fd8e6a140a1b7c73506dd13e639a88d889c71cd446a44e18e6a235a0dac7350369137639a8a8289b71cd454044c78e6a2ac2262c735155112f639a8a5289731cd44cd44918e6a29e2244c73511a1120639a8ab288f71cd452a44738e6a2ae2232c73513bd10ee39a899c88531cd453d44198e6a2afa205c73514f9100639a8ab687df1cd455e43c98e6a2aba1dfc73513990ede39a8a5a87631cd452443738e6a23b21adc73513190d6639a899e865f1cd44d2432d8e6a260a185c73514b90c2622d83ba85ff03a406641678e6a116c17f86470a1e0c2426581671a2606d2184c45b05fe191c28342ff8e46378a17ec1c1037e085a11cc44b06e5085e10b8239002d0b9e157816485a3070c208837a85830abc18f42bf805200241ff8f14831b161c3ab862503190af61ee80b485532cfc05a42498b2213e436b817083ab21dc33a8763076e16440c041cf89de14220abc157002d06b62e6826682eb1cd4221843d155903e6198830881a3099c061855b0be1033e1a98350816b00b405a401d89fa21dc00e87630dae1dba05ac735016a2334451853706ca2a9c4188aa3019e06bc22e812309b603443038321065e29da067c735083202d6067873503aa266405a84c7098902d639a80fb154a0cc4528874114ee1c8c05a80170a3e025c1878b4a819f1cd40ea8999119a0aa44a58175035a073c0c78351049a17b42e18661019e141414684a10bce11ca067c7350bda135c1ae80cf0d421be41de81d101f1073e39a81d506a626620d6c735049105d639a8aa50a6e0cc45288aa70d7e0aa44a58aa303aa26644668353031e0d442f685c30e82109433084d714ee141c34a843b02ea2a7c23985cf01ee102c0d685fd0c3e12b43b381f70dea12340e785851c0e05dc2b141758e6a0d4c1a882ad049a063c2af80c901a2182444f80170a3e025c425830f160220cc0cb817485531cd40ea84c71331075639a8aa50662294439a853703a909261968a5083ab2a9c3df874114ed06ce2d481d1047d05a60e885dc81a31cd429540178e6a005c01682bd124203444ef845b0a5a1c8c185809705fa2d62068c735005a0b044f28331139a0af400b876105ce2774275892101a2276c18584b50ade12441bf89e10d0e3942068c735005a005c23580d117ea2782068c735002e11ac016876113ba0af4490844107c2075416089e50662273417386bf08ea0d6c4b5816910d217f412685ed0e820d4c351828709a6176c068850882d313ac3e387df0cf1005e39a802d058227940ea8429002e05a422b846113be0b444ee41698e6a0b040ea8017005a279419889cd08521afc15e862b0492277c16889dd09de2cfc0da87e113c20afc1d8869f02d20d640d982ff094e0aa415242bf8c0e227c424884b0b2220cc0af84750966060427388450f89092639a82c1005a09244b581df8bda135c1ae40178e6a00b416089e50662273421482bd12420c2c04b82fd057e277c000845313ba0b9c2e781df04922c045af896b002e3a2c12f83530e8203dc3e641df8e6a00b415e82fd012e24841858001057e277c16081d513ca077c28289d50f7e0a344b541df8e6a00b416089e50662077a15fc735005a276c0ea82c113ca0cc44e684290d7e0bec15f437382920a3a17ec73513b62484227851b0ec2278a160c735005a0b0439a82bd03361b82163c1db0bc90b06409896a857f1d041d842bd8e6a00b415e84f1057e278c23883ba857f1cd401682bf13ba0af4278862b0c461c6445184391e5e11744f089db0d2e277a15fc2bd08ce228a15ec735005a0af42778467057e142215ec735005a27940ea89dd058e0b0469f842905a2277c5eb82bc85a31cd42e786bf09d600b41f0843f048a0c043e389e105fa1002163c73503aa00b4236845d08e2276c4ef871f08510b0639a802d057f06bc15ec96b04931cd40ea802d13ca1efc19883b103bf1d044e641d58e6a00b429b89e6834713b415f836282f31c8c028414b984612045d840d180ca068c751405183aa01440ef85a480a307542b5824900a2075439a802d0b4e164c2cf8309004a034419686190e6a169c4ca817902aa00942cf859301a200b418486c302960e045e282c717a505e640484ed1ca2192423881790bd109260128249017e1ae2124c1d50b4901460ea85a50b52080c0ea80250c460fbc12981cd049a092406182bd0582320c6348c850b76159c66a878100a2163c2c583b30a7e0e4c63f42c18e6a0c2416682cf151605541608f2117cd0af60ea8309004a184c3ed837302aa0b0425e83bf05a1075615e802508ca16a40ea864f085a184c30786990d6612f41248735079235aa232c2bd049a17a42f586ba87c701ec34042bd804a02fc12981cd0612072c5b586b90d6a12f437e82bc865b)) (q (ReplayFast.packedGroup 6 0x132c0da8e54807b003c01e85010d9600c428d853700af0214281403d8336003c23081cf036a003c052881d0a05003e29b802d0aa20294281800f17ae1174280803d09de0f9c043806107de015c1bb82ef0d89021e5eb802d094611540438349067e031c2b540618292139443b85b10ec602cc25d403d814a140c0078bd70a0202d401683c9007a21dc3b1859100c236741f74061816a00b425a80a50a06003c5eb850108ba14dc29f80e900c2025426d8321011617f42974095869a07c4305406189da0294281800f17ae1404016803d10ee1d9441980310a3602d41e4844908ba005c2ae807d09b6000434f8b5b012900f60528503001e2f5c01680310a3614dc2a88335094603a4305824d09fe3a040fc80ca801f01840528503001e06d4339400f818200b41e480b900c202d40da816700f20fbc126800f15f200f43048096801f00b405a80c102ce0fbc0308501030614dc29f8431001e1af43a0832b09b5018601680310a3602d4060844f014a140c07b8061079202e4146835302ce2d5403c83ef095a14640008505091a0c12030c0c1016a114c0308340814b00c428d8537010900c601680ef0ec21c8c281836f079214b405a80a50182014401883ef09fa040c07f8c9c814b00b43b083c9016a10f42388809014a0fbc0cb833280631d84276850d0d0e2cd40a7831700623bac2fc40a58792202427e824e810b00b429f80a50182111c08084db094a140408a853f014a030401684db094a140422386070c4610842a8818f06a6170c1a8824d0bda0abc15686bd113e0bec425884d016a20cc3ec874b104a04741208515002e03540758315010a0f2208ec02d09b6057c06085510c7617342118017061e01dc6838df707de15f41e44115849a00b41db86070c4610840c783530bda1a8c1a785c31a6a1e640a3818b02c61fec310841b0af504063a0802d0cbe0d3405280c10a7e188c21083b7049a047408a801703e2062414180d502a614040808b5c82a7063c1a782ec822b051c06084470a7e181c03b82410e1e04543a684990a01047601683b7014a02d4060853f0c0e051c04c85010de2005c12084b6814b14fc303802d0aa202940d7850102ba0c8426d834d00da02d43a083b7049a0d4414482b3002e07c42cd818905060ffc17a81d30aa501b62a8846d00da012673480490d5101b620f801700da197c1a6815d005a15441db824d06a2051c18982b505660ffc2b585d70dfe178c24b847907de16643cf853d054a2f541fc83c881970d343118349049a0d4415983ff0ad6099c2eb819d1c11029629f802d014a136c0d58501123e0dbc1e4834d015202d42128d1a8153057421f83e10306181c24784b50fba0e1c3b5849d0b021bbc1af40a58a7e181c76783210a0101ae3f080b480d3115c05a40638c3a1f9a025c25500210126024825903f500e62988253085900d629d86c505cd00861328035039a0084008813900a100d601a805104ca073401c801100c6169c22f870703823bd417e804b02ad018e01a805104ca073401c801100c61c1c0e281e10775018e06182650b6e165c3098017079a0cea025c0c304ca046c0928b7f0c7e09ec10b40398186049c132803508de0e4c32480b5025200e201ac01104ca030c01a840d0252049c2368ce1034602d46d58038806b030c06383090022030c1328ce10096049401a404b84ca00446708309042e189c13d8d9b0a0d00e62c18b24806b3094628863718ad004601a85c90a6a030c00880391d2a0ffa01cc039006a00442e4853501860ffc71482288073012c01c801100c600d42e485310a6a14a429080c304ca16bc2f783ff016e38a41d58e5f080e1ac4404403984ca094c01a85c9018604741428127002214d41ff81f3002e11b401c401184ca14d400c801108fa00246a382650b7e0064008853500120c940b282ad060614a4298833700c6030c26f8335016613b418c824b005a0cb424d853880c709942df85350186010c0318019027e0592031c5c90186010c29a803505ea0a1403182650b8214a415f8e2900d601a40f980170452091c3578d1902a5012e129826480730e7c111403584ca16fc18180c3078e0b1413280630b9200d41418287014a028c0da822904ca0bc42e286b11b36142a01ac0c3078e09940318035036a02a201ac1b505760f1c2e480cb0186018c13280a5050a389c037833504a603042df852106aa012c218881b0a9a151c016803508b619d42404035834e181c6088c55188a2e745fb8541007200d20d3c02d0a3e367c26340cb836a09940618063078e02a429480c10196091c00b823504f22e7a065c0cb018609942df83c708620b142e2815305c1032e358822881530b1429a85310a52032c2df82b909a20b140d386a71be2122c05444d1805a0edc1d8832d030620b41aa830a886313b405443c785ba0992178c5bf0a620bc21d7c5290a4216bc34f83c680c71724061826500c602941a68286814b0b746f340639d6a10c475a822904ca16fc2e485350a5214840618323069a0c0c26a80a503220a0c18f8287014607e417b82f900860ebc2d7877107fe018a218c229002e1ac4218442f84aa0992114c23f002e088e111868b0ef208a459743bf805a0d6a1abcc4b189a18a460d429386ce30ba11bcc5106ae316a0abc08d0f5a005a071c23702ad025604a842f09a2) (ReplayFast.packedGroup 6 0x1ac433b83090122035a008c1130aaa003608981530406066c2bb8237061100260898011009a080c089801100be03f412d8009008a003460682251629011610181130022017c07e82c904b6120c02280090aaa15e40e082af021e14ec032827b0db20154007826b044a185c6194065822615e4101801100be03f416482af020a155400482810612155c148809480bf002408980110aaa15e40e0820304de09e4776831f0c22068c17b82b5059217ac29d84c906120ebc14880c08013044c008820300be00245c980fd0906096c1648c1f18160aec04f8e230f06104c0cf81130db630943588c228013044c00885550af20704101806504de09e4776831f1b360c8c15a82a705ca0d8400486fd1a9e1bfc24b89e9029614e202fc0110226013671387410e05004608981c10406028c5798bed182a087c58b8e2700be013413280c30022153c01d831b02ca03c405e8093057d059601d86fb011e02f2026c0a30406044c5f68c15043e2c5c0b28c1b1c4e09bc1388c21020e097c0268759061105962bc823102c9028e0898579049a09942a781c1040606740518105002214ec061803b00be389c0df800d06f20adc1558797005204b405e41bf981a08645f540a382260934132854f0186080c2bc81c104f23bb418f801105ee0de429d8797094e0adc09680b701450676089824d04ca153c06182030af2070411886490612155c148819d017a02dc76586af034615bc43141a395ca089457a416585da054a026c27104da097c089826f046200ec02681130ca61ac42604105820a04ca089c203107208440b28c1d182a08ac58b803f042a044c2418e8f16e209740d1819717620b4c100831e83470f0c65881971761059610181a3107206fc1138225163a00fc747848316f20974108819717760b4c18f8279069a05920dfc2031072068c2418211037e30c45b98691007e085402f825d1d1e08d410d862d186a15fc71785bd0dea0f0a10dc30904360a6211acc0d0d261e1210dc36110b209e432581308423086c2ce8c3104222ffa10dcc1d0cc6305210ac8390406017c01f808e840309e40b241139072068c60e8c1504562c5c01f821517fa017c10182010226068c60e8c1504562c5c101821517fa017c41c803f040201fc0fd830884030bc471741a39072080c0d18201044e0844319869117fe086c11a827d04f609c45ca8361060e303211ac30900fe30d40908127046a2e545b98e0f185a00b41fd421b9072080c10082270d2200fc108821b17fd08060d1883918620d9c112820d163a300c02f803f05860804047803f18620d9c12082f184f609c418f826705f20bdc05e80f08483044c03f8c5504820c22161c03f0afe044c03f8c550612086c120c121024e08d45cc8b791c1e0fec620421b80be023a0d1cc33044e314a0b2c1c104c203f402f8e25007e0594364808f0c0a04c40d182411d1501fe03f82f0801b0c7c1a6827b04f207042bc8e271c56003407e82c305ea089410d8bf11956155424185f50d8a13642e5870685eb2c0c58c871304321e0c58884130906067c13586b116490bc6328830885db179419c854f0aad0a0e0c48282847b08f45c242e783c2015c05a42c5810a141a125c0850a1103ee1f3824a81c706d407d81d100be038a15fc167095d074e276806f00f202140e288090f421ac415e404f9a72053c5ad81bd03a6013a15cca030c2a0f12152c0dd01c21baa147c223039d0a260bb818b0ac50a0e09781e084b3159c21b424f816a39740ec424b8ace10ca07dc0fb128d024e07d8092848f03ec213408f81f6023a0dac0fb0a6504d607d81b4818304d4060413182620302099c1330181068e0d180c0833b0674060408981120302120c5690181023604680c08107020c06040c7818e030211ac4690181088e23380c0842f1174060412382460302094c1290181046e08d80c083f711c4060412182420302095c12b0181049e09380c081d303a406040e581ca03020d7c1af0181020604080c081c3038406040e781ce030206dc0db018102f605e80c0816f02dc0604125824a030206ec0dd0181047e08f80c0807314d401c41f988960a3a0b0c69902c107ce1cc843881270ecc04941f187660e7205ac3db016907861ea80b483b30f5c05a41d3872202d20e2c389016906ae1c680b48347118c05a419d88b202d2044c0890169066e2d380b4811b023405a4195871e02d20c5c38b016906262cc80b482cf0f2c05a41638b4202d20abc3d10169054e1e980b48107020c05a4137875602d2097c3a9016904760168490822b00b4214410b805a131a081c02d09b90406016837281ff12d42ec40eb8a620d12002c1c3000903461d68f1c819b093419340cb855a0782052c7bf0921025e26c84cf0215025605a846d0181022e2e7843f07c213a435f8369048a06541a1408788d602d2042c461016901b609780c080af01b402b85a480db152c70181d900d9015e70185611406015c036c2630cfe075a02bc0410ac22ccc5018e030cfe1ba436381d6807b111c226802d098900c61ee83b8801f14dc018851b00ae003c126808a801f003c018803d08ae02140438cef099617f429b853f005a374c280832100da136a045c00f006200f422b8085010e04dc30d80d105fe231406640878c360e9c07482771e620342042c00f08ae33c46798db101d2)))) (q (q (ReplayFast.packedGroup 6 0x1a01cc6850e460bf401c813880231c8c0cd82fd00210106077802d00861c8c020819b088a01ec00086490d01010639186b305fa02fc1f1801080070c243918b6b00921a6400185a9143e168c3438523007214ea001c04909521c8c3b081b50486021c0cd86bb03c2010400182b880931c8c0e586b9036a066a023c0730c11002e02184e10a6e002c23d8331049a1004364881303e60d9427888a30e321b9c21d8481026a048c131803f92be00ae19a85148017138400580230801002e01f843b008614dc27080490852014c02884c309c20124214815f0a6e11cc34a803f08760d4c275804500860c2400584c501720e943e387cb049a10941a887910efa20cc14e82ad05e636146838aeb03d217f4240804f0ba20a2a005c051030e061425f84e1009210a40af853708e61a5401f843b06a6063c02284fb00860c2427184f9049a17b41a882c109a6135c14e82ad01920ef402384650bde01dc2b2869d009a00ac0338481096622bc273853d0a92199c3a687910efa1a941798d8500b2002a028c4e1009210a40af853708e61a5401f843b008a010c0288d85109620cc02980551a0e2bac262806b0901014e1a98351055a0934160818f0b860c3c00b83bd03a205fc28a80c91bcd014601f843b06a60934160818f0b86138402484290bfa01441f9805300aa0c3c00b81d102fe379c1c2405580860c2401f843b008a11342e783f306a6109427080490852057c0c786d50ed2120427b8cb680a7010c184803f0876011422680b909c2012421483bd08ca0c3c11e40518a6e11cc02183090c0617fc01f843b06a6011435f8351055a17b426b84d3049a0b0427080490852057c0c784eb09f6138c27c84c501920ef42328077061e011c2f7869d009a00ac033848108ea22bc273853d0a92199c3a687531a4a34a43f8874b0c0202841f2404d86a6063c38584a10956103a023c41d04d20b4c3c64045835e039443a403f8a6e11cc270803f093e1002021c179008620c420087610e4607ec26288090776143c24081af0876007419a8424808720c420084e10ec21c8c2628011047201e4240850d09da1a1c0a78a1f0f4206d41cd81cd0d0100fe3df80490229004602880870336195c32a85bd0c261bd4359896700221c4201bc12f016900c6185860708f5009e0748130802315640f0400998a2002460d81cf052600dc0088bf3006230fc0db876d0546004412680c3006200fc2b6804300762ee401386b1092a0b8412b403f802209345f98c0f013605ca01bc01117e600c461f80ab036d00c6008824d0062099420880c2806300c41268011018600340238aec806309340088bf3189215040048c1b04ca030c006881b0ab21044023839b006216340e48c51189a1dcc3208e091a42015c11d8c5108fe00445f98c490a821b5413186df05ce313c097866f0cb214ea019c137085602d2018c01117e60b3c1668c4f00062ee2013cc49163600c461f4011801a00241268c0f006600441308b77020e009c04e827f04fa08cc61d8c01189230bc17482728023306c00681d1049a303c6258037045a08cc6008c49002230bc14b830c806f093460780330012041458d827f04fa30ec6008053037630ba019cc1b001a0744626803704c200cc03f830d046608bc617829f18020d9c0f74037983600341268c0f16ee009c04e82331c32312461782a306ce1e142f940278e520302008c6350e55003600b8009801a0024008820f044a2ffa008c00d00122ff41098c14801b00340898203004e0c2402a801104ca099c2aa8037024e0fc4148805d15e615dc6124037808a044c0138309001200fc01b86b1184901160088009180a307c1068c32806f044c02a80270406003400882650aaa0c2401985730aae055c2f582bb001200fc5fe8c0b182a308c60c83f70b6a150c36d80370ba62ec440b82d30e620a84609403f8c6a30041068c2e80670d5c3ac8c210c6a3162008c2030022120c026800900ca2ffa008c055040600440da800d0226030c01f820302a6041c02d808e802301145b8811300aa00440a9803318350046579801100a900ce0068c0b013a044c0ab8c1907f200cc05d87430e7e1ecc15181eb070501160898055001a030c381803f06f6153c01383090012080c148804501260f3c2b985bd020e155c29d871100b6059c25780a301220c7a051c141055600a406d816c8127002401383090522024c051820d180e18bc60040a39df230d2049c055001a00240908284808b01145784011801a030c01f801081230f3c13f810680ab002402a40278012009c02acb171626083458c4027840600340048113004e191c321826702320a12006c0090226003402a825b01fa024458b825d163e024c13b8b210c520c243268b2481272be458b80c1021a2c6a048c00d0226002402a825b01fa02445fe8b6f021209740608c0504ee301c31483090c9a3022048c213041e305202ac20500aa08241078bec80ab00243ae8bfc801b003402a8065809a356c5f8405f814e15b202ac00d009a00245ff404d801201345fe821917d10136106820717d90036004800d15e22bcc022c20d15e9009e004820a801b00fc00680118226080c302842b0d3e1abc10e400d8226096c01f81e30aaa054c0838027002204ec006401182261c0c01f825b02a6041c01381e30aaa00440a082df0336) (q (ReplayFast.packedGroup 6 0x4010830902ea01f442b87bd0b2200bc228812b0d0100be00c8005084219943438171006602ba000c00d0a0a006400b8005005a1c8c0ba807d000204943604029816e0b1a013c7190e4900860e181fb0fc6194c30785a502ee03ac29d4017802e0034013801700520ef40e8804b0032003408d8129016e097c451802f004219040e6864716fe0a1474381f5006900be670823e8053108c00b4019800a00641d187610612110c06384ef044609341de83f50bce005c2c48029005e07c2014c0c7049a099c2e680c30bce09441bd86cd082e196c01e83df07d603340b782ad0bfa00a40fe80e1050900be34782d102b6019c00c80c7006e094401740378d1e0b4428680c704460a94036402f8e221a1c2888705008e181200cc01909de031c111802f03160b4406382510e0e062401b402f83b21b3420b82bd025e13641f48163005738dc3834019818e006436040239146003a00cc223018e00341bd81dd05ba0884007808d002e1c1c14181c50ec210141bf8537023e0014210800300321d042778761005a0d6c205824d0056018200cc02d02be0c3c29e84190f7e0d62002c0050032085c286814f029a1a1c72888a301de13b4074824d004600bc1688328805f068430d861f0e0d008e775855a803300b40054005805a002c001802d042e03bc07483090046080c002806d0166031c05b802f00fa000422484b9015e1d04279879e800b03a40778217001a04941bd8019011203ec04182590ace186c30f84330996135c1f68507005200140f08a031dfe1792002c6b1000a228c6704005800a0ac46d64019801a04941bd820301d2085c01d8605003203d40d084d709b2171c30f803d86f60fd406682af0a7500ee0ed856a8047003400b8023004f04941de4023802e03bc18480e9042e14dc001802d00da100c06380b7005e008c0138000805f159c1274023842e005c074806d018e100c07783090a6e000c016807100ea008c013c4490972124405784c7067a0752011c01703a203a410b82bb005a008c14a8c6d174600bc3b6874501b2027c1268c9280471e243c28d270e8a071c5d080d9013e0934633400d8046009c1118217012a00b400684c50a6e00b42638003097200ec05786870a1a39440a787bf100616ac248403b805a131c1d18003097211d425889d10e821242006c027042e00b4005802703f60c2404a8217001a1a5c019c309005a120429b871f08310036013822303f6003427686d503a2012c38d8422804f073c1b28027006602f405b813301c2093469f85090652032c01440338a12093401380bd0076133426780cb1c6e00a4040800c804f0304013808d0019009e060806f0262035401381cf000617ec0168033015e120421e8008806700b4019863d16b900ce21d83750971008e1b2800e8007000c0224015835e142426580e7086612ac0d24007835e0a3a001c015005a008c0218489015e000c0f9800e80070054021853702161afc00380150046010c05784ed009e14dc085802d090a047424480030c46063c1a985ed049a033c02084d7055a005c01985d105c60a4403b803d098a02c444f80b3022e2132021c0030a6e008c00384850172204c00780430a1a17b43698353019e3bd416b8e51032a075c0c486c48087173c274802d081610642f686950d7e135c3e780330901008e29b80150086121408e815f005a122400380030c46042c011800f0d7e17b426b8033098a014c402889e80873d2c00180b909ca11d40038623090a00b440983530bda003c77a84d70066002c1f0808b074a040c3e5815f00a60a6a019c06906b9001e00180330cca001c00a8485005a3d2c0218475029207e408e810b02be01e407f84e707461d34005877d01ee17b435e84d71b49010e13a802d015e102c25a8039028a178400b8a930e92056201cc15f089e271c3a7875306d61f243a58b5302b2130c00b824d02d1001e0198665002a13b43d88e51029e13b4003839a806700540018623031e00e4276804309ee17b421184d70065010e364868d092613d4728814f073501060c7881309ee108a01cc18f002a000c311881306a617b4067842509a6135c1568033077a108c774866b1a9100ce1a98ef5031e170c001844f002a188c00b81b500f6000412380f7051a034428286f516c1005600180390066113c00a8017036a0a4403d80010a0a2d0a00ac01505b6063c069835301920ef200ac485002a010464780ce808307441a5401589de11dc033815b0f1a05340c78353002a093477a80c909ae03140264033810a01040c5818f06a617b42e18ef50da21b14388818900650106020818f010a0a0c277804305ba07740b0835303ed010e05684151c6e0fa438381630511010627782c5010a1a1433b86ab0d6200ce0c783530bda07dc2698283025e00cc0d5813d011e02d201cc365005a073c229800b035213bc12581cf001e00e43478687081213bc125807904d606d40e881b08073000c24280390b0a162400b852303a2012c70e82290dea339c071403980f212d41d1844f005a0f043e186e30072040c20c815f09cd00e622783a3096a01e41e087bb03ce0ed2003ceeb0ac2099402f85e480070c240778485005a0f643918043001e000c0d9801700821a1c3428011088a01ec00080390b261ab432486450a461c5c217825503b60b5416c8bc10286) (ReplayFast.packedGroup 5 0x228c40980b90832025410b837d0152002a008c009032e00140088813026a0d92008c4f1061200b429b871911460d947278095042e048c0d782630016063425c824d007d00261b28813026a1c64000800902aa051c5b64009914604a41b24005800205e2001cdb700c500060008003005a04d40028011047200241be853706ca1d0420c800f0f7e102a004c0030036000409a8005002208e4225800900f20064009830909d2143400b81450071006e0088001000a02e4274818302ba14340a28751138d004e01680ef0026120200cc3f30002000c016842103da091c1ac801382fa03ca008c001000a02e427483f3000604d4016800d001614dc1b2844107c2003c00480870612069c1d286bf048a1f1a006c0ef00d20c242268008800b00040018135005a001400687610ce60c240058013002e0004001813506ca003c29b802d030602641888010802f000c3a083be80270004001813506ca003c29b802d0026147419740138a6e000401684a5013200460a281490a1a1062006c001000604d41b2800f0a6e00b425c84c70e820292002c003005a000409a82a9097214dc2638365001e1efc0084001800600b400280190002025400684ed002612e429b83bb098e0c241cb80108027000404a800d1012004c39183088027000404a800d000a14dc00983010045004e002843f07c213a40068001012a0064001851f0202060c009800f0d1a124c7288145054a0dfc02b806d0166352c0cc40138306001421f862307c213a400684ed00321b542e7850d0d0e0514728837f07fa1f1c3e88d1d0ebe21dc0cc833501660d44169836280231d0408e400d80020254451800f0a6e003400c8005000600b40088309002e001400c853700020254451800f001a0044009830904ea108401681830036042c20c801d04920cd43b18ecd049a03540368515050e09842e4401b8d7e20b43a08491081611d41b440138a6e000404a88a3001a004400c80050006004c184800f005a005e197837d097211d40454013801a000404a80190052093c1d0853711460044184800f04ea001401681830026042c20c85cf087e00740a4833517c20db41a84013861220b4126874104ce149424880b30595003600681250d82003400c854b024a00040418089023e0254141837b049a1d041fa8035018603b471940018002008412981cd002607ec2c983bb099a133c0154013800200840e68253002e1c8c101801303f6195430987db0dea1a6435940138036004c30282fc8043005c1848589005a001400c81750002173429b88570f86355437188230aba18e4303874109b9000600b8019000a00340168027001e))) (q (q (ReplayFast.packedGroup 4 0x341268377004a1b4c36282ef00160c4411180c70d9a1454061839501ba07fc0f2400d805a000438a800f001314dc1988527019e0d44295834d0f7e0ec2002c001004a00140f98005001e0024006801106120004016853700160cc4180830a8023003c00080f8801b0004016854509790026004800509da0004012824d001a0044009801f0322099400a839b1c82099c09f856d019a17d407484d701a10056341867c8027001427680011b4605441b88e40802306f4243400d800203bc00284ed004a3bac27b871b1c1213640c9819101be06f40254009800a01a400480690ace13b4000802501d20964219861f09ae136406685171b8100262fd81df02690016000802d000a0c2400486d5002214e425e84750b9e14dc185808b08f605540a4801300d2159c00a844d001a2f8409a8e7f06a6033c07b8594802b093400080e9002a10cc29584d709b2384c00e4013802200b400080050612002436a84bd0a6e14e423a830b011611ec2e7814902aa08e42248381068e085c0748be117ba0f7c21a85591c1100461988009801e000401680090a7212f4008814903f2005c009847a802f000401681b910260cb2009c069114500460168001097a14e40028309000200b44518095042e095c0c6800a801300141848275005a002400880af0a6e) (ReplayFast.packedGroup 3 0x1afc003855f0bda0d4c00580310da2165422380d5076a1f7c410817103021b6c1bf86390c76161409686f107620bec3e2808507420782006c0050ec20c242778001005a1c5400784eb0a6e0cc429386bf049a00346e0866500220cb4003855f06a6144c0e9800b01aa111c1da8747107e044436e80b30359004600687150002003c002853706620934016852709de1efc1d8834d0566004419284d90026390418e8145082e025c11180850132002a009c477000a13bc38a8001001e14dc19880111aae003401685270f7e0ec41598dc1072a05aa008c0010e2a003c00287610a6e0cc4016852706121efc1d8834d0306)) (q (ReplayFast.packedGroup 2 0x1e0bd800e800700140008025005a1b541988527000e14ac3df83b1056a0acc00582ef0bde000a005c02d000200143b0833106121b5429380070a561efc1d882b5069a003434f8183049a009400583110446031c674826705d617bc2d686b6800f00143b08309005a000400683310a721b5429384b308ea) (ReplayFast.packedGroup 0 0x280070006000401686d50011000e29b80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25174 : (runProg 6 (evenMask 217) (s25174,get4 s25174 0) p25174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h30 h64 h76 h78 h87 h88 h92 h93 h112 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25174 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R Z5442 u22 22),Z986,Z986⟩,⟨Z1967,(R Z7314 u16 16),Z1967,Z1967⟩,Z2790⟩,⟨⟨Z173,Z4224,Z173,Z173⟩,⟨(R (R u87 Z1195 87) u88 88),Z5670,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2175,Z7474,Z2175,Z2175⟩,(R u124 Z2985 124)⟩,⟨⟨Z357,Z4668,Z357,Z357⟩,⟨(R Z1410 u92 92),(R Z6730 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u112 Z2476 112),(R Z3258 u111 111)⟩,⟨⟨Z618,(R Z5221 u22 22),Z618,Z618⟩,⟨Z1742,(R (R Z6981 u64 64) u88 88),Z1742,Z1742⟩,(R u113 Z2616 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,(R Z5473 u22 22),Z1004,Z1004⟩,⟨Z1996,(R (R Z7340 u16 16) u88 88),Z1996,Z1996⟩,Z2834⟩,⟨⟨(R u1 Z207 1),(R Z4331 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1276 u29 29),Z5754,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u43 Z2223 43),(R Z7674 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z386,Z4789,Z386,Z386⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z6776 u16 16),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,(R u113 Z2507 113),(R u112 Z3306 112)⟩,⟨⟨(R Z749 u16 16),Z5273,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,Z7076,Z1784,Z1784⟩,(R u124 Z2668 124),Z3602⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z5498 u22 22),Z1042,Z1042⟩,⟨Z2053,(R Z7378 u16 16),Z2053,Z2053⟩,Z2868⟩,⟨⟨Z283,Z4492,Z283,Z283⟩,⟨(R u30 Z1312 30),Z5784,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 Z2309 45),Z7834,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1599 93),(R Z6824 u88 88),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u49 Z2526 49),Z3373⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5317 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R Z7186 u16 16),Z1862,Z1862⟩,(R u113 Z2713 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5623,Z1140,Z1140⟩,⟨(R u112 Z2086 112),(R Z7401 u92 92),(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u87 Z332 87),Z4573,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5871,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u45 Z2334 45),Z3205⟩,⟨⟨(R u43 Z531 43),Z4893,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1626 30),(R Z6883 u64 64),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u113 Z2558 113),Z3460⟩,⟨⟨Z931,Z5376,Z931,Z931⟩,⟨(R u45 Z1892 45),Z7279,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2773,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3771,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z992,(R Z5447 u22 22),Z992,Z992⟩,⟨Z1981,(R (R Z7319 u16 16) u64 64),Z1981,Z1981⟩,Z2801⟩,⟨⟨Z180,Z4246,Z180,Z180⟩,⟨(R (R u87 Z1199 87) u88 88),Z5681,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2180,(R (R Z7502 u88 88) u92 92),Z2180,Z2180⟩,Z2989⟩,⟨⟨Z365,Z4713,Z365,Z365⟩,⟨(R u12 Z1416 12),(R Z6754 u92 92),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u112 (R (R Z2483 u108 108) u111 111) 112),(R Z3263 u111 111)⟩,⟨⟨(R u45 Z631 45),Z5241,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R Z7021 u64 64),Z1768,Z1768⟩,Z2647,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1008,(R Z5480 u22 22),Z1008,Z1008⟩,⟨Z2018,(R Z7351 u16 16),Z2018,Z2018⟩,Z2844⟩,⟨⟨(R u65 Z227 65),(R Z4348 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,Z5761,Z1283,Z1283⟩,⟨(R u107 Z2238 107),(R Z7679 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z394,(R Z4801 u22 22),Z394,Z394⟩,⟨(R u93 Z1518 93),(R Z6781 u88 88),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2511 113),(R u112 Z3310 112)⟩,⟨⟨(R Z774 u111 111),Z5283,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u107 Z1818 107),Z7160,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2672 124),Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1067 u22 22) u29 29),Z5588,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2061,(R Z7383 u16 16),Z2061,Z2061⟩,Z2878⟩,⟨⟨Z292,Z4508,Z292,Z292⟩,⟨(R u30 Z1319 30),Z5805,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 Z2314 109),(R Z7841 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4847,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u87 Z1603 87),(R Z6843 u92 92),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2530 49),Z3394⟩,⟨⟨(R Z905 u22 22),(R Z5325 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1870,(R Z7201 u64 64),Z1870,Z1870⟩,(R u113 Z2720 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1146 u94 94),Z5636,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2091,(R Z7422 u64 64),Z2091,Z2091⟩,Z2963⟩,⟨⟨(R u87 Z336 87),Z4582,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1365,Z6006,Z1365,Z1365⟩,(R u45 (R u14 Z2338 14) 45),(R Z3209 u94 94)⟩,⟨⟨(R u107 Z557 107),Z5196,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6910,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2579 49),Z3465⟩,⟨⟨Z936,Z5384,Z936,Z936⟩,⟨(R u109 Z1924 109),(R Z7293 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2777,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,(R Z5453 u22 22),Z996,Z996⟩,⟨Z1988,(R Z7329 u16 16),Z1988,Z1988⟩,Z2818⟩,⟨⟨(R Z189 u76 76),Z4274,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1220,Z5691,Z1220,Z1220⟩,⟨(R Z2203 u108 108),(R (R Z7530 u64 64) u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z2997⟩,⟨⟨(R Z375 u16 16),Z4720,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u12 Z1425 12),(R Z6764 u16 16),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u49 Z2490 49),(R u124 (R u112 Z3296 112) 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5250,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1772,(R Z7052 u64 64),Z1772,Z1772⟩,(R Z2654 u60 60),Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3847,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R Z5486 u22 22),Z1025,Z1025⟩,⟨(R Z2043 u111 111),(R (R Z7357 u16 16) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2852⟩,⟨⟨Z244,Z4430,Z244,Z244⟩,⟨Z1290,Z5767,Z1290,Z1290⟩,⟨(R u43 Z2244 43),(R Z7695 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z403 u88 88),(R Z4806 u22 22),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u30 (R u14 Z1538 14) 30),(R Z6792 u64 64),(R u30 (R u14 Z1538 14) 30),(R u30 (R u14 Z1538 14) 30)⟩,(R u113 Z2515 113),Z3324⟩,⟨⟨(R u112 Z813 112),Z5296,(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1833,(R (R Z7176 u16 16) u88 88),Z1833,Z1833⟩,Z2681,Z3632⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u87 Z1072 87),Z5608,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2076,(R (R Z7387 u16 16) u64 64),Z2076,Z2076⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z298 u78 78),Z4558,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1326 30),Z5824,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 Z2322 109),(R Z7850 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4862,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1611 93),Z6869,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2550 113),Z3434⟩,⟨⟨Z920,Z5348,Z920,Z920⟩,⟨Z1879,(R Z7247 u64 64),Z1879,Z1879⟩,(R Z2757 u22 22),Z3679⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4044,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u87 Z1187 87),Z5648,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u112 Z2095 112),(R (R Z7433 u64 64) u88 88),(R u112 Z2095 112),(R u112 Z2095 112)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u87 Z343 87),Z4592,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1383,(R Z6238 u16 16),Z1383,Z1383⟩,(R u112 (R u109 Z2358 109) 112),Z3229⟩,⟨⟨(R u12 Z579 12),(R Z5210 u22 22),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1674 u92 92) u94 94),(R (R Z6920 u16 16) u88 88),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,(R u49 Z2591 49),Z3491⟩,⟨⟨(R u87 Z967 87),Z5401,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1939,(R (R Z7297 u16 16) u92 92),Z1939,Z1939⟩,Z2781,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1000,(R Z5467 u22 22),Z1000,Z1000⟩,⟨Z1992,(R (R Z7336 u16 16) u88 88),Z1992,Z1992⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z193 u76 76),(R Z4322 u22 22),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1225 u22 22) u23 23),Z5703,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u43 Z2213 43),(R (R Z7647 u88 88) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z380,Z4774,Z380,Z380⟩,⟨(R u93 Z1503 93),(R (R Z6769 u16 16) u92 92),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u49 Z2496 49),(R u124 (R u112 Z3302 112) 124)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5268,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1779,(R Z7063 u16 16),Z1779,Z1779⟩,(R u124 Z2662 124),Z3582⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R Z5492 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2048 u111 111),(R (R (R Z7361 u16 16) u64 64) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u14 Z262 14),Z4468,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1304,Z5773,Z1304,Z1304⟩,⟨(R u45 Z2303 45),(R (R Z7765 u64 64) u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R u1 Z423 1),(R Z4812 u22 22),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1579,(R Z6805 u64 64),Z1579,Z1579⟩,(R u113 Z2519 113),Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5308,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,(R Z7182 u16 16),Z1853,Z1853⟩,(R u49 Z2693 49),Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5613,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2082,(R Z7392 u16 16),Z2082,Z2082⟩,Z2893⟩,⟨⟨(R Z323 u23 23),Z4563,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1353,Z5841,Z1353,Z1353⟩,(R u109 Z2326 109),(R u30 Z3167 30)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4870,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u87 Z1615 87),(R Z6873 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2554 113),Z3452⟩,⟨⟨Z924,Z5361,Z924,Z924⟩,⟨(R Z1887 u108 108),(R (R Z7256 u64 64) u92 92),(R Z1887 u108 108),(R Z1887 u108 108)⟩,Z2768,Z3684⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4204,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1191 87),Z5664,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7448 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2978⟩,⟨⟨Z348,Z4626,Z348,Z348⟩,⟨Z1401,(R Z6715 u16 16),Z1401,Z1401⟩,(R u45 (R u43 Z2393 43) 45),(R Z3236 u64 64)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5215 u22 22),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6927 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2605 113),Z3500⟩,⟨⟨(R u87 Z979 87),(R Z5433 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1956,(R Z7305 u16 16),Z1956,Z1956⟩,Z2785,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,(R Z5444 u22 22),Z989,Z989⟩,⟨Z1969,(R Z7315 u16 16),Z1969,Z1969⟩,Z2792⟩,⟨⟨Z174,Z4232,Z174,Z174⟩,⟨(R (R u87 Z1196 87) u88 88),Z5671,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2176,(R Z7482 u64 64),Z2176,Z2176⟩,(R u124 Z2986 124)⟩,⟨⟨Z359,Z4680,Z359,Z359⟩,⟨(R Z1411 u92 92),(R Z6732 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u112 Z2477 112),(R Z3260 u111 111)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5237,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1754,(R Z6995 u92 92),Z1754,Z1754⟩,(R u113 Z2617 113),Z3522⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R Z5475 u22 22),Z1005,Z1005⟩,⟨Z2002,(R (R Z7341 u16 16) u88 88),Z2002,Z2002⟩,Z2840⟩,⟨⟨(R u65 Z221 65),(R Z4332 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1278,Z5757,Z1278,Z1278⟩,⟨(R u43 Z2224 43),(R Z7675 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z388,Z4793,Z388,Z388⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z6777 u16 16),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,(R u113 Z2508 113),(R u124 (R u112 Z3307 112) 124)⟩,⟨⟨Z755,Z5275,Z755,Z755⟩,⟨(R u43 Z1789 43),(R Z7112 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z2669 124),Z3604⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5504 u22 22),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2055,(R Z7379 u16 16),Z2055,Z2055⟩,Z2871⟩,⟨⟨Z285,Z4498,Z285,Z285⟩,⟨(R u30 Z1313 30),Z5785,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u45 Z2310 45),(R Z7836 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z455,Z4839,Z455,Z455⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R Z6828 u64 64) u88 88),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u49 Z2527 49),Z3375⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5319 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,(R Z7192 u92 92),Z1863,Z1863⟩,(R u113 Z2714 113),Z3660⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4016,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5626,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2088,Z7406,Z2088,Z2088⟩,Z2942⟩,⟨⟨Z333,Z4574,Z333,Z333⟩,⟨Z1360,Z5953,Z1360,Z1360⟩,(R u45 Z2335 45),(R Z3206 u94 94)⟩,⟨⟨(R u107 Z551 107),Z4899,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1627 30),(R Z6885 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,Z2574,Z3462⟩,⟨⟨Z932,Z5378,Z932,Z932⟩,⟨(R u45 Z1898 45),Z7280,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2774,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R Z5448 u22 22),Z993,Z993⟩,⟨Z1982,(R (R Z7320 u16 16) u88 88),Z1982,Z1982⟩,Z2804⟩,⟨⟨Z183,Z4247,Z183,Z183⟩,⟨(R u87 Z1200 87),Z5683,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2200,(R Z7507 u88 88),Z2200,Z2200⟩,Z2990⟩,⟨⟨Z366,Z4714,Z366,Z366⟩,⟨Z1418,Z6757,Z1418,Z1418⟩,(R u112 (R (R Z2484 u108 108) u111 111) 112),(R u124 Z3291 124)⟩,⟨⟨(R u109 Z657 109),Z5245,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,Z7023,Z1769,Z1769⟩,(R Z2650 u60 60),Z3553⟩⟩,⟨⟨⟨Z35,Z3842,Z35,Z35⟩,⟨Z1009,(R Z5481 u22 22),Z1009,Z1009⟩,⟨Z2020,(R (R Z7354 u16 16) u92 92),Z2020,Z2020⟩,Z2846⟩,⟨⟨(R u65 Z231 65),(R Z4354 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1284,Z5762,Z1284,Z1284⟩,⟨(R u107 Z2239 107),(R (R Z7681 u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3079 124)⟩,⟨⟨Z397,(R Z4803 u22 22),Z397,Z397⟩,⟨(R u30 (R u14 Z1531 14) 30),(R Z6783 u92 92),(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,(R u113 Z2512 113),Z3318⟩,⟨⟨(R Z775 u111 111),Z5286,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u107 Z1819 107),(R Z7169 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2673,Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5592,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2062,(R Z7384 u16 16),Z2062,Z2062⟩,Z2880⟩,⟨⟨(R Z294 u78 78),Z4512,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1320 30),Z5816,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u109 Z2315 109),(R Z7842 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u14 Z478 14),Z4859,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1605,(R (R Z6847 u64 64) u92 92),Z1605,Z1605⟩,(R u49 Z2531 49),Z3395⟩,⟨⟨(R Z906 u22 22),(R Z5326 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1873,(R Z7230 u88 88),Z1873,Z1873⟩,Z2731,Z3674⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5639,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u112 Z2092 112),(R (R Z7424 u88 88) u92 92),(R u112 Z2092 112),(R u112 Z2092 112)⟩,Z2965⟩,⟨⟨(R u87 Z340 87),Z4584,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1367,Z6007,Z1367,Z1367⟩,(R u45 (R u14 Z2339 14) 45),(R Z3210 u94 94)⟩,⟨⟨(R u107 Z558 107),Z5198,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1661,Z6911,Z1661,Z1661⟩,(R u49 Z2587 49),Z3467⟩,⟨⟨(R Z957 u23 23),Z5388,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1925 109),(R Z7294 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2778,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R Z5464 u22 22),Z997,Z997⟩,⟨Z1989,(R (R Z7332 u16 16) u88 88),Z1989,Z1989⟩,(R u87 Z2820 87)⟩,⟨⟨Z190,Z4276,Z190,Z190⟩,⟨Z1221,Z5694,Z1221,Z1221⟩,⟨(R Z2204 u108 108),(R Z7572 u88 88),(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z2999⟩,⟨⟨(R Z377 u16 16),Z4730,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u12 Z1427 12),(R Z6765 u16 16),(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u49 Z2491 49),(R u124 Z3297 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5252,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1774,(R (R Z7056 u16 16) u88 88),Z1774,Z1774⟩,(R u124 Z2659 124),Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R Z5487 u22 22),Z1031,Z1031⟩,⟨(R Z2044 u111 111),(R (R Z7358 u16 16) u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2853⟩,⟨⟨Z247,Z4432,Z247,Z247⟩,⟨(R u93 Z1292 93),Z5768,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7696 u64 64) u92 92),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R Z404 u88 88),(R Z4807 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u30 (R (R Z1541 u22 22) u29 29) 30),(R Z6794 u88 88),(R u30 (R (R Z1541 u22 22) u29 29) 30),(R u30 (R (R Z1541 u22 22) u29 29) 30)⟩,(R u113 Z2516 113),Z3325⟩,⟨⟨(R u112 Z823 112),Z5299,(R u112 Z823 112),(R u112 Z823 112)⟩,⟨Z1837,(R Z7177 u16 16),Z1837,Z1837⟩,(R u49 Z2682 49),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5609,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u112 Z2077 112),(R Z7388 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R Z2890 u88 88)⟩,⟨⟨(R Z299 u78 78),Z4560,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,(R u109 Z2323 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4864,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z6870,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,(R u113 Z2551 113),Z3436⟩,⟨⟨Z921,Z5350,Z921,Z921⟩,⟨Z1882,(R Z7250 u92 92),Z1882,Z1882⟩,(R Z2759 u22 22),Z3680⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4048,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u87 Z1188 87),Z5649,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2098,(R Z7434 u92 92),Z2098,Z2098⟩,(R u124 Z2973 124)⟩,⟨⟨Z344,Z4600,Z344,Z344⟩,⟨Z1384,(R (R Z6246 u16 16) u88 88),Z1384,Z1384⟩,(R u109 Z2360 109),(R Z3232 u64 64)⟩,⟨⟨(R u12 Z581 12),(R Z5212 u22 22),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R Z6922 u16 16) u92 92),(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,(R u113 Z2602 113),Z3493⟩,⟨⟨(R u87 Z968 87),Z5406,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1943,(R Z7301 u16 16),Z1943,Z1943⟩,Z2782,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1001,(R Z5469 u22 22),Z1001,Z1001⟩,⟨Z1993,(R (R Z7337 u16 16) u88 88),Z1993,Z1993⟩,(R u87 Z2829 87)⟩,⟨⟨Z194,(R Z4324 u22 22),Z194,Z194⟩,⟨(R Z1226 u23 23),Z5704,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2214 43),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z381,Z4778,Z381,Z381⟩,⟨(R u93 Z1509 93),(R Z6773 u16 16),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u49 Z2499 49),(R u124 Z3303 124)⟩,⟨⟨Z724,Z5269,Z724,Z724⟩,⟨Z1780,(R Z7064 u16 16),Z1780,Z1780⟩,(R u124 Z2663 124),Z3598⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u92 92),(R Z5493 u22 22),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2049,(R Z7371 u16 16),Z2049,Z2049⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z270 u22 22),Z4476,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1307,Z5775,Z1307,Z1307⟩,⟨(R u45 Z2306 45),Z7819,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u65 Z434 65),Z4828,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,Z6812,Z1582,Z1582⟩,(R u113 Z2521 113),Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5312,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R Z7183 u16 16),Z1858,Z1858⟩,(R u49 Z2694 49),Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4000,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z5615,Z1127,Z1127⟩,⟨(R u112 Z2083 112),(R (R Z7394 u16 16) u64 64),(R u112 Z2083 112),(R u112 Z2083 112)⟩,(R u49 Z2902 49)⟩,⟨⟨Z328,Z4564,Z328,Z328⟩,⟨(R (R Z1354 u92 92) u94 94),Z5852,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u109 Z2327 109),(R u30 Z3176 30)⟩,⟨⟨Z512,Z4881,Z512,Z512⟩,⟨(R u87 Z1616 87),Z6874,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2555 113),Z3454⟩,⟨⟨Z926,Z5373,Z926,Z926⟩,⟨(R Z1888 u108 108),(R Z7271 u64 64),(R Z1888 u108 108),(R Z1888 u108 108)⟩,Z2769,Z3686⟩⟩,⟨⟨⟨Z160,Z4214,Z160,Z160⟩,⟨(R u87 Z1192 87),Z5665,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7451 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2979⟩,⟨⟨Z353,Z4628,Z353,Z353⟩,⟨(R Z1407 u92 92),(R Z6721 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 (R u43 Z2394 43) 45),Z3237⟩,⟨⟨(R u12 Z589 12),(R Z5216 u22 22),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6928 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2612 113),Z3501⟩,⟨⟨(R u87 Z980 87),(R Z5437 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1962,(R (R Z7306 u16 16) u64 64),Z1962,Z1962⟩,Z2786,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,(R Z5445 u22 22),Z990,Z990⟩,⟨Z1975,(R Z7316 u16 16),Z1975,Z1975⟩,Z2793⟩,⟨⟨Z177,Z4240,Z177,Z177⟩,⟨(R (R u87 Z1197 87) u88 88),Z5676,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2177,(R Z7487 u64 64),Z2177,Z2177⟩,(R u124 Z2987 124)⟩,⟨⟨Z360,Z4688,Z360,Z360⟩,⟨Z1412,Z6742,Z1412,Z1412⟩,(R u112 Z2481 112),(R Z3261 u111 111)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5238,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1755,(R (R Z7000 u64 64) u92 92),Z1755,Z1755⟩,Z2628,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,(R Z5477 u22 22),Z1006,Z1006⟩,⟨Z2015,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2015,Z2015⟩,Z2841⟩,⟨⟨(R u65 Z225 65),(R Z4342 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1279 u29 29),Z5759,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2225 43),(R (R Z7677 u64 64) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z390,Z4797,Z390,Z390⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R Z6778 u16 16) u64 64),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,(R u113 Z2509 113),(R u124 Z3308 124)⟩,⟨⟨(R Z772 u111 111),Z5276,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1807,(R Z7157 u64 64),Z1807,Z1807⟩,Z2670,Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5505 u22 22),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2056,(R Z7380 u16 16),Z2056,Z2056⟩,Z2872⟩,⟨⟨Z286,Z4500,Z286,Z286⟩,⟨(R u30 Z1314 30),Z5788,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 Z2311 45),Z7837,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z459,Z4843,Z459,Z459⟩,⟨(R u93 Z1601 93),Z6833,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2528 49),Z3382⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5321 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,Z7195,Z1866,Z1866⟩,(R u113 Z2718 113),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4020,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5630,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u112 Z2089 112),(R Z7410 u64 64),(R u112 Z2089 112),(R u112 Z2089 112)⟩,Z2946⟩,⟨⟨(R u87 Z334 87),Z4575,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1361,(R Z5966 u16 16),Z1361,Z1361⟩,(R u45 (R u14 Z2336 14) 45),(R Z3207 u94 94)⟩,⟨⟨(R u107 Z554 107),Z4903,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1630,(R Z6900 u64 64),Z1630,Z1630⟩,Z2575,Z3463⟩,⟨⟨Z933,Z5380,Z933,Z933⟩,⟨Z1913,(R Z7291 u64 64),Z1913,Z1913⟩,Z2775,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z994,(R Z5450 u22 22),Z994,Z994⟩,⟨Z1985,(R (R Z7322 u16 16) u92 92),Z1985,Z1985⟩,Z2815⟩,⟨⟨Z186,Z4248,Z186,Z186⟩,⟨Z1218,Z5685,Z1218,Z1218⟩,⟨Z2201,(R (R Z7511 u64 64) u88 88),Z2201,Z2201⟩,Z2991⟩,⟨⟨Z369,Z4715,Z369,Z369⟩,⟨(R u12 Z1419 12),Z6758,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u112 (R Z2485 u111 111) 112),(R u112 Z3293 112)⟩,⟨⟨(R u109 Z659 109),Z5248,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,(R Z7026 u64 64),Z1770,Z1770⟩,Z2651,Z3555⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R Z5482 u22 22),Z1018,Z1018⟩,⟨Z2021,(R (R Z7355 u16 16) u92 92),Z2021,Z2021⟩,Z2847⟩,⟨⟨(R u65 Z232 65),(R Z4366 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5764,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2240 107),(R Z7682 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z400 u88 88),(R Z4804 u22 22),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u30 Z1532 30),Z6787,(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u113 Z2513 113),Z3320⟩,⟨⟨(R Z776 u111 111),Z5290,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u107 Z1827 107),(R Z7171 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2674 124),Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5594,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2065,(R Z7385 u16 16),Z2065,Z2065⟩,Z2883⟩,⟨⟨(R Z295 u78 78),Z4554,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1324 30),Z5817,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 Z2316 109),Z7843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z495,Z4860,Z495,Z495⟩,⟨(R u93 (R u87 Z1609 87) 93),Z6857,(R u93 (R u87 Z1609 87) 93),(R u93 (R u87 Z1609 87) 93)⟩,(R u49 Z2532 49),Z3432⟩,⟨⟨Z907,Z5342,Z907,Z907⟩,⟨Z1875,(R Z7232 u88 88),Z1875,Z1875⟩,Z2734,Z3675⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,⟨(R u87 Z1185 87),Z5641,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u112 Z2093 112),(R Z7428 u88 88),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(R Z2968 u60 60)⟩,⟨⟨Z341,Z4586,Z341,Z341⟩,⟨Z1368,Z6209,Z1368,Z1368⟩,(R u112 (R u109 Z2356 109) 112),Z3211⟩,⟨⟨(R Z559 u76 76),Z5206,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z6916 u64 64),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,(R u49 Z2588 49),Z3488⟩,⟨⟨(R Z958 u23 23),Z5391,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z7295 u16 16) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2779,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z5465 u22 22),Z998,Z998⟩,⟨Z1990,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1990,Z1990⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z191 u76 76),Z4308,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5696,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R Z2205 u108 108),(R (R Z7644 u88 88) u92 92),(R Z2205 u108 108),(R Z2205 u108 108)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z378 u16 16),Z4732,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u12 Z1430 12),(R Z6766 u16 16),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u49 Z2492 49),(R u112 Z3300 112)⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z5254,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1775,(R (R Z7058 u16 16) u92 92),Z1775,Z1775⟩,Z2660,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5488 u22 22),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2046 u111 111),(R (R Z7359 u16 16) u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2856⟩,⟨⟨(R u14 Z256 14),Z4444,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1293 93),Z5770,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7747 u64 64) u92 92),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R Z405 u88 88),(R Z4809 u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1572,Z6800,Z1572,Z1572⟩,(R u113 Z2517 113),Z3328⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5301,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1841,(R (R Z7178 u16 16) u92 92),Z1841,Z1841⟩,(R u49 Z2688 49),Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3990 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5610,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2079,(R Z7389 u16 16),Z2079,Z2079⟩,(R Z2891 u88 88)⟩,⟨⟨Z300,Z4561,Z300,Z300⟩,⟨Z1342,Z5827,Z1342,Z1342⟩,(R u109 Z2324 109),Z3158⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4866,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6871,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,(R u113 Z2552 113),Z3439⟩,⟨⟨Z922,Z5353,Z922,Z922⟩,⟨(R Z1884 u108 108),(R Z7251 u92 92),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R Z2760 u22 22),Z3682⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4194 u22 22),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u87 Z1189 87),Z5652,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7442,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u87 Z345 87),Z4616,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1385,(R (R Z6254 u16 16) u92 92),Z1385,Z1385⟩,(R u109 Z2361 109),(R Z3234 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5213 u22 22),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6924 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2603 113),Z3496⟩,⟨⟨(R u87 Z969 87),Z5413,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1950,(R Z7302 u16 16),Z1950,Z1950⟩,Z2783,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1002,(R Z5471 u22 22),Z1002,Z1002⟩,⟨Z1994,(R (R Z7338 u16 16) u88 88),Z1994,Z1994⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z200 1),(R Z4329 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z5707,Z1254,Z1254⟩,⟨(R u43 Z2217 43),(R (R Z7672 u64 64) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z383,Z4782,Z383,Z383⟩,⟨(R u93 Z1510 93),(R Z6774 u16 16),(R u93 Z1510 93),(R u93 Z1510 93)⟩,(R u49 Z2505 49),(R u112 Z3304 112)⟩,⟨⟨(R Z746 u16 16),Z5270,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R Z7065 u16 16),Z1781,Z1781⟩,Z2664,Z3599⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5495 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2050,(R (R Z7376 u16 16) u64 64),Z2050,Z2050⟩,(R Z2865 u64 64)⟩,⟨⟨Z276,Z4480,Z276,Z276⟩,⟨(R u30 Z1308 30),Z5777,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u45 Z2307 45),(R Z7822 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3105⟩,⟨⟨(R u65 Z437 65),Z4832,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1591,(R (R Z6819 u88 88) u92 92),Z1591,Z1591⟩,(R u49 Z2524 49),Z3351⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5314 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R Z7184 u16 16),Z1859,Z1859⟩,(R u113 Z2708 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5616,Z1128,Z1128⟩,⟨(R u112 Z2084 112),(R (R Z7396 u16 16) u64 64),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u49 Z2904 49)⟩,⟨⟨(R u87 Z329 87),Z4566,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5858,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R (R u109 Z2328 109) u111 111),(R Z3179 u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4887,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u87 Z1618 87),Z6875,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2556 113),Z3455⟩,⟨⟨Z927,Z5374,Z927,Z927⟩,⟨(R Z1889 u108 108),Z7272,(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2770,Z3688⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4216,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1193 87),Z5666,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7452 u64 64) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z2983 124)⟩,⟨⟨Z354,Z4644,Z354,Z354⟩,⟨(R Z1408 u92 92),Z6724,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 (R u43 Z2395 43) 45),Z3246⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5218 u22 22),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6931 u16 16) u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2613 113),Z3517⟩,⟨⟨(R u87 Z981 87),(R Z5439 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1964,(R (R Z7308 u16 16) u88 88),Z1964,Z1964⟩,Z2787,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z991,(R Z5446 u22 22),Z991,Z991⟩,⟨Z1979,(R Z7317 u16 16),Z1979,Z1979⟩,Z2795⟩,⟨⟨Z179,Z4245,Z179,Z179⟩,⟨(R (R u87 Z1198 87) u88 88),Z5678,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2178,(R Z7488 u64 64),Z2178,Z2178⟩,(R u124 Z2988 124)⟩,⟨⟨Z363,Z4692,Z363,Z363⟩,⟨Z1414,(R Z6747 u64 64),Z1414,Z1414⟩,(R u112 (R (R Z2482 u108 108) u111 111) 112),(R Z3262 u111 111)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5239,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1756,(R Z7015 u64 64),Z1756,Z1756⟩,Z2640,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1007,(R Z5479 u22 22),Z1007,Z1007⟩,⟨Z2017,(R (R Z7343 u16 16) u92 92),Z2017,Z2017⟩,Z2843⟩,⟨⟨(R u65 Z226 65),(R Z4346 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5760,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u107 Z2233 107),(R Z7678 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z392,(R Z4800 u22 22),Z392,Z392⟩,⟨(R (R u93 Z1517 93) u94 94),Z6779,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,(R u113 Z2510 113),(R u124 (R u112 Z3309 112) 124)⟩,⟨⟨(R Z773 u111 111),Z5279,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u107 Z1815 107),Z7159,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2671 124),Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5508 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2059,(R (R Z7382 u16 16) u64 64),Z2059,Z2059⟩,Z2877⟩,⟨⟨Z289,Z4506,Z289,Z289⟩,⟨(R u30 Z1318 30),Z5790,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 Z2312 45),(R Z7839 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4845,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1602 93),(R Z6842 u92 92),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u49 Z2529 49),Z3392⟩,⟨⟨(R Z904 u22 22),(R Z5323 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1869,Z7200,Z1869,Z1869⟩,(R u113 Z2719 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5632,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u112 Z2090 112),Z7417,(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z2952⟩,⟨⟨Z335,Z4576,Z335,Z335⟩,⟨Z1362,Z6005,Z1362,Z1362⟩,(R u45 Z2337 45),(R Z3208 u94 94)⟩,⟨⟨(R u107 Z556 107),(R Z5193 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1636 30),(R Z6901 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u49 Z2576 49),Z3464⟩,⟨⟨Z934,Z5381,Z934,Z934⟩,⟨(R u109 Z1918 109),(R Z7292 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2776,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,(R Z5452 u22 22),Z995,Z995⟩,⟨Z1986,(R Z7326 u16 16),Z1986,Z1986⟩,(R u87 Z2817 87)⟩,⟨⟨(R Z188 u76 76),Z4252,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1219,Z5689,Z1219,Z1219⟩,⟨(R Z2202 u108 108),(R Z7526 u92 92),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z2992⟩,⟨⟨Z372,Z4716,Z372,Z372⟩,⟨(R u12 Z1421 12),Z6761,(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u112 (R (R Z2486 u108 108) u111 111) 112),(R u124 Z3295 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5249,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1771,(R Z7033 u64 64),Z1771,Z1771⟩,(R Z2653 u60 60),Z3557⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3845,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z5484 u22 22),Z1019,Z1019⟩,⟨Z2038,(R (R Z7356 u16 16) u92 92),Z2038,Z2038⟩,Z2850⟩,⟨⟨(R u65 Z233 65),(R Z4368 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5766,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R Z7686 u64 64) u88 88),(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z402 u88 88),(R Z4805 u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u30 (R u14 Z1535 14) 30),Z6788,(R u30 (R u14 Z1535 14) 30),(R u30 (R u14 Z1535 14) 30)⟩,(R u113 Z2514 113),Z3322⟩,⟨⟨(R u112 Z812 112),Z5292,(R u112 Z812 112),(R u112 Z812 112)⟩,⟨(R u107 Z1828 107),(R Z7173 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2677,Z3620⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨(R u87 Z1071 87),Z5596,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2068,(R Z7386 u16 16),Z2068,Z2068⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z297 u78 78),Z4556,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1325 30),Z5821,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 Z2317 109),(R Z7847 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z505,Z4861,Z505,Z505⟩,⟨(R u93 Z1610 93),Z6863,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2549 113),Z3433⟩,⟨⟨(R Z908 u22 22),Z5345,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1876,(R (R Z7237 u64 64) u88 88),Z1876,Z1876⟩,Z2748,Z3677⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,⟨(R u87 Z1186 87),Z5642,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2094,(R Z7429 u88 88),Z2094,Z2094⟩,Z2971⟩,⟨⟨(R u87 Z342 87),Z4588,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1371,(R Z6230 u64 64),Z1371,Z1371⟩,(R u112 (R u109 Z2357 109) 112),Z3224⟩,⟨⟨(R u12 Z573 12),(R Z5209 u22 22),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z6918 u16 16),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,(R u49 Z2590 49),Z3489⟩,⟨⟨(R Z959 u23 23),Z5395,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1936 109),(R Z7296 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2780,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R Z5466 u22 22),Z999,Z999⟩,⟨Z1991,(R (R Z7335 u16 16) u88 88),Z1991,Z1991⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z192 u76 76),Z4312,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1223 u22 22) u23 23),Z5697,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2206,(R (R Z7646 u88 88) u92 92),Z2206,Z2206⟩,(R Z3021 u60 60)⟩,⟨⟨(R Z379 u16 16),(R Z4769 u22 22),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1435 u60 60),(R (R Z6767 u16 16) u88 88),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u49 Z2495 49),(R u124 Z3301 124)⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z5256,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1778,(R Z7062 u16 16),Z1778,Z1778⟩,Z2661,Z3581⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3855,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5490 u22 22),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2047 u111 111),(R (R Z7360 u16 16) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2859⟩,⟨⟨(R u14 Z258 14),Z4456,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1296,Z5772,Z1296,Z1296⟩,⟨(R u45 Z2300 45),(R Z7755 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R u1 Z414 1),(R Z4811 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1578,Z6801,Z1578,Z1578⟩,(R u113 Z2518 113),Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5302,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,(R Z7181 u16 16),Z1850,Z1850⟩,(R u49 Z2692 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3992 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5611,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u112 Z2080 112),(R (R Z7391 u16 16) u64 64),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R Z2892 u88 88)⟩,⟨⟨Z309,Z4562,Z309,Z309⟩,⟨Z1343,Z5837,Z1343,Z1343⟩,(R u109 Z2325 109),(R u30 Z3165 30)⟩,⟨⟨(R Z510 u78 78),Z4867,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1614 93),Z6872,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2553 113),Z3451⟩,⟨⟨Z923,Z5359,Z923,Z923⟩,⟨(R Z1885 u108 108),(R Z7255 u92 92),(R Z1885 u108 108),(R Z1885 u108 108)⟩,Z2764,Z3683⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4196 u22 22),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1190 87),Z5663,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u87 Z346 87),Z4620,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1400,(R (R Z6490 u64 64) u88 88),Z1400,Z1400⟩,(R u109 Z2363 109),(R Z3235 u64 64)⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5214 u22 22),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6926 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2604 113),Z3498⟩,⟨⟨Z970,Z5417,Z970,Z970⟩,⟨Z1955,(R Z7304 u16 16),Z1955,Z1955⟩,Z2784,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R Z5472 u22 22),Z1003,Z1003⟩,⟨Z1995,(R (R Z7339 u16 16) u88 88),Z1995,Z1995⟩,(R u87 Z2832 87)⟩,⟨⟨(R u1 Z206 1),(R Z4330 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1275 u29 29),Z5753,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2222 43),(R Z7673 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z384,(R Z4784 u22 22),Z384,Z384⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z6775 u16 16),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,(R u113 Z2506 113),Z3305⟩,⟨⟨(R Z747 u16 16),Z5271,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1782,(R (R Z7067 u16 16) u64 64),Z1782,Z1782⟩,(R u124 Z2665 124),Z3601⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5497 u22 22),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2052,(R Z7377 u16 16),Z2052,Z2052⟩,Z2867⟩,⟨⟨Z277,Z4484,Z277,Z277⟩,⟨Z1311,Z5778,Z1311,Z1311⟩,⟨(R u45 Z2308 45),Z7833,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z440 65),Z4834,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1594 u23 23) u29 29),(R Z6823 u88 88),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,(R u49 Z2525 49),Z3372⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5315 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1861,(R Z7185 u16 16),Z1861,Z1861⟩,(R u113 Z2712 113),Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z5619,Z1131,Z1131⟩,⟨Z2085,(R Z7399 u88 88),Z2085,Z2085⟩,(R u113 Z2928 113)⟩,⟨⟨Z330,Z4568,Z330,Z330⟩,⟨(R (R Z1356 u92 92) u94 94),Z5862,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,Z2329,Z3195⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4892,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1625,(R Z6880 u64 64),Z1625,Z1625⟩,(R u113 Z2557 113),Z3458⟩,⟨⟨Z928,Z5375,Z928,Z928⟩,⟨Z1890,(R Z7277 u64 64),Z1890,Z1890⟩,Z2771,Z3707⟩⟩,⟨⟨⟨Z164,Z4220,Z164,Z164⟩,⟨(R u87 Z1194 87),Z5668,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2155,(R Z7473 u64 64),Z2155,Z2155⟩,(R u124 Z2984 124)⟩,⟨⟨Z356,Z4648,Z356,Z356⟩,⟨(R Z1409 u92 92),Z6725,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u112 Z2475 112),Z3252⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5220 u22 22),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1731,(R Z6978 u88 88),Z1731,Z1731⟩,(R u113 Z2614 113),Z3519⟩,⟨⟨Z982,(R Z5441 u22 22),Z982,Z982⟩,⟨Z1965,(R (R Z7310 u16 16) u92 92),Z1965,Z1965⟩,Z2789,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25174 ok25174)
