import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s25155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344104) (lf 57349) (lf 57349)) (node (lf 61027123601455) (lf 918844280247222312) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 1004403883382341674) (lf 1744981) (lf 1744981)) (node (lf 13724918087124272316500) (lf 6494001601647080685604) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 109960357789828) (lf 3087204368) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957927) (lf 927843783054671918) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 936823494652559368) (lf 1728667) (lf 1728667)) (node (lf 139104597410012) (lf 8781695105466144456742) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1745045) (lf 1135039055815114768) (lf 1745045) (lf 1745045)) (node (lf 12752191664) (lf 1117002666804510792) (lf 12752191664) (lf 12752191664)) (node (lf 7449944167) (lf 8707718961494147710984) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 1071984262045827132) (lf 3244331) (lf 3244331))) (node (node (lf 57728185999399) (lf 138546786926622) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 122607492284428) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057627309) (lf 101159096745996) (lf 132507057627309) (lf 132507057627309)) (lf 3482023))) (node (node (node (lf 1597579) (lf 138551552344110) (lf 1597579) (lf 1597579)) (node (lf 26941189365801) (lf 136347495694376) (lf 26941189365801) (lf 26941189365801)) (node (lf 581655) (lf 116010288382000) (lf 581655) (lf 581655)) (node (lf 991351) (lf 6789194542823244169252) (lf 991351) (lf 991351))) (node (node (lf 9887652990688889487364) (lf 109955994943504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1405189058262794264) (lf 1117024657037197358) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1827023) (lf 6493992579054663139336) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 855777391849996330) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 94561087356952) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 9298276018015710412876) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751456828358694338600) (lf 1071934784021839884) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309881)) (node (node (lf 90068884478223274941366282) (lf 100062001020958) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 1004393985898496014) (lf 44535523139655) (lf 44535523139655)) (node (lf 110620845065368920025317422) (lf 1062953972912341004) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211649))) (node (node (node (lf 13221568645) (lf 1135017068199903304) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357227327522) (lf 837764095133827116) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002143725928598) (lf 1062972119954849848) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641238745) (lf 936838887815741476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13825597574) (lf 6442827792) (lf 13825597574) (lf 13825597574)) (node (lf 105015911276699) (lf 1080963973644025910) (lf 105015911276699) (lf 105015911276699)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 8707691961886615994416) (lf 3375377) (lf 3375377))) (node (node (lf 1368227) (lf 927843783054671896) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 9298276037806919712880) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 1044925280483049484) (lf 7315742763) (lf 7315742763)) (lf 3342667)) (node (node (lf 59926403964965) (lf 116554675683358) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 1004403881905946644) (lf 1712209) (lf 1712209)) (node (lf 7584211025) (lf 7674611224670521081870) (lf 7584211025) (lf 7584211025)) (lf 136352529055760))) (node (node (node (lf 11208417415) (lf 1080980469741125716) (lf 11208417415) (lf 11208417415)) (node (lf 12416491669) (lf 9298086849239174463532) (lf 12416491669) (lf 12416491669)) (node (lf 761931) (lf 1004417079266902084) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 8560081975002093977638) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389090457605734408) (lf 1135017065582231568) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1564735) (lf 9150539925943575281722) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 9002803816279254106120) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 1098979471933276216) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 116554675683352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1004417075240370184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 110016824881924623630630956) (lf 936842186350477324) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3514795)) (node (node (lf 130303739125925) (lf 102258474074152) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843385361) (lf 950352991003951142) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856689) (lf 8781587005880947834894) (lf 132507057856689) (lf 132507057856689)) (lf 107214866432030)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568939520044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 1135017065582231592) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 1004407181917274154) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114419) (lf 8560036937906308562980) (lf 16712114419) (lf 16712114419))) (node (node (lf 1138699) (lf 136347495104528) (lf 1138699) (lf 1138699)) (node (lf 105015642841255) (lf 109957605818414) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956932425629850) (lf 6272532570977943535624) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024121) (lf 6789194546121779052586) (lf 1024121) (lf 1024121))) (node (node (lf 2080563207) (lf 109955994861592) (lf 2080563207) (lf 2080563207)) (node (lf 1630403) (lf 9298276015816687157320) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375)) (lf 3211569)) (node (node (lf 57727649128485) (lf 94564442800158) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 116011227922444) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1062950674377408524) (lf 139104127393965) (lf 139104127393965)) (lf 3277173))) (node (node (node (lf 872488965) (lf 900827140340645946) (lf 872488965) (lf 872488965)) (node (lf 26941055115281) (lf 1135043453861691432) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827033) (lf 1004417077924724784) (lf 1827033) (lf 1827033)) (node (lf 16712130791) (lf 8560081973902582349860) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797121270329483268) (lf 131948911853584) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 2039993) (lf 8855274924974350483510) (lf 2039993) (lf 2039993)) (node (lf 942181) (lf 7231862342004387381256) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 1062942977796046890) (lf 3318163) (lf 3318163))) (node (node (lf 1810581) (lf 94564442800152) (lf 1810581) (lf 1810581)) (node (lf 8412670170696942895236) (lf 9150666037728258162766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803301) (lf 828743699054886924) (lf 136905372803301) (lf 136905372803301)) (lf 3244349)) (node (node (lf 837764100167843978) (lf 1135009369000722462) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12322920481182758551566) (lf 1004399483456716814) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 131957436268774) (lf 1099005860212703244) (lf 131957436268774) (lf 131957436268774)) (lf 94568939094032))) (node (node (node (lf 1105927) (lf 954875284275494988) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 7527172396562072010796) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 116011630624828) (lf 8120901717) (lf 8120901717)) (node (lf 1121531563521933496) (lf 1098968476816998436) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 44531361898509) (lf 100062001020944) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001260109995) (lf 9298276005921082507318) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 6789167505832317108232) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 1044931877553012784) (lf 3178773) (lf 3178773))) (node (node (lf 10773096719422698307588) (lf 1116994970222805016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99135754527527676485861384) (lf 1004392885984198664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 765703198936973324) (lf 16040960235) (lf 16040960235)) (lf 3375445)) (node (node (lf 33538393350181) (lf 138546787385374) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412361) (lf 1004396186398179364) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 8707655914397899292686) (lf 7584194641) (lf 7584194641)) (lf 102265520603160))) (node (node (node (lf 22541129293831) (lf 131952334995552) (lf 22541129293831) (lf 22541129293831)) (node (lf 101167016476820) (lf 9298113870836938735660) (lf 101167016476820) (lf 101167016476820)) (node (lf 1007643) (lf 1099005867393450088) (lf 1007643) (lf 1007643)) (node (lf 8389566573) (lf 7010591501604692099110) (lf 8389566573) (lf 8389566573))) (node (node (lf 12013707411) (lf 1135019264605519888) (lf 12013707411) (lf 12013707411)) (node (lf 4228341807) (lf 1135009369001033786) (lf 4228341807) (lf 4228341807)) (node (lf 6778560549) (lf 7674674271766769500168) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 882809985133166652) (lf 3178789) (lf 3178789))) (node (node (lf 126456052375714) (lf 131948912312344) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262142083443753096) (lf 116008006303756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016824881924623227781164) (lf 1098971775351734284) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3228009)) (node (node (lf 1062946280693907620) (lf 116553870065704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595529) (lf 122606687060006) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587504) (lf 747678906030800916) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 116561319460894)))) (node (node (node (node (lf 1335429) (lf 109964249595950) (lf 1335429) (lf 1335429)) (node (lf 34637770711055) (lf 1117004865827602472) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117540287063797563540) (lf 1062965521945559082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028053) (lf 6789167521225479897124) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403045515) (lf 100059182252048) (lf 10403045515) (lf 10403045515)) (node (lf 9076653869361651925142) (lf 1080977167783411758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 7674485120582419595272) (lf 6241820749) (lf 6241820749)) (node (lf 991329) (lf 9002803834970951778346) (lf 991329) (lf 991329))) (node (node (lf 100065692762246) (lf 138546786844696) (lf 100065692762246) (lf 100065692762246)) (node (lf 46734143692805) (lf 8855392030659290234956) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 9003074032256896827400) (lf 16040911015) (lf 16040911015)) (lf 3227955)) (node (node (lf 31339370061833) (lf 100059182383134) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629957) (lf 122609505796108) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 107756703416332) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 102265520914490) (lf 1409392645) (lf 1409392645)) (node (lf 91882494582086001678942224) (lf 94564442816556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728711) (lf 1099000916437008432) (lf 1728711) (lf 1728711)) (node (lf 1117028513516142774) (lf 7010591500505180471332) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 25840603766799) (lf 94564442800144) (lf 25840603766799) (lf 25840603766799)) (node (lf 33539064487979) (lf 7822338321638029361206) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 8781388844198808289288) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 7674701312056231444522) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580369010702) (lf 109955994992664) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 13893181639) (lf 1117009263874277460) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579048063176) (lf 747687700647411724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3350935)) (node (node (lf 1053944578863022218) (lf 1135017065582231582) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967695) (lf 1004417075643023374) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344877774) (lf 7674584203072756809742) (lf 131407344877774) (lf 131407344877774)) (lf 112163272884240))) (node (node (node (lf 2617434119) (lf 954876383787122766) (lf 2617434119) (lf 2617434119)) (node (lf 133603213631667) (lf 9298059827641410191404) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288921) (lf 129757338239036) (lf 6510288921) (lf 6510288921)) (node (lf 1121530463204868280) (lf 8781695104366632828964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 26939175837705) (lf 900822184887795728) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126004372998013082) (lf 9298059835337991585850) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1597603) (lf 8781415865796572561416) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 8707800048277673082928) (lf 3326229) (lf 3326229))) (node (node (lf 10773348923200854310916) (lf 1135017065582231576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 950356287525617672) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 855775192826560524) (lf 16846282987) (lf 16846282987)) (lf 3359067)) (node (node (lf 59927477755949) (lf 94561087356968) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395977) (lf 1004403882979688484) (lf 53331750395977) (lf 53331750395977)) (node (lf 7583965233) (lf 882783596854083598) (lf 7583965233) (lf 7583965233)) (lf 6442999832))) (node (node (node (lf 40133852274697) (lf 1117024662070427760) (lf 40133852274697) (lf 40133852274697)) (node (lf 134152767963284) (lf 9150666019036560490540) (lf 134152767963284) (lf 134152767963284)) (node (lf 1810635) (lf 738665108095467528) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 855775192826740774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46730922074117) (lf 116554675683344) (lf 46730922074117) (lf 46730922074117)) (node (lf 4228309023) (lf 918844281589432392) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 882780298319200264) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 1098982770468175932) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663461) (lf 1135039055815114776) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 122606552645644) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639757) (lf 855780690384781324) (lf 139104127639757) (lf 139104127639757)) (lf 3195245)) (node (node (lf 26941189349415) (lf 138546786975784) (lf 26941189349415) (lf 26941189349415)) (node (lf 131955422773448) (lf 1044957720237375526) (lf 131955422773448) (lf 131955422773448)) (node (lf 1990771) (lf 7010528441314304147476) (lf 1990771) (lf 1990771)) (lf 138549404860446)))) (node (node (node (node (lf 1335431) (lf 13087014958) (lf 1335431) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 1135020364117164072) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 729159) (lf 1098994318964588586) (lf 729159) (lf 729159)) (node (lf 16980549861) (lf 7674611236765148987428) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624500363) (lf 136347495153680) (lf 13624500363) (lf 13624500363)) (node (lf 31339772715033) (lf 1135023662652096558) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810645) (lf 666607515668217864) (lf 1810645) (lf 1810645)) (node (lf 8389533793) (lf 7010591503803715354666) (lf 8389533793) (lf 8389533793))) (node (node (lf 1269787) (lf 116553870016536) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 1117004865827766348) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 792711602964119564) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 1400875) (lf 131948911902750) (lf 1400875) (lf 1400875)) (node (lf 1062970472298815690) (lf 130856849883148) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856897071) (lf 130849266171916) (lf 62129856897071) (lf 62129856897071)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 918844288233209928) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 819749696624312364) (lf 16174686381) (lf 16174686381)) (node (lf 2023647) (lf 122607895019576) (lf 2023647) (lf 2023647)) (node (lf 66528306077753) (lf 8781478931584518651940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9597698182) (lf 100059182383120) (lf 9597698182) (lf 9597698182)) (node (lf 94905178124558541550665754) (lf 9298077847537477845046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 747672308961034248) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8707664940288851722288) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 100062001020952) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 9298276022413756923988) (lf 13893165191) (lf 13893165191)) (node (lf 1117024664621465800) (lf 90163980304396) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260741)) (node (node (lf 26941055131661) (lf 1135019264605519902) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 1099000914155307022) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946225) (lf 8707610878401625505806) (lf 62129856946225) (lf 62129856946225)) (lf 10939531280))) (node (node (node (lf 13355786375) (lf 1117005970372755534) (lf 13355786375) (lf 13355786375)) (node (lf 16443187379) (lf 9298077842039919706156) (lf 16443187379) (lf 16443187379)) (node (lf 16711885013) (lf 1044957721847988286) (lf 16711885013) (lf 16711885013)) (node (lf 1007675) (lf 6789194543922755797030) (lf 1007675) (lf 1007675))) (node (node (lf 10035244958226898321416) (lf 918844280247222288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1423205656064114732) (lf 9150512904345811009594) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7852597349) (lf 7231916385199915925512) (lf 7852597349) (lf 7852597349)) (node (lf 3473689) (lf 936849882932019256) (lf 3473689) (lf 3473689))) (node (node (lf 1368103) (lf 1135019264605519896) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 122604673794056) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 828755793682972684) (lf 15772246187) (lf 15772246187)) (lf 3375457)) (node (node (lf 59926403915789) (lf 1080958476085461032) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 1044957720103157796) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 1071934784022216718) (lf 132507192074449) (lf 132507192074449)) (lf 131954482479128))) (node (node (node (lf 79791760605864921497911300) (lf 1135043456478969976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638441930791) (lf 927841584031383598) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056415) (lf 828737101985054728) (lf 2056415) (lf 2056415)) (node (lf 139105000128748) (lf 1062940778772791334) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1220755) (lf 131948912312336) (lf 1220755) (lf 1220755)) (node (lf 12819308721) (lf 954873078608461896) (lf 12819308721) (lf 12819308721)) (node (lf 16443547845) (lf 1071931485487333384) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 1044949469739221052) (lf 3227943) (lf 3227943))) (node (node (lf 31339370061863) (lf 102258474024990) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 122606955347980) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823949) (lf 1062946276330831884) (lf 132507057823949) (lf 132507057823949)) (lf 3342701)) (node (node (lf 34637904994343) (lf 954865381221548072) (lf 34637904994343) (lf 34637904994343)) (node (lf 1745107) (lf 950356289807319082) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 855765297222090772) (lf 16846315699) (lf 16846315699)) (lf 10939531304))))) (node (node (node (node (node (lf 90119) (lf 878304193461829676) (lf 90119) (lf 90119)) (node (lf 61026184060943) (lf 109957605818408) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327672045589) (lf 116009885728810) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 6789149506826970382372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 109960357789828) (lf 102258473893904) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107957911) (lf 102261024309294) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 1062924286097981448) (lf 2056395) (lf 2056395)) (node (lf 974959) (lf 8781713119864653971494) (lf 974959) (lf 974959))) (node (node (lf 2080579607) (lf 1135043453861691408) (lf 2080579607) (lf 2080579607)) (node (lf 565315) (lf 1135017065582428232) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 8781505937789120135176) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 1099005860212703292) (lf 3260715) (lf 3260715))) (node (node (lf 57727112241161) (lf 94561087356958) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 122607894986764) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 855785088431357964) (lf 139104127590605) (lf 139104127590605)) (lf 3178869))) (node (node (node (lf 1597587) (lf 927848737836482614) (lf 1597587) (lf 1597587)) (node (lf 26941189365777) (lf 138546787385384) (lf 26941189365777) (lf 26941189365777)) (node (lf 974871) (lf 122607358148656) (lf 974871) (lf 974871)) (node (lf 8121147447) (lf 792723698397610020) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797105876965343236) (lf 112155286634512) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515703) (lf 1135039055815114798) (lf 1515703) (lf 1515703)) (node (lf 1585320401323098192) (lf 6789140484234552836104) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3219847) (lf 882798990016872490) (lf 3219847) (lf 3219847))) (node (node (lf 1532059) (lf 837764092583575576) (lf 1532059) (lf 1532059)) (node (lf 117111747289221) (lf 9298113889528636407886) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803303) (lf 765693303332175884) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 90068884532266470469812234) (lf 1080963973643681822) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806735) (lf 950352989393338382) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192090831) (lf 1071961172301299724) (lf 132507192090831) (lf 132507192090831)) (lf 13086425104))) (node (node (node (lf 11074183301) (lf 1135017070347386952) (lf 11074183301) (lf 11074183301)) (node (lf 11289920813158002606098) (lf 8855274919476792344620) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777753) (lf 1071979319209607224) (lf 1777753) (lf 1777753)) (node (lf 136905641238713) (lf 1044925280483246116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 113259295359110) (lf 131948911902736) (lf 113259295359110) (lf 113259295359110)) (node (lf 138001528610995) (lf 1116992771199860790) (lf 138001528610995) (lf 138001528610995)) (node (lf 1892547) (lf 8781397851398063046664) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 855780690384879664) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 954865381221548056) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 116007603634184) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 1062939679260966924) (lf 7449960523) (lf 7449960523)) (lf 3359055)) (node (node (lf 33538124898317) (lf 1135023662652096542) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523156041) (lf 1004407180440879124) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210993) (lf 8560054940210190172174) (lf 7584210993) (lf 7584210993)) (lf 138549404860432))) (node (node (node (lf 13356032135) (lf 1080980471888609364) (lf 13356032135) (lf 13356032135)) (node (lf 16443187365) (lf 954857685445673004) (lf 16443187365) (lf 16443187365)) (node (lf 761883) (lf 1044957723055947856) (lf 761883) (lf 761883)) (node (lf 16846250171) (lf 8707655927592038826022) (lf 16846250171) (lf 16846250171))) (node (node (lf 1204243) (lf 112156629106704) (lf 1204243) (lf 1204243)) (node (lf 34638576148511) (lf 9298113878533520130106) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315693605) (lf 801715504489578504) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 8707718987882426777656) (lf 3473695) (lf 3473695))) (node (node (lf 88859811120685952352403462) (lf 1080980466318344216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 1044957718224109576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016382146554406048989228) (lf 1044928579017981964) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539297)) (node (node (lf 130304007577765) (lf 109955994992680) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 1004396186532397094) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 8781713106670514438158) (lf 132507057660081) (lf 132507057660081)) (lf 109964249595934)))) (node (node (node (node (lf 1106053) (lf 107213927219244) (lf 1106053) (lf 1106053)) (node (lf 34637770743823) (lf 954875276826345512) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762974726248130400632852) (lf 950367284923760682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 8707610890496253411364) (lf 16980549875) (lf 16980549875))) (node (node (lf 1006739467) (lf 138546786795536) (lf 1006739467) (lf 1006739467)) (node (lf 100617327796375) (lf 112156629106734) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 639585917903945736) (lf 6510321749) (lf 6510321749)) (node (lf 1024113) (lf 792726996932493354) (lf 1024113) (lf 1024113))) (node (node (lf 3691241495) (lf 113254932398104) (lf 3691241495) (lf 3691241495)) (node (lf 1663171) (lf 927853679867445324) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863)) (lf 3244337)) (node (node (lf 31338833158153) (lf 1080958476085461022) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 122608297689100) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 1071957873766367244) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309941))) (node (node (node (lf 1409359877) (lf 918841538850160698) (lf 1409359877) (lf 1409359877)) (node (lf 62125695639569) (lf 819749693805674540) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777863) (lf 1044957720908464176) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 8707655926492527198244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1171471) (lf 136347495235600) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9297996782744185028662) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 7674584199774221926408) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 1071950177185005610) (lf 3326211) (lf 3326211))) (node (node (lf 14765211796) (lf 1080958476085461016) (lf 14765211796) (lf 14765211796)) (node (lf 8412670172895966150788) (lf 9298239990318203011150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388489) (lf 81367887151116) (lf 132506789388489) (lf 132506789388489)) (lf 3277117)) (node (node (lf 1053944578930204834) (lf 918844280247222302) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12322920481182758518798) (lf 1004403881503293454) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1080995317913796814) (lf 1099008059235991564) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107213926793232))) (node (node (node (lf 1006706695) (lf 112161125564492) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 900814489917128748) (lf 16308953267) (lf 16308953267)) (node (lf 5973385241) (lf 116012436029500) (lf 5973385241) (lf 5973385241)) (node (lf 1121531563521802424) (lf 8560145024297365651492) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 26939175854089) (lf 1080963973643681808) (lf 26939175854089) (lf 26939175854089)) (node (lf 855786745484361882) (lf 900822186498523194) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925283) (lf 765686707470549000) (lf 1925283) (lf 1925283)) (node (lf 3227925) (lf 1062946276330930224) (lf 3227925) (lf 3227925))) (node (node (lf 10773348923201055662114) (lf 1135009369000722456) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 128106595147973) (lf 950352988990685192) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 792724797103849484) (lf 16846266603) (lf 16846266603)) (lf 3391829)) (node (node (lf 26941055082509) (lf 1117024657037197342) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523123217) (lf 950356289404665892) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194609) (lf 828740400788733966) (lf 7584194609) (lf 7584194609)) (lf 107214866432024))) (node (node (node (lf 13745036271621) (lf 131954482479200) (lf 13745036271621) (lf 13745036271621)) (node (lf 134152768077988) (lf 1080958476085887020) (lf 134152768077988) (lf 134152768077988)) (node (lf 12765696388744587329562) (lf 1071986468652433516) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8389566525) (lf 7674674288259443916838) (lf 8389566525) (lf 8389566525))) (node (node (lf 12013723795) (lf 113256140750864) (lf 12013723795) (lf 12013723795)) (node (lf 4228341791) (lf 9150666026733141884986) (lf 4228341791) (lf 4228341791)) (node (lf 15906709733) (lf 8560117987306438590472) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 1044939574134423612) (lf 3195173) (lf 3195173))) (node (node (lf 126455045701766) (lf 136347495694360) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 122605076070412) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 801737494051029004) (lf 139104396091627) (lf 139104396091627)) (lf 3260777)) (node (node (lf 129754184655018) (lf 6442827816) (lf 129754184655018) (lf 129754184655018)) (node (lf 132505178579145) (lf 1004407181648838694) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919390896) (lf 6494019607249497178132) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 13087014942)))) (node (node (node (node (lf 1597573) (lf 112163272884270) (lf 1597573) (lf 1597573)) (node (lf 61027123585063) (lf 1135019264605519912) (lf 61027123585063) (lf 61027123585063)) (node (lf 9003002018649834406036) (lf 1062972119015325738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980582645) (lf 765702100633337892) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476787339) (lf 102258473943056) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 1117005965339246638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 8781289765007005958152) (lf 8389369941) (lf 8389369941)) (node (lf 925793) (lf 6789203553321033809962) (lf 925793) (lf 925793))) (node (node (lf 31337759285257) (lf 3087335448) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681079912863791333380) (lf 9150539935839179931724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 738668406630367244) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 57728186064937) (lf 102258474074142) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898132676) (lf 127558314950668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 114354578489356) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 107214866743354) (lf 2483134469) (lf 2483134469)) (node (lf 11216124826914795126800) (lf 1080958476085477420) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2023635) (lf 1004403883919212594) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 7674674287159932289060) (lf 2039929) (lf 2039929))) (node (node (lf 43432789811215) (lf 1080958476085461008) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064422427) (lf 918834385984782390) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 6272640657369000624136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 8707718980185845383210) (lf 3293449) (lf 3293449))) (node (node (lf 1288063580368977934) (lf 6442827800) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 15503794375) (lf 1135023662652194900) (lf 15503794375) (lf 15503794375)) (node (lf 1117024664621465828) (lf 765702099425329164) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567)) (node (node (lf 1417261) (lf 954875276826345502) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 1044957718626762766) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 8707601871202370748430) (lf 1974385) (lf 1974385)) (lf 113262784528400))) (node (node (node (lf 9597689991) (lf 113262784675918) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 7822338316140471222316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973286937) (lf 130856849883196) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 9003056033251550101540) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 102261024309264) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126002723126591642) (lf 7822338323837052616762) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8929278100447367282850) (lf 6789194527430081380360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 8781713125362212110384) (lf 3375385) (lf 3375385))) (node (node (lf 11611185285) (lf 954875276826345496) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 1004399483054063624) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1071947978161569804) (lf 16040943819) (lf 16040943819)) (lf 3391835)) (node (node (lf 59926672416781) (lf 837764092583575592) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843418185) (lf 116009483075620) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 936826793187835918) (lf 132507192107241) (lf 132507192107241)) (lf 13087014936))) (node (node (node (lf 40134926016521) (lf 1135039058432458864) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 9298239971626505338924) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 765686706262343688) (lf 2056413) (lf 2056413)) (node (lf 139105067245805) (lf 882796790993616934) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1243006692703223812) (lf 1080980466318344208) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228243487) (lf 8855355999663247949896) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 936823494652952584) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 936856480001851452) (lf 3326245) (lf 3326245))) (node (node (lf 31338833174565) (lf 1135043453861691416) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 116009617113100) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 882802288551657484) (lf 139104127639725) (lf 139104127639725)) (lf 3244397)) (node (node (lf 34637904994347) (lf 100062001020968) (lf 34637904994347) (lf 34637904994347)) (node (lf 131955422757064) (lf 1062972118746890278) (lf 131955422757064) (lf 131955422757064)) (node (lf 7852679219) (lf 8560054943508725055508) (lf 7852679219) (lf 7852679219)) (lf 138551552344094)))) (node (node (node (node (lf 1597575) (lf 131954482479150) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 116554675683368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 729111) (lf 1004400585250062384) (lf 729111) (lf 729111)) (node (lf 16980549845) (lf 8560054952304818077732) (lf 16980549845) (lf 16980549845))) (node (node (lf 909820593553129611) (lf 138546786844688) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 66524279136281) (lf 131948912312366) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353229) (lf 7674512142180183867400) (lf 16980353229) (lf 16980353229)) (node (lf 8121098337) (lf 7231952432688632627242) (lf 8121098337) (lf 8121098337))) (node (node (lf 2080595987) (lf 6442778648) (lf 2080595987) (lf 2080595987)) (node (lf 125907840344261) (lf 1135019264605683788) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 828740400519954444) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178809)) (node (node (lf 32438747504683) (lf 136347495284766) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970472097464516) (lf 134155384815628) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211023) (lf 134148203708428) (lf 7584211023) (lf 7584211023)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 927851487487967304) (lf 4630814725) (lf 4630814725)) (node (lf 16107577516) (lf 8855256905078282829868) (lf 16107577516) (lf 16107577516)) (node (lf 1826967) (lf 1004407182856798264) (lf 1826967) (lf 1826967)) (node (lf 8121032761) (lf 9002839860469435924516) (lf 8121032761) (lf 8121032761))) (node (node (lf 113259295359110) (lf 102258474074128) (lf 113259295359110) (lf 113259295359110)) (node (lf 94905178124558541550600218) (lf 927841585239539766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 7010510420318724866056) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 828759092486406192) (lf 3260685) (lf 3260685))) (node (node (lf 352291) (lf 1080963973643681816) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 1117024657037197408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621449416) (lf 855774093314916364) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293509)) (node (node (lf 59926672416811) (lf 113256140750878) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297806) (lf 1004393986301149204) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211049) (lf 6494019603950962294798) (lf 7584211049) (lf 7584211049)) (lf 13087014928))) (node (node (node (lf 10134610055) (lf 1135020366734786638) (lf 10134610055) (lf 10134610055)) (node (lf 12013838485) (lf 927836087681400876) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 1062972120357503038) (lf 16711885001) (lf 16711885001)) (node (lf 16980599027) (lf 792724797909237798) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035389073414974177288) (lf 109957605818384) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 173731159187514) (lf 9298086856935755857978) (lf 173731159187514) (lf 173731159187514)) (node (lf 7047258181) (lf 7674638242969750470664) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 1044936275599523896) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 113256140750872) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 1004407179635572744) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 93462515236876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225)) (node (node (lf 59927477723149) (lf 1116987273641295912) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843418129) (lf 1062965521542905892) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 1098956382189092878) (lf 132507192074417) (lf 132507192074417)) (lf 136352529055768))) (node (node (node (lf 79791760605869319544422404) (lf 1135043453861691459) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638307680295) (lf 100062001020974) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 74770817318920) (lf 1826971) (lf 1826971)) (node (lf 139105000128732) (lf 1071947978161750054) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14295408787) (lf 136347495694352) (lf 14295408787) (lf 14295408787)) (node (lf 1564857) (lf 8855392028460266979400) (lf 1564857) (lf 1564857)) (node (lf 16443547813) (lf 1098953083654209544) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1062963868517138492) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663433) (lf 109955994943518) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 116010288283660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057823917) (lf 1071953475719790604) (lf 132507057823917) (lf 132507057823917)) (lf 3211631)) (node (node (lf 26941189316623) (lf 102261024309288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 1004399485335765034) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 882786895388966932) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13087014952))))) (node (node (node (node (node (lf 155655) (lf 954857689941966892) (lf 155655) (lf 155655)) (node (lf 34637770743847) (lf 1080973869248479272) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135043605) (lf 122606955495466) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 747687702123823140) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13422895238) (lf 112155286503440) (lf 13422895238) (lf 13422895238)) (node (lf 135802102669491) (lf 1080966172666970158) (lf 135802102669491) (lf 135802102669491)) (node (lf 1663131) (lf 5460875831733246869512) (lf 1663131) (lf 1663131)) (node (lf 909375) (lf 9003074048749571244070) (lf 909375) (lf 909375))) (node (node (lf 3691192343) (lf 2684600344) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 9150666034429723279432) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719)) (node (lf 3457327) (lf 1071986461069115452) (lf 3457327) (lf 3457327))) (node (node (lf 31339370061861) (lf 819749693805658142) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 14160461836) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 882806686598234124) (lf 139104127590573) (lf 139104127590573)) (lf 3195253))) (node (node (node (lf 7158066364012550996100) (lf 100066497658934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189333009) (lf 1117024657037197352) (lf 26941189333009) (lf 26941189333009)) (node (lf 12618104419557378146326) (lf 950363986791481392) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 974903) (lf 7231916400593078714404) (lf 974903) (lf 974903))) (node (node (lf 81000834017446539126980612) (lf 113254932480016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622839) (lf 1135043453861691438) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 738665109706276872) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 936842186350624810) (lf 3252619) (lf 3252619))) (node (node (lf 12550627467) (lf 900814488306286616) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172896167502018) (lf 1117005965339394126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789404873) (lf 792714901499052044) (lf 132506789404873) (lf 132506789404873)) (lf 3178813)) (node (node (lf 102815948431499) (lf 1135007169977434142) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 1004396184921784334) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 1062963868517138444) (lf 132507192058063) (lf 132507192058063)) (lf 13086474256))) (node (node (node (lf 13221666949) (lf 927853686511222860) (lf 13221666949) (lf 13221666949)) (node (lf 11289920815357025861650) (lf 9150422824656682041388) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510288981) (lf 1099000916973879352) (lf 6510288981) (lf 6510288981)) (node (lf 136904835801273) (lf 1062939679261163556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9346855575561) (lf 136347495284752) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015911211163) (lf 1135007169977778230) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892515) (lf 6494019600652427411464) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 882802288551755824) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 102261024309272) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 122604673400840) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 1071946878649925644) (lf 7449960491) (lf 7449960491)) (lf 3440975)) (node (node (lf 59927477723179) (lf 131948912312350) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412365) (lf 1004393987374891044) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194665) (lf 6789194530728616263694) (lf 7584194665) (lf 7584194665)) (lf 138551552344080))) (node (node (node (lf 7305658333200028598407) (lf 1135023665269669972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443187349) (lf 8855392013067104190508) (lf 16443187349) (lf 16443187349)) (node (lf 680011) (lf 1062977070374420584) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 801731997163995174) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 1080976068271767568) (lf 3422724115) (lf 3422724115)) (node (lf 4228341815) (lf 1080966172667281466) (lf 4228341815) (lf 4228341815)) (node (lf 7852564549) (lf 7674647250169005228040) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8707746009480191049784) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298439) (lf 1117009263874179096) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262138234951729288) (lf 1062972116733624328) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824881924623630434348) (lf 1062942977795899404) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3162467)) (node (node (lf 96768634470564) (lf 112155286683688) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912858317001) (lf 1004399485067329574) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506789224625) (lf 9003074035555431710734) (lf 132506789224625) (lf 132506789224625)) (lf 112163272884254)))) (node (node (node (node (lf 1138821) (lf 1116987276527599660) (lf 1138821) (lf 1138821)) (node (lf 61027123585067) (lf 112156629106728) (lf 61027123585067) (lf 61027123585067)) (node (lf 134704470204565) (lf 1044951123436044330) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 8781397866791225835556) (lf 16443662549) (lf 16443662549))) (node (node (lf 2885787659) (lf 2684600336) (lf 2885787659) (lf 2885787659)) (node (lf 7010591510958326464662) (lf 1135019264605519918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 7010402333927667777544) (lf 6510321741) (lf 6510321741)) (node (lf 1024097) (lf 7231916403891613597738) (lf 1024097) (lf 1024097))) (node (node (lf 12282159251) (lf 6442696728) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 9298086866831360507980) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831)) (lf 3309873)) (node (node (lf 57728185999397) (lf 1116987273641295902) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 116011630624780) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 1098979471933243404) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 927848738104918074) (lf 2483101701) (lf 2483101701)) (node (lf 11215841098488869093392) (lf 837764092583591980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023641) (lf 1062972119417978928) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 9002803831672416895012) (lf 16577880247) (lf 16577880247))) (node (node (lf 17043571204107) (lf 138546786926608) (lf 17043571204107) (lf 17043571204107)) (node (lf 34638710399027) (lf 900819987475267638) (lf 34638710399027) (lf 34638710399027)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 1098971775351881770) (lf 3350935) (lf 3350935))) (node (node (lf 1288046537603203086) (lf 1116987273641295896) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1630279) (lf 9298276019115222040654) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 855765297221763084) (lf 136904835899593) (lf 136904835899593)) (lf 3309885)) (node (node (lf 1053936882281627786) (lf 109957605818398) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322920480632667160590) (lf 122605076447246) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131957436268750) (lf 6272631653468280750094) (lf 131957436268750) (lf 131957436268750)) (lf 13086605328))) (node (node (node (lf 2617319431) (lf 112163273048140) (lf 2617319431) (lf 2617319431)) (node (lf 12550824083) (lf 8855337969871575646252) (lf 12550824083) (lf 12550824083)) (node (lf 6510288969) (lf 127558314950716) (lf 6510288969) (lf 6510288969)) (node (lf 9187586568371679461560) (lf 8707718976887310499876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 44531361898505) (lf 1116992771199516688) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004372998078634) (lf 8855337977568157040698) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 7010528434717234380808) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 1071953475719888944) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 109957605818392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 1004396184519131144) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 828753594659684364) (lf 15906726091) (lf 15906726091)) (lf 3424599)) (node (node (lf 59926672416805) (lf 1135039055815114782) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412305) (lf 1004399484933111844) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161873) (lf 7674674275065304383502) (lf 7584161873) (lf 7584161873)) (lf 113262784528408))) (node (node (node (lf 40133315338245) (lf 136352529055840) (lf 40133315338245) (lf 40133315338245)) (node (lf 134152768077972) (lf 1116987273641721900) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827037) (lf 1099008066416705644) (lf 1827037) (lf 1827037)) (node (lf 8389500989) (lf 8560118003799113007142) (lf 8389500989) (lf 8389500989))) (node (node (lf 7748434236364146507923) (lf 1117005965339246608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307647519) (lf 9298239979323086733370) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443580645) (lf 8707691939896383438856) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 1062953972912341052) (lf 3227941) (lf 3227941))) (node (node (lf 1035927981061849222) (lf 138546787385368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 122605478772748) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 828759092217905164) (lf 132507057873101) (lf 132507057873101)) (lf 3309929)) (node (node (lf 129753983303844) (lf 131948911902760) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912791199944) (lf 1004410480183771174) (lf 114912791199944) (lf 114912791199944)) (node (lf 1085498367650955440) (lf 6567806583544469602324) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 131954482479134)))) (node (node (node (node (lf 1138823) (lf 116561319460910) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 113256140750888) (lf 61026049777679) (lf 61026049777679)) (node (lf 9002984002601856041108) (lf 1071972721200316458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114405) (lf 7010528450110397169700) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624270987) (lf 109955994861584) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 1135020364117164078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 9002650693891923230728) (lf 14832804045) (lf 14832804045)) (node (lf 8389599345) (lf 7010564482205951082538) (lf 8389599345) (lf 8389599345))) (node (node (lf 10330573011789929414664) (lf 102258474024984) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115941660810297348) (lf 9298113888429124780108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 747675606019325964) (lf 15503777959) (lf 15503777959)) (lf 3408183)) (node (node (lf 57727649128457) (lf 113254932529182) (lf 57727649128457) (lf 57727649128457)) (node (lf 990906280989769924) (lf 129756532932620) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298240007367613317292) (lf 127550328635404) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 1116994973108994106) (lf 4630618117) (lf 4630618117)) (node (lf 11216124826914795094032) (lf 1116987273641312300) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728663) (lf 1004407182454145074) (lf 1728663) (lf 1728663)) (node (lf 8121131113) (lf 8560118002699601379364) (lf 8121131113) (lf 8121131113))) (node (node (lf 43433863553039) (lf 1116987273641295888) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624059232299) (lf 8855355989767643299894) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 9003074050948594499626) (lf 3178765) (lf 3178765))) (node (node (lf 10551816850382935736334) (lf 131948911902744) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13490512007) (lf 9150666041026793046100) (lf 13490512007) (lf 13490512007)) (node (lf 1080992019110461640) (lf 792723697592205324) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195205)) (node (node (lf 26941055131685) (lf 112156629106718) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532684431) (lf 1062972117136277518) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 6272640660667535507470) (lf 62129856946281) (lf 62129856946281)) (lf 116559171977232))) (node (node (node (lf 10134560903) (lf 1080977171206242382) (lf 10134560903) (lf 10134560903)) (node (lf 12416606373) (lf 918828888426643500) (lf 12416606373) (lf 12416606373)) (node (lf 8120901657) (lf 134155384815676) (lf 8120901657) (lf 8120901657)) (node (lf 1024123) (lf 765703200144965670) (lf 1024123) (lf 1024123))) (node (node (lf 44533509398541) (lf 1116994970222805008) (lf 44533509398541) (lf 44533509398541)) (node (lf 68723570860077) (lf 918836585008037946) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 792708305234821128) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 855785088431390776) (lf 3408153) (lf 3408153))) (node (node (lf 15369347237) (lf 112156629106712) (lf 15369347237) (lf 15369347237)) (node (lf 128107668906181) (lf 1004400582565707784) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 792726996127137804) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 33538124849165) (lf 918828887084204072) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388905489) (lf 122606552842276) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 1044913185855340558) (lf 132507192107217) (lf 132507192107217)) (lf 131948911812632))) (node (node (node (lf 40134926082057) (lf 1135039060579942512) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638441930803) (lf 9298276000423524368428) (lf 34638441930803) (lf 34638441930803)) (node (lf 1810587) (lf 792708304429219848) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 936839987327369254) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1243039678052057092) (lf 1117009263874179088) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12819325111) (lf 9298077857433082495048) (lf 12819325111) (lf 12819325111)) (node (lf 15906676933) (lf 1044909887320457224) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 1044942872669356092) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 3087335454) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 122606686879756) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 936845484885409804) (lf 130307900154029) (lf 130307900154029)) (lf 3260781)) (node (node (lf 26941189349391) (lf 1135007169977434152) (lf 26941189349391) (lf 26941189349391)) (node (lf 696403) (lf 1071979318001647654) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 792714902304587796) (lf 16846332147) (lf 16846332147)) (lf 94568939094056)))) (node (node (node (node (lf 1204363) (lf 136352529055790) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 1080980466318344232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 680007) (lf 950360688256548912) (lf 680007) (lf 680007)) (node (lf 9298276040563618513108) (lf 8707628904894762926116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 24740152582155) (lf 3087335440) (lf 24740152582155) (lf 24740152582155)) (node (lf 66524279021593) (lf 136347495694382) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810637) (lf 6125057697579801018376) (lf 1810637) (lf 1810637)) (node (lf 1729450434685173856) (lf 8560118005998136262698) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 3959676955) (lf 136347495235608) (lf 3959676955) (lf 3959676955)) (node (lf 112713432342661) (lf 9150666036628746534988) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487820840) (lf 78069352218636) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227961)) (node (node (lf 90067113590792198824411146) (lf 138546786975774) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472298815684) (lf 950349690858405902) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584210991) (lf 882809985133166604) (lf 7584210991) (lf 7584210991)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 109964249792584) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 9150404810258172526636) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 1004417078461595704) (lf 2023623) (lf 2023623)) (node (lf 136905775554793) (lf 855774093315112996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 113259295359110) (lf 109955994992656) (lf 113259295359110) (lf 113259295359110)) (node (lf 94905178124557991190806554) (lf 9298086854736732602422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 7674593206973476683784) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 7674674293757002055728) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 1135007169977434136) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 1135039055815114848) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 882795691481792524) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 33538124898341) (lf 1117005965339246622) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125265038) (lf 950352989795991572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 6789167509130851991566) (lf 62129856913489) (lf 62129856913489)) (lf 131954482479120))) (node (node (node (lf 11208351879) (lf 1135020368882270286) (lf 11208351879) (lf 11208351879)) (node (lf 16443138213) (lf 8855364991469339918380) (lf 16443138213) (lf 16443138213)) (node (lf 136354006204616) (lf 1071979319612260414) (lf 136354006204616) (lf 136354006204616)) (node (lf 16980599019) (lf 7010555472807673069606) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035389090457605750796) (lf 1080973869248479248) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1423205656064114732) (lf 954865382027067450) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7047258149) (lf 8560081958509419560968) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 1062950674377441336) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120685952419553314) (lf 1080977167783411736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107668906121) (lf 936823494854443016) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 855777391849848844) (lf 1941613) (lf 1941613)) (lf 3440993)) (node (node (lf 97318390292645) (lf 1135001672419213352) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 1062972118612672548) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 8781505941087655018510) (lf 132507191877809) (lf 132507191877809)) (lf 138549404860440))) (node (node (node (lf 9195012228) (lf 1135043458626453624) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407855638) (lf 1080963973643681838) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 855758700151930888) (lf 1728715) (lf 1728715)) (node (lf 139105000063196) (lf 1098969576328626214) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1220741) (lf 138546787385360) (lf 1220741) (lf 1220741)) (node (lf 1564849) (lf 9298113886230101524552) (lf 1564849) (lf 1564849)) (node (lf 15369543845) (lf 7674701293364533772296) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 1071971067906097212) (lf 3162411) (lf 3162411))) (node (node (lf 57727649128487) (lf 113254932480030) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 122607358050316) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1098975073886666764) (lf 139104396091597) (lf 139104396091597)) (lf 3285391)) (node (node (lf 61026184060967) (lf 1116994970222805032) (lf 61026184060967) (lf 61026184060967)) (node (lf 1990867) (lf 950357389318963242) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1062930883168141332) (lf 2007157) (lf 2007157)) (lf 131954482479144))))) (node (node (node (node (node (lf 155659) (lf 954870334929666092) (lf 155659) (lf 155659)) (node (lf 25841409253391) (lf 1117002666804314152) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 950363986388828202) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028083) (lf 7674593222366639472676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13422895236) (lf 6442647568) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 1135009369000722478) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056347) (lf 6051171642093026263048) (lf 2056347) (lf 2056347)) (node (lf 1720442135784570942) (lf 6567833617236861780010) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 2080563219) (lf 94560953024536) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 9298239987019668127816) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463)) (node (lf 3178801) (lf 9003074061943710777406) (lf 3178801) (lf 3178801))) (node (node (lf 26940786647049) (lf 837764092583575582) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 14965768204) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1044936275599491084) (lf 130307497500845) (lf 130307497500845)) (lf 3228021))) (node (node (node (lf 1089541) (lf 107214598307894) (lf 1089541) (lf 1089541)) (node (lf 62125695688721) (lf 1135039055815114792) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777875) (lf 1004407182319927344) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 7674638258362913259556) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797121270128132100) (lf 6442778640) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16711622839) (lf 837769592691966006) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 7010501413119470108680) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1044928579018129450) (lf 3285391) (lf 3285391))) (node (node (lf 1269909) (lf 954857684640038936) (lf 1269909) (lf 1269909)) (node (lf 8412634141899923931268) (lf 1135020364117311566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 801722100888010764) (lf 136904835915977) (lf 136904835915977)) (lf 3195197)) (node (node (lf 129205167038635) (lf 102261024309278) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322785372643846045710) (lf 792711605313208334) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1080995317913796814) (lf 1062977062656868364) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 13086556176))) (node (node (node (lf 13221798021) (lf 954875282128011340) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 9297996777246626889772) (lf 12550856883) (lf 12550856883)) (node (lf 5973385289) (lf 122608297689148) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521933528) (lf 1071946878650122276) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 26939175854093) (lf 138546786975760) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001528610987) (lf 9298239977124063477814) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990891) (lf 6567806576947399835656) (lf 1990891) (lf 1990891)) (node (lf 3391763) (lf 936845484885508144) (lf 3391763) (lf 3391763))) (node (node (lf 1351717) (lf 1080966172666970136) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 1004380791356112904) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7181262891) (lf 1098968476816801804) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 59926403964941) (lf 136347495694366) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 950352990869733412) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722695729) (lf 792711603769704462) (lf 62129722695729) (lf 62129722695729)) (lf 13086474264))) (node (node (node (lf 1122313) (lf 1135023667417153620) (lf 1122313) (lf 1122313)) (node (lf 16443023509) (lf 9150539918246993887276) (lf 16443023509) (lf 16443023509)) (node (lf 614427) (lf 1071984269629177960) (lf 614427) (lf 614427)) (node (lf 8389615677) (lf 828753594928267302) (lf 8389615677) (lf 8389615677))) (node (node (lf 82814444134824463330082835) (lf 1117004865827602448) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576082975) (lf 1116994970223116346) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852564517) (lf 828737102253850632) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 9003074058645175894072) (lf 3522847) (lf 3522847))) (node (node (lf 100066766635142) (lf 1135023662652096536) (lf 100066766635142) (lf 100066766635142)) (node (lf 8560262142083443769480) (lf 1071979315988381704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016824868412175078228012) (lf 1071950177184858124) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211625)) (node (node (lf 1062946280693907620) (lf 113254932529192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595533) (lf 1004403883113906214) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587536) (lf 6493992585651732906004) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 113262784528414)))) (node (node (node (node (lf 1204357) (lf 1116999921515298860) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 1080976068271767592) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002018649834406084) (lf 1044957720505810986) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028069) (lf 6494019616045590200356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885804043) (lf 3087253520) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925158) (lf 113256140750894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 7231763262812585050120) (lf 8389402717) (lf 8389402717)) (node (lf 991345) (lf 8707655929791062081578) (lf 991345) (lf 991345))) (node (node (lf 12282159239) (lf 136347495153688) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 954875277631717452) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 8781695088973470040072) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 57727112224777) (lf 1135001672419213342) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960662733) (lf 122608700391436) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855504637150434525356) (lf 104457765879820) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 954870335869190202) (lf 4630585349) (lf 4630585349)) (node (lf 11216124826914795126824) (lf 927836086473179180) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1777815) (lf 1071979318672736304) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 828752495416639524) (lf 16577781943) (lf 16577781943))) (node (node (lf 17043571204103) (lf 94561087356944) (lf 17043571204103) (lf 17043571204103)) (node (lf 34638710399019) (lf 9298059833138968330294) (lf 34638710399019) (lf 34638710399019)) (node (lf 942183) (lf 8707601867903835865096) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 7231979454286396899370) (lf 3178761) (lf 3178761))) (node (node (lf 1288063580369010710) (lf 1135001672419213336) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 5302198343) (lf 1080980466318442580) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803273) (lf 1044916484389896204) (lf 136905372803273) (lf 136905372803273)) (lf 3326269)) (node (node (lf 8633913990596238000266) (lf 1080973869248479262) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300559) (lf 1004407180038225934) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957436235982) (lf 738668408241160206) (lf 131957436235982) (lf 131957436235982)) (lf 107214866432016))) (node (node (node (lf 2617368583) (lf 1117004870861127756) (lf 2617368583) (lf 2617368583)) (node (lf 16308986035) (lf 9150485875051465343020) (lf 16308986035) (lf 16308986035)) (node (lf 8120967257) (lf 129756532932668) (lf 8120967257) (lf 8120967257)) (node (lf 1121531562716496056) (lf 8707908128071660404772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 44533509398543) (lf 1135007169977434128) (lf 44533509398543) (lf 44533509398543)) (node (lf 1126004372998078618) (lf 9150485882748046737466) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 7674611221371986198536) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 1098975073886765104) (lf 3293461) (lf 3293461))) (node (node (lf 10773348921001831055364) (lf 1080973869248479256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595147913) (lf 792708306778325000) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 91263491948556) (lf 15906726059) (lf 15906726059)) (lf 3539287)) (node (node (lf 33538393350157) (lf 1135043453861691422) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434513) (lf 1004400584444756004) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584161841) (lf 855761998687207438) (lf 7584161841) (lf 7584161841)) (lf 10939531288))) (node (node (node (lf 22541666230281) (lf 138551552344160) (lf 22541666230281) (lf 22541666230281)) (node (lf 134152365310100) (lf 1135001672419639340) (lf 134152365310100) (lf 134152365310100)) (node (lf 1810643) (lf 666607512983797768) (lf 1810643) (lf 1810643)) (node (lf 8389369917) (lf 8707691956389057855526) (lf 8389369917) (lf 8389369917))) (node (node (lf 1220629) (lf 1135020364117164048) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 9298276008120105762874) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 855758700152324104) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 1071961172301299772) (lf 3260709) (lf 3260709))) (node (node (lf 1035927981061849222) (lf 1117024657037197336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 116009482878988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057873069) (lf 96761050169356) (lf 132507057873069) (lf 132507057873069)) (lf 3342697)) (node (node (lf 129754184655012) (lf 136347495284776) (lf 129754184655012) (lf 129754184655012)) (node (lf 131955422773452) (lf 1004417077253636134) (lf 131955422773452) (lf 131955422773452)) (node (lf 1085497268139327664) (lf 765693304540315668) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 136352529055774)))) (node (node (node (node (lf 1204359) (lf 10939531310) (lf 1204359) (lf 1204359)) (node (lf 61027123585039) (lf 1080977167783411752) (lf 61027123585039) (lf 61027123585039)) (node (lf 9003002017000365523092) (lf 1071979318270083114) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 7231889378995314442276) (lf 16712114389) (lf 16712114389))) (node (node (lf 11476885643) (lf 6442696720) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 116554675683374) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 6272559592575707807752) (lf 16980353237) (lf 16980353237)) (node (lf 8389599329) (lf 828755793951522858) (lf 8389599329) (lf 8389599329))) (node (node (lf 10330573028832560988168) (lf 112155286634520) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 97926681115943859833552900) (lf 1080976068271931468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 765690004797243404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 57728185999369) (lf 6442827806) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062963875027697860) (lf 129757338238988) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 129749620326412) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 1116999922454822970) (lf 2483200005) (lf 2483200005)) (node (lf 11216124826914660876304) (lf 1135001672419229740) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1827015) (lf 1044957721042681906) (lf 1827015) (lf 1827015)) (node (lf 8121131065) (lf 8707691955289546227748) (lf 8121131065) (lf 8121131065))) (node (node (lf 43433863667727) (lf 1135001672419213328) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576115755) (lf 9150503894947532996662) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925349) (lf 6789149491433807593480) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 801737494722134064) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 138546786975768) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 9298239993616737894484) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425608) (lf 828752495148040204) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227973)) (node (node (lf 33538393350187) (lf 1117004865827602462) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092566125297862) (lf 1071979316391034894) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211053) (lf 747675607495917582) (lf 7584211053) (lf 7584211053)) (lf 116561319460880))) (node (node (node (lf 11208302727) (lf 1080977173353726030) (lf 11208302727) (lf 11208302727)) (node (lf 12416606357) (lf 9150503889449974857772) (lf 12416606357) (lf 12416606357)) (node (lf 14564368585) (lf 1004417078864248894) (lf 14564368585) (lf 14564368585)) (node (lf 8389615675) (lf 7010528451209908797478) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398537) (lf 1135009369000722448) (lf 44533509398537) (lf 44533509398537)) (node (lf 173726931304492) (lf 8855364999165921312826) (lf 173726931304492) (lf 173726931304492)) (node (lf 7315726437) (lf 7010555456314998652936) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 882806686598266936) (lf 3424537) (lf 3424537))) (node (node (lf 1026915284114751620) (lf 1117004865827602456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1004403881100640264) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 801734195516096524) (lf 16846250155) (lf 16846250155)) (lf 3318163)) (node (node (lf 59927477723173) (lf 94564442800168) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192781) (lf 1004407181514620964) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107185) (lf 1062927584633257998) (lf 132507192107185) (lf 132507192107185)) (lf 131948912074776))) (node (node (node (lf 79790579942186610048679940) (lf 1135043453861691427) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339772796967) (lf 837769590141796398) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 801715503818178568) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 1044926379994873894) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1243039678253408260) (lf 1135023662652096528) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12819316918) (lf 9298086864632337252424) (lf 12819316918) (lf 12819316918)) (node (lf 15906676901) (lf 1062924286098374664) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 1062957271447273532) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241189) (lf 100059182333982) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 116009885581324) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 1044931877552914444) (lf 139104396091621) (lf 139104396091621)) (lf 3309933)) (node (node (lf 61026184060971) (lf 927843783054671912) (lf 61026184060971) (lf 61026184060971)) (node (lf 679955) (lf 1099000915765919782) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 8707691946493453205524) (lf 16443662515) (lf 16443662515)) (lf 107213926793256)))) (node (node (node (node (lf 1335435) (lf 138549404860462) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 131948912312360) (lf 1450033) (lf 1450033)) (node (lf 974919) (lf 1004403883784994864) (lf 974919) (lf 974919)) (node (lf 2023543) (lf 8781415881189735350308) (lf 2023543) (lf 2023543))) (node (node (lf 42334217707533) (lf 102258474024976) (lf 42334217707533) (lf 42334217707533)) (node (lf 1405189058262908968) (lf 138546787385390) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 2072797) (lf 6272631650169745866760) (lf 2072797) (lf 2072797)) (node (lf 3162371) (lf 8707691958588081111082) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 138546786926616) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 9298239989218691383372) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807456308923179341512744) (lf 1062927584632881164) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277113)) (node (node (lf 90068884532267570048622626) (lf 837769590141796382) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 1004392886386851854) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 936853181466918924) (lf 7449731119) (lf 7449731119)) (lf 3539327))) (node (node (node (lf 11074084997) (lf 1117002671837872200) (lf 11074084997) (lf 11074084997)) (node (lf 11289668611578869858322) (lf 9297978762848117375020) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023575) (lf 1044957721445335096) (lf 2023575) (lf 2023575)) (node (lf 136905775456441) (lf 882795691481989156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13825597578) (lf 112155286683664) (lf 13825597578) (lf 13825597578)) (node (lf 105015911276715) (lf 9298113876334496874550) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 8560118009296671146032) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 900822184887795736) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1135043453861691488) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 936838887815544844) (lf 7449976939) (lf 7449976939)) (lf 3424585)) (node (node (lf 24741897609229) (lf 1135020364117164062) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1004399483859370004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 765690006005432334) (lf 62129856913457) (lf 62129856913457)) (lf 136350381572112))) (node (node (node (lf 13355835527) (lf 116561319559252) (lf 13355835527) (lf 13355835527)) (node (lf 16443138197) (lf 9150512896649229615148) (lf 16443138197) (lf 16443138197)) (node (lf 761939) (lf 1099000917376532542) (lf 761939) (lf 761939)) (node (lf 16980598971) (lf 7674638259462424887334) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035389090457605750792) (lf 1117002666804314128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 173731159187500) (lf 8855392020763685584954) (lf 173731159187500) (lf 173731159187500)) (node (lf 7852630117) (lf 8707655911099364409352) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 1071957873766400056) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 1135020364117164056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 950373879711924232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824881924623630630988) (lf 882798990016725004) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490145)) (node (node (lf 130304007577771) (lf 100059182383144) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 1071979317867429924) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 7674728318260832927758) (lf 132507057856721) (lf 132507057856721)) (lf 138551552344088))) (node (node (node (lf 109960357789828) (lf 94560952975376) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 1135007169977434158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 882780298318807048) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 8707718977986822127654) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14295408773) (lf 1117024657037197328) (lf 14295408773) (lf 14295408773)) (node (lf 1515697) (lf 1080973869248675912) (lf 1515697) (lf 1515697)) (node (lf 1892455) (lf 8560145008904202862600) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 1062977062656868412) (lf 3195179) (lf 3195179))) (node (node (lf 31338833174537) (lf 6442778654) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921869) (lf 116010422517772) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091565) (lf 828760191729549324) (lf 139104396091565) (lf 139104396091565)) (lf 3342703)) (node (node (lf 34637904994319) (lf 1135009369000722472) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728659) (lf 950360687853895722) (lf 1728659) (lf 1728659)) (node (lf 13724936103172250681444) (lf 6272640672762163413028) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 138549404860456))))))
set_option maxRecDepth 524288 in
private def p25155 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0e385815d0df31a9437c46ff8a9615342444601873a180466d46cf845e1ad637a87910e0d18be269802502ca134c012862f021e0a52300cc81011a06e40ce44d98f261bfa1cec6b5027e13647908ccf0d9e33f430081570016059c1448ce5073a0ac4679439d8d6a13647908ccf0d9e33f409f860102ae002c0b585111a1615140b3828919ca320404682731eb60e7464d8f0d0e2233cc35281c30e02068a367c4d91eb61b3c7a94601873a326c27d8d0d0d6a136479e84f106c63d3479f8ce91a0e18e426a84b51e42333c7ad8d0500720c0c09f816902d6012402e8c91011e3d547ab8cfd0512339407285f3001218043c1869e9eab09cc1ce8c9b09f6343435a84d91e7a13c41b18f4d1e7e33a4683863909aa3d6c7a98cfd05123d52790c13f1eb2055c25a84b71e413d6e35a813f027604f46678ce51eb2055c25a84b702d2091c0d54f59801600340b584bf03591b3e35a813f05563d5c66781ab035212dc3674f57855e33ca7aacce50be63c34300870f0f071e443c14f53873a326c35a84d91e7a34147a98d0d080a139479f8ce919e6294c27b866b05b61ca435287870c0a18cc31c8d070a1a17842994f53873a326c35a8f3f19d204fc27d8157001a09746408ce519e603941568275047e1c3c350872505ae076c0e18d09199e3d1e2a781ac89b313646794f0d81ca08fa2cac2050b2a333a26cc6b505fa3c3466784d91a1a3d1c35a84d91a1a13ec7a7c13f0d9d3d1e09f81a91e4e097479ac123059d165610982110b293c3617e8cfd197a04e410282af1902275604681c305ae06747a387248f0b04fc0ab471f827e153c78646cf801a055a26cccbd073a326c35a8f3f027e17f43678cf309b2341c2788f3d02ae341401384051902294c2f08f3489b333cc33586b51e7e33a431c84d9073a326c0c085030f0a148419e8f4d0c0a1e2435387390f0e1a94394851d13aa33942fe871f1e9d3d46183804709fa0c9a7a7c6b51e9e17146844f4f8b6613dc2c785490b76342a38fc39d19360df438f8d05060600e418b471f8b661ad409f8307008e13f419484950b8a342438f84c70bf219ec2c64f4d880210146828a59860e011c27e83288f0b1ad479f8ce90c7213644ea8ce5073a326c09f87670d461c9c3b887850c0a17fc2008405096217c46828307008e13f4195837d19e61c7c684856703b632023b5c2bf0b5d1c7e679827319020b6c16f82ab0386094c667801d0a9e06ba367ccbd0d6a3cfc6748f3d1a0a139452c8d070c7233a40c08503047616cc28e876b0d4e1c7c14f46a98d521b3a52cc39d19361ad479e8d05080a00e479f84f11902296479a4a53990234145af8d09072e0e240ed8a530932105a7a3c7910df93cd667984e5060633a433586370c0a1e1c3c486a50d4e1ca439c82df062e076c0e1837d1a12333c2a7858e94b333cc6408d050bfa178468483970ce20e240ed8a5914a6126434049d582720e7464d86b51e7e33a407285f304ee090c38786a10f063cf468284e5080a18dc300439d8d6a04fc021839d1a1213dc0ab455d827a0014024824304e605b21cecc81073a333c02186b519e6076c79e855d0d6a04fc68283970712055c35a8f3f19d204fc25a84b709e2341c4ea8181197a3c860b5801503590e7604681c71e8e33ca1cbc39d08e20e5a3bbcf2102551ad679a8d0509fa078c6848cf3190207746678153011a15040d98f4719361ad4672825d1a1a137c6868671193600c4046854103662d7c7a68567014e1ddc35ec7570d793d36183837d064e0cac7a5c4571e93126420946b580620c1c046813b056203940d186fd0d421ad436480a701ea0df4200832a9e8f150409d825b04ce339468682b10ce2068c7a2c6fd0d421c9416c4f3599020774667808d03c634242a0813b19e606cc2708389006a3d1467282b103463cd437e4f45806a0c0c12d825d1936343420280a7062e3d0e35c8f418f1a1cda79ac6a11e693cfe09f8f3d1a0a3cfc00680270086326c12a826319ca3434679813d01ca17cc20280f50d921a84387824505560ac40d48cce9e7f3cf4682813f02ae098412a8263096e135427b8c9b19ca34346798d0901ca101409e85f30ce2180c3c186a10e1e091415582b10356333a79ec13f008e13f40ab4f3b8f1a1bb279cc05d02d53cde2ac8099035d3cd635a80a68b2b324468580930aaa06b22c8c591096e1652799c6c101831e6436e40bf817e00540604f3182a603f41384f2f8852109c0908d0381321222668c429084e024404a84889927024c2a781b0991b32346818c9304163342681c217041a3222646cccd191a083c6814f2d8a2215242d84f2b997a336c0f88cce8a7714ec25a85389e5305f40b88cac9e33128478c434b86aa0d2c22045ab8aaa16aa5c4cb8917161102793c55703590da6331866109a50d8e1b4842b06c53c96183840d09f20caa791c5530aa21222790c11f0242009278fc75b1e3b1e543a54f1b89420cc41b883e507713c6619883bc9e2f0dc41c94f15996a334c0c08cdc8b5f15540d845ad8b5e12fc2d64f13822e3c4636e87990da53c3e37287610f390b360d481ad0246155c2ac848885970b3424382ca9e1b055c00681ac9e1715cc2c284d29e13042c0974d3d9a1634242dc8cda995304ec10682af033d053609b814c98ff32a4019802d18fd32a669e80291951) (q (ReplayFast.packedGroup 6 0x12c60a284bf098e05bc00b82528807342c67e854519510ad63758f61045d07e60a28015003a05bc260825280a3336c0a28cbd00a207ec79581fd03f232446858cfd01261daa028ccdb00a21e443748cf304fb0e7465581c904fa096468642b3873a32ac0198c8084fb04dc273814a80a332f466d8297047a05141ce8cab026e1bd437e825704b2326c6798d0d039218f43528ccf09520ad415782b30cd60e746558137006e0524377877d0f12139c5ae870f034212b4258854702ba057c2ff860300a2188c201827d08d61c543ca87528e1f023464046a5873a32ac09b8cdb19e6072401b81490dda1e343b984e70d4a15542a7870f1ebd1a961ce8cab026e336c67981c9006e0524376878d0d7232043528c91012606c27afcd091a1634f4792c53f0ac11a9604580c7014118f61ce8cab026e336c0e48c9b006e0524376878d0e520a2a254c6fd0dea067c0ce84ad0006057a145c2ab05ad0916376878d0e520b5a0b6c08d073a32ac01981370dd205b40d084a702a105b6374839d195600cc67e81370e021a94388816d197a05440a484a909ce05cc6868ce919e60abc12c8ce504f609020b6c6e9073a32ac0198cfd1ebe341c1228ce50a1a05041ce8cab026e2d7c5b0815109aa138c27384e91a12343468285f7060e134c2b785330a6a18f41a5828b00c205b2122cf5f1a0e14340a086e9073a32ac0198137056e054425484d509c6139c2748241048a34246868d0504e609d4072816d19d2326c00586431e4a16042994f5f8dd20e7465580331e9304dc26e81508ca3011479246498c9210b432847698e161e343b44f3f8a0e15242e985a894a7172c684478b893619ea3c1cd090ce2159a350c6fd0d421c9416b470f8ce2342234fc69f00111c1e063822c8d471bd43c887070459180627b858c895716fc28e43918f1a1dca1c6c391071a12221cec39d19b612ac2e3cc81039e33ca255ccf30d46343425585c7004e011c6828043193619ac30046a78f221c3a300c40509ca33a4353873901ca1802353c5f30c03095467245c7895633a467986a31a1a0e7466d86a71936180468484df0ce219e42e5825519ca17cc0728783190200c416f87390e5e1ab42e3478389e205542f78a728ef3120c1cc47398c0603d4354878a8b8f18043538c9b0d46343420084051a0a0c1c195837d0b8d18063538c9b095633a467986a31a1a04fc27b815703c20954667877919ca04ec15885f301ca091430087110f1a1c0235bcf3f0e1d1a9e255826119d119e633c84730d0112ae3518d0d19021ce435384a7095613946828f3d03c2333c3bc808d03421bf4350872519e6343433582de8d4f33cc3518d0d0cd61ce427b8c8119e61a8c686878314a61adc0f0825b199e1de464d813b011a00c416f87250e521cac35086a50d4e1bf43c386bb0342029c258837d0c0610042028d051e8b0c1c1954a5399e61a8c68680470086341464d840505be1ca435287870c6e18123c1c2970d4633943c186b7008609b23c1c13d0e7233cc0f08ccf0ef23d1239cc739008e0c1c67986a31a1a34243388a5302aa137c7af837d06563d4420084571e92096c67285f30f06180a7a4cb5f1e913d7e1ce8cdb19e61a8c6868d090ce2294c0aa84df05be1ca439586a50d4e1e1c3ba85670ad212c47af45c78d4634346798d090ce2137c1ce8cdb0ace15a429e85b30b8e34f46838f418a0e16a239cc39d19b633cc3518d0d1a1219c4529815509be32046828303006a0e247a08c9b04b633942f9873906260cf47b286a70eea15a42d985c71a7a341c7b3c5070a693d966828c811a121a8c68684df19e619c47a08c9b04b633942f987890c6e17fa39cc6a31a1a33cc684867109be0e7466d87370e721a9435387730f1215a47afc5ff0b66171c69e86331a0e3d7628385329eab0c0c18b86030e723d4e3be87889e830e2401a83030ce2137c20282df062e3d043944a5399e61a8c6868f3d0d6e34140218c9b080a294a7a2c2b11e8a180279fc7910e491e0e3c386cb8d4a1ca416f46b7873a336c09f815709e213dc6838d090b8e064c2f789d88d4733cc7a9839d1eaa078479f8c811eba1adc1ce8cdb04ce098c12e8c9b19d23394018813d01ca0b5c39287270e521a8435186a50e1e1c243658f0d045e0a6407946b785563d741ce8f531eaa078479f8cdb027e1adc04985af0362342c25f8f39197a04e4282826304ba33a467281791ebe1e0a35bcc81073a336c64880c70116099c64d8031014208cc35b8f618f261c227aecf53073a336c09f8f5d05563d9465e8f6102d6005402e85af1922080c6854f65873a336c09f81fd03f63d8e6858c91012616ba7b0c39d19b604fc25f85110362342c049820319213d7e1398277197a059c0b48015097e06c27aecf531eaa32041ce81e11e7e04fc133826304ba326c6748ce5006204f407282d70e4a1c9c39486a10d461a9438787670d963c3412280f304e609dc25484af05320a6c65e851d1eb705a47abc50d1a0d3d567a984fb027e055c133826304ba003464d8ce919ca04f47aa82d70e4a1a847ac870f197a09dc7864f55827e0aac0d44f53999e04ec3bc825d19ca33cc64082b113a91de6667839d19b63cac0fa877900ba32423bccccf073a336c09f8f2b03ee05ac2888d0a8d5b1ab43bc47838f0608ba7a6c7910de93cfe68485cb19b5) (ReplayFast.packedGroup 6 0x12a464041f9848a12b413e86e90f221bf40a2839d195604dc2008cfd051212c40fc84c10362324466780eb1a1614440b444c180ba059a256c0030b8e336a254c00719d20e74655800319b606142544401800e33a40018cdb073a32ac0c28401199e06d40f9827d0dd61e4c384822f095a170c68544ad800e33a41ce8cab0006336c0c28401199e07cc0da827d0dd61e4c384822f14a614440018cdb0802333c0f9800719d20e7465581b5030a09f437587930e1208bc2d985490b5110060038ce90006336c1ce8cab030a100415a8c91190212a60e580c704fa100c11642b5848a001c674839d1956000c66d8185028a024c64981a90b5e06cc69e82b504f9100e7b086ea880309140018cdb028a08040ff8f62848b0e74655800319b60aac67981c9048a09f60038ce9073a32ac0018cdb030a09f216ec63b0a39000e17e8002856714442d44285812e12220cfc4f30cf5000e001819f1901000e001824700060aac1428cf3048a09f2145c45b08810a160038ce9028a0e746558173031a3d6c65e400f8a9e06aa001ccfd0006001c6748145073a32ac1458173031a0a1465e8d07199e0a0c648820b19e6003c1578a2c851733f4001828b199e33cc00782af13a50a2e67e8003028a0e74655828b0356153c64081d91a110a2e001814513a206a40d58595002a12fc0b58cbc850b000c0038ce9028a0e746558173035632f425f8284801f0e740078caa850b06a400a816a82db0514144850d02d103d62a481ec81d71514107808f0341000e0018cbd01ea01740758ccf036633cc0b6827d0dd21e4437e814502d6059c288828908050a0e2868f3882db001c6748145073a32ac0c68f5702d503d60018cbd01d6333c648816d0416083c07a8cfc82db03ac667808f000632f40d9839d195604dc679828302da09f437487910dfa06842a280f59a16144407a427d873a32ac09b827c82db06cc1ce8cab026e05b2141c00719d20e746558cf3000632f40758ccf036604dc0c68d070a1a03d40b6ccfd055e067437e879102da3202001c0eb199e001c67482fd073a32ac0b981b3026e33f413c8cf300061e44374827d856605220d1c77d0e5505460478207034103d60a2828902d103ae6408cf30366077c684866d073a32ac09b84e3006633cc0a886cb0dd9022604981ac80a3127c33d4017892e19ea001c6f50dfa000a003c39d1956005c684800703ae33ca003c0171a120e7465582591a1a139c00382ab026e33cc33880f5073a068c6554017800e0144091801680a3001c155839d195604dc1648cf3199e095c12c81bd1936343401b84e7048a054200bc051028a0e746558b5f16c2005c1be838d1a0a3204274803b011203ac0cfc39d1956075467940eb873a32ac09b80a704fa1ae2044c089011a333c0ef8f46802f001c028801703be0be41684017800e01441ce8cab002e0afc6798cfd1902075401980eb0bae1a1468540eb99e6001c1558591033e1994075419f873a32ac09b819f1a0e13ac2c784bf0a66190c68684e702a1068e01b82571935067e1ce8f491955038e09b8150802f333c640839d195633cc0de80070556014409b8033011a005c2c885e10bae341c68584dd01c5005e1ce8cab006633cc0de8007055601445af8b610cca005c0cf858f0a9a127c244419f800e0aac1ce8cab026e135407ac15101d71bb43c6872905b9005e046839d195600cc67981bd026e175c2bb856b1a16005c071c5450516068a00bc39d19562d7c5b084e909ba3414683838d0bc2163a003c39d195633cc003800f83aa3202001c205055e067c0ce84ad0006058a003c4c1073a32ac09b82591a1a139c12b8c9b006e054437887570e761bbc3be86cd0dda1e3435c877319e601440a28b5f16c2320400b8cbd000e05dc68386030506094c007802301c603ac07a8401080a341414284ef06520d2c195c50909a50a1625b85f106fa0caa141c39d1956096468684e704ae326c01b8b5f16c20a9414182850a760cf41a58546800f095c64d8cf309820e74655813704b23434273803702a21bb43c687730dd21e4437a8051028a2d8400384a90c4613fc28185051a0e342c30185ab03620de400e80930772094c19882a50a71188e0a2839d195604dc0d8801d0126094c6488273009e0582254ccf3073a32ac09b8ccf0c4612a4157863c8c471a9466740079902095c64d8cf309820e74655813704b23434273803702a21bbc3be86cd0dda1e3439486b90ee61ba43c886fd0dea014429e85f106fa001c3118ccf03421a96102863d85f233f2311c54f1a1219c416f4007899212dc1ce8cab006e051409b8003000e023407a8ccf080210142aa8d051a160cac282800f02c209cc12945f18a7a0e7465584e7014e0234667854f0f0516d62da8f248983014412b8c9b19e6096468685f1073a32ac09b84e7006e0544377877d0f121bb43c68773098218d46834335866a00922f8c5f1073a32ac09b84e7006e0544377877d0f12188a260c5f1098212e41ce8cab09ce180c29986330c4719ac2ff4603873a32ac27385b30bb617846858d090ce23c922a3cd050606101418a405199b60e74655805102e232f4140814503123d6a145c70104fb1e34376815080a3336c0288cf304fa1bb43c68729073a32ac0e4828a80a301441408145002e13040b44017828a0a04129801702cd))) (q (ReplayFast.packedGroup 6 0x291408e82e31a1114b67c38f930d2624a453188b1093e26243478a6d0a5a336c51c452d8d1e29b408183f50b6618941788c9314823dc432c86e10dc6130435586c30f3a0cb434385970b82170c2cd8a5b0c2619ec33c84830cba0efc1db80ab07ca037c2c780670a5a13d41b24b5f85ea2d7a7cec98d1ee229125afc12316bd3e6e0998f99816228aa7cbc4f31f2b15242694f938d161a4c5374f91801a12743bb4f8f9e860c4a115c22b00de037c070808b014d3dde0598f7707510466096811902553e36037875f0ede040c4c24f8b8166036a7b8c11d1ee13e26005816e9f0f3e1c493845114c53e1e225844512513e16037876e9f0713e41924f818eb2128a7bfc331076d3df605981309e2f0f9c78b4f7b8d96128a128c2510bf513f627e8f449ef30f642514f0985c604747844f7788ce04b27bac33107dd3dce32f867c9ee30bac6844745820602cc08a86d70e89151e2a3840a9edf120c1cd4f6d8c2619227b5c7470dc532ae2fe8caa8ef315f43bc85f09ed313e433c4f6586e6134a7b1c62d049617ea7a5c4d3021b0ddc2d183b681db043407647458dc21d147a54f618c2219e27acc4570c350ece79183b306f53d5619883b89e8f276c794ccfd0cf53c361ba839493bb0dcc24449d58f3a1304099479982021872076c24901d91e561b883b68007000c1ce826a8a8f151c08a47938d3e1b223c8c65f059d1e3e123828c8f1b10f43274781871612223bfc4ef06491dc6198835e8edf0a647a3476589e613d4323843d06bd1d5e2728f548abb05042ae475582762752166c143059916d631289dc82a3135c2da400f8286003a09cc13902a11d4e0bd8f288ea304f4786431782863d62121c13d0485090609e8240847f04f411f415f8272057a0b1c13902c5057609c815c834304ec0d0419d82760672189c30306250c56181831482970c0c18b4137826e052a205c3f50815101e1fa8406829f04dc0a74149826e0522358c78d0d611c763c6871c8e6b1e4c39a47278f261c9a375c7930dd51d063c987708d871e0436146ab8f1e1aaa363c7950d8d039e3ca80e68e631e643a0436f8e620dba3a7c7310efd1d36398876e8e7b1cc439e46b38eae1aca259c79109651a7e3c8869e89671d94259446b8eaa11aa3a0c75108d51b1e3a9846a884b1d3c21246ab8e9a10921b7c74106dd039e36380e680131aac0044f5f8a06058609c8160895b0fe425640eb827603aa044c14301113ce60a08f389e4f050c79345af828616ba192c30706490ca618383288bf70ff42fd40ed87fe03b20b7c14102dd06a60a181a882d705040b54169828205a20b3c14102cd105e1fc841688230fe4208441587f210521bdc30b06f50c9e1838326877312841dc433b86120cea0d8c143036106ae0a181aa835f050c0d741ad828606b21ddc4a107750ede25083b6877b12841de43bf89420efa672c00319c9094e0a28252850705041414f3782863cda790c1dd1e413d6e020807c8ee7127c30987730c91104e22c84129eaf127c22d86130c96192433d86290a5a33f2209c49907f204042094ee59dce10147724f4b825a3d2623383a68827185c2094f47820a1d7e22881170ebe12c2795c37107313c9622d852f0c8d186e24c83f90202186a340c5770c321a0278ccc7b1a9e060c6ca4f158e461b7a69ec34f08811cde2b1839187221cda686c4f10a693426081812e9a0f184c3254d0599b628ea67ec65d0cb6134a39fc78f0e7d33a62bb856b09a51c463c6871099b718ac30982a50c9510261fa8408999f04fc135415784d6055c1364cc389d6134a65ec06f022d32ae1fa80ef0815055e021815699530bb4784473381c21b1639986c49937343c658817719851d0e3cc87429927197c640c6130cf52d7e32f86cc96bb01bc039892494a7050c7a349dd85de09fa254c3f9095110fe217843f0c95276e31485230c8d276673081971e2909fe0ad827e93af0fa478c47058f021c12147c37109110a36146843f051d16562ca89d693a711cc23a82ce8c37186c20947f7876202fa3fac3f91e951c8e3ca87228f370fd418784068e271e6438945958b2a1a444ed47978f361d1e3c08746802f186c00b478987fa12223c3c50d0a6916564eb8595055219243fa87f70d1a1a4c4ee89d9093e1dce29187730f07196c33d477d8c56192a3b9c52909a615ac32e86768ed711341ef84a28ec3014c04046e78e661b9a38bc78f0e2d1d7e3ae86d78f1e1b5a3a5c6290c4e134a39dc49f0e57197c33d46dd8f1a1e1a365c6cb0db91c561078ecc8e1f0fe424a84128dfb0fe4209440f87f2103a37ac7610ebd021e2a485d3000d0216042800b010d1bb6304861509a51b9612382ca8db7127c33e46cd848e0b3a365c7990eb11ae631586a588b614bc32745958b2a275a31ec7990f2d188e29785ee8c1f091c14846038cbe17c624d857d0cf9171e12382a5052116ae12c82ce8b2b184c34689dc8a8f1d2c3ca86d48a731d2c3ca86de89ab181c30784d289831d8437244b188a2128a256c45709321042254c49506321042200c5150a26110215ac5550b5109f626584bf00ae05aa122c7610db507e62758532800f13ac2c74003800e33a41ce8cab0006336c0c281f9095a091479581e513a1091613e8c9103f232f4122800319b6051404985af1a1607f415a427d83f232f40018cdb03f6) (q (ReplayFast.packedGroup 6 0x60c70043a98752118623084a294bb17bc1d885e888cb1b8c3a386e101660cbc3558465074d296e239847505a112a622b84a893130f7c4c44a578e9a1bca527c69312dd1db628f80790d661db2526c2231add292e347896894931a3c47c4a478afe19f2521c06706c12906263858e947b130438c45198a3204d24b2c32f12c928e6344869115d128d62bf81ee933f267c51c8a351d1607546aa4a39836a072c0e48d5a946b06f40df8d6e933f267c7118d350386383a4cfc99f1a66073c7094a31836a07340e48ea8945706f40e08eca933f06e40db8d3893233b3c6be81c31d21262e4c5899105e60ba44cf499193220bac53b498b85de0b941788992889f1a3c5724449889e11224c4c0710ebd259603887448893112422a896086b30d641a684408a13142c2848440925b122c205492b92ca1144598480789da201a494cabf05e2270a493c2f1139d24963488a9f05de2b12491c69111f913661678f27059512b626c8708863f0cc41f4836681ff0c7c07f84ac8a8f14bc15486a50c9210f430a83670a8e0d7a490c6190cf1241e17a824713a522d617882f314551ae615386b89167148c32448b18d960d2243fc49b0afa0e4a407c45b0a5e0d7a406c00d00fd1df6153877c901701bc06f480985ea0c02403c4eb0cf1201611380de8d0315540d646018a9e180228ccf6b075503c607886810a311ea630983010f3b1eac33c46819f0e1e743d48681125222c44c48a6d02062d7c4054681925a28d445a849f148e2d7c2458681100a03043ac834914961dac1e083cd0d2217c45278a5f101e20342418cfd066216941db48058d223e723d4c8090f3a18ac15387a9124e21fc495890709161a944c5892512461dac08e82eb0eb2030409880b112411ea63ce87a9100e201451d8a648f531ea4459498b8c560a9c24f81230cbe0bd433e82d1060215ac2f081ad1e5e193a459c48b04e622cc4c5892f14863dc406087590ed6293422d8d048f3b3e1c3ce8929116228e44048a3114d9202e520880b1ee128c64c4810314623e8c405c6e10dae295a404c80914d6202c51dc2a90ee51e763ce892b0f5224b6348892c8f3b1e7453287a9146b1a44533479d947622d45248a350f3a296c245849f0692292c1e085f10afa120c33c83930bfa0c34203874901821a4451e4a5b82061d643ae80c10dae28f452bc59514ab0a7465e4a35946a2926348898c946b197c24f8a470be21cec5258759018229241708a3494970d241ec869114ad28d6081813301621a4451a4a4982460b3c12f812a916b1a4445a4a478d2229c251dca3b0f52262a389c7130da528ee49787a90f3927461f383ba8f57178432447a98c260aa432486790a5e177c2be8595010a1ea45ae800307b20f7c52447a98f521eac3b9479d8206122c1fa88b31476290c312865905e23dc408e86df0dc2030426086c70d561d643ce836b065a0d2434383c1079a165c1db8a5c925f127c649454780823d12296c52d125d146628c8547125f29bc45bc68914d9151e28c852d8d1a1a4453a45198a3224a4346892e8a33296c52381031f0e22dc29683f50a3222c45378a4b09261954038854714823dc408e82eb0dbe1b8c3638f1d0d860dac4e883c107aa295424e8a7305fa28c42498595010a08945348cd494e7124c0428cef14d319ac2038a51861a0e524e8ca310162037c11285948a8f18ac1538fa90c1e03bc32585fd0a8d1466153848b13a2146452883df00e21dac3ac876301821b147d78f710602087c7d680de93a3040c2ca851900de29443b5875d0dae04540778fa88a5b296c523852d13a228e4525810300e228c47d98fa293a3122c52883df00e21dac7c687590ec60304362810313a229a418082e11f3529a610f8f9901bd27460818fa30d1a28da45bc0f113a20a9c31586a514d618ac15386a5116d298e1798fa093a3274452dc9890d1a263a4e8c9d1148f29a43468a6293a3040c22d8f8701e20fd429689d114d629bc51c852f0926195431282f1148e0aa452086a50c923dc408e843d0bfa1b7c37084c11e3a1b1c355879d080e1a1c18683a506be0fa452d4a4794de124c0818f8714e60f041f483eb14b62954059836d02661b8c3a383a90b3e28c24e8c10308b603c424588b70a5e27441e08a7305521a94324843d0bfa0d7c18684070e9203047b88a4694e714bc22d812305521a94324843d0bfa0d7c1b384f90082019c7a28547093a28fe077812a93a314bc245845b1f1a0d2435286490eb21d6c21e85fd01823c74203830d06ca019c4e88a3e948f1a345234a3f8d1a28fa4e8c1030ede3e8c4e848b78d1a29ca296c8b10a331a3445b43498916128a15cc48b0ed508ae06087590ed503c67c3852d1f261a4c4948a631162292c4c48fb51f3e28e408183e100e2199431982a716be29047b8811d05d6196436f86e10dc61c8c39f86d70d86045408b80ef01e2184c1368649047a146415c834904560b7a7dac0711f3e2624081849f192629047b88fb38dc21b5c08b82990b2908ae187822a9f63089c05880de9f5f040c1708d09026604747d6c0b114593eae1878ef294a31a345284fa985ea091c7d3c9d31f4b048c095422b8e521cb438e86bd04560a7a7d1c2ed1f4302c40994f8d852e3e342ca452d8a5a116c3498f9f8d1e29b2307c42f085a0bd43074a4585ce04c251ec98d147a) (ReplayFast.packedGroup 6 0x1d343848b8f01aa16fc5d88bb31fea0bec5db82dd17553fd625085d50b592e3e2508237045a16cc2d6859d176d16fe25080d101aa2d1c5d885df171d0b7626e85010b7e0b72201c403185d3f0623c847b1fea0b3c1238977188e0aac06181b308da0b5c3948f3b1f863f045eb4ff98d1a27c27fbc9eb0d2227ba7fac97909423fd405f889d1fb62eba7fac9791f9e2ebc7fa8fe911193fd625080b1016e22927f4c4a112f9341e4fb8ba5042e305a4fbc20d04162eda383c66b0c6e28a2317c2a91a0d100e5ef8bb71f86100c3834249887210ec1488249049618ba4efcfe913be08044fb49df93be309a7f4cbb718ba07fc6174fdf84c204aa7e0c25b02552e6e0b5801b09a52e460268fde93ef085c1098ba91f822f924efc20303fa2ebc7e08bea8db3015c06dc51102d5030e7f480db036612844ef821f13ee030c01681490de61d3436c81ef1732153c7ee8b9309ba16b42d885b30baa13fc5cd8b909fe701340b04b9b868a147a36cc21f03c9030e4ef821f01b6030c0f2413783ea07ec5f140c393ee277c7f481b317362e645a28fdd1726137409b86e91e9a1b640618fef97022dd2061c4a10a06057c024804f16d6024c06146d989423cb45ba81fb0db12e6e4ef821f01b607ba4bec0b1016a25f25c7c35b07e12db625085ac8ac31bcc356856093ef277c7f481b31fe62db40a486eb0e12170c4fb4b6d89ce2e6c26e8b9309d22e3c0168037168a3fbc5b649f7894227da7f9c4a1026e1bac38485c313ef08bc10189f693bf2df44ef82fd17153fc605f8bae93c32f8c0758ba08ac316dc336856093bf11ec23c82e112f20b3c123897793be0bcc177897693bf277c178897492f325e417989e092f325e417489e193c20bac4ba4fef881a3eba7f6c4a10bae16b27f4c0db16e13f7e282815e9fbb12842e985ac917712844c98a81016622ea7ecc57509a53f563488a229f971a4459e4fc78d2223125c0c4a1113d27e65e28bd9179a07ec7ed8230913f15547ea48018942155428385b08dfb0a8c14a40db81b6078437e889f027e128423c8437087210ec23684291fba0bac5c482fb0cfa1a343488693143220044f88a29144e167c7f285551731227e155897f094228544f5859f016e2e645b585af812616ba37ec4a10dfa28544bf89f913d51bf606d8fc703c21bf40d3889e93f302dc4fb489f88f211ec44f82cf027e27e24fec267025527e623c846d0d220bec33e868d0d2620045148fe5144d227e5cb8b8708f211b412e82bf048e2e6c33f8b8b0ce2260417889f48dfb1bf45a284a1113e032c4fbc0bf16d51bf6250889f1fb21b665b580931f95036e23d847916f21bf40338b8713f203bc12d82d317023fb41588979122a040c22881150db21b0c44f84a113ee3f641e680da93f311ec236812a8dfb3f7c5bc847b08f210e42148b8703d63fa47f786fd13f2096c1698b811fda0ac44ff8d070d2227f24fccb831fd22d1423c846d16da044c33d891e8dfb2e6c5c38b7902aa054c23d847908da10a412a826105a62e045b686fd056227e44ff84050b123d145c74fef9fd22e6c3358b869fd32e1c5a28b7908f611e4131825d04ce2e0c1698b8116da044c15889149fbf2de423d847903c62e1c7f78fe905a62e041588fde9fd32e1c5cb8b4508f211b412d825d04aa2db433f8b9b1fd22e0a7f7cb87172e11e42368fed04ba19fc5cd867114453fb65c38b7908f611e41698b81056227ea7f4c6711fd13fae05f8ba89fd3044c48f4fe78eb20d227f0c47b08f23f827f2c43908523f8e327864b0a461bb21a4c44506913f8612382d29fbf3f7c34689fe9fbf11e4236867c9fbb25fc23c846d0d1a19f44c04fdb894225d405989e69fb312844bc80b313ed3f5e50a868d14313f5628885b09fa7229c34688ac9fa309741484fcf894202fa7e6c74d0df53f2e02980ba9f932de47e3c1dd16f93f162888f389f8700cc0a44fc189423efa0f9c4a103e607fc60b8bb71f7f024c02e80c29f7b3ef461f8c1f03122f427decfbd185606345e64fbd830a064c5ec4e4b9c9606340c58cfe930f0ba417989869c97392c0cb8ca68107116c0414fbb806a0c4c7a180a29f73153c0ef80889f6f00cc0a646b586a63d42118c04f0a0607ec11886b502bd3ed622c84970c22103a7d9c5a5066e0eda190c49506e20f9c2bc832107253ebe1ab84ef00820ca27c5c3c71f153eb620c842109461b2c0974fa1893a04aa7cfcd6f1c4607647654f9d83de06aa193c04109de0d5c1934f9b8a9e13dc0f0858e9cd3056c1778e689f3308e42d44cad9f3238d4704817f19593e667cc8173031632fa7cccceb02ea39b265ac43d085a32d27b4c4f51ed132d61f7835e94cb29940c4817d032a3272532ca65031e05dc65a4a6594ca32827c9ce2d03aa35f27c6cd771c8636540e58ec89aef3e346bb81c91a813e360ea81cf1c513e1e7c38e41037e364a7c3c1c3037a34fa70ccea51ac2075470c40e984e203a41294a699f0e29a46ad81c11a7129a60e38a689f0f365c72281bf1d513c9e79381c303aa3872793cd65037a350a759c17702fa388a748c5d303f134166828e911d66070c6d04e91838a076c6ae4d059dda3a840e38d8e997b13dc3c24b5d8c763602070c0e114e71b143b148b1888a22c2536c8070a6529ae7208d9303963b1a534c1d91c25299e2aa81aa94cb)))) (q (q (ReplayFast.packedGroup 6 0x16b42b08031036604e45ba8ba50a8a2dac046c08d03421c0c0d182d9055e06725bac4a10a83230c2cd8693151d04e60d98bb717ea305c38081e318d6150409c870303460b6415782fd18b915862b08a79176e2fd41038c1694f329e410a8209174929e65d0820f17c515860d981dd03be1c0453c8bc517e62dd4271853f006615840714a79842a2eac50bc173173d1c065fa8c4302e62f7a0b1cfcf014a2ea460f8be5030230ac0b18215040e30bc4008bfa82c7307c0528be5030230ac01884a102c630bc2d685d905ba30a454a8a9f079a231a0b1cfcf17522f940278c1f014a1aec01881b308f611b4282816301d62fec0f0812b17ca307c23c8439087611b412d826718360a4c33f827714fd058e38087030df2068c0b182d904e609e415582f7184d1bf621c843b0df9265602e81668063265401880a508f611e44ef8a791f9e2e840bc817117562e7c1518255142e2ebc167898a942f0954151847b08f20bdc50b82d2952311e421c8f630bf6093c17b4a79894226540188fea93bf12847f58fcf13be2ecc286816902d60a8c02b8bab03222d1a4efc193032a2eac5a382a3026d26665ad819518b1265611c8031094216b438880bf175a2edc3368bb503be2e94106819d85fa2eba018c19d006208e438848c38942230c4cc80b315211c46346868b153500c60188711188e067425089df1812083c1038c5d17d63cb44ca49df988e077c4cac66d18b51c460ce84a10e22085c10582390b5a314c60b81df0cda31aa388c031132a1b34250871105e229e405988b8932b22ec17587118d1a265a350c4a1047222ec2d682eb132a26642cd8c53055e305a0cec0310366277c6188711184e308c5fd82af011e1a840ce47118062277c23d847905a21c444c58bc385460c02388c031014a311c3888beb02f205c461d8bd704c630d2388c03113be302462380a50366311462e80eb0e021c445e18c358cd6317a5e1cc550d762f5c13282590312061c5e18c35046603941588273047d315621c843b04c609741488bc0988b311c05284a1087210ec16b8f2d0a22316c0b4867118be098c7e84c31986207fc0fa8c089863309c1058bfa9783309c61d81790322064c1198bea93bf00c405580a5142e1aec16b89df05522efe346868915391b3623d84790d992ee65ea8c2302e22fa24fcc9f9032e062c5ec49f996c606345a449e1807a02023aac28904651c262868b9a8d773ef43848755183e05cc0c586ba8e133ef44f08bcc8063029401882fb0e12087c7de875513c32f440bc8191178a2e3c5a4475582e206140c38be7171e2d5a384c2fb00621d5438482fd17991d5617e8c1e8e1302940b9818b05fa1aee7de8be5171e2d4a28fc05702d512b65ea866d17b908ce0b481670a1a015c5b1413780ae059a018c47b08f2285c01882a304aa0b4c17b4031814a00c461c82fd18462ee40bc8be88063285c01886bb03c604dc3848bfb185e2df412e820f18360ac43aa41378cd6285c09b8c431706300462282030eaa09741588c32826f285c23d80ab08ee026c0a980a5036605e40c88193095a147c5fa8b7513c204dc2e180c70465147e02b851e895b2d145b38b4d018e080c2e180eb046712b4119451f827e11ec0b3816b09861434012851f04ce03b235dca17014a11ec23c843908761c1c12e82d305ee0a4c4fc8bbf05fa1aea50bc0a503c2077450b84030e0e098c5dc86bb13f22efe0c88193177e015c0b5850d0cda31925dfc66d16c92ee66118c390322064c5ac8c4d171f015c51ac50d02d51c1e3838c550cd2314250bca17184631440bc86691872098c62a4a178d7605e4383826313f319b462047078cda19ac63646bb8cda30b2018c0a5094211ec23c85ad047200c415182f705ae095413182d303c220045c084030a3e05f43848c228a3f31343358c6888072fa43368bf285af100c0f3880117020b5a201c4a11fba3cb416bc2d708062f140c48bf0880705f40b88bd885af2f34615817717c900c605284030cda147c7ee8fbd014a100c336851f1fea0b5c5be8c29019200c216bc0a505ae031c018451f985a31040c8819302f22d946328bf300ae141c0b542d78a3e2e0c0bc8b748063029420184a10b5a16cc0d984390876022c28f87070062028435d86bd03461c3416b82ab05ee0a4c12e8709046607ec3358bf68e1319ac61847078e121c1c5df866b04ce30c2384cbc10cd6099c6224707832605e45f88bbb0cda19ac2e9826718d9147e2508b811e5a07aa201cc23187205e40c88be90db22d6216ec47908da291a052cfc10a3e029420182dc8b7f16fc34686f18d1228822dfcfd514510b7616e88a708f211b43468a471159100e250847b08da100c05f82fb13fa2eac5d68479087211b42148bb90cf6192c383451f85fa3f02201cfe91fb50b7625085ad017e227444688a51152285c05b8bb6814b128405f80a481872f140fe8bde814b030c0f281ef0a9e3f040d984a105ba022c2df8403100216b45c085b11fea16cc51a89f909fe00cc7e186f10de61bac35e874d0e122e3c6148c2b0192137428e851f014a1a241e18a18971f031c11b440389422f7c61784031f86031c3758709046e1a4c4bf80b7142916fe2508a170b7e28d45c78fd79ff227aa5c7c4a10b3e3f5a50bc59d0b36279a2dfc4a113da167c50b42dd973e2ea47e186f30dd6) (q (ReplayFast.packedGroup 6 0xaa4327880113ef1a146294999842e08446298b8117d1263e7e7898705fa263c5da8999042e08446358b8117e5266623684790cfa10e421480a1177e0aa432788010d0a31aa4c7cfcf05fa261c45a846d08f219f40ed81d7131e19b4050498f96d6085c1088fef17be3c845fa40a18142267436682eb150d261e23684790cfa0bf40188c4718b619b44cc84a1146e29844c7859f016e31745d789858aaa022245ac031130a260c45a82eb0d9a28b24c2c03105e62614366898693332e2c4cc8c4693bf096c167498593060bbc4c2499983b6316a491c1a9035600342a048c389421e6605880b5137d07ce0f98b8716e2075c5cb477596761a345a047558f3209aa396c72d180a0704628472d837a075c60941518ab6134a046c15101191c0e25f81ac8e03295c28e46bd828606bc26480248d431a8435e8bd902e62fc235ec181031a2f12350cbe7187e05dc5e84541896e1e12271c50d02d10b7616c8b7d170e07245b842d985b22f340e78bd485b3072c0ea8c2285af0474684425989e2092601f878483e707cc0ec81d518a108ce4fc8bd116ae063c61f4201897e163a0f9cbd503b62f720b7cb59030e2f520a8c15116c6061c5ec41518312054209cc4a108ee11b41e0838307262c3458d83c915e9038e0718139179a062c5a94139832206145a440e3983e2f440c38b56814b1a44437408d979a2d4c0c78c2a806f14340b740338066307c5e6817317c900ce0198bc5030a2f9a019c17902e22f42018c0a50066023409c8031006e05a40b380e30a1a015c17d8998806f00dc01882550272023401980a505f611ec23c82cf13162fac0be81fd03e2316462e88011811038e10080eb03e500c60528033027200dc018847b08da27f40714139811a00dc09f803108f611e4236813904660bdc124825d05a607840d3867d03422a7c4108fe504af1a4c5514249806200dc09c8248846702940188033006e023409c821f08f611e42368bc11316028416782d104ba078433f413984c611e423682a90465023601b8033043e00c4052847b08da0a8c09c89df011a04ac15182670491023610181f5011a2e042888c0102d6064402b8b4c811b310c046819109c504e61518037006210e421d829304ba04e4124c479087211b4214864b046719ec0d04139814a00cc1518037087610e4149825d0062038e1128479087211b4214864b0cf6030e4918902811b319c0c98c42806f00cc10f80a50d760a8c01980a5011a030c0b8821f17721aec01881b3027211ec23c8beb13160aac16782d904b2095c3948bf717763cec273803701c5030e0528033011a087c16b86bb006211ec23c846d018604e45eb898b0142068e16782590cf504e610f82fb0d750236046816902ce143402b813917b205460ca8b48827306240c38232811b087c15186ba806700cc17f808d00660aa41518031014a128461785ad01d62f9416e815102b60682075c51102d1023601982a9054600c4052859705fe023416e8151034203ac0ad8bfb02722f920d0ca9f02a71a44552415195921a44562413982d2059c2868057185617a45a981e1031e2f32075c20f0412277c5f240a1933a0bc453f408d80660aa417f84a1017e2ea4046821705f6309a046c4a11186166c5478691152500ce01880a509423f3c0468bad184608e42d68c53006630141078540806712842d68c53187206cc0ee81df17aa00cc0b98be8811b3f3c01880a5036604e40468ba90d76307c0a98c2f014230ac0cb8b5300ae059c0758bfb03c230b40a8877503460b7a050c08d02a630bc05286bb1f9e2ea409c8031036614340b4816b00ae2d4c0758fc9011600a406280a0833b192c29940a185be028435e872c81d703ac38181a305b20abc1588c270512306a0a9c08d1f9e2ea409c8031094216b45c0851117f605a47f082dd06020a2460d82b115b62a1c05b89a8811b04e47e78031014a128411c85ad03421c040468c4317be054c0ce8c67032e2d9c0b6c05700f902367e781390e02029401881a10472023428681691fc206745e48163041e1a8445d8bd7056205b45e7419d8a1a05ac00d8015001605a425085ad028211e423b815503c614cc2ad86ed17362a44124408d9f9e04e405280310342128411c85ad03661d545d28b6b0a8a02344fb819c8eab02940188fcf027208e40d087010eaa078c50b8217168f083c17e8c08942f128423c846d1186166c33e8a948eab2f240b18a1717b11c0605280310342128411c85ad028e058c2b08701168e06340c58c0f0466083c7f086a1117631641588755186d2d1e6008c3f142f083c2dd88c28e03029425082390b5a1584286816902d63f8402b87010316300410786a1117630ec158816d18651c065a6820f0d4222ec5ad82b102da2d522b0c5611885068625082390b5a06cc0ee81df02c606846218bdf0ac306340c58c6709c72e3c5b341a188f211b40198bdd05fa2f5c33e82170b6e2a8a019c4a1034231045c1853f09c600cc07186f30d5a159c1be838707de30f20d0c4a1031a062c0d0805702d614345c98c65006614fc27180e30de61ab42b3837d070e0fbc63141a189422d145b280330a7e138c07186f30d5a159c1be838707de2d820b1cbab173e06340c58bb3171e2d1a09ccfcf014a12840b182390b5a158409c81dd0e022dd45d58a17174104e605284a10472) (ReplayFast.packedGroup 6 0x5140a182ca84ff042c176827e9783132c2c64bbf82063c4c0964bbb89a618347b14bb58206042c49e4bb3805a053a5d7c8f711c20c3c4744bab952a02cc4634ba9834a2d925d2c11d0df92e8602e80b8973f10c42444b9b8b020e625c1c0b306da2e0a5ccc4f506492e5e24f8fa4865b0cb43554b938c32182c2694b8382663dac5c1437b8ab20dea5c5c369091102be057869e97133bcc1c48d9297070f1c1d3433586120cd25c0c6c70dbd2dd668182cc96e30db450b4b6788e62d9a5b5c48502552d9e243812a9163130c18484c9061622c25b2c053017113f602384fc96c73da419241a38246127c32f82fb0345100e279840281d303a41354b61893204aa5adc4bd0996163a5acc16702d201842004b57813206c2520c4b914812d562a781ae96a704fc0a181e4954f0bac1788aa6969b014c03e461d896e131c30e47f58932098c3fa4b4985aa25125a3c2eb05e62a0a52fc4990feb1fd452f4b4589e61872586c6e10dae27da548c339077d2a060f3865d1f3929e624c841694eb08e41804a6f8ade134a076c11f01d929961b28f7506c51cce3b183d90e6529861dd83bf06620fca52fcf51082d295609f826891bb0f4446e4119820603bc08c42bb83360aea51fc00b001a02e251bce2b12563a3a0fcc1f909d60802519cd7d080a3492090c12106f2026a517cec51d9e10146fa4a2d9bf23ba42028ef094570d9c1b084ef1e89285e1fa84910d8d1fc63f887f3004927e60a08b9a8e130504384423182fa08c24fbc45514a9025623880948ecb13ac3b244038a9e100a4ccc03d00f924ae0da8a2a8f53112449543f785521ea21b7c10b1f45039e1fb80e6860b0c141b740e389f2038a4c7c5071d21183e151860e931b127478643b38cbe005a04ac09507652016038880493073b746c083891dad22ee3098678916f1144225885e8ea71d4c64d8183031e383245ac4a1074522c62d483be90ff121c33e47539a1e3a040ba8e508873299421c87531c12061c65f48459f0e38623afc06f0ebd20e60588d18901f051c53481d71e4d0b1616284888ee318ec70d472d9f3a079a1d1c49f06160fec1d146fd85d63df235dc3e708d912b61e0843708da12b41e283d1107512b642283c9107111b6183830b10fd0f0e1e18faa887715fc33c443994ca337471481751cc110de1838309101d08ce3498232885322c409742338466134a206c49f0745100e0ef858e8747197c0918488846708cc347886d0c26127c39d867b1066121c3f587bb0fa6040c7b886e10dae127c1838fb510be28fc225811500de1fea119c68b10dd05be1b482ce82c70fa43b840e3881a0ca2061c6110e750236283855109a500ce01880330b2a028416e403381420b7401880a1011a00cc15484790186058c00b80f081871a3445b408d8142030c046850d01c60a8c0b4416394ea1a44537413982de308a061c05701860a8c0b340c38d760286061847b08f20e8c17082d113160a8c37e8fcf028210e421d8291049622d44bc80a102c604e46008bc903161cb40c68b4d181e09f42758708827311ec23c82e105a225e410584030272015c0b5850d04660abc45d4233987231340c68bd4827308cc09c81bd16b2062c61c413989422f545ef81c5055e2f7454085e10b362a12050c0c308f611e41d182e105a225e4018898b05461bf47e7843908760a4445a846d13061a8412e8d0702721e1427b867f0e0e028209cc03f027210a421b81971872070c5c14437968a070c5ac44299726070c6264139969a303c0cb8c008187030c17e84a11fe1030e1d18437087210ec214813901860be46048c4703862e22061c139074612b40618b471319030e2568139074600c42508479087211b421485ad1fda176c396867d0c9e263c6028c130cda230c061498f840e263c0e28be913062f524c7cfed17e6260c5ee498d982e314c0e18b98895b04e423c846d095a095c33d8613130f158454e868f1535158634886931541095e3888257153d12b61d1840308f211dc21c84290ac2192c327852309da184c30485e10e5a156c45784ad0d1a04fc40c84d2915f207c41084d28ac312842b08691132e2304400c0b3151d15862508a93133602cc4624403894211e421c846d085216b47f685db0cfa193c0d0cbbf034104e61d180310942200417c88af0156128421c84290272100c1078a79180215843278c0f0c76167c52f45618a1a1a840b585951792015c0c58b4c8807305c1038bf508061a845ef85610b291a8628684f10f0a002c0b544039886128421c842918ce193c31d8a5f016e263209cc4a10b5a3fb42ee85db0b2a100c09c82071802060460744038d421b64119413988da11e433e843708523cf41af898317e6100c5f7813917d9260e2508986900300c41d184a1181220045eb8983041e081c62e8beb130f14440b585b1001615024c1c4a1115d200601884a1028e2004457ca2f130602cc457480180621284107820718ba2fac2d685110bb616c42ca827d01d60a8c11943a380620bf44008fb90a9e3fb40d581ad0d9a00540068cbd130e2f5c6238baf18ba2e2c0ea83a3042a059c5f543a39fda31742508a2f0746166c62b85e31465261e4008fed0062153c0d682fd001a32f445a89870d0a2e640ea8bde930f3fb44fb480185fa11e421c846d085219f44c38fcf131e2eb44cc80a1177e))) (q (q (ReplayFast.packedGroup 6 0x1d641908017166a122c1a4876b079a2c145948f1b17da038c055859714e2086c2b040178d261a4400b8f591609005e7b886e10dae11440818071022a03bc00b432181f6127418cc5f10afa2fa433c40ff879a0d2207dc68d02320bac32c811d093a1a4461a871710f2040c2288f710dbe1b8437180c10dae1c143ac832116120fac07d8b39091e0fd41a486c7079a0dac5968f1b17da2a94055859704362e6c07840fb863203fc2548457131a03bc07d833514860452190c6e70f3e03043ac86e10dae1cfc22881030d2230d4346849d07be01c43b5811508be123c0778653165a0f9c190870f082e10ac1868795068e165c196c41f0d0d0c86190837107ce3ecc077887d10f2183424384d315920434312832c890f0c841b883e71f6612742438a550e9315b41cc465387be02cc5c5411987521a44349868d023225243e587c9128e252c2308ad91282250c05983cd06921d643a18bf31532108456341198d1a1a4c1d4849d0206114408c874908b620d43bc8aed15be2a143ac834915ae2fb42cb89990dce1e7c66d8aa905e21894343865319012a1634980c11333298c542477987521a4c3468119020611443a48835093a0fac3bc86b90a5e116c3468ae315560bc44cc875906920f3456d831f9e36058c18f831d1699266634680c117e604cc5e48ada906b266418c8fb515d91d26346869307521274348883715d62bbc1f585f10afa20d4241867917e62f7c60485fd0e922f94570411988a2040c3468693075204645678ad1159a2bb45dd8adf00e20d243ae86d7186f0454077861318672d9c0284ad18d1a2b44618c57d11752b460818ad115c60f7c1a487590182298c5434acf88260466346869307521274348883715d62bbc56781191069156e1b9855a985b11646164ad787c60f3456b40af815a02ba616c6110ef92eee1f183df15991e36215878c933311641f5852f063212a41b1835f00b2266256cc57d1ec120d641a846115b1121e24e8487020204aa52ac2a314aa2eea549c0b301622a4a615c51105692fc61e68b9f95323f9a5c5c32f074d2b1e34283aa957f16041cd4a99879a307a4e8c59713a11d162c083eb07310f260918fa082330cbc1e4845100e202cc3a283a702312a560e98d389433222c1ef8950925b149c327481f86160c1c1cd4699915601c4503442f854a10ba331c8ff0d32240a1d4c49d0d22198c61c8663103e12746498c370826114408186930d1a2cdc551848b0162298c36f86e10dc6030478e86d70e8e1d641a483a907822cac1b884091f522b1a40fc6630d2230cc61a8bf108a2040c3498561166a298c36f8f1d1259198e091849d0d22180c33187170552104c346888b126e259c3ee82f3088a122c5cf895f079a307c7c047178d1a25ca331c60302462e2c154871705ea183c123877d059e0a34304866318591c5e3018b8b0d1a0aa40818123093a207c3e188c7119e2e7c1798c2b016e04cc37087170b6a22b240fc41305521144081860302461274231881f14c61b7c3708f1d14320dc41f38b9f10ca2954245840894331c5c55e85b51431207e54a881f173d118e1e680b317e61d64251834908c62afc54c8ca90b3e2f725f9c3cd01821d0c60f868517e52f961868bf69717048c24e869118621a342288103154a21f443c80b114c61b8c06087470eb20ea45968b8b17ca123c3b58b088753167c1e683a88b6b0a642da4c39949e324c583c6930d1a25c215cc6930d1a2cdc15c8b06958f11443468ac7185e289a595c6930d1a2caa61bc6930d1a240261ac68d16831a4c5a04b298d262ca2548c371152130ce34988fe965b1a345964c318d1a240a247c48f09162ce2617c06f185d10be315826b0c92192c278842f08b61e1c149476f80ea1dba617c299022d2e7e250837107ce3ecc5cf8c290f1214a42bc864909f20e4a616c2a30c561df432786150e1130ae34688ee973f198c2d18b9e9853006c010830901720ee260fc743018202cc099813108423d2260dc1030265305e1548300973f12841b883e7173e1e52295c0fd0255149629585249827089406f45258a4a134a496cb970e7603bc2fe892c981f0e6c1cb837107e130262be83eb072529560a28a5498031d9c7d04bf78916101a5fac37107ce0e624e8c0ab06e227425c5c3f909420dc41f38fb317150a3e250828e86470c8c2084a51816e23ba3b3c49d090a0e6a204c49d01de294420447358e6a1d9a5f9c3cd1eed2fbe0598bee8d5712643554bf1893a1aaa076c0f901d92fbe7bb84210755291608e8a4497db0dc41f28f7e81c70dc424f85890cfa19e41cc83e501c5118624f857d06e20f9c78b8fb30be23da467e43a78dc603043a3875908c20e9a5f5c4a11f661e2210dc2e704352fa6241839907d6038e243848301c604aa5f3c48d1ef12e2e1908b8a97cb0f9c1b88fb309420cc408687890af20c6c78b478989a60da43c44be388c6128a5efc49d06320e5210dc2230336086a096c12d1eee118c3a1875909612f7637180c10e8e1d641d44bd99296222c4b3895f023a0f342144a4581622912355c1011f490e861d086aa97af1274203840b061a03bc5eacb6b07292f460808017802e121c5b04bcf9e1e04d23bdc5090a651d3e27a8f4481c70e6c022c04501c51bee3a786fa8e831d043bd46cb8d960b5a5e6c17b17212f260558f1a978b) (ReplayFast.packedGroup 6 0x1e7465c448f85da123a3a6ce5b1b8e081c745473588a218460828c2e892f3ed430884971ed23d1a379c1050b6a28f4531427f84fe28f41b746ef87d23dfa34fc3d91f0917fe037811d177d16f624684a287870cf45cc83c28a37136c19f85bd06261cd428d455f8a92175c2c74521877216c209dc5030302013c103815e811f04ec047804b0d3d139e0d98f3c84870394121405580aa01f2257c3910abd0ade2738343031e0adc37786f31ea61d342ff84af0a41001e2f0800692bb140c0af4957870a034c46c494f92ae027c444494382260e2420289529283040452f493b870a236249ac4c70b2524ae20280390d75210624f8840882b3cf420a432f865e0f2c1d549258cb63d8a490c49b0b123dca47bc59f0d0d23d6058813185e604c2479ca4507b23dea478c1d319ed232e46589a31582002456089a31276040c55a84690eb203045318a7c90ff0ba42cf86590d0d21e622d836687630ec42d64393893e0e4a439c25d05951dee278877a90cb05140a0828c90c31a4c3458a2290b712bc0b0485582e606340c58db51b862e3c644415f82be3f3428e4843805e31fa420c57f1ee520d61e88348901b1a3447d48059e6e153c14281ae8faf015c4f047d5898e094a053cf43014d1f2e1a18fba8123024405d47c9838e383a15bc4e7176509ee15b820504f629da145c5350a6618ac14547b78f6e28c44958e8a8f6f388c72281bb1c251ed6037844b1e260b5a3cbc63b0f2d1e760c5817f1c091e5e31b8f028ef315dc49045a38b463dfa28cc32f079602cc28c4773807a2d3230ac1fd0b41183e153862b052106960d2802482df0bd4154878f0c56091c307877d0c9e1854091850d02dd195e47887b70f6a1a34349869111ee23cc51d88f48577195c16a82ba8ecb15fc45d475d93ba134a2e3c62b0b8d1d2615287728e87127c43f473f8b1222ea39cc57909a51cc630a84eb0c9105461fd83fd08fa11fc0a847178366163a387c06302d51bf625b85a88d7717cc07287388ca70054406463d938e1a244e4461f92da1836344896a8be31a4438b45838d221a2447e4561802a003403e454b94d23c9c0ed81c51a65151e7628e3f02e239ca2a1c35d0109053e26e814e848709dc12144a982e6053a247c0b7090f042c0994469891a0f6425840f381ca03ca233c46514ca0fca199c33306c9119622d83f288c70ddc1df4461938e1a3c4e2445f8d1a273a22bc093036111362118a250d262882211c6910d1e287a06eca7301b9090e7a686a71fe612bc1214421823a042c1718134881312741b883e717350eb620483ac883f184c3ce441d8a9e152c1684339876e0eec19c80b8883700540b544179c4238d40be8e028813102420b81c90396365a20bc4091af207547cf440983ae07640e68d6e875b0eb42048d3503b63e7a204c1d115290eb67158d43039e39121d3c55703550e9624f8f7287272d9c33e434787c2201218fc3d91ef60dba18cc41d074a1b1a188c13302621084211846708d20eb43cb868684a31d6412843058ab206b215cc6bb08c10946099813108362f8a125c74301822fba10dc6e317ba1d1c20c83aa823302c410d4095890a0252084c45b0ec9041e2228bf681ff18b412840fb8ab22d5a055c45b0a8d01b61e58464802f1a2449240098232047434982eb002e03ec15c8413001201b44b18445091602b44ae8f1b17da038c055859701e204c43718705043624d2056c2eb023a02cc1e6824a80db005c004845b02321a4c07d82b908260bac32c8f710dce1e7c0368bed0b2e1a1c30f862e80db01b41e6885710aa0aa47ab406d8206116c175811d093a10a443088630c2619e433d858319fa18a4293864680130464349801701f60ae420982eb0cb204741be83190fae1f544b1894f07ea111424583df01fe1dac7d684290eb21d742118109020e030431e87310e7e1a1c0988543015a0c14004831100da0d1a18cc693020611447b886e10dae0c640388c3686333dc436f8f1d08a2040c1758659023a2bec1fa848b08521b1c1e0836b0c2601442048b66857303ec618801684971bf47d683a681f7005c346811905d619641d480fb160e092c4b382b90d7224f45da8f090c4a2f643738bed0f3e165c34342b989160bac32c811d12a2286407f876b0852257c3ac8423018218f434389d10261092e209801681ff113408e86530df903ee00b868d02320bac32c8693023a12742288f710dbe03043738f1d0eb21e7c07d887310ea104c15c8b3708b60fd424583490d8e0f041e6836b16560aa45f685970d0e187c325864f0bfa182430a852717ee134c1868549072503ee08c8017082603ec22d852f063e0fac21b86b90a5e3dc4373879f08a2040c34682eb0cb203fc1e6885b157a189434382a90b2e1a9432485e70c5215b437640ff81821d64346834908c62c8a07dc119002e104c7b880c10eb21b8436b845102061a3407f837107ce3ecc07d824b07be01c41a4811710ce219414b86ed010a000a125c4511ee203fc07d837107ce3ecc37086d70dbe3c740818afd0916102418c884110860aa413686490a522824269806f0496045c14c8aae8633210442186ec81ff03043ac80ff07be194c1a48b2281ff2bdc07f8afc81f70f9c1b8849d0e91005e349849d0d2203ec00b831912dd0c862268652802f03ec08c86930d223dc437180c10e0a)) (q (ReplayFast.packedGroup 6 0x3c7408385fd01720efc2ea86788c031804410460b8d222062300c68d103117fe52a881a8b4f024c5b245a389ca24aa059c4530165166e246869e803f008400f44d183c21802033c06710850dde1bb85a2892b0c2c24a44af916201b204ac47d01290dee04c837a860b026418244ad9e7212fc044401f803e3e4224acc2900d910f608087f4886f0fac31140ff8cc203fa212c3ad03de14b220bc49d09323d12208ce350c6a38ea207ce350306380a191c49506450f3e4308a1e87570eac1e789d90326064465f43cf875632dc72c81951cd90eae1d583cf02f605f467543cf8756334c0c18ebe875705e40c0817f19b90e8e1d583a3082e05e40c08e2887570eac4c68185031a39821d5ce031c02064c70443a382e205dc305414b89c212bc0a543498846289218ec39907e20c741cd4335866a3a0c1018db8866b07f40fd8de28633074c18c81fd03f6348218ccd5304063452128cd4b1af6085468c412d9cc63b4c10a8dc880cb009419a806480ff10f443c406d80fe1a44036825100fd02ce1e5896480db01b418c80b3108214b2059c31900da04b403f87b30042006c05d80b30c061a4442640b387462e5c39d83a50d22099c3dd82dd01660f1c2f18bb0863301fc18c842480db01fc036869110650c66347807e84a31a24437424b881e099c208412d879e01fe125807f00da20cc09686550fd61ecc12882e105ea206441380b7021618944ea868684a301fc12587eb0f66132401084c3003602ec3dd80b3103216c41798ddc849701fc3d9859f103104b6096807f10de01b449788328437064c0c68ca080ff01fc09687b30632092c1e684c9099a130c25d868d0fe6086c457424b84a2006c01080bb063201b43d9830706120eac1f6845b0a5e0d94033824b01660d22125c24b069324bc3f0424b860e3ed449783cd105620bc1a487590ec6092c36285971f16037c04f821f095a200a1d5c3071f6a0f3421b83ab0166377c5d883a3105620bc18788288757199418387e50fc20eac3f1830f18c20e8a128c3ef0036008405d87b30632132426185a704a202cc4074251879a132426684d1098612ec6f0823304a21fb2236c45b06c9115611c8c1686331ec43d983c50f4a086c3d643118dea12c210dc0b70b3e0bcc10d831080ff132426684d1098612ec22a807f0d1a1f1430187bc84a3166c1e6868d0d0a2e7c3f3407f80fe11541d487c680ff04b41288013003601fc22a87b3079a0ea43f1807108da180c346831888db1ecc26484c30b4e0fc43f6859b1a15094622a84c9099a134426184bb04a20ea43f8445580da1ebc00487e084a30fac21b4131816e04c2096c7ef0f6601b441b8021003602ec3e087db10da04b42cb8250825b040c05983cd043604b2128c7c1016609445db83a30bfd09462cf881c80db01b422a825114aa21c2128c45500da1ecc34187a30fb621b4228849f060e0c2c1758f7101821d642de884f08da30243e083c104a220fa3d1c45500da1fba341c45500da21b42ffc68d10f9146608187b488ab1a4422a87d2895b15fc2f44455879e1a443d986211ee21b9c3cf887f10311096348886a879f1a443f540a58d1202921b6c10114f10cb622a829d0bfd02b624e830706162afa036c4250f66132426684d1098612ec036836d046602b218cc0090fe502b618c87df08a2104c3f98867091602b218cc3cd05560c1c7da83190fb2218c228848b06590db6346806c865b02b43f6431985520c1c00984c9004212ec7da88bb0c261d9432481af0f0a177c42280f080db1ecc21287d300da1f3443788bb0fd619645d2836d065a21342be886a80db0f3c3e98413116e1f4c21287b30fd604741758103174a0c64413832d10d61ae441e85190d0601b2196c0b30cb20cb21e7c49310450cb61e7832c884b12b43d643198c4a040c175811d0cb23dc436f86e70f3e1a1c18c8413116e109442f44ad8f4a1eec3d182e9023a1a4c08184ac8f7b08cc3de44ad895a1a343e2480f8992133426884c309761fc611987ec8fd314b42a5c80f0a950eae18380130046008400d87e91f6a1fc21b6c36d023a285c36f8f70865b1b9c3cf86e30e8e166c175832d0755208e209885e8fcf0c1c4318fb510e912b61838fb50f7a195c25684288b7b0f142de47cd860e21bc7da885e8f67214c3d9869110b11ece532885110a6297c42e892f105a1ecc41187cd020a1f9c172811d10ad1ece52f885d125e20b43d9885314ca214466d87e70f9a116c08e82eb0206266441d485788521a4c256885694cb0c1c7da885d14bf1a344294a55899a134425d84c9098608ca251c47f08f2110206ec0dd0945274e32f89d30cf9290e6e68db103163242520cd8d0c7636a251ec57b14dd28ee3488a9a9263098c32349139262244c03889e2926301bc0398930892f125c1838fb4892f116424b4157999e055a0a9c68d02a52496652817b1c090a3e24d828e8c1705cc75f43478c16249209ac10301620d1c09a442587ea1092518c43d0c4e3d2a50cc8070a690c861ad83f284a302cc1908a9904a1278631485230c9d27763148627134527464e88ebd1cd605c471949d193a2389c0bc8e0693a305cc0c28e5e934717bc7cb85ec8b6b04142da452d934614b420980f08f17196c3c58a40868f3ccc1a349a397a203c24ccc3df08510c7e246831e931b39b40c48e5892c7) (ReplayFast.packedGroup 6 0x19c433f81c90396366a33fcf931d9d19c67248e2d039e351a026c04d0a061db2326ccd5037a3312216c42b085a145a31cceab040636fa2dccd2518ea044c6b645998cbe0b4a2cacec51ae6070c746457599963aac0b08e548acf31ec6cc81611a9d158e184830b076e01b20ddc1bb0a5915762ae85631ada07446c4456383b6073c760455d9d7636040e98edc8a63261418283b8847f21e411f835e89df0aa47b644e99b1e35c40e48d3a892325544a684478922111a259c00f074e19f221ac435168e0ba44cb44a98c2622ca252c991094a366c0dc8eac894b073c0db8d68839b07346118b7d03862fea0e6c1cd180a073c5bc41cd837206dc5c341bb839a06ec25281b90ec512960dd8ea9039e35920ddc1d103a606ec6ad444983f6395221acb47134d10ce3a5864a86970a6473441b5836a0d2a218c62b087e0a521a5c34b086207643e444319a6a07046aa43ff8d4a02121fec52309a90fee21a843305210fe6038897a879f22a434988a687230e4445483d711450e461f183d9141d0d961e7868d144d0d4e12785fa80ff1a94297807e869706d451b42b789c208dc1c88566824b06b418281ab024a1222149cb9319fa014211bc4e1006a0c4a0a6c4dd031e0532100c4b5040108b630385fa83d313bc1a584410a621164194405b80b602e20f3c49b072907963d48449088a112c4b5419d99f619a467b409b813632e20afc04f0a0607ec0af409b813639da0aec207041e39ea0acce5b042a3b320a8c1e5133e14b20a7c1e70f6e14b20a3ccd503063b2204dc18f1c0901e645a806c806f07f401b40778b7214fc1c485628077050c1fe83fb0075012623e83f908de13f452c8351073100ee2a78cc2806f05e413b850502b900a639e86bf0151001635b8750800300045e3848108de3f7c014800517f22ffc024803702f22e3c5f0403780022f1c09f800517f2300c5bb81cf00522ffc01b81eb009200ec60a8001178e00a401f8b77000a2fe45a6816d17462f840638215113901265ff8001178e00a401f8b77000a2fe42198427181a064c0f482671832193431c8b4d1746031c4554037800a2fe40008bc704b216540c98c0c80532ddc5a58029000a2fe40688c03039e00045e38433084e026c0f5815917fe06440f4826704b630645fe8037181a193431c88aa806f00145fc819100022f1c0aa813f028e18cc01d8c1500ee2f842868001178e04fc01d8c15000a2fe40c881470c6617cc1fe83fb07f2134c51e853d0aea14d427e833d18160c0c272814f0d5e1c6c03c829f009209cc01b414f827a1a9c2ae84b300f21acc386822d0b3208da03bc00517f201dc7a6816080ef01340028bf9032200045e386af0e3601dc14f811304ee053c5de4147800a2fe40008bc7027e263c0a38c1517c205840fe86a2828f0ff41fd850d147a14ca04dc00517f200045e38595032a05ec0c88c0d17c22ffc278850d05463e243c2400582b200045e3814703c630446018b7701362d2c240847f08de0a4c60c867f0ce205440f4825b17fa0b4c4ff82ad180e0014456415180022f1c1498bff01362d2c09f8433084e05fc0cb8be1181a1434278815103390a4e0008bc70483120423789fc828f00045e3848108de27f404d814703d1053e12d8bfc828f00045e3804318322d2c2188433084e3cf4130878518162ffc2788c0d0c9a0d9431c8197029d026e0f4877302b22ffc0008bc708fe10cc237842703d2099c60c809b0492096425a84f7181a1934601867f182218e433882411451026e0008bc703d2099c60c8159007e04fc240847f08fa0fec1fc83ff08de078c04d8c030cfe3044012867100ae051c5f08c1116ee2ffc0008bc708fa10cc21a846f18160e6c1c4825b05262ff413b8ab88483060428f8be082b300045e3826103d1051e27e8a5906a60e62000c159028e00040f2423f80821d3a0f4c48108de04aa0c2c77d09c505462f085db02a105860fe8bcc8077141c01d415982b2000600082ff17fd05665fc8c03039214b201dc3fd07f613ac7ca400180022fe40c28c030392051c0f285948003300c0008be102820ff41fd8159182a144436c8b4b0076152426984eb09e613d46068c19181618e433582b68077300c0a3879b0075056634282fd180d053e1a18a0681e307a4296400196ee051c0008c0303aa0fe417e81e501e100ee0f6852c800b034417e8bf8800305cc00086f70dd62ddc7e181d518050006603827902e60fe400286a70dd200047af8161181a1294254803b005a302c7d78b4a800305cc1fc8001009a12a40a78b4b09d230347d78c0a800b300c603827908660a5c21a8159052a05cc240847f07fa0ffc168825317fa0ab411f8241000a216a3cdc1d7037a30422d0c6fb0b411d8e0db8d96839b07343b18d55038a35ba3b1c1db038e3a2a0e6cd791d1e070c76541b5836a072c0e981b91c3906d60e68d43036a35920e6c1bb039a34ca37ec2670a951bd625a86fc8d8b0f7c1f18af28d3f006c01080b88d0f111418f4447888e1e6a341c093174118b631683db07ae236a316c8d907c62bc2311c34112ad03d62d482b501e90b1616382c48c17366472381d91e090cae316832a8c0328cc6b945ff975602c45284107820e182c40e4107903201b42ff849507ce204c24687ad07d22044183830b0612008400d86011f6a2054187876b0eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x2962145c49d0cf20e4c33e80451edd01262f5804907ce01b41f585e9084a02fc1458085018d0a2e41d85830a4601662788059093a04fc2098a5907361d9c1b9812b0e96134c376825b0bf5016624e848316ce0e6c021810106510126212804900b20a2a03bc7111545016641d85e90376204c02c82a90ee9016601f813f0b4e1adc042807d00b2015c03b88330c92116c27d864f08261d2c27e846319690a2e02485e9084a20ec40987750552064c1b240a9882613f2024c4250376012423b8259006206cc193803f09e204fc21e856300aa12ac154808506020cf41ae834f0a4e02a41458355088112ae29d8533067a0d7428480a9970a313c6248c4b09c202a223bc0490bd610f61ad808486ab1d2c0d382f68497092c0898842849737f469583891bf5052e22c8499049501de2558e7b03f63762024c425009201dc21e84fc80ef1094024826100ee0cf4409873702960aa41c98582829703446cc82fb0d0a363a024c077084a06ec409814b09fa3cf41a88355009200c42f584130ef6016c063861b1055016e049805a829701dc19e8813084a1cdc2d18849032222a4297882080ef1b6c154842509e23d4429d85370bd6143403b8821005231ec67b8cf10712238c34888e6805305ec6a78e791ce600a41c48075110901de7a8881300ee0e7c1f640cb871200d4202814a80ef032c63d8cf719f220346788cb90a7e138423b874100ed1b6e2128f5109e2204c42985a310b217ac36d83ec90b314d4454850d108d1b6e21281bb0602168c278813f0a46215c42387a70db63f4a42bc28309c605ac17a806301f60efa2d1c0c70506168a429cf5109e214dc28685a31042211e4238ce702f232e2423c191108d168e40980c7017e0e7c06585a318f633dc67c8cf119720e240fe89e490a339f473984051bd1213e678819d175d1cde63d8cf719f2203467882370a7e0e2427087369093360476e80291dad211e733898302f6228a421cc7b19ee0e24678481598f603541ce40cb81a236646cb88151a9d031e0658c7b018e322a41fc0d11b2106ee0f581ba901b23c463d45838b06203448140cb8196034468e483d81a233e2367c6cf12e520ee33c883784ce0e4a419ca3b154106560ca817b1ced168e4198cb919e205e4673826304c209540ce8cfb1932168c671483382f6064473c8e731cce00bc270826304c2095473e8de91cca1aee20286690d7520be1318678905b23e434888fe8eeb1dd43448fca9057240447c869711fd2076414881d145120a6411868d0fd5208e346891a9043229c34888aa903b2074038869116052076348896c8d9f1a344b5416182c207f4367481b991606546ea4193832633d40c88eda832706540c98ce6845f25d444e89eb13ce2fc44f441f783ee08ba31cc63903ee07d46ec48199d92063475d47698d0a3b0a0c3c187194a065472141878312061c67a4501924a061c0b88cb8895707f41018db6845f140431d84ab0ed208ba2d0c0d70196374a282c5050b422e4240ac53f0df503ce08980f29027172c2e18f049023201c36dccfd0db5203e0ee823a86af0d5c1cb43dd86b60f72401c3511ea10f762ec83dc8643177c19047f58bca0c821ebc3d70d8b0f6436246fb82c21bec23b47f389ee078c124431383ba2612054c03501aa0e147c780a8814f00d40538312805300d40e98389005208da1eec5071a190f5e1ee83d711b91fc61a0893a8f97135c1c487ca87bb23941ee88d88fd701bc3f544578aae115a1e9c3d311c51fbe1fc890900e624123f6c8bd00ea22721fcc06f07f11fae0388a028fcf221c039894c8fcb26c418789c28fc704745c047e186e606b23efcd811c5e06fc74b47db9b0238bc0ec8edc897312e449a47d99c8e36640df8eaa8f9b089c1128a1e8f931a244e347c79d76072c71747c199aa1ef60628dc68c2b123447944778a0a18520a6c02d029908de1c4823686a719841a9422d8c4e08b200fc015003d025623b809487870df41e147b78c5228c2121c17f04851e2e3c586788f6b2a4c3d9c99b016a26f2197c59f065d1ade184830b0d6d1ec676f8e97041e372a3aec3690eb91dbe1e8876e8f5f2a3455c815b14251eb65458ab302b628321dcc3b900d91ea637f858c8f4b160429647a39f66134a1bbc3e906ee3ecc5c9470f8e1e09aa3cdc5df0bca10923c3c74b1fc51dce314862714791db60628d808a1f3be472081771ce90d9e297845b1e4a0d9c2f686070a1e268a2c3c58706370e5c1cc831b1ec91c3e655826888031104200870e8ec72d6472e45878b0e3f622dec75b0b791c567a781ac836b371c38a8e8a82b305646e3415f89b6057a078c1b501e1146e280851a8ea33e740a747499cee171473c432f816a0cba39cc1711c811c6e53083ee862b1cf418a470d8906121416746f78c221c4c2da46eb9f8a3c6a115c22b11e91ba62b687388d6f0efc03646b393ba192214ac2a30c2610fc14a43f78d6626ca14ac2a30c56336c1fb86131176192414a845b0e621e1a359cb0f0d662b4c4a9868d162a3dc437086d70d222c4c2288849108e1adc5888657141618443a48ab08d6f1a4c58746b3961e1a44589868d125e2c5203fc3eb00fd1abe35786b31c86076c6a046b383ae07646ca46af9b4e393c0ea8efe8d4f05dc65b424b9ea2092a351c1771ccd19fe74b82071b950b4e23a82d28ce3) (q (ReplayFast.packedGroup 6 0x5c12d828c802f14b40d08215013e126479e82cf0202079400b449994261a245084017834214ec00b86cf0dee2ada167c12316ce04ac167849904ba0fdc4288a2d0422084c6ec4215842a353a238c089147e15021f6c5e700521b2c11c82ff0a5a1cf40b387510aa219241f6826708e22daa2a8c1a10b061dec04f87ad016215423d6cdd7038e36fa3bdcd991ab6083c68e47519e7228fc25a87848e7b00a417f852d0e7a192412e82fd05960a343a0c98b1a091cf638381a082cf05a40b384b500161e1239bc03f16991c466cc8d4f0412356a383c2fd0a7d0ede1928efb076e365a381c3851b2d1c062f282590a5e0c944218efb1b2e188c77b46cb805208e436546db8b46063c67c8c8b042e33ba2d1ce471b5e085c71e451d8a06137428e8a571f6d026e2d1809a87db0a9c35c878d077e0fb2365c52d0c1614b434286bf85fa1aea0eccdd71a3a07646d746bb9c7a3bb435ac1d91b1d19a60b38169002a1c0a1c3c3871cf1168e2d181770306329232dc5ff133917be470868d11b51766411891e829b13740c787010299172e6658cf9041e322a2d8c2091971168e7218cf502ea39da29fc5a30a7e39ec1028eaa8b473a8477782091ce1168673b8e05031a399a29fc213041a395229dceeb1ce2060c677446d877e11b41f643b7870a3bda1c3cd4f03b2381210acd99042a347202fc305012602e402f83b7017d07b60f687e886a7353c0648db6864b2e241c383831b210576578868d15e9029e0538e7b1caa083c6db40a7814e05741048dd8814f3aac10a8dbe811b3bf410a8dd2811718d43348b08808f022c0534029811a0c940148425008e3b2476585c511760aa429d4047808e141c15a81ba869f12741a78c0e864b02341a985ef00523b2402384251d9635bc0dd85550fee371c192834f010a3b1466a8537811603143e54353808e00a404684250a5e0d3c76285d91d8e35bc0dd8397010a0d4c66a8dc7019a1fc2071c7af0d1a1eb2067c0b10fdd02360148047011a033c6108ecb184614dc3a18679074a127c79185ad0b52141c76485c50376299c07185a28a6f3b2c37a87750b8a3d74764414f82ea3352067c14f1d9614dc1d282b50eea141c2e28ec881971f046b7408d808e00a404685ef084a3b2c41d81a10b0616841f385ca811b011c212853f09e2032c24f867d0cb60232065c029008e176421280cf09e2141c2c181bb1d8e155438a85b11ade0cc406980c9019633545d48dc68bf303346e345cb8fee371c05a80b1137e1a243d945a18fee35bc6e380c5016233542d086b51d8916861c48551936e1a244dc453f827e050c0a74537829e15543a8446381ae2052014c047005220ec24f867d0aa20e943a84231846205c40be8e42846338140c48e76811b176424a808c80b306cc0d540298052011c0dd823100b2118a118c507056907d6498864e80b3172c2e78efe8053011c0fa8029093a10940dd881f00b208c2258c13f093a207c37642318aaa08c400f83c90361106e463868d118108c613382610c9100a602381bb0aaa10940fa80290bde08c4192c3e9096108c62f781bb0b660fb452e85a5064a0a9c0758085018e08c47e94325810a106c06383ab1fa5092e12589828297222c3468886805310940fa852f010a052c29480470a0e06ec1a9841b064a031c7e988470c8600a4427441b8aaa03ac20d82a7101206c21a9c5290bb2141c2aa813f0b5e1254269874b0dda0d4a258c5b108b612c2290cee91dda0e246c74231832a206c4068cb9046233d2258c9e104c6276a152c2a50c91112600a81ac83eb160c0d082250b7d07c60fa8dbf03e236da0fac1f5089105b638388c31759035e06b80d11b25033e28384f10a6d032e2d7855501f61482051c5a119e6033c6454049859217e412940478196028c0248425096222ec7668ecb0b6e0aa41b2849d1d963aec1ae853f02da19a47648ecf09e2099c209812b090a1d9c1cc804706a20ca229fcb3d00122732258c0a30092109441d853f1d95032e2128049014612c476588bb1d9a16dc06582a91d9214ee75d836502db065c0c08cd51cb6038601f816c81973b342db836506ba03843468b17019635ba070cb1f167a25c406583d908d201bc07044b181460124212853b1d923b2c76685b70a7e0e9441784b08b47098c258cebb060218ec47f82e1163a2cec57583d912de272c24686cb096114fe76685b70ee914ee05180491d963b342db84251ade032c11bcb1d0d222c5a065c389070e3b144018ec6814710942f585e90146032c1f3806d00b3148c2978058819717a405184250bd601247658ecd0a7e16dc4018ec5046e190c1308ecf1bea35bc33480ca846f17a429785eb10063b142918ecb1d760c041f6808519aa35bc0dd883b0712215c72d817f114620a450940a3884a17ac02480a307ce0fac6b7883b0b06021466a80bf0f79028e21285e90bd6012476580a30b463d4476282610a7637d2051c4251076012475d84250bd617a476586bb067a0fa41a8835b1d8a33540178d6f071208dc05f873d1b8e1afc062808b01451aee2f484f10a6e02142868cd51cb6160c0bf881c8b4709846fa83511d8a14ee270803904c6095476786bb1d6d12ae023839a88ef20ec3ba40498092109441d881308c70d741b2822500ed0dce59b868d165d0d76480868d11f10d561cd834f8826) (ReplayFast.packedGroup 6 0x114071835b06a2218413385c905fa0974125853f10e60a3413d806f180222fa071c34f07e5022e04581ed00ee22ec0128017056a2184283839c811701dc45d802510c2009402285a1087a022a03bc025002e038c014801700ee07b4226802506a61712071c83b0b8901de00b80250b8a005c0128029093e19f441d865d05fe0a9422680e3064a0b32012c029002e057407a816d1e4201dc1a7845b05fe061401286eb0b5900961a78bed08b6127440f814104ce2d9c7d0801f0ab6120423d8485023e12c45ac831d02ca009203bc01701ea20ec03b802902ba05b405485e7076e11941548f21030a099c07082fd0496148443982e9128d06160c2864882db005c23b80f583da0574014801706ae22ec1ae836500ee152c153862b0d0612bc07a816d0a760b3a0b6c49d002e00a4341862b054e22ec0a0850d146a002c031806105fa0a440b684ed0bee14d44fc831b0ab20d441cd416d893a18ac00b816d0efa109c22d81e9181d03d61ab80170052057445d854b054e01dc1b2835d01ea179a2a5c13701d6138c4ca854a81eb03d4167851f0a2614ee327845788b6021207ac1ed0052005c45d823b0a1a0a0c5c78a3509c603d4005806300c2115c27686410a6a0bf430785f713f2156438d84131455115e315816d0efa109c23281e9076d0d5e00b802902ba07b43ba834906a70e9424f867d08ae197417f84af036214ec2b082ce82bb0d5c0ae8017005220ec1a9834f093a08ec03b81dd0e0e16b42ab8f1a86a700a40ae80170c16203c1ab80a91076179c1db807707620d4a305c029002e057441d823b03ba1c1c03b4557817e1fdc7954357802e11dc0aec1ed02ba00a400b8557117608ec2aa8f9906ca141c19f415d8052155c45d801706ca057417f832581c604ec042835b06ad057600b8557117600a403b82fd02ba0bfc1b280e302761fd419383250bcf2c5c3468b1e8aaf005c3ba801703da00a41d2849f0cfa0d242ab82ff0362158409d45c9960e1a2c4b645c58d1e30d43458b3e8b4316842e245b798a216dc62945c59dfe16dc78045b19dba171476d45a18b7617147824551808a013c14185028a9701dc1b2854182020be4167453b8282143440845378e0e14c634989ea84f7332c65c8cef04f6338a281c5070b5a16a437a85531eaa3d9a24cc70713d9070674b8edd038238ba238c3f30a4e119a1f0c2ff02750e1e1c3869b0d2a23f21c3c66311f50cfe17f80e2859b005c01487f5100e3d7404542a5808a3d04027428b87c218b209dc13b12c6399a09dc13b02ea1e74717413b994a05cc673408b811616dc7228e7902ea33da045ce7b1c8e05d467c404f809e3bec2e28ef8809f17242e68efe808b011477e85b71df501162e085c91e09005e0148017093a013c0228f2104721a8417f8f3d0ea20e6c1cb84850bba0fac095808504ce19240454045809e005c24e8bf5005207b411c86690a5a0c140f98399073604ec2f283eb008a1f5c14582a503da227c3058fbf03b206842c1821712fa1aec14382ce82771274095801f09020b32027c017093a00a4027813b03ba3cf4182839a8277013c00b849d17ea16cc014823905fe3cf405f83970bba17941f58085067e04ea027c017093a2fd42d9802903da08e42968305017e0e1c1cc81d90bba17941f5804f09321abc1458471034218cc4ae80850135126630582130d7d0e7615480e286a70bf4102408b8cf2160c0d085cb019e37446ea8ddb0116375a19fc70701b50c4e19f85028423332c2d88cf881c716840718edb02e6390a105c8a3140201c448b420799e631ec0648c8a82bb3c1473c82131dd902360468e74827732e467b8cf519e2322c6738ccb09c218ec09d41018db63c046ea82171dd5036e48987ed1101005e01480170bba176c06d82390a5a3cf40ae8ef91df6364c77981c71d4a0c4c0808dd30a6e0e720aec2390bba176c10582ff1e7a081c0ae82490e6e040427d86490db2176c11c852d0a62082c2c181a109320d4c0c082108a633bfc75381c71b29057679e836302ba0cfc77a8503868a33c2103c3251dee0c943814205840a081a1a0cef51ce6060476b433f867e0d0467a408b8686022a108c67f1ccd036e0148017047207b42aa81ad002a036c10582390a5a07b42aa81ad0bb60e1c29d82390a5a07b44c281d9009e176c35784710bba16cc7e985030c66257410886bb05f21e34298897c8a071264281809f1b2514ee2b0809a8a0712641ec84dd8de2288a26cc35309b203246ea81771b5d136669c81771b29135e68e8db71baa14746d7414d8a3a140c0a68c7a88e3135c26e8e44841720ec2384205841636dc1028dbe841708441058e5488e30e9411c852d14ce152a103cdcf1ce2081c75040e381c6168200bc0171076005c24f867d074a00a411c852d074e152a236c21704163aaa167c2cf1c8632940cb8e2e859f0b3c0c5818d19e90b3e76d818f19cd08567808ea7041e3752071c18102ee38ba00bc0290d9608e42968f3d002e13c43508785001a010c17e8a3f08da248c09186ab1f52136412e82150e020fdc0718850842b06842c18215013e0b3a236c6a10a5a14fc2a8870107db2a343468a8a802f00a4365823905fe3cf42f383ed1e42248c18284710202005c3c6846c802f005c2c14101849212dc2b081ac802f14b40d08215013e0bfc79e82fd059e))) (q (ReplayFast.packedGroup 6 0x5c2ef810d0afe079e05d8fd2821b035c03280a90102005c2a78143021a15f40538fd2821b177c2b184eb0482164a032c0d7002e13ac040854f028617840ef8fb9000e163435b835309a6149c2858065002e02042a781df0b1a126c259830514a6030c0f3800d0651035e08680d7015211320fec65f0249035e08683e1089902ee05d81fd1d8e035c67941fd81a6035466a410d802e178405480810b7e15fc0538820817735bc06b8c7a814f153c0d68093018d02461a48360810309ec00b80a70fe604340408737017502060fe827b002e029c3f980910bda00fc27b813f0f0a0aa41ff8773003601b41f4808083fb043413d8017014e1fcc01f8091054a2d3405d41799ade353c0bc8d80821b0244277801704f6024405384f7027e09642c4857301eb0c842b1874b08ae18ba05dc14704ad029e07a80bb014e024411a804681eb02ec053870704ad02f634982b6817702442778389002e09ec0538091070e16242b98399002e13dc09f80f5079e0d6c401846508e218bc045c62701161d2a053c09103fa029c07c84ef1fa63f5c05d824a814f07f400b827b012213dc09f81e30bc61e142b1800b001a0aa411686490f1a029c05e87b7021a145c37640a7814e053c20d41fd802e09ec04885e10bbe0d6c0fe8fd3046b0aa407a41fd8bc2177c1ad85630b6604fc2be856b092e15fc0ca83fd09fa195c2968043145e08440fe82a9037208d2041c03f0105065627b857f0f0903e607c81951cb50e66130864318650e2e76283851d8d0e1e0488017070e09ea1c4c01704f602440f1838789ee1e143098365808630ca116c4f7027e15ac20f86130e960954323842b0a2e33a467e822c86c33b342dd8ec88693170c2e78f00832b03e40ca4325870e20aa166c83d1b3102460488325056a0b34211834913de089c12542cd856a0b341128986859b092c4c342359caa05e474b4195832a32e2108cd2b1b2210146cd41fd83fa08d438586f90ace06e42ba40f581ea32e473381911cb502ee38880d104210246192827b002e0b3404880bb0b7e160c39b80f91e3232e40688e5a817709ec00b84f70afe1e1401f8043001a002c192852d03fa024416685b3186602ec131839f075620841b083650372034466543659b32353c6ad8c7b0a8a1bea1b0ce5b1d163b3466a85450a09024600b827b064a0b342ef80910b061cdc1adc46319aa35bc0698ec68123005c2ef856304f60c9416684f7027e15ac2bf87850016010c04842cd828e0b347fb80cb0afe13dc2968785045200fc72d8cd51ade03e406985df1d8d07f61258711037207f21acca4b12d50c96192801704f6078c27b8785147e0d62048c49f052604ac2428fb301210d6600b827b0bc61fcc053814f01950d5e0a3898683fb39540fe8eaa859b051c0d042b5859a0ad21a8c3510b82174476643519d8e170c77e419f8e360d4424f8483033d0d4e303878a86a3163c2a6871a84f709ec0a8434f8b260c76154873084f709ec18e853709310cf67218d95037e3a9a198ce3d1d4206fc6c7431d847214b400b85e304f61c1c4f5889d108a0f641ef83cd13ca278c5f689e684f7054413d82a906620bf4342831c866339ec72381731dbd09ee13d83258e0e261a18eced51ce205cc71e431b8d22293a166c69310590ade47c868b11f90ad652488fa854b14bc042427b802e05442f0833e824308c40548bb91842396c711812101c5090624f82408497396c74582091d99090629183fd1e5108ce76387391ce908c61188e5b1d663b22054c0a90a02396a032c38b00c9081e2868a6c836b18e40da420590660d2441682250369064e0c98ec91d76065c66a41f190660d2441682251032388a0c3c1871c4633540c78ec883d3117c4e34185842e3b0a0aecec506863b22051c0a302ba33520a7c14f040d04061678287020105f625a84b7089205aa0bdc249096a147a041c08303e905b617f876d1b9505962b284a70ad1032e46286911181031e06380ca82bf365468e8b5d02bd05762fc8ec6829f053c6c980c51ba5053e06980cd1a3901562a180550a11051e0f8874c824318fc32280551a7a021207cc14702fa05ec67a40f581ea05ec0bc8ce681eb33540bf8eba81c705cc0b88eba815314040a78e22811708cc3fe407789f61922032c3bf07e1013e22c845b14b1011e4308364808b081429889ec805317143ba40259cea3b640c08ef8802f00a403b8025002e011c0f680450a2203ac2a8816b16da0a9c315806300c2013c22d80e2809f06141208440808f00a400b8c2b008b005c01480250aa201dc2d085b7050628d427180610c5601141a8835908de11f41cd871a808b0fc454883f28053022c00b8029101e00a40458017008a0bfc2d680251076218403b823b0366019402787490b621fdc07183e503020cf40548eff1b2a375477a84e10712011a032c0290116005c02286f505fe16b441d8077004a141c7b385a9099203d43fb83dd06a20f9409080650b920bf412582050d162a32032c13f0086099c21f80f900c903d628385a90aa616b437a8f670662116c2818a3f169a104c1b08a2b082e0e62022c02905fe00942d08045002e01dc04580e306b60d44293845b067a00a411d81b310762184278813f01ea192c31382330a7a0bf429f85c902ba01bc421819d19ee33c415b8c7a82bb1a2c46340f58b42) (q (ReplayFast.packedGroup 6 0x160a01dc063007a009400b803b00c2178c0a78064812b12d406a40659fa6106c2f082390a5a019404681010cd1019606180f5054e059a030c03b00c600f400b823b03be078c0238257008a172c05e818b02d900ee031803d004a005c06386b702823f4c20d81b50a9e023409c81870a1a13ac51a84e30e1200ec195801500c210040d8864101fd018e01e8025002e1444032898f012a175c031832480cb009428880170a9202ac01280eb007a005c03285d30baa028c15381931fa502ae2eb85a88137048c16840958a9216a42c185d5014500f600b80ab004a02542f1857f0bae1784296803d029e208406585411e4203240614095802e02ac2bf852d0ad615dc01e8025018e025441080cb044206d46e38ecd01360612055c03d004a005c10382b500c7031c11d82ff089a078c167403d802e00f42bf80250282125c2b5857d00c617842eb85e30156053c17f86570d6e0b3c3c68121114622841de83c31149018e00b803d004a018c51a84ee80c715fc0058015032a294c0a8403d804a005c277850d09d628d427185350016006c0318c2d054e116c01e8f3f0ae215cc0cf8a2a828f0bfc16741218e621d2c352410982821cc43a5853a81f30a9c167804681eb0cf43bd80bd018606fc0c78dbf0b9611b409b82870661035625f859281930a8c0b340bd817a391a01ec1410a1a14d422d803c818708543d88197031a172c0bd87d9017b36bc1078e1281571a84277404f830e04dc14385a3009e371c0c48dd4814f0c6c4b4409b821a19a204ac51101d60d1c4fc40839b7e06fc6d74065804a005c2a482b280a7029c63d404f809e1da4766404f840607fc7774045817a0d7201ec4d5086500960128017007a15240278065012a3cfc0228053010618a42d44045802e00f4012804f008a3cfc07c80d4812b0194022804f0c66009401e80171e7e08c40238151130a16bc0d985890b5a0ec406183b5012a026c22d823e8137283c50e8a0517320c3c0844065804a026c027806501a9025604a85d10b9a3b2204dc065008a013c0128017046203e427b803f0f0a07840a384ef04ad025676385cf1df1011601e8025002e152402285a90b5a0cdc1d88065009e0254055809b01a902ae0428b4d08b601041af4045802e00f42a48025009e019404a833f0156077c17e80448157009411d40a7999606fc652409589ee078c277858c80cb005c79f803c809f005c01e898f004a1134027823109ee03e401f878503c22d340128356809f11344c7823b03c60cfa012c0a7002e00f42eb806516a6160401280950af617542e9804e814f019400b803d0bae174c2bf85bf046203e401f8b4d0049013e2a482a90c9202fc3048fb3092a134a012c01700ca029c09f803d0baa020405587730bae07840a385810afe174c15481f5009e3f5c1f6802502f20e141a040ab802e00f42eb8065014e07840a3857f0341029e00b80650afe00f42e985d7046216fc319858102e206cc2ea85b30552192430b80ab17323f5c26b80c90212029c0fd83851ce902ee34687f880cb005c05d80f5007a005c2eb852d133e019405dc017007a02ec09085d70baa174c1ad80f91fa5048605d8017007a175c2ea85d306b603e427788208177005c01e85d70ba603e42ea81e7007a005c2e985d701f214b42ea85490aee15f44cf8f8d0176050c3d388211146125c3a5865706ce2d8c45083131f5504266c88e731c7e147477a40f589ee0922071c09f1499035e24e8bd481930e2c6b7408186120c2c1dc403d802e0204046803c80b7153c0fe800e807b00f40648231007a016c22680d589de011a064c0170102077c02d823a8153098c1308c32814f35bc6a7815f1b21016e00b808100b602360f084f70e3d016e046801700b6160401e85ed07d608c42be80811fa60214053408d8102005c02d857d0b020194054405b802e032404081b300b600f404682310b7e18cc2d98fd301aa0aa40a185a707fe1adc3b940d58462035416680d701a205846a740d7994a32e40a68cf481ab08c472d8e23029a3b22064c05b007a023411885bf002e02042a7834e811b005c040854f00b6077c2c98fb90bc600f40468109002e02040ef80a90ca6294a054c081002e3ee42f1803d0136053c7e9408d8b7e143c26c858280b700f427780170afe016c01e85ed01020234296808b05ba02a432f849f02462dd2054c0170102153c2b081ae811b14b401e808b05ba08c441080170102153c06381ab081a0ebc1bd405b802e178c040803d1f7215fc1828a530ac20eec04d814f1146229c44e88a5078a023201ec017010200f4275801703c21c7a01ec01700b603240e580d701ea162402380a9087a011c014835104660d7406a80e30242150c321803d00820c8c517837281eb016c193801709d60324040854f0b16072c0a1832106a203d42268237015208cc1c2854680931224339804904d5072e04080c9002e077c11d40c980b6005c06b857f0102177c2f082a5019105c6509868d1419038e72d80e31c4503262df8583015208cc06480d50b4e371a086c2f50355035e00b805b00ca0202054cd6f1a9e05c469c40658ac2294a02dc10d00ca02a406b808100b608b2045cbd31842072c5c2405b802e011c275854f02860f3c06380a70b120fcc1f784650a4e0d34250803b0116016c220422d81760f3a086c0650152) (ReplayFast.packedGroup 6 0x54a030c1310826024432b848b03d21a3446380450472115417b83a91fa61f143e180610b6a038c38c83c1062107a6346888a83cf002412b831f03c31a4c58f410b821604744a54157820a0a640ab806f010a26244d58ced0b0226ba085c911111624dc176810b12ce054c5f8842912be0f8c204897083bf226c0ef82d711ad054e4b389591222222c3438936826307840988ac3138e25ac0a988fa826307842c186cf08a204c20f0c6910b06187c09281e70dc2078431e41e7820a1b5c4fb85be83c30dbc0d0415383421bcc2df4131814e03840048131063e054a0d7c2d7035e04ca0a7c7e305ad045e08b888f05de053a0efc8d705ce231a0e9c22519b105360a681cb812220220dfc62908b624b20daca3f169906be54188d30162269a0c4c68b0311056e34589c4822f0bc40a74091822e056c24f8a470afe19e432e82390122098c3964167891a122c1fb41178552045a07ac0f508c1045e08b846101ea045e22682b5012206140b3815b052e06bc4b582eb02063dc403785190dc22cc436b81170886186a0d7c2b5012206140b3811d035e05b20b3c167052e11340aec1b50d2625bc0ae8b1c836b1a6c18d815d046d059e0ad858905fe059a0c2c0bd030a2b920adc2a902b616fa0bcc0d302f1056e154815a8307040c1e38c1f17061b4c20c811682b70a5c0ad8183139e240c4b98b3f020600240ab8b208307056c0488183036303844e441838d222ba447e818312d9067e3d0872705bd056e34481e90d9e160c0cf82a302b606820cfc0090546067a0d7c2a3154e06520cfc5f1014e166c0984195820627dc788812e83271a444a441898d1a2b920c3c8fb12d62cc45108ae7138e0b8c28c41858d1e2b9a0c1cf7102062c320bdc66d1a2105e651c8ae681230bec0bc80910cbe048c2d541798e7602420b6c31b06b1059e33c826303dd057e22586f6818f031c4b441378896102a048c2fb054604dc15484dd05520bfc0af8137012206840b0815b8b061a243798ac28123265c44b89a10dee08940ad82ef0886309c0484161953e2b1437988fc82bf04dc154861e80c3233c474806111c105760818156826f04dc15380e10d1a057409b82a7052e0ea408185830b7e055c3488b2082bb04dc15385f0826f0a5c346813702ba26944fa810307522ae44678157891a055a0aec1370d1a05744ce89810b6a1c6412287351135057615485830342051c2df41378d1a24f434689110d1a0a5c49b891f026e222a0abc3d90ebd053e45c82f31121053611c8028824b0494561414788a204e61b78f110c2104de312827e82631a3459041258d122b12084c69f095d0406138826d04b6105207fc1d31d8d03e61f480e281eb1a4434989ca81e71a3434989cc81d7197c12382f505461b3448386e507f6274c53a856b0249038e352852f0d650386348845e80f720d478f84468097012c03d40dd828a333a06ac6911199034e51c868d15dd029e34680a681a303a427b8156819b1a4c46540bd8d2602f2065c62505de23da064c4b702aa15ec396406587b20192063c5b30b9103161ba87e0809b060c02640c3933e2d541d640bd8d222baa055c69315d9029e3488ac88147066c54d4091984a1d8a032c48d013e0372031c3f509261b1a02ec2e3023a02c415d8f150841015e29c844680a73e0c3bf8648809f0a6403a85b50e26045a015c02b01e500f61978f6b026100ee48782eb129100960128d61019a345a012c0c501a6370200bc0250076005c02e8a3f00f9005e01d8017007a0094029804f0bae178c11c8f39096a12fc28a85930f2a02fa027c053009e009401d8283132a03e40144053809e00ec00b803d1f72009414180570bc608e42be89950a5a014c19e8845068a018c17f833d059e1f7c410863b14420f645084063854e1ae41678a0304160f644504057809e00ec01e80250506015c0a3844c80af009401d828309dd013e012803b007a005c0f18750807b009401d804f01c200f2027c025007626541518301004a00ec0318fc500ba28d42f6899500ca16cc1438683017e064c0a883e707d23f5c7e981711ea2038c027882900ae2822032c0630076009400b857f095a1d440a8406380c6009401d805d132a28d40148047054e064a031c02500763f1402e80171e72265451a8513012201942268987056a08940318cd480cb0a9c324864f0ce619d466880b880c701bc0534061891a1dba02bc05702ba03446ca405782ba0d0c41f404f99ea33546658cf919ce33c426d81f6807b169c0a8403b8076009403180170fe600f402b8041005208e402786d900c1018e012803b0a3e144402b8a35007a005c02081a10b7e160c0da8225011a371c7668ec91c46085c0c68ec305f63aea020c51f0a26015c51a8137054e14ea01ec0250076015c00b803d0db21fcc020857f009e018629687d905fa1a141984041804a00ec01e86d90d6e015c51a813704fa005c3f9823b03be01042268987017a08540c682ff0f6101061538108807b009401d8057002e00f428f8a350a2201042bf851f096a092402b8151009f0c5c03e4041812211341028987011a013c0f8403d804a00ec02b80170a3e09f409b8a350986144428a810901c20a1c14080850ac201f422d81510362010452989210e1a0d7c2bf871a8077005c01e803b00c2160c01485e3029d018601e803b018e)))) (q (q (ReplayFast.packedGroup 6 0x13c17e8294807b024401880630c2630cc0d98665002e0b7c394871d1e7622ec2c284130e7e3cc47a28633060202b41398cdb085e116c232823d04b60a2401e808519ca2744033829f029238ca056c03101220c04031849f19260bda01ec03d07ae236c1e988f880c700c407182b5036600c4332801705be1ca437c8bd10192018c04880f502da079408180ad04e60d1c4c381090162030460d86e10dae02cc17e844d10ca01bc06f811501de0e4a059c063006202b40608109130e0d1c139816d01ea0ad40d98665002e0b7c39486f9093e03245a980df0e8619e433e80cb0c3233f413384ff1f4202ca06fc5891e1613fc05940c1930e03d421a82e7017902ce0588c1b0dc61b0c38280c116762c642ce822707b6087406f806f1fe502b60188bd10192018c056816d01ea0ad422682990166061a064c0c90062038e21d849f047215fc41b80ca819b02c440040c9819203d2027c04f0cf10326031869102da0ad45a380c90899032e0318031150219f2031c0311082018c01883b316be05b40f282b5130e02b437b844c80c700c4420816d056a261c03180f48193065408e844e818302f422886930c2a08da059c00902b902b60668ac280c7040c22689f70da6014e0608a62809f078c023c78301d100f636280e2806300c4048804f007a011c4e7889b133a2444209806304721ae407d89b900a6260404283f90fca074a031c03d008e03cc4e44047807a013c0188091008e08e434689c7112e1ae44d6890d00e2265c07d89b508262704029897f010a0c3c0e94047807a1a340ad403d809e00c40d98017007a011c2d982390396018c35c80fb015a067c34e40ad815a02cc06480c10eb2104c23481670ed62bd2064c10314c63dc454340b388a2077c47088e901820f442468f80815b052c4a5893712a202cc08e822a80c72cfc4818aa50d9e034c00484510c2a2c82023c03d00c6032447e8a9f167a02c44b680ad15d204741738a45026a1b8c58186c3020e011c58d806f07b63ec2064c063007a2c1c22880ad008a095c00481e10d2618545764063807a013c5a08b3e807b024401880170cde19b4333866b01da1a3407c8103019608e435c8a7503960b840d786df0dc63c74361810b01f6104c064810f023a1fac01e8a8b1512111c54b403d816200f478e8063088e0f546098a1a80c73c7457c8a030896018c11284070702036201ec0b1109a212c1fb8af100c601c401e836b161602140b8822501be337c67083c10ade18243d1410f95aa2b2c2238adc81f708e40e586b9093a16040dd81ef01f60d52085c8db08a6104c32b8407026e111c18680ef11c63e842c08766819703e4081868d01da005c333804504ae02c420980ad168e06240d7811d0dbe1b8c36180cb008e1f3403780df01b21a2c58b8b2f06fe018a065c0ed015a1a3407c804502062d1c0d786e30d861b7c78e841304ae02c400b866b0cde1a2c597844b17ae0f040654107893a024401882570212011422d81bf0efa011c3e6860900de037c1e0858710ca0bf45a9405785ae015c46d40f98d1a03b400b866b006203e411c86b90396052c4a28933129a0474522803d08261b7c4ad89611e3a1024223895481f31a3406340ed802e199c3378031009e053434688fb153a2b9c4b580b1023a0b9c52286e30dce1d1c36180ed160204d459d8239065e2c9420480f881db013c34688fb00622a740a68ae7148a1b8c36186e7002e0474058896b0cce19bc014823901da03e658c85bf00de089406f80d906fe11ac5d381b5169d03b624e85810e8a03ec0dd40e385162bfc1ea8b1681971f344058a1e816712344ac40ad8062024417a8865006203b404882f5024629d42e389070dca0424087852b0349013e319804f036200c4319804f029a1a4447e896d15d22a7c058832d1445013e31986970f921a5c0188633029a160c51c81a10162183419685be806300c40278ac5119e26940048ab9127a2ed423487590182298c53f404f806204c4346804e80c319ac00b404f919226840488a7b05e602c449c8c1b0dc61b0c34588cb047229d417b804f156601844f9822510150186413882507820f540718aac809f08e42c08409079210dc55d80ef01662ab2018c061006227244b68161144500c608580610262054c0488a7505c208e420982f70062013c05689971382057c4bf40ad815a2a5c3798a1a815b19540568a0d13d61fe43fd836f0dbe1b9c00b866b1e3a1e7c22380cb140603e450a40ad88960a6403786f30c22005c40b810715161b540c18f1d151e19ac22380f91511013e44b8657114e112c46087b90f7604142da804f0e32236c26080f9028d00c6091809114ea08e42098031093a160405683c916a610dc0f781eb14b2099c0aa825b034e0b1c1cd86490e9617ec23e85230eb9054e030815b0216011412b86f3008d051e460848f11d5042e03081310216221c486841312c224cc32a80910fa61f3c11c836f002e19ac36f86e71e3a1e7c065895b081203e4248410b818e0186085868d00c204c40d9889b01e6005c16f872f0d5a051c4dc859b1301051e20989c3091608e42d9889b012206cc1be858102ca10dc0ab898082171a3448880618262018408584510d1a051c17b845503cd051e346810b00c20ea40a38a8d0b363f5a0a3c451028e0c7c0b8410b8262104c346810b0752) (q (ReplayFast.packedGroup 6 0x3a82026c4db06860132080c4590c2e0402011c1b30045061e0d984b881bf06cc06f410183660402018c0310a5902560d9809482fb06cc0be405b8366016a086c1b30219060e0d9866880bf06cc02f40c583660312043c1b3010d05d60d987a882e706cc529417183661c520b7c1b3096505b60d9820082cf06cc402416583662d52003c1b3000d05860d9855e82bf06cc124415b83660e9a0a9c1b30609003e0d9800e829b06cc5ad41498366096209ec1b3124504de0d98680811306cc044413383ba14b2097c1b30f09047e0d9823a823306cc0d440f583661642077c1b30b25030e0d981ac814706cc2c6406385ea1b9202ec063005201744658063167a00c42968869002e0b540858ae480bb27140318b3d153600c429688f900ba2b943558b2f09260bb40588969020a04cc36f8f1d0246088c00b866d0cd604dc077812b093a2c5c2c8809f1af20bf46d04069806222ec27782a901ea080450c406380c601a405181190186005a08cc069093e018c018811908063dcc25941198062127c034872b0291030e03180310a5a0eb42a7858f100e13cc6bb86710c6a0c7459d40a39f3620ea034c0310a5a025c57280a300d102a612e825b009d025e091873b172e097c2cc4069806214b4002899f05fe018c018800503da080450f852d10d225a40288b3b03f20a7401e801703aa3842028c7310c2603e40284063938a018c572896917a22cbc03482970546287c46582e30a3223e2034c969138a040c0318ae5023a012424d80310a5a0c0417088f9025e1b8c3828a9b0966066c11180b1023236ec2cb8a3f017e2fb457f876100e23312031c9690092126c018852d0cbe324c0918b5f1676271446588f903460a6c54d8223016230746e2828f017d0126018823a8037048c08f801a80770014018852d075a00ec0248821089a027c2be8a0d0d222842024c0310a5a005c0ea8005039e2f2c1d6899f0a9e0b6460b81ad021a007404b809900c6127c024406385f6305a01dc0310a5a00144cf83ad0a9e00ec0868bc28077001401d8069074610e4018852d000a018a034c005006214b4334899e80c715840d180c28077138c018852d002e075400281cf1c02267c1d6854f0076068c0d5403b806214b400b81d5039e00144cf83ad0a9e38840d6817f002a003403e8ca0800b00c40a984fb0f0a0034124861304ba099c0548f3d0cca14b41c98b9716aa005c0318069013a0bf4002814d038600ec0ad409d813a35ac0db8d56813b073c0e18e8680d300c40a9861304ce13ec3c28b9700c605741248017001a0e4c5aa802704ba02a479e852d027a0ac4156815b02aa057c3e8891b110e01a41148e891bd6355401580e5013a1e4a0afc03102a613ec1248267002e1e140068393172e2d542968f3d0152184c12e806302ba0ac4156815b02aa057c6aa8d5903221a4448e415f8062054c13383930a5a184c031831b0d2215f44a7415b8cca0bf4002815b1ab905760c98944807700ec348843482b73abc0b6857d0bc617841b186231d610536018852d02da178c2f0836302b6036c0cd814d1ab9018e018815309f6092413380170f0a00341c98b9716aa009c005861304ba02a479e86650a5a055c17e800502ba070c03181131b0636146bf82af0606039416d8725011e02e468d4063806214b40e18d271a5234b4158806302be34ba0aec03116aa14b40ab815d022637b46f882ad00c637cc0afc19712f105760188b551d363a6474982ad00c6061474e85e3068602e41b1802511a10016018852d02ba070c6648c97198e333413a82ad0009057663b8c7318f231bc63e82b104ea001600282da82af055c0aac155039e06dc639415782ba073c0e1815682bb16e40db8d590226348a0adc883122a01cc49f41579d12044c6f5415598ea070c6624153806219e427b83650f09013e252804f145e08440dc8def080a3a8a031c5e10309013e02780630c0105361568d568293003c1d38676824317c430f4013802604820a3c0130f0d04d600983768263004c374412580260a4a08ac01319d1043e00987b68217004c0b7410980261492083c0130f1103ee0098bea81f3004c67e40f580263d5a076c0130eed03a6009836881c7004c26940df897a2f02068c1db1c6e382c0bf8cae8197075c0658ced02e63302065c18b02ea39ba064c0c903ae320c0c58d88819331c4698817f1a6d031e0c08d30816706340bb8d4c815b02b40c686a2815b38140c08e2e814f029c09240ab83ae076c69b407980f21a3405540a5969225b2040ce1f03aa359a03cc18915d101b658380c68047197c1d3402183aa386a009c0810026008434680a510f900860098081014a21b200dc2a304a5004e03c81090026008c010801b00621af4036830b0612125434f83bf0baa17740dd4081810202cc018830700260c2c26484bb0f0a02b42c9858d093a178c1ca4081806213240108081035a06ea040c0b30062132401084bb0036164c05c80808167008c0188079099a22ec15486130166094c06840b38062004c25d829505fa1e1403c8021018614b2056c4c9004206b40f640919daa38c40de8e98810301b425783e70101019e0338d1303b636ca033c1d703aa347a031c1b71a4610146af404f839e070c6f584051d1900f66998d59031a358a018c06300621d9403180310122127c3098c93007a) (ReplayFast.packedGroup 6 0x54075809502d61e3a01bc2ff003700840a180310072127c00d80d1002a00340768267005b1cec007401b804200c42a780390036127c016871709e60c0439d810d008d00d60f0808a805b00e400d80510042006c01c80d10132024c01880170aee153c16e8035024e080c24f8665028600f4155872b0cbe103408386511e5e0b6c39486b1006e3e3431d856100762d0c19981f916d22dbc5c6802d0d320d0c0254037807a0aac00d80390062005c332849f00420c04068809905ba10342a78035024e0b6c39486f90aee050c08382bf0406021c286803b16e607645bd803716fd006e00d8039093e00f4132872a807b00840078030807300f4018802b0042153c07784f30ce213ac0308038807b0344010401b806200ac16e80210a9e0bec00b8035030e03bc27584f309ea077c338826f0cd6006c5b0803d039e07547128de7080a0aa459c403d802e19ac01884e905520a8c49380a68073024c2b0817d087222b450989f11302027c103403596ce127c5cb812b0902059a015c0210a9e00c427b800501dd00860108151006a098c0108151006a00c4133825d002e027401c803d1a46355427b81d302be05540ab802b0322246c35486910e420a8201ec021007600d401081510062099c00b826309ee00fc01e814b013e1a344aa403f806200fc0a8403d9116027c4ac4039806200e40db8016807300f40108151006a09746b580310042054401a8267007a34946b784f701ca098c0e98069012a010430b84fd0b2a0c0c01c815f02aa16e401585d90d9205fc04781fb1e723462034c021000a0542020c15104c60ac413384f703ba1aac0ae803f82be055a01ec0310386005a01ac031004205440f4802102a200c44a084fd094a013c1fb8657013e00d417d8189000a005c151866b125100d6010803102a213dc0978031004205444a084fd009e195c1fb809f094a009c01f80350b7216546928c7501ee24642728073062a1b4201ac031045224640ab8016805f07ac0ea8dac804b0cc40e1820e804300c417f82fd002e0084012809501ea175c0178041041d00be2f185e10bae16cc27b87f309ce07a4097836316ce002c51f809b02d600d40178d48806b00d421a82af13160a3412e864901a500d66d18c7d1aa2082406d40258042005c17e82ff006a15ac012403585fa064c010801705fe00c4002820f086a00d4157803d0bae01063428080807b1c5c39880bc806b00c4003803d12f1009601880f5000a083c04b816d029a12dc0348533030a1134157803c8043005c01881c303aa0bf417f80ad006a008424f867b0cba001c32480051c2a03042eb8040804302b401a82ff002e00c40e182fd01ea175c2f085e30f56008402087f3025e28fc2c181a1004a3232010c1c303aa13dc27a8020806b005c01881c30002075417e82ff0246064c04d8a5b083a03d423c8b67000e175c2f1819f03d200861028e17010200844228035034d02b617e803109e602b40918193083a03ba056c03105fa13cc0b0801703860bfc08f85e100821fcc00281e9025e097404a800b02d60a344c580c6808300c408f81c303aa0bf417f81f11c2a00840f38979019a02b404281a90082275c0df8dac818f031c6f88e99199a3a5412186c90055084e2ca81b9039e3a8a054c0a902a107ee0fd8d48842316540db8d5e83f7352c0db8d4e805f358c6398d5f004a00ba0c4c18903f635c2107c3311aba06f469d420d85fe0542103c223107107865bd81c916dd07060e081e103aa081620886370c76394a0efc1df0061080e10187c703aa073c71042039ada36040e48d3684033b1c0ea8e2683ff04bc01840818102070c0de8d4483fb288c16a89fa83f7073c0db8d5c83f3065c10d41cb933a0b544c940cd819a06340de81f0819b03340e181cb032e31c2066c1f1032e327a05ac0cd132e02d44dd41cb839636020fbce4d1b42075477641b1836217fc44d41f581561abc0c6819718e20b3c0ed8cae818f39c40e18e5680bb0e4402e8a0d07b6229a059c00509a102b605680b303aa070c0f881811bfd02ce0e580b3018d020e04181ea83d313dc021812e815702ac3ed4021867a00840e181e883e338446ac81d51d2d07be6278b9503aa2f6a0f5cd171a2606f468e41e9837a35020f3c03103aa070c3b841e382a60b140ad41e183c236a431b8d8683c318d452041df8ce218d47c641dd830e2d120eccd991a8a07246bd41d39ab235b40db8d80815702ac6c481d51c6d072e6ac81bd1a6d07063cb8edb0c6a3b820adc15302b60a1408c413b819204ea010c0211ac503462a7811480cf019c0ec40cb8e762e5c12f87908193032406580d08047127c011867c81f336f442a8dac809b12fc26380f8805f00bc02640c5818a00c2086c10d00610456061803080a3184c33c84a901ba014202fc05f006103e608a80f90cf906fe3da88ed113202dc46241b588e60b4a0bbc753036a329c67f8177197506d6109820d196506ce48583cb121106c63cc865a835f139c1cb839503161214295419d8382067470881d71d3d06760de81c51c6d05ee0ce866b02f504de0a98137067106b664a8c85080a323a07dc3710af203ea0d5cda503a235d20d4cb65017e0de43778652834f0e1428d41a5871e1e020cfc6ff09ea03ba0cac44516e216f20c9c65f0135062e27b812f0f4906267618d8f0372))) (q (q (ReplayFast.packedGroup 6 0xc417d81e902be007c0b2815702aa029400ec02b0be201b4004807f0fdd003e00e81510062003c01d401d807600c4007801c802300c400c84bd098a050400884cb099e037c3ee87ff0bae178403e87c3115e00f403782f902ed007600b803b000e016401882fd05fe025c04c82d513920bac00e4099800e00c4418801703fa01e40bc856d0bc2004c21a80850123392c04840978d1a00ec0038097001200aa04bc2fd002e00ec0038059006226a404d801c810711a404f87328077020c01d80970131028e4e78911053a260204cc0170062026404d80a30d1a0bcc4d440a38d1a2a1a04dc2e905d6072a04ccd05027a010204bc2fd006206ec09e8424810f021c66f4095812a025c07f8d92812f076c0d54095802e3b440e78da4810700c404186790dfa0e4a041c023006100ee041803b0062025417e80838062020c09e84351a09020e0188435008101a6562896d05362cfa02fc031093605bc02c405b8d4a14bc22d816307d2043c27c864880b3001400dc15103da15f400d865f00a900be0f58083038600ba02ac2fd013501460b88132806b0144535403386020aa40148007004215e4180826100660a8c1548bc51e6a03f4338803501d2005c2c180930242029c2df866b001208a40378b3f03be0bc402a8cd6804313cc133815105ba00d42a7804701de0084062805904ce011c0a8854f09e61274077402184ce008202cc2c504ca0c02028c0510392073c69f404784ce054416e8675006a016a01bc2bf0faa016200ac425006e07b400a81f3002e011c094815a802b10940f6815303e6005417f8129002e09ac1648489008f07bc0eb81db16dd00de17f8270802b11d4240812302b5000e3248015000614a42f2879b037604bc021826d057e025a00ac0150a52176c0dd84250aaa05c200ac00305fa17aa001c0dd0a5e148c29480150602176c2f281690146052409784e7008604041cb809701d200dc001820b12ee00ac04f8d9d1b420e0c6cf40038cf2000c0bd8a13115a0f5450440378146139c1cb8043006e0264034805f02fe011a02fce7f03b6354201bc0a309ce010c0068679002e048c168805f026e045c05581b1125200dc0d640ab82f619ac33680db019e3792051c04112ee021409d40158a5218ac05181ed087e10c41488a35048e005408c40a3825e010c1368247012d02666c18ed503b63b8a04bc4f1025e002c04a8a35025e003408c82fd08621d0204ac13d037500f601e8cad012a1a9c6514095831e103a049c0e10c7900e601c81ba811f153c051408d8262001a045c08b063205640ed825081170cd4096408783a2076c63a40818fde0ea4501407b914e0ea4446407580f601bc03a88db0752225203dc02b0fce00240d9403d995a063401e40738afa001a034cdf919de3bc47768ee91286363a02bc25f1e69007600e833080a308046ba404d84260842025c1e909ce127409581af0bc61d9a01bc06f006d011e63e81db1a0101060fb804103b6075c69d40418d6a38f201fc00d025d00f60c08197193900d601a808b039e07545e5403792a201cc48f402b806e0aa40158037000a22ec4978051003500e62aa85e8805700dc154803d007200ac01dc2fd084900ae01b80450296106c7e9803d002e00e4018803f053200ac35c8865010a17bc01d80751a02075c653403f815600c201ec039007a3f4c0a58031060206ec2ae813d05320bd4015403d806e106c09f803b029600e47e9803105fa341409e8f2102160d2c015403b822e0ba4179810b112500e60a580450062001c2bc849d007202340af81e9002e06bc2f181568073001c24e8037083600c47e98221029601140198039053200ac35c80850bde01d401d8ca105fa17842eb8e4b0d0a32c201dc18d00760bf42f085d71c961a14687403b80620c043268b5103c500e601b8017000e0114018803b03aa080c022841b0bc2178c2eb878d0f2a00e42cf8d8a8077388417e85d71c621a1471c403991de1a3447540378b060ad401b8897006e221c01d88c9005a234c172803d11d6041447d86210072230201ec02d11a61de43dc849f009a04945e886570572169447180070cf219f42fe8483112e1bbc02b403b806200b401b88d30f72127c47d8621110e0a8c44b816f118210d4081803911d60ae40038821000a0a740ce4039823a21fc05b8bce806f00b4018869111122354228865917a2195c245803701aa0a8c44c8fc705d60474684819b0dbe1c8c78e82bd047a001438740378d2200b446a8bd10cae196444487bf0c4a04141728037057223b424583f508a2226408e8d090852053c1d086e0806f00b446a8bd10cae1efc24f800711ce19e433e85fd090601ec44c88df023a04d40ca88ec805b0e9430180068057232434688ce8003120423f846f05fa04ac4ef846f090204ac01881e9027a00040158c4f038e2e12015c1c503862e52012c001004a2e140db8b7a804b070c0dc8c208043003c0a8401d804a38540ea820e803700c4007811f02a1001e01880210036001c07a84030059001e00d82fd003600c4010800f006e05cc006812302a600ac2f1854f000e3ee42b08017007200ec3a783630196005400e81110bae178c1dd8007012a061c077833b09e61cc413881c108ba18c409481bf094602842448b9d03aa2da201dc02100621aac0074039806e00c4010800f02e6) (ReplayFast.packedGroup 5 0x6a006c049001700c401c84f1025e002c0128001001a045425f816b0aaa03440a48005002e02e4045825708363f5c29782291226021a01cc025000200ec01f803903160034068403f81660aa4018864909f604bc062849d095500ee0128001055200c401d830105ea04f201dc031004a012c00082a9000e00e40278183075500e615480310072192401d84fb007d013e003804b000200c4273846700ba0252025c001055200c403b815e808701c404040258062009400381e900963e82012c001000a06ec17e8009003a0b2a000c0250012048c0008fdf0085011659f83a9139d010e0188009009e0094021812f00a2139c1b681e5000a0112028c03100c605f43c7404f8062139c012836d03ca002400282f5008b16fc2c181a1014e024c09c81208003002409480011f4e0bec13640258012048c002825d04ce098c095801b0d563e840da861d000e0092021c043000209b2012c03100020014180855d05c20434012403b822a06ea01bc1b10d1a02d2012c583002e06ec0cc81a10126029c11180b1090e1b8c382821904ee35ac0ed8eb88003002412e873b001209341238255000200dc00b803b003a097412d823d055600c409186ab02560b6c0f2849d0e521c9427e86dd004a01140278d891b1a361426f84050c0a1a44599404f83b6013c77283f6809f076c04f8ee50cad01166fb81db1a5100960128068806f00c4180803703750096018821f01462ed43488b2110f621dc481897317ce0194041806b02261d6c057811b01cd00060048001000e095412d8247049a00c4180803705820b0c01281cd034a0e3406b400185fa002402680a1000100ee12e82550012091c126803b01420114027804d0003048c000404f802e19ac336804500120934123825504ba00ec00e80311dce36ac78381c31d6a3c847428279014d013627b854f00a1012e0918008800313dc0038a5b000200c416881750906178c2738394808b0024126824704aa097417e803b80620c0401b80610949007612e825504b600c432481490202139c00e801f04b60954018814909ce047c00e401f8c921784001401d802e0024123824d00620c0401b81bb0152055c0aa8007003a258200dc2fd1f4d003e078801b000d0026007803b003e011402687f3002e001c018804b05fa02cc00480a503fa01bc03c82d513920bac66681c318f9002600480f2808b003c01d801f00620134003804b0089013601d805f000d007e0078005003d009e48d802b0012241200fc03b001e13dc003837d0062005c02c830104aa098c13081ff09ce007c0138165009a0274252804f0be619ac3ab40598076003c00b84f7000e)) (q (ReplayFast.packedGroup 4 0x2401880150016000c00686ab0ac21874061400d8b06024c2df81a1027607d4058828300cd002e00483a5000b00240038031093a048c09580050cbe1cec01082fd00ad00160048123000e12740958003000200c4002802904d6002c01085f505fa3cd2005c5790ea900160018029002e0514005854f0062002415f83010112087c0918007093a000c00085e301f6030c00285bf0b0604842b081d500de00dc643400b80060024000803102a2015424186610052160c04685e31f6600dc05f802e800b16fc049858303420484058806f0206036402986c0800700240008031000a000c00780230e76011c5cb4003800a000c000803102a21094398808e800b0124001c00300120c040008031000a0afc134826b00421092002c00102a1000e00180070ada178c2f0800500fe00c400f86170012002c0858731028e175c30480e3085a26540c180170f1a1e54039800d0012000401882fd0122045c01b80f9148606f403a8c86801b00244bb822f05fa01ec01380431919002e00180070ada178c2f0800500e600040a08143002200f405d40058f1a021422d801306be00647ad400380120e94018800103da005c0a1810b03060bf40208977022e03242b0808516ca016c01b8066800300c40028001055200940058009003a0134006800304ce) (ReplayFast.packedGroup 2 0x10006005c0058009005a048c17d82ff000a050c0188425000e153c24e812b004219c4335802b001a011404981df0752177c01a80fb164e0f2c5818109049e00ca006c2a90005002e00182a9000600240d18028800b00041068003800a00040f68001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25155 : (runProg 6 (evenMask 217) (s25155,get4 s25155 0) p25155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u26 := (R u90 Z1307 90)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4308 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1157,(R Z5382 u84 84),Z1157,Z1157⟩,⟨Z2155,Z6412,Z2155,Z2155⟩,⟨(R Z2970 u26 26),Z7399,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4737 u72 72) u76 76) u87 87),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1388,(R Z5535 u87 87),Z1388,Z1388⟩,⟨(R u109 Z2324 109),(R Z6725 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3210 u94 94) u128 128),Z7558,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4899 u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u96 (R Z1673 u94 94) 96) u128 128),(R Z5808 u112 112),(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (R u96 (R Z1673 u94 94) 96) u128 128)⟩,⟨(R u49 Z2576 49),Z6859,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3521,(R Z7788 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z998,(R (R Z5206 u79 79) u84 84),Z998,Z998⟩,⟨Z1950,(R Z6060 u70 70),Z1950,Z1950⟩,⟨Z2776,(R (R Z6992 u70 70) u94 94),Z2776,Z2776⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4416 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1202,(R (R Z5409 u84 84) u112 112),Z1202,Z1202⟩,⟨(R u43 Z2223 43),(R Z6458 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7424,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4790 u72 72) u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1439 u26 26) u32 32),(R Z5581 u87 87),(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6781,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3318,(R Z7597 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4952 u76 76) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1774,Z5835,Z1774,Z1774⟩,⟨Z2652,(R Z6898 u70 70),Z2652,Z2652⟩,Z3586⟩,⟨⟨Z1065,(R (R Z5253 u79 79) u112 112),Z1065,Z1065⟩,⟨Z1997,Z6116,Z1997,Z1997⟩,⟨Z2810,(R Z7012 u70 70),Z2810,Z2810⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1276 u26 26),(R Z5459 u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2241 107),Z6556,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3092,(R Z7455 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z4821 u72 72) u87 87) u112 112),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1504,(R Z5698 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2512 113),Z6802,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3392,Z7648,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5005 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,Z5869,Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z6941 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3670⟩,⟨⟨Z1102,(R (R Z5298 u79 79) u112 112),Z1102,Z1102⟩,⟨Z2049,Z6196,Z2049,Z2049⟩,⟨(R u64 Z2848 64),Z7101,(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4678,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1347 90),Z5492,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2299 45),Z6632,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),Z7507,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4874 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1572,Z5740,Z1572,Z1572⟩,⟨(R u49 Z2528 49),Z6827,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7739 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z960,(R (R Z5042 u76 76) u112 112),Z960,Z960⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨Z2756,(R Z6965 u70 70),Z2756,Z2756⟩,Z3763⟩,⟨⟨Z1128,(R (R Z5329 u84 84) u87 87),Z1128,Z1128⟩,⟨Z2068,Z6350,Z2068,Z2068⟩,⟨Z2879,Z7160,Z2879,Z2879⟩,(R Z4212 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4350 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R Z5388 u84 84),Z1161,Z1161⟩,⟨Z2177,Z6420,Z2177,Z2177⟩,⟨(R u90 Z2976 90),Z7406,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z194,(R (R Z4748 u72 72) u76 76),Z194,Z194⟩,⟨Z1397,(R (R Z5554 u87 87) u112 112),Z1397,Z1397⟩,⟨(R u109 Z2328 109),Z6735,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7568,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4928 u76 76) u79 79),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5814,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3546⟩,⟨⟨Z1002,(R (R Z5217 u79 79) u112 112),Z1002,Z1002⟩,⟨Z1962,(R Z6070 u70 70),Z1962,Z1962⟩,⟨Z2780,(R Z6997 u70 70),Z2780,Z2780⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4520,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1213,(R Z5415 u84 84),Z1213,Z1213⟩,⟨(R u107 Z2227 107),Z6472,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3033 107),Z7429,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4795 u72 72) u84 84),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u96 (R u90 Z1452 90) 96),Z5659,(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨(R u49 Z2492 49),Z6786,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,(R Z7601 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4961 u76 76) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1781,Z5847,Z1781,Z1781⟩,⟨Z2665,(R Z6907 u70 70),Z2665,Z2665⟩,Z3601⟩,⟨⟨(R Z1089 u87 87),(R Z5266 u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2020 u47 47),Z6124,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7029 u70 70),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨Z88,Z4628,Z88,Z88⟩,⟨(R u90 Z1283 90),Z5473,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2245 43),(R Z6574 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3100 u128 128),(R Z7459 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z357,(R (R Z4844 u72 72) u112 112),Z357,Z357⟩,⟨Z1510,Z5705,Z1510,Z1510⟩,⟨(R u113 Z2516 113),Z6808,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3412,(R Z7655 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z904 u26 26),(R Z5009 u76 76),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1863,Z5972,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6946 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3707⟩,⟨⟨Z1106,(R (R Z5305 u79 79) u112 112),Z1106,Z1106⟩,⟨Z2054,Z6300,Z2054,Z2054⟩,⟨(R u64 Z2854 64),Z7114,(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z147,(R Z4694 u112 112),Z147,Z147⟩,⟨(R (R u90 Z1354 90) u94 94),Z5497,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2311 45),Z6684,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3169 64),Z7523,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4881 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 Z1587 63),(R Z5745 u112 112),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u49 Z2532 49),Z6842,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R Z7769 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5047 u76 76) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1889,(R Z6030 u70 70),Z1889,Z1889⟩,⟨Z2760,(R Z6969 u70 70),Z2760,Z2760⟩,Z3795⟩,⟨⟨(R Z1144 u70 70),(R (R Z5334 u84 84) u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2081,(R Z6368 u94 94),Z2081,Z2081⟩,⟨(R Z2888 u128 128),(R Z7206 u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R Z4232 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4388 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1165,(R Z5394 u84 84),Z1165,Z1165⟩,⟨Z2203,Z6434,Z2203,Z2203⟩,⟨Z2984,Z7413,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4772 u72 72) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1409,(R Z5568 u87 87),Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z6742,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7576,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4935 u76 76) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1746,Z5824,Z1746,Z1746⟩,⟨(R u113 Z2614 113),Z6879,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3557⟩,⟨⟨Z1006,(R (R Z5223 u79 79) u87 87),Z1006,Z1006⟩,⟨Z1986,(R Z6080 u70 70),Z1986,Z1986⟩,⟨Z2784,(R (R Z7002 u70 70) u94 94),Z2784,Z2784⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4534 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1224,(R (R Z5426 u87 87) u112 112),Z1224,Z1224⟩,⟨(R u107 Z2232 107),Z6488,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3047 u127 127),Z7445,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z308,(R (R Z4808 u72 72) u112 112),Z308,Z308⟩,⟨Z1471,Z5681,Z1471,Z1471⟩,⟨(R u49 Z2499 49),Z6790,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3353,Z7606,Z3353,Z3353⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4970 u76 76) u87 87),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u107 Z1815 107),(R Z5854 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2675,(R Z6932 u70 70),Z2675,Z2675⟩,Z3613⟩,⟨⟨(R Z1094 u87 87),(R Z5283 u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2032,Z6148,Z2032,Z2032⟩,⟨(R (R Z2839 u87 87) u127 127),Z7076,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4652,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1293,Z5479,Z1293,Z1293⟩,⟨(R u43 Z2249 43),(R Z6588 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3104 u128 128),Z7480,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z365,(R Z4850 u72 72),Z365,Z365⟩,⟨(R Z1516 u94 94),Z5723,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2520 113),Z6815,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3420,Z7674,Z3420,Z3420⟩⟩,⟨⟨(R Z908 u26 26),(R Z5027 u76 76),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1875,Z5982,Z1875,Z1875⟩,⟨(R u113 Z2718 113),(R Z6951 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3733⟩,⟨⟨Z1110,(R (R Z5313 u84 84) u87 87),Z1110,Z1110⟩,⟨Z2060,Z6312,Z2060,Z2060⟩,⟨(R u64 Z2860 64),(R Z7138 u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩,(R (R Z4103 u76 76) u112 112)⟩⟩,⟨⟨⟨Z159,Z4712,Z159,Z159⟩,⟨(R (R u90 Z1359 90) u94 94),Z5503,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2315 109),(R Z6716 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,(R Z7531 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z474,(R (R Z4889 u72 72) u112 112),Z474,Z474⟩,⟨(R u63 Z1591 63),(R Z5791 u112 112),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2552 113),(R Z6849 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,(R Z7774 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z990,(R Z5052 u76 76),Z990,Z990⟩,⟨(R u109 Z1918 109),(R Z6044 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2768,(R Z6974 u70 70),Z2768,Z2768⟩,Z3811⟩,⟨⟨Z1149,(R (R Z5338 u84 84) u87 87),Z1149,Z1149⟩,⟨(R (R Z2100 u72 72) u112 112),Z6384,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2893,Z7219,Z2893,Z2893⟩,(R Z4246 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4404 u87 87) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,(R Z5401 u84 84),Z1169,Z1169⟩,⟨(R u43 Z2212 43),Z6442,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2990 90),Z7417,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4781 u72 72) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1421,(R Z5575 u87 87),Z1421,Z1421⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6755 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3278 64),Z7589,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z618,(R (R Z4946 u76 76) u84 84),Z618,Z618⟩,⟨Z1768,(R Z5829 u112 112),Z1768,Z1768⟩,⟨Z2628,(R Z6889 u70 70),Z2628,Z2628⟩,Z3578⟩,⟨⟨Z1042,(R (R Z5231 u79 79) u87 87),Z1042,Z1042⟩,⟨(R Z1993 u70 70),(R Z6092 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2794,(R (R Z7006 u70 70) u94 94),Z2794,Z2794⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4592,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1242 96),(R Z5449 u112 112),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u107 Z2236 107),(R Z6536 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3067,Z7450,Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R Z4814 u72 72) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1489,Z5685,Z1489,Z1489⟩,⟨(R u113 Z2508 113),(R Z6797 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4997 u76 76) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),Z5860,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2679 u84 84),(R (R Z6937 u70 70) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3637⟩,⟨⟨Z1098,(R Z5290 u79 79),Z1098,Z1098⟩,⟨Z2044,Z6164,Z2044,Z2044⟩,⟨Z2844,Z7091,Z2844,Z2844⟩,(R (R Z4030 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4664,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1337 90),Z5486,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2271 107),Z6612,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7502,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4868 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1541 u26 26) u32 32),Z5735,(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R u49 Z2524 49),Z6822,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,(R Z7735 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z936,(R Z5034 u76 76),Z936,Z936⟩,⟨Z1880,(R Z5996 u94 94),Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R Z6961 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3758⟩,⟨⟨Z1114,(R Z5323 u84 84),Z1114,Z1114⟩,⟨Z2064,Z6332,Z2064,Z2064⟩,⟨Z2872,(R Z7142 u94 94),Z2872,Z2872⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z164,Z4722,Z164,Z164⟩,⟨Z1365,(R Z5525 u87 87),Z1365,Z1365⟩,⟨(R u109 Z2320 109),(R Z6721 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7535 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4894 u72 72) u112 112),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u96 Z1656 96),(R Z5802 u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2556 113),(R Z6853 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,(R Z7782 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z994,(R (R Z5197 u79 79) u84 84),Z994,Z994⟩,⟨(R u109 Z1931 109),(R Z6052 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2772,(R Z6978 u70 70),Z2772,Z2772⟩,Z3817⟩,⟨⟨Z1153,(R Z5367 u84 84),Z1153,Z1153⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6402,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7257 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R (R Z4294 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4328,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,(R (R Z5385 u84 84) u112 112),Z1158,Z1158⟩,⟨Z2174,(R Z6414 u94 94),Z2174,Z2174⟩,⟨(R Z2971 u26 26),Z7401,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4740 u72 72) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1389,(R (R Z5537 u87 87) u112 112),Z1389,Z1389⟩,⟨(R u109 Z2325 109),(R Z6727 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7561,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4901 u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5809 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),Z6860,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3522,(R Z7789 u94 94),Z3522,Z3522⟩⟩,⟨⟨Z999,(R (R Z5208 u79 79) u87 87),Z999,Z999⟩,⟨Z1955,(R Z6064 u70 70),Z1955,Z1955⟩,⟨Z2777,(R Z6993 u70 70),Z2777,Z2777⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1204,(R (R Z5410 u84 84) u112 112),Z1204,Z1204⟩,⟨(R u43 Z2224 43),(R Z6460 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3009 43),(R Z7425 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4791 u72 72) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u96 (R u90 Z1440 90) 96),(R Z5582 u87 87),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6783,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3320,(R Z7598 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4955 u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1775,Z5841,Z1775,Z1775⟩,⟨Z2659,(R Z6904 u70 70),Z2659,Z2659⟩,Z3591⟩,⟨⟨Z1067,(R Z5254 u79 79),Z1067,Z1067⟩,⟨Z2006,Z6118,Z2006,Z2006⟩,⟨Z2816,(R Z7013 u70 70),Z2816,Z2816⟩,(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1278 u26 26),Z5460,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2242,Z6560,Z2242,Z2242⟩,⟨Z3093,(R Z7456 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4822 u72 72) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1505,(R Z5699 u112 112),Z1505,Z1505⟩,⟨(R u113 Z2513 113),Z6803,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R Z7652 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R Z5954 u70 70),Z1853,Z1853⟩,⟨(R u49 Z2693 49),(R Z6942 u70 70),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3680⟩,⟨⟨Z1103,(R Z5301 u79 79),Z1103,Z1103⟩,⟨Z2050,Z6204,Z2050,Z2050⟩,⟨(R u64 Z2849 64),Z7102,(R u64 Z2849 64),(R u64 Z2849 64)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1348 90),(R Z5494 u112 112),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2301 45),Z6656,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3151 109),Z7508,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z406,(R (R Z4878 u72 72) u112 112),Z406,Z406⟩,⟨Z1584,Z5741,Z1584,Z1584⟩,⟨(R u49 Z2529 49),(R Z6830 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,Z7744,Z3464,Z3464⟩⟩,⟨⟨Z962,(R Z5043 u76 76),Z962,Z962⟩,⟨Z1886,Z6012,Z1886,Z1886⟩,⟨Z2757,(R Z6966 u70 70),Z2757,Z2757⟩,Z3764⟩,⟨⟨Z1134,(R (R Z5331 u84 84) u87 87),Z1134,Z1134⟩,⟨Z2069,Z6352,Z2069,Z2069⟩,⟨Z2882,Z7167,Z2882,Z2882⟩,(R Z4220 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4352 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1162,(R Z5391 u84 84),Z1162,Z1162⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨(R u90 Z2979 90),Z7407,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4749 u72 72) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1400,(R (R Z5561 u87 87) u112 112),Z1400,Z1400⟩,⟨(R u45 Z2330 45),(R Z6739 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R Z7569 u94 94),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4930 u76 76) u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5818 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3547⟩,⟨⟨Z1003,(R Z5218 u79 79),Z1003,Z1003⟩,⟨Z1972,(R Z6072 u70 70),Z1972,Z1972⟩,⟨Z2781,(R Z6998 u70 70),Z2781,Z2781⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1220,(R Z5419 u87 87),Z1220,Z1220⟩,⟨(R u107 Z2228 107),Z6476,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),Z7430,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z300,(R (R Z4796 u72 72) u84 84),Z300,Z300⟩,⟨Z1466,Z5661,Z1466,Z1466⟩,⟨(R u49 Z2494 49),Z6787,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3327,(R Z7602 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4962 u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1782,Z5848,Z1782,Z1782⟩,⟨Z2666,(R (R Z6908 u70 70) u94 94),Z2666,Z2666⟩,Z3602⟩,⟨⟨(R Z1090 u87 87),(R Z5277 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2021 u47 47),Z6132,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2836 u87 87),(R Z7032 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4630 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1284 90),(R Z5476 u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2246 43),(R Z6578 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3101 u128 128),Z7463,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z359,(R Z4845 u72 72),Z359,Z359⟩,⟨(R Z1513 u94 94),(R Z5720 u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2517 113),(R Z6809 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3415,(R Z7656 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R Z905 u26 26),(R Z5010 u76 76),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1866,Z5978,Z1866,Z1866⟩,⟨(R u113 Z2712 113),(R Z6947 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3708⟩,⟨⟨Z1107,(R Z5307 u79 79),Z1107,Z1107⟩,⟨Z2056,Z6302,Z2056,Z2056⟩,⟨(R u64 Z2855 64),(R Z7128 u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4696 u112 112),Z152,Z152⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5499 u112 112),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6692,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u64 Z3171 64),Z7525,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4884 u72 72) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 Z1588 63),Z5747,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2549 113),Z6843,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R Z7771 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5048 u76 76) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1890,(R Z6032 u70 70),Z1890,Z1890⟩,⟨Z2762,(R Z6971 u70 70),Z2762,Z2762⟩,Z3797⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R (R Z5335 u84 84) u87 87) u112 112),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2087,Z6372,Z2087,Z2087⟩,⟨(R Z2890 u128 128),Z7215,(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R (R Z4236 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4392 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1166,(R Z5395 u84 84),Z1166,Z1166⟩,⟨Z2204,Z6436,Z2204,Z2204⟩,⟨(R u90 Z2985 90),(R Z7414 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4773 u72 72) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,(R Z5569 u87 87),Z1410,Z1410⟩,⟨(R u45 Z2335 45),Z6745,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7578,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z579,(R (R (R Z4938 u76 76) u84 84) u87 87),Z579,Z579⟩,⟨Z1754,Z5825,Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R Z6886 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩,⟨⟨Z1007,(R (R Z5224 u79 79) u87 87),Z1007,Z1007⟩,⟨Z1990,(R Z6084 u70 70),Z1990,Z1990⟩,⟨Z2785,(R (R Z7003 u70 70) u94 94),Z2785,Z2785⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4536 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1225 u32 32),(R Z5427 u87 87),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u107 Z2233 107),Z6496,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,Z7447,Z3052,Z3052⟩⟩,⟨⟨Z309,(R Z4809 u72 72),Z309,Z309⟩,⟨Z1474,(R Z5682 u112 112),Z1474,Z1474⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7608,Z3357,Z3357⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z4974 u76 76) u87 87) u112 112),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u107 Z1818 107),(R Z5855 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2676 u84 84),(R Z6933 u70 70),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3620⟩,⟨⟨Z1095,(R Z5286 u79 79),Z1095,Z1095⟩,⟨Z2038,Z6152,Z2038,Z2038⟩,⟨Z2840,Z7078,Z2840,Z2840⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4656 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1306,Z5482,Z1306,Z1306⟩,⟨(R u43 Z2251 43),(R Z6592 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,Z7481,Z3105,Z3105⟩⟩,⟨⟨Z366,(R (R Z4854 u72 72) u112 112),Z366,Z366⟩,⟨(R Z1517 u94 94),Z5726,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2521 113),Z6819,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,Z7682,Z3432,Z3432⟩⟩,⟨⟨(R u90 Z926 90),(R Z5030 u76 76),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1876,Z5984,Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z6956 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩,⟨⟨Z1111,(R Z5316 u84 84),Z1111,Z1111⟩,⟨Z2061,(R Z6314 u94 94),Z2061,Z2061⟩,⟨Z2867,(R Z7139 u94 94),Z2867,Z2867⟩,(R (R Z4104 u76 76) u112 112)⟩⟩,⟨⟨⟨Z160,Z4714,Z160,Z160⟩,⟨Z1360,Z5504,Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z6718 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3189,(R Z7532 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4890 u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u63 Z1592 63),Z5792,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2553 113),(R Z6850 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,(R Z7776 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z991,(R Z5054 u76 76),Z991,Z991⟩,⟨(R u109 Z1924 109),(R Z6046 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2769,(R Z6975 u70 70),Z2769,Z2769⟩,Z3813⟩,⟨⟨Z1150,(R (R Z5358 u84 84) u112 112),Z1150,Z1150⟩,⟨(R (R Z2101 u72 72) u112 112),Z6388,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u49 Z2902 49),Z7222,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4408 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,(R (R Z5403 u84 84) u112 112),Z1172,Z1172⟩,⟨(R u43 Z2214 43),Z6452,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u90 Z2991 90),Z7418,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4782 u72 72) u79 79),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1423,(R (R Z5577 u87 87) u112 112),Z1423,Z1423⟩,⟨(R u109 Z2363 109),Z6758,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3281 64),Z7590,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4947 u76 76) u84 84) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1769,(R Z5830 u112 112),Z1769,Z1769⟩,⟨Z2649,(R Z6891 u70 70),Z2649,Z2649⟩,Z3581⟩,⟨⟨Z1044,(R (R Z5232 u79 79) u87 87),Z1044,Z1044⟩,⟨(R Z1994 u70 70),(R Z6096 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u63 Z2795 63),(R (R Z7007 u70 70) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z5450,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R u107 Z2237 107),Z6540,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3070 64),Z7451,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4815 u72 72) u87 87),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1490,(R Z5688 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2509 113),Z6798,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3376,(R Z7643 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4998 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z5863 u112 112),Z1833,Z1833⟩,⟨(R Z2680 u84 84),(R Z6938 u70 70),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3639⟩,⟨⟨Z1099,(R (R Z5293 u79 79) u112 112),Z1099,Z1099⟩,⟨Z2046,Z6180,Z2046,Z2046⟩,⟨(R u64 Z2845 64),Z7095,(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4666,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z1341 90),(R Z5489 u112 112),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2276 107),Z6616,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3137 109),(R Z7503 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4871 u72 72) u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),Z5736,(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2525 49),Z6823,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3437,(R Z7736 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z941,(R (R Z5037 u76 76) u112 112),Z941,Z941⟩,⟨Z1882,Z6000,Z1882,Z1882⟩,⟨Z2731,(R (R Z6962 u70 70) u94 94),Z2731,Z2731⟩,Z3759⟩,⟨⟨Z1115,(R Z5324 u84 84),Z1115,Z1115⟩,⟨Z2065,Z6334,Z2065,Z2065⟩,⟨Z2873,(R Z7143 u94 94),Z2873,Z2873⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z165,Z4723,Z165,Z165⟩,⟨Z1371,(R (R Z5527 u87 87) u112 112),Z1371,Z1371⟩,⟨(R u109 Z2321 109),(R (R Z6722 u70 70) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7536 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4895 u72 72) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u96 (R u80 Z1657 80) 96),Z5803,(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨(R u113 Z2557 113),(R Z6854 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z7783 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z995,(R (R Z5199 u79 79) u84 84),Z995,Z995⟩,⟨Z1939,(R Z6054 u70 70),Z1939,Z1939⟩,⟨Z2773,(R Z6979 u70 70),Z2773,Z2773⟩,Z3820⟩,⟨⟨Z1154,(R (R Z5368 u84 84) u112 112),Z1154,Z1154⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6404,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,(R Z7258 u94 94),Z2942,Z2942⟩,(R (R Z4296 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4346,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1159,(R Z5386 u84 84),Z1159,Z1159⟩,⟨Z2175,(R Z6416 u94 94),Z2175,Z2175⟩,⟨(R Z2972 u26 26),(R Z7402 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4743 u72 72) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1390,(R Z5538 u87 87),Z1390,Z1390⟩,⟨(R u109 Z2326 109),Z6731,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7562,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4921 u76 76) u79 79) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5811,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3540,(R Z7791 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z1000,(R Z5210 u79 79),Z1000,Z1000⟩,⟨Z1956,(R (R Z6066 u70 70) u94 94),Z1956,Z1956⟩,⟨Z2778,(R Z6994 u70 70),Z2778,Z2778⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4494 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1207,(R Z5412 u84 84),Z1207,Z1207⟩,⟨(R (R u43 Z2225 43) u47 47),Z6462,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7427,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z270,(R (R Z4792 u72 72) u84 84),Z270,Z270⟩,⟨(R u90 Z1443 90),(R Z5584 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u49 Z2490 49),(R Z6784 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3322,(R Z7599 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z664 109),(R Z4957 u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1778,(R Z5844 u112 112),Z1778,Z1778⟩,⟨Z2660,(R Z6905 u70 70),Z2660,Z2660⟩,Z3598⟩,⟨⟨Z1076,(R Z5256 u79 79),Z1076,Z1076⟩,⟨Z2008,Z6120,Z2008,Z2008⟩,⟨Z2819,(R Z7023 u70 70),Z2819,Z2819⟩,(R (R Z3984 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4624,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1279 u26 26),Z5461,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2243 43),Z6564,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3098,(R Z7457 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z354,(R (R Z4823 u72 72) u87 87),Z354,Z354⟩,⟨Z1506,(R Z5700 u112 112),Z1506,Z1506⟩,⟨(R u113 Z2514 113),Z6806,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3399,(R Z7653 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5007 u76 76) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R Z5956 u70 70),Z1856,Z1856⟩,⟨(R u49 Z2694 49),(R Z6943 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3683⟩,⟨⟨Z1104,(R (R Z5303 u79 79) u112 112),Z1104,Z1104⟩,⟨Z2051,Z6296,Z2051,Z2051⟩,⟨(R u64 Z2851 64),Z7108,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨Z139,Z4686,Z139,Z139⟩,⟨(R u90 Z1349 90),Z5495,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2306 45),Z6676,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R Z7513 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z414 1),(R Z4879 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 Z1585 63),(R Z5743 u112 112),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u49 Z2530 49),Z6833,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z7750,Z3465,Z3465⟩⟩,⟨⟨Z982,(R Z5044 u76 76),Z982,Z982⟩,⟨Z1887,Z6016,Z1887,Z1887⟩,⟨Z2758,(R Z6967 u70 70),Z2758,Z2758⟩,Z3765⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (R Z5332 u84 84) u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2076,Z6356,Z2076,Z2076⟩,⟨Z2885,Z7168,Z2885,Z2885⟩,(R Z4224 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4358,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1163,(R (R Z5392 u84 84) u112 112),Z1163,Z1163⟩,⟨Z2201,Z6430,Z2201,Z2201⟩,⟨(R u90 Z2982 90),Z7408,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4768 u72 72) u79 79) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1407,(R Z5564 u87 87),Z1407,Z1407⟩,⟨(R u45 Z2331 45),Z6740,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7571,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1731,Z5821,Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3550⟩,⟨⟨Z1004,(R Z5219 u79 79),Z1004,Z1004⟩,⟨Z1975,(R Z6074 u70 70),Z1975,Z1975⟩,⟨Z2782,(R Z6999 u70 70),Z2782,Z2782⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1222 u32 32),(R Z5420 u87 87),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u107 Z2229 107),Z6480,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),Z7432,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z302,(R (R Z4797 u72 72) u84 84),Z302,Z302⟩,⟨Z1467,(R Z5675 u112 112),Z1467,Z1467⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,(R Z7603 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4963 u76 76),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1784,Z5850,Z1784,Z1784⟩,⟨Z2668,(R Z6909 u70 70),Z2668,Z2668⟩,Z3603⟩,⟨⟨(R Z1091 u87 87),(R (R Z5280 u79 79) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2022 u47 47),(R Z6136 u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2837 u87 87) u127 127),Z7069,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,(R (R Z3996 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4632 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1286 90),Z5477,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2247 43),(R Z6584 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3102,Z7464,Z3102,Z3102⟩⟩,⟨⟨Z360,(R Z4846 u72 72),Z360,Z360⟩,⟨(R Z1514 u94 94),Z5721,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2518 113),Z6810,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3417,(R Z7657 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z906,(R (R Z5024 u76 76) u112 112),Z906,Z906⟩,⟨Z1869,Z5980,Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z6949 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩,⟨⟨Z1108,(R Z5308 u79 79),Z1108,Z1108⟩,⟨Z2058,Z6304,Z2058,Z2058⟩,⟨(R u64 Z2857 64),Z7131,(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z154,(R Z4700 u112 112),Z154,Z154⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5500 u112 112),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3173 64),Z7526,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z455,(R Z4886 u72 72),Z455,Z455⟩,⟨Z1589,Z5748,Z1589,Z1589⟩,⟨(R u113 Z2550 113),Z6844,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,(R Z7772 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5049 u76 76) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1892 45),(R Z6036 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2763,(R Z6972 u70 70),Z2763,Z2763⟩,Z3799⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z5336 u84 84) u87 87),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6376,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z2891 u128 128),Z7216,(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R Z4240 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4400 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R (R Z5398 u84 84) u112 112),Z1167,Z1167⟩,⟨Z2205,Z6438,Z2205,Z2205⟩,⟨(R u90 Z2987 90),Z7415,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4775 u72 72) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,(R Z5570 u87 87),Z1411,Z1411⟩,⟨(R u109 Z2360 109),Z6746,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3275 64),Z7580,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4941 u76 76) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1755,Z5826,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z6887 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3574⟩,⟨⟨Z1008,(R (R Z5228 u79 79) u87 87),Z1008,Z1008⟩,⟨(R Z1991 u70 70),(R Z6086 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2786,(R (R Z7004 u70 70) u94 94),Z2786,Z2786⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4542,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1226 u32 32),(R Z5428 u87 87),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u107 Z2234 107),Z6504,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3063 64),Z7448,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z310,(R Z4810 u72 72),Z310,Z310⟩,⟨Z1475,Z5683,Z1475,Z1475⟩,⟨(R u113 Z2506 113),Z6794,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,Z7628,Z3372,Z3372⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4975 u76 76) u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u107 Z1819 107),Z5857,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2677 u84 84),(R Z6934 u70 70),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3633⟩,⟨⟨Z1096,(R (R Z5287 u79 79) u112 112),Z1096,Z1096⟩,⟨Z2041,Z6156,Z2041,Z2041⟩,⟨Z2841,Z7082,Z2841,Z2841⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1335 90),(R Z5483 u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2252 43),(R Z6596 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7492 u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z369,(R Z4856 u72 72),Z369,Z369⟩,⟨Z1528,(R Z5727 u112 112),Z1528,Z1528⟩,⟨Z2522,(R Z6820 u94 94),Z2522,Z2522⟩,⟨Z3433,(R Z7733 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z5031 u76 76) u112 112),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1877,Z5988,Z1877,Z1877⟩,⟨(R u113 Z2720 113),(R Z6959 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3741⟩,⟨⟨Z1112,(R Z5319 u84 84),Z1112,Z1112⟩,⟨Z2062,(R Z6316 u94 94),Z2062,Z2062⟩,⟨Z2869,(R Z7140 u94 94),Z2869,Z2869⟩,(R Z4105 u76 76)⟩⟩,⟨⟨⟨Z161,Z4716,Z161,Z161⟩,⟨Z1361,Z5506,Z1361,Z1361⟩,⟨(R u109 Z2317 109),(R Z6719 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,(R Z7533 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4891 u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u96 Z1599 96),Z5794,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2554 113),(R Z6851 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,(R Z7777 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z992,(R (R (R Z5194 u79 79) u84 84) u87 87),Z992,Z992⟩,⟨(R u109 Z1925 109),(R Z6048 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2770,(R Z6976 u70 70),Z2770,Z2770⟩,Z3814⟩,⟨⟨Z1151,(R Z5361 u84 84),Z1151,Z1151⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6392,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7229 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4412 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,(R Z5404 u84 84),Z1173,Z1173⟩,⟨(R u43 Z2216 43),Z6454,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2993,Z7419,Z2993,Z2993⟩⟩,⟨⟨Z250,(R (R (R Z4785 u72 72) u84 84) u87 87),Z250,Z250⟩,⟨Z1433,(R (R Z5578 u87 87) u112 112),Z1433,Z1433⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6779,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z7592,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4949 u76 76) u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1770,Z5832,Z1770,Z1770⟩,⟨Z2650,(R (R Z6892 u70 70) u94 94),Z2650,Z2650⟩,Z3583⟩,⟨⟨Z1063,(R (R Z5233 u79 79) u87 87),Z1063,Z1063⟩,⟨(R Z1995 u70 70),Z6110,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u63 Z2796 63),(R Z7009 u70 70),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4604 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z5451,Z1254,Z1254⟩,⟨(R u107 Z2238 107),Z6548,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3080,(R Z7453 u94 94),Z3080,Z3080⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4817 u72 72) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1492,Z5691,Z1492,Z1492⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3378,Z7646,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5864 u112 112),Z1837,Z1837⟩,⟨Z2681,(R Z6939 u70 70),Z2681,Z2681⟩,Z3641⟩,⟨⟨Z1100,(R Z5295 u79 79),Z1100,Z1100⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨Z2846,Z7097,Z2846,Z2846⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1342 90),Z5490,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6620,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u109 Z3139 109),Z7504,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4872 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5738 u112 112),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2526 49),Z6824,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R Z7737 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z958,(R Z5038 u76 76),Z958,Z958⟩,⟨Z1883,Z6005,Z1883,Z1883⟩,⟨Z2734,(R Z6963 u70 70),Z2734,Z2734⟩,Z3760⟩,⟨⟨Z1122,(R Z5325 u84 84),Z1122,Z1122⟩,⟨Z2066,Z6336,Z2066,Z2066⟩,⟨Z2876,Z7149,Z2876,Z2876⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4724,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1383,(R Z5528 u87 87),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z6723 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7537 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4896 u72 72) u112 112),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u96 (R u80 Z1659 80) 96),Z5805,(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨(R u113 Z2558 113),Z6857,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,(R Z7784 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z996,(R (R Z5201 u79 79) u84 84),Z996,Z996⟩,⟨Z1943,(R Z6056 u70 70),Z1943,Z1943⟩,⟨Z2774,(R Z6980 u70 70),Z2774,Z2774⟩,Z3823⟩,⟨⟨Z1155,(R Z5370 u84 84),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6406,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z7261 u94 94),Z2946,Z2946⟩,(R Z4300 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4348,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1160,(R Z5387 u84 84),Z1160,Z1160⟩,⟨Z2176,Z6418,Z2176,Z2176⟩,⟨Z2973,Z7405,Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z4746 u72 72) u76 76) u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1391,(R Z5540 u87 87),Z1391,Z1391⟩,⟨(R u109 Z2327 109),Z6733,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7567,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4922 u76 76) u79 79),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5812,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3545,Z7813,Z3545,Z3545⟩⟩,⟨⟨Z1001,(R Z5211 u79 79),Z1001,Z1001⟩,⟨Z1959,(R (R Z6068 u70 70) u94 94),Z1959,Z1959⟩,⟨Z2779,(R Z6996 u70 70),Z2779,Z2779⟩,Z3845⟩⟩,⟨⟨⟨Z35,(R Z4496 u112 112),Z35,Z35⟩,⟨Z1211,(R Z5413 u84 84),Z1211,Z1211⟩,⟨(R u107 Z2226 107),Z6464,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),Z7428,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z272 u14 14),(R (R (R Z4794 u72 72) u84 84) u112 112),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u96 Z1446 96),(R Z5658 u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u49 Z2491 49),Z6785,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,(R Z7600 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4960 u76 76),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1780,(R Z5845 u112 112),Z1780,Z1780⟩,⟨Z2662,(R Z6906 u70 70),Z2662,Z2662⟩,Z3599⟩,⟨⟨Z1077,(R (R Z5263 u79 79) u112 112),Z1077,Z1077⟩,⟨(R Z2018 u47 47),Z6121,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2834 u127 127),(R Z7027 u70 70),(R Z2834 u127 127),(R Z2834 u127 127)⟩,(R (R Z3988 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4626,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1281 90),Z5462,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2244 43),(R Z6572 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3099 u128 128),(R Z7458 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z356,(R (R Z4824 u72 72) u87 87),Z356,Z356⟩,⟨Z1507,Z5703,Z1507,Z1507⟩,⟨(R u113 Z2515 113),Z6807,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3403,(R Z7654 u94 94),Z3403,Z3403⟩⟩,⟨⟨Z883,(R Z5008 u76 76),Z883,Z883⟩,⟨Z1859,Z5960,Z1859,Z1859⟩,⟨(R u49 Z2700 49),(R Z6944 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3684⟩,⟨⟨Z1105,(R (R Z5304 u79 79) u112 112),Z1105,Z1105⟩,⟨Z2053,Z6298,Z2053,Z2053⟩,⟨Z2853,(R Z7109 u94 94),Z2853,Z2853⟩,(R (R Z4056 u76 76) u79 79)⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨(R u90 Z1353 90),Z5496,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2310 45),Z6680,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3162 64),(R Z7522 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨Z429,(R Z4880 u72 72),Z429,Z429⟩,⟨Z1586,(R Z5744 u112 112),Z1586,Z1586⟩,⟨(R u49 Z2531 49),(R Z6839 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z7764,Z3467,Z3467⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5045 u76 76),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1888,Z6020,Z1888,Z1888⟩,⟨Z2759,(R Z6968 u70 70),Z2759,Z2759⟩,Z3794⟩,⟨⟨(R Z1143 u94 94),(R (R Z5333 u84 84) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2078,Z6364,Z2078,Z2078⟩,⟨(R Z2887 u128 128),Z7190,(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R Z4228 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4360,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,(R Z5393 u84 84),Z1164,Z1164⟩,⟨Z2202,Z6432,Z2202,Z2202⟩,⟨Z2983,Z7411,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4770 u72 72) u79 79) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1408,(R (R Z5567 u87 87) u112 112),Z1408,Z1408⟩,⟨(R u45 Z2332 45),Z6741,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z7574,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4934 u76 76) u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1742,(R Z5823 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2613 113),Z6875,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3553⟩,⟨⟨Z1005,(R Z5220 u79 79),Z1005,Z1005⟩,⟨Z1983,(R Z6076 u70 70),Z1983,Z1983⟩,⟨Z2783,(R (R Z7001 u70 70) u94 94),Z2783,Z2783⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4532,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1223 u32 32),(R Z5424 u87 87),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2230 107),Z6484,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),(R Z7444 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z305,(R (R Z4799 u72 72) u87 87),Z305,Z305⟩,⟨Z1468,Z5678,Z1468,Z1468⟩,⟨(R u49 Z2496 49),Z6789,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3351,Z7605,Z3351,Z3351⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4964 u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u43 Z1789 43),(R Z5853 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2671,(R Z6912 u70 70),Z2671,Z2671⟩,Z3604⟩,⟨⟨Z1093,(R Z5281 u79 79),Z1093,Z1093⟩,⟨Z2026,Z6140,Z2026,Z2026⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7073 u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4640,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1287 90),Z5478,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2248 43),(R Z6586 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3103 u128 128),Z7479,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z363,(R Z4847 u72 72),Z363,Z363⟩,⟨(R Z1515 u94 94),Z5722,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2519 113),Z6812,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3418,(R Z7658 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z907 u26 26),(R Z5025 u76 76),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1873,Z5981,Z1873,Z1873⟩,⟨(R u113 Z2714 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3724⟩,⟨⟨Z1109,(R Z5310 u79 79),Z1109,Z1109⟩,⟨Z2059,Z6308,Z2059,Z2059⟩,⟨(R u64 Z2858 64),(R Z7137 u94 94),(R u64 Z2858 64),(R u64 Z2858 64)⟩,(R (R Z4102 u76 76) u112 112)⟩⟩,⟨⟨⟨Z158,(R Z4704 u112 112),Z158,Z158⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5501 u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2314 109),(R Z6714 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3174 64),Z7527,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z459,(R Z4887 u72 72),Z459,Z459⟩,⟨(R u63 Z1590 63),Z5750,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2551 113),(R Z6848 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,(R Z7773 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z988 u87 87),(R Z5051 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1913,(R Z6042 u70 70),Z1913,Z1913⟩,⟨Z2764,(R (R Z6973 u70 70) u94 94),Z2764,Z2764⟩,Z3800⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R (R Z5337 u84 84) u87 87),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6380,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R Z2892 u128 128),(R Z7218 u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4402 u87 87) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1168,(R Z5399 u84 84),Z1168,Z1168⟩,⟨Z2206,Z6440,Z2206,Z2206⟩,⟨(R u90 Z2988 90),Z7416,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4779 u72 72) u79 79) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,(R (R Z5572 u87 87) u112 112),Z1413,Z1413⟩,⟨(R u109 Z2361 109),Z6751,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3276 64),(R Z7588 u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4944 u76 76) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1756,(R Z5828 u112 112),Z1756,Z1756⟩,⟨Z2626,(R Z6888 u70 70),Z2626,Z2626⟩,Z3575⟩,⟨⟨Z1009,(R (R (R Z5230 u79 79) u87 87) u112 112),Z1009,Z1009⟩,⟨(R Z1992 u70 70),(R Z6088 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2787,(R (R Z7005 u70 70) u94 94),Z2787,Z2787⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4544,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1227 u32 32),(R Z5429 u87 87),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u107 Z2235 107),Z6516,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3065 64),Z7449,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z320,(R Z4811 u72 72),Z320,Z320⟩,⟨Z1477,Z5684,Z1477,Z1477⟩,⟨(R u113 Z2507 113),Z6796,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z7634 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4977 u76 76) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z5858,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2678 u84 84),(R Z6936 u70 70),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3635⟩,⟨⟨Z1097,(R Z5289 u79 79),Z1097,Z1097⟩,⟨Z2043,Z6160,Z2043,Z2043⟩,⟨(R u64 Z2842 64),(R Z7086 u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4660,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1336 90),Z5485,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2270 107),Z6608,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3115 45),Z7493,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z372,(R Z4857 u72 72),Z372,Z372⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),Z5734,(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2523 49),Z6821,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,(R Z7734 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z932 u84 84),(R Z5033 u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1879,Z5992,Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R Z6960 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3756⟩,⟨⟨Z1113,(R (R Z5322 u84 84) u112 112),Z1113,Z1113⟩,⟨Z2063,Z6320,Z2063,Z2063⟩,⟨Z2870,(R Z7141 u94 94),Z2870,Z2870⟩,(R Z4107 u76 76)⟩⟩,⟨⟨⟨Z162,Z4721,Z162,Z162⟩,⟨Z1362,(R Z5521 u87 87),Z1362,Z1362⟩,⟨(R u109 Z2319 109),(R Z6720 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u128 128),(R Z7534 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4892 u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5800,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u113 Z2555 113),(R Z6852 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,(R Z7778 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z993,(R (R Z5196 u79 79) u84 84),Z993,Z993⟩,⟨(R u109 Z1930 109),(R Z6050 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2771,(R Z6977 u70 70),Z2771,Z2771⟩,Z3816⟩,⟨⟨Z1152,(R Z5366 u84 84),Z1152,Z1152⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6396,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),Z7253,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4414 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1201,(R (R Z5408 u84 84) u112 112),Z1201,Z1201⟩,⟨(R u43 Z2222 43),Z6456,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2999,Z7420,Z2999,Z2999⟩⟩,⟨⟨Z263,(R (R Z4788 u72 72) u84 84),Z263,Z263⟩,⟨(R (R Z1435 u26 26) u32 32),(R (R Z5579 u87 87) u112 112),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6780,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3317,Z7593,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4950 u76 76) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1772,Z5833,Z1772,Z1772⟩,⟨Z2651,(R Z6897 u70 70),Z2651,Z2651⟩,Z3585⟩,⟨⟨Z1064,(R Z5247 u79 79),Z1064,Z1064⟩,⟨Z1996,Z6112,Z1996,Z1996⟩,⟨(R u63 Z2807 63),(R Z7010 u70 70),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4612,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1275 u26 26),Z5452,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2240 107),Z6552,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3087,(R Z7454 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z4818 u72 72) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1503,Z5696,Z1503,Z1503⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3380,Z7647,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5003 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z5866 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R Z6940 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3654⟩,⟨⟨Z1101,(R Z5296 u79 79),Z1101,Z1101⟩,⟨Z2048,Z6188,Z2048,Z2048⟩,⟨Z2847,(R Z7098 u94 94),Z2847,Z2847⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4676 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1343 90),Z5491,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2298 45),Z6624,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3141 109),Z7506,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4873 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z5739,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2527 49),Z6825,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R Z7738 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z959,(R Z5040 u76 76),Z959,Z959⟩,⟨Z1884,Z6006,Z1884,Z1884⟩,⟨Z2755,(R Z6964 u70 70),Z2755,Z2755⟩,Z3762⟩,⟨⟨Z1125,(R (R Z5328 u84 84) u87 87),Z1125,Z1125⟩,⟨Z2067,Z6340,Z2067,Z2067⟩,⟨Z2878,Z7152,Z2878,Z2878⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4736 u72 72) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1385,(R Z5530 u87 87),Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R Z6724 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3209 u94 94),Z7542,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4898 u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 (R u80 Z1668 80) 96),(R Z5807 u112 112),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨Z2575,Z6858,Z2575,Z2575⟩,⟨Z3519,(R Z7787 u94 94),Z3519,Z3519⟩⟩,⟨⟨Z997,(R (R (R Z5203 u79 79) u84 84) u112 112),Z997,Z997⟩,⟨Z1947,(R Z6058 u70 70),Z1947,Z1947⟩,⟨Z2775,(R Z6982 u70 70),Z2775,Z2775⟩,Z3825⟩,⟨⟨Z1156,(R Z5371 u84 84),Z1156,Z1156⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6410,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2968 u26 26),Z7398,(R Z2968 u26 26),(R Z2968 u26 26)⟩,(R Z4306 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25155 ok25155)
