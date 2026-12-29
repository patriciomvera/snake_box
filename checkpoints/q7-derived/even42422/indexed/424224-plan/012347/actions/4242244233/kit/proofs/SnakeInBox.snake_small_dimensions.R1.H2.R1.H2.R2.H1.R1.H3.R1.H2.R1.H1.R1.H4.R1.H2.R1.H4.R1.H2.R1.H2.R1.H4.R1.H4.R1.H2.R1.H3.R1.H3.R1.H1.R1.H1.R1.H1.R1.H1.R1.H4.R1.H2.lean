import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29662 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 51195928) (lf 5637) (lf 5637)) (node (lf 12942525941900) (lf 17068247806006) (lf 12942525941900) (lf 12942525941900)) (node (lf 27836386959) (lf 16248993536104) (lf 27836386959) (lf 27836386959)) (node (lf 16808995413) (lf 17624184446032) (lf 16808995413) (lf 16808995413))) (node (node (lf 11278859) (lf 27699257422) (lf 11278859) (lf 11278859)) (node (lf 25414683285) (lf 15972884860936) (lf 25414683285) (lf 25414683285)) (node (lf 114327) (lf 17617454659592) (lf 114327) (lf 114327)) (lf 33356411)) (node (node (lf 47001235) (lf 54090830) (lf 47001235) (lf 47001235)) (node (lf 17062196767) (lf 15346766466084) (lf 17062196767) (lf 17062196767)) (node (lf 130783) (lf 8601224480872468) (lf 130783) (lf 130783)) (lf 201987)) (node (node (lf 15281266961550) (lf 65073248) (lf 15281266961550) (lf 15281266961550)) (node (lf 31325523653) (lf 14525089216562) (lf 31325523653) (lf 31325523653)) (node (lf 33347194056) (lf 15966836650034) (lf 33347194056) (lf 33347194056)) (lf 216393))) (node (node (node (lf 68101) (lf 65111672) (lf 68101) (lf 68101)) (node (lf 16380782793894) (lf 14595422988360) (lf 16380782793894) (lf 16380782793894)) (node (lf 21273161) (lf 34423809652) (lf 21273161) (lf 21273161)) (lf 34022484661)) (node (node (lf 35990280714) (lf 33862776856) (lf 35990280714) (lf 35990280714)) (node (lf 25683650215) (lf 14523737072652) (lf 25683650215) (lf 25683650215)) (node (lf 56994505) (lf 11426238319628) (lf 56994505) (lf 56994505)) (lf 13378667733366844)) (node (node (lf 28635902613) (lf 34138553396) (lf 28635902613) (lf 28635902613)) (node (lf 17480430476446) (lf 16383598451748) (lf 17480430476446) (lf 17480430476446)) (node (lf 118467) (lf 8597240898675748) (lf 118467) (lf 118467)) (lf 205077)) (node (node (lf 85543) (lf 25811252254) (lf 85543) (lf 85543)) (node (lf 8177644761352328) (lf 28369254456) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8812479994762410) (lf 14318905096248) (lf 8812479994762410) (lf 8812479994762410)) (lf 210267))) (node (node (node (lf 51718789) (lf 14044993460278) (lf 51718789) (lf 51718789)) (node (lf 16654588274322) (lf 8740320487450702) (lf 16654588274322) (lf 16654588274322)) (node (lf 109141) (lf 6274106492733448) (lf 109141) (lf 109141)) (lf 33353271)) (node (node (lf 18564731638790) (lf 45693982) (lf 18564731638790) (lf 18564731638790)) (node (lf 14969369) (lf 14523737596942) (lf 14969369) (lf 14969369)) (node (lf 6237280849675981850) (lf 6625951826855956) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 9024618900871356)) (node (node (lf 41758355) (lf 49210) (lf 41758355) (lf 41758355)) (node (lf 28642218693) (lf 14526159816742) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 8598065532402724) (lf 61196997) (lf 61196997)) (lf 197939)) (node (node (lf 29221) (lf 14180685487158) (lf 29221) (lf 29221)) (node (lf 10891856397) (lf 32804497464) (lf 10891856397) (lf 10891856397)) (node (lf 122479) (lf 16386402865208) (lf 122479) (lf 122479)) (lf 209261))) (node (node (node (lf 70153) (lf 47783990) (lf 70153) (lf 70153)) (node (lf 15719494197) (lf 14523736024072) (lf 15719494197) (lf 15719494197)) (node (lf 61017) (lf 7330599735944200) (lf 61017) (lf 61017)) (lf 13237654830239800)) (node (node (lf 7258857692533894) (lf 88122) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16793237045) (lf 14523739169812) (lf 16793237045) (lf 16793237045)) (node (lf 113245) (lf 12939141607444) (lf 113245) (lf 113245)) (lf 9024756340350174)) (node (node (lf 29031214228) (lf 33338486856) (lf 29031214228) (lf 29031214228)) (node (lf 52792967) (lf 29975146538) (lf 52792967) (lf 52792967)) (node (lf 62770887) (lf 17617462523942) (lf 62770887) (lf 62770887)) (lf 212283)) (node (node (lf 31587130027) (lf 17481636314184) (lf 31587130027) (lf 31587130027)) (node (lf 8317833031813260) (lf 15971288404030) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 28627537) (lf 8389848737566780) (lf 28627537) (lf 28627537)) (lf 221561)))) (node (node (node (node (lf 4650039322884967428) (lf 100014) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16243074877580) (lf 14592981903414) (lf 16243074877580) (lf 16243074877580)) (node (lf 7825252091006094) (lf 16798749354088) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16807930421) (lf 17623922301032) (lf 16807930421) (lf 16807930421))) (node (node (lf 44898955) (lf 45166616) (lf 44898955) (lf 44898955)) (node (lf 12943601780884) (lf 16385201724424) (lf 12943601780884) (lf 12943601780884)) (node (lf 8670640303869078) (lf 8317823746088968) (lf 8670640303869078) (lf 8670640303869078)) (lf 66451187)) (node (node (lf 11415071251) (lf 66149500) (lf 11415071251) (lf 11415071251)) (node (lf 34276212407) (lf 15348377084964) (lf 34276212407) (lf 34276212407)) (node (lf 58981) (lf 6626091413294116) (lf 58981) (lf 58981)) (lf 209815)) (node (node (lf 20003) (lf 34156379256) (lf 20003) (lf 20003)) (node (lf 29180138181) (lf 15350796683314) (lf 29180138181) (lf 29180138181)) (node (lf 28628523) (lf 6697973865543730) (lf 28628523) (lf 28628523)) (lf 213327))) (node (node (node (lf 18094597) (lf 26213924894) (lf 18094597) (lf 18094597)) (node (lf 91699) (lf 17344738949196) (lf 91699) (lf 91699)) (node (lf 28105874065) (lf 7327988395808776) (lf 28105874065) (lf 28105874065)) (lf 34021427925)) (node (node (lf 27552717451) (lf 14041898588184) (lf 27552717451) (lf 27552717451)) (node (lf 33201942183) (lf 14525079255052) (lf 33201942183) (lf 33201942183)) (node (lf 56988313) (lf 16786373242892) (lf 56988313) (lf 56988313)) (lf 34560407229)) (node (node (lf 14592728181394) (lf 27428165686) (lf 14592728181394) (lf 14592728181394)) (node (lf 34410429628) (lf 34415134756) (lf 34410429628) (lf 34410429628)) (node (lf 16661580728514) (lf 14315683868708) (lf 16661580728514) (lf 16661580728514)) (lf 210207)) (node (node (lf 24473325190) (lf 17338547093534) (lf 24473325190) (lf 24473325190)) (node (lf 20748875) (lf 29980392504) (lf 20748875) (lf 20748875)) (node (lf 34019333837) (lf 34409052216) (lf 34019333837) (lf 34019333837)) (lf 207763))) (node (node (node (lf 3936775) (lf 26894712904) (lf 3936775) (lf 3936775)) (node (lf 8202250803) (lf 17350626701408) (lf 8202250803) (lf 8202250803)) (node (lf 6128983214411523092) (lf 8174062599686152) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65400503)) (node (node (lf 21378702983) (lf 50412574) (lf 21378702983) (lf 21378702983)) (node (lf 10985778093516824) (lf 14525348215822) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 128733) (lf 17614236567572) (lf 128733) (lf 128733)) (lf 9024618093459644)) (node (node (lf 48049799) (lf 52527176) (lf 48049799) (lf 48049799)) (node (lf 28641168005) (lf 15971282112550) (lf 28641168005) (lf 28641168005)) (node (lf 62245541) (lf 17624978221092) (lf 62245541) (lf 62245541)) (lf 212277)) (node (node (lf 27554341) (lf 50420794) (lf 27554341) (lf 27554341)) (node (lf 5984585725245949964) (lf 14525360274492) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 34288291503) (lf 16799258171448) (lf 34288291503) (lf 34288291503)) (lf 218023))) (node (node (node (lf 20573393543) (lf 53551180) (lf 20573393543) (lf 20573393543)) (node (lf 8201194005) (lf 18278543368) (lf 8201194005) (lf 8201194005)) (node (lf 60951) (lf 13487288905736) (lf 60951) (lf 60951)) (lf 33485089513)) (node (node (lf 28089589385) (lf 54089806) (lf 28089589385) (lf 28089589385)) (node (lf 42445339188) (lf 14525349788692) (lf 42445339188) (lf 42445339188)) (node (lf 24422989) (lf 15962810118164) (lf 24422989) (lf 24422989)) (lf 8989227831901374)) (node (node (lf 79387) (lf 28507678796) (lf 79387) (lf 79387)) (node (lf 8106588688450694) (lf 14526160865322) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8671741968485542) (lf 8597241703982122) (lf 8671741968485542) (lf 8671741968485542)) (lf 203069)) (node (node (lf 31452124810) (lf 33331671136) (lf 31452124810) (lf 31452124810)) (node (lf 106063) (lf 34418293822) (lf 106063) (lf 106063)) (node (lf 25303559753808) (lf 17624179203132) (lf 25303559753808) (lf 25303559753808)) (lf 213919)))) (node (node (node (node (lf 99973) (lf 100032) (lf 99973) (lf 99973)) (node (lf 25681548943) (lf 27699223610) (lf 25681548943) (lf 25681548943)) (node (lf 107089) (lf 16386969361516) (lf 107089) (lf 107089)) (node (lf 6705727369733253172) (lf 17624997619822) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 53288587) (lf 39875608) (lf 53288587) (lf 53288587)) (node (lf 8597930391455892) (lf 34418266120) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 31765077) (lf 17623360262152) (lf 31765077) (lf 31765077)) (lf 17488635880682)) (node (node (lf 4974933052512019460) (lf 50423860) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25683648159) (lf 14525353983012) (lf 25683648159) (lf 25683648159)) (node (lf 58947) (lf 17614509198372) (lf 58947) (lf 58947)) (lf 203021)) (node (node (lf 10280715586651140) (lf 12530340097054) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 29178038921) (lf 16246163167282) (lf 29178038921) (lf 29178038921)) (node (lf 65919723) (lf 8599304362041394) (lf 65919723) (lf 65919723)) (lf 214357))) (node (node (node (lf 37032581) (lf 26220256310) (lf 37032581) (lf 37032581)) (node (lf 5516420680164066322) (lf 34141699168) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105609360) (lf 17611280620552) (lf 28105609360) (lf 28105609360)) (lf 8883537143515316)) (node (node (lf 27560059533) (lf 13218338596888) (lf 27560059533) (lf 27560059533)) (node (lf 16929599868054) (lf 15972885909516) (lf 16929599868054) (lf 16929599868054)) (node (lf 47691) (lf 17623898183692) (lf 47691) (lf 47691)) (lf 34560404205)) (node (node (lf 77335) (lf 33333768246) (lf 77335) (lf 77335)) (node (lf 101059) (lf 14523743888422) (lf 101059) (lf 101059)) (node (lf 30726757) (lf 16789594468388) (lf 30726757) (lf 30726757)) (lf 198949)) (node (node (lf 15829952974470) (lf 14595954616396) (lf 15829952974470) (lf 15829952974470)) (node (lf 53843595) (lf 29985120312) (lf 53843595) (lf 53843595)) (node (lf 34019330733) (lf 34409577528) (lf 34019330733) (lf 34019330733)) (lf 217441))) (node (node (node (lf 43848327) (lf 33874049120) (lf 43848327) (lf 43848327)) (node (lf 8201201189) (lf 14518904167432) (lf 8201201189) (lf 8201201189)) (node (lf 32939281045) (lf 6626087655197704) (lf 32939281045) (lf 32939281045)) (lf 66973367)) (node (node (lf 27824824975) (lf 28495620126) (lf 27824824975) (lf 27824824975)) (node (lf 8202769947) (lf 16383592684558) (lf 8202769947) (lf 8202769947)) (node (lf 114331) (lf 8596688995374100) (lf 114331) (lf 114331)) (lf 13449173914926142)) (node (node (lf 14955029) (lf 98400) (lf 14955029) (lf 14955029)) (node (lf 8036082504795268) (lf 16383598976038) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 8601235784829092) (lf 14315952304166) (lf 8601235784829092) (lf 8601235784829092)) (lf 210231)) (node (node (lf 53769) (lf 34136980538) (lf 53769) (lf 53769)) (node (lf 29717011141) (lf 15972898492476) (lf 29717011141) (lf 29717011141)) (node (lf 16455422287022) (lf 7331843665856572) (lf 16455422287022) (lf 16455422287022)) (lf 205173))) (node (node (node (lf 27015844485) (lf 65085560) (lf 27015844485) (lf 27015844485)) (node (lf 5550549658663143444) (lf 14525346642952) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 111303) (lf 16373517938696) (lf 111303) (lf 111303)) (lf 34559349465)) (node (node (lf 14313150027912) (lf 66148476) (lf 14313150027912) (lf 14313150027912)) (node (lf 34006723245) (lf 14527765717012) (lf 34006723245) (lf 34006723245)) (node (lf 66435797) (lf 8597925945964564) (lf 66435797) (lf 66435797)) (lf 34560406209)) (node (node (lf 21247108234) (lf 28508203086) (lf 21247108234) (lf 21247108234)) (node (lf 14112033289) (lf 15972893773866) (lf 14112033289) (lf 14112033289)) (node (lf 53833) (lf 34404331562) (lf 53833) (lf 53833)) (lf 209815)) (node (node (lf 31855040165) (lf 25817038900) (lf 31855040165) (lf 31855040165)) (node (lf 6020685853485732934) (lf 16383606840388) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 64875251) (lf 8601230118017086) (lf 64875251) (lf 64875251)) (lf 210303)))) (node (node (node (node (lf 75403) (lf 55674452) (lf 75403) (lf 75403)) (node (lf 32128196263) (lf 33873262650) (lf 32128196263) (lf 32128196263)) (node (lf 13040393801) (lf 34421718636) (lf 13040393801) (lf 13040393801)) (lf 34021435093)) (node (node (lf 72205) (lf 27688737816) (lf 72205) (lf 72205)) (node (lf 7664854567) (lf 14522126453772) (lf 7664854567) (lf 7664854567)) (node (lf 25473561) (lf 10189287729164) (lf 25473561) (lf 25473561)) (lf 16807934525)) (node (node (lf 28628560531) (lf 28501387316) (lf 28628560531) (lf 28628560531)) (node (lf 13219822918814) (lf 15352403632164) (lf 13219822918814) (lf 13219822918814)) (node (lf 124645) (lf 7330603494040612) (lf 124645) (lf 124645)) (lf 203023)) (node (node (lf 30648916133) (lf 17478142458910) (lf 30648916133) (lf 30648916133)) (node (lf 31329718921) (lf 16795918985266) (lf 31329718921) (lf 31329718921)) (node (lf 62772939) (lf 8390122273298482) (lf 62772939) (lf 62772939)) (lf 213335))) (node (node (node (lf 39131781) (lf 28505365588) (lf 39131781) (lf 39131781)) (node (lf 32662447763) (lf 14595397822536) (lf 32662447763) (lf 32662447763)) (node (lf 109267) (lf 6624850704607240) (lf 109267) (lf 109267)) (lf 8883537139837108)) (node (node (lf 14041895736452) (lf 8740313239693336) (lf 14041895736452) (lf 14041895736452)) (node (lf 16255315509) (lf 16795909023756) (lf 16255315509) (lf 16255315509)) (node (lf 63059) (lf 34396991502) (lf 63059) (lf 63059)) (lf 34560391869)) (node (node (lf 40185491) (lf 52465722) (lf 40185491) (lf 40185491)) (node (lf 11428729413) (lf 14525086070822) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 8316453114640420) (lf 30722597) (lf 30722597)) (lf 203051)) (node (node (lf 29223) (lf 14180417051700) (lf 29223) (lf 29223)) (node (lf 8247326714725514) (lf 31730751544) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17349179197612) (lf 16383181627448) (lf 17349179197612) (lf 17349179197612)) (lf 202083))) (node (node (node (lf 52240007) (lf 41492510) (lf 52240007) (lf 52240007)) (node (lf 15717393957) (lf 14522125405192) (lf 15717393957) (lf 15717393957)) (node (lf 8599858840176788) (lf 17614501858312) (lf 8599858840176788) (lf 8599858840176788)) (lf 16271600185)) (node (node (lf 23529856647) (lf 34132786206) (lf 23529856647) (lf 23529856647)) (node (lf 5660817894048293914) (lf 14522128550932) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128715) (lf 7330601346556948) (lf 128715) (lf 128715)) (lf 34560931519)) (node (node (lf 20574972553) (lf 27432884296) (lf 20574972553) (lf 20574972553)) (node (lf 20746823) (lf 34415135782) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 34403282982) (lf 64869095) (lf 64869095)) (lf 220471)) (node (node (lf 20492646372898) (lf 14183101406280) (lf 20492646372898) (lf 20492646372898)) (node (lf 31863442061) (lf 16795921606716) (lf 31863442061) (lf 31863442061)) (node (lf 29153897) (lf 8317830725410876) (lf 29153897) (lf 29153897)) (lf 214393))) (node (node (node (lf 13763258682500) (lf 17479212530742) (lf 13763258682500) (lf 13763258682500)) (node (lf 32932981427) (lf 14527762571272) (lf 32932981427) (lf 32932981427)) (node (lf 126675) (lf 7331286930716680) (lf 126675) (lf 126675)) (lf 17144231350488)) (node (node (lf 13380115) (lf 89146) (lf 13380115) (lf 13380115)) (node (lf 33872505004) (lf 16247765915668) (lf 33872505004) (lf 33872505004)) (node (lf 48719) (lf 8319474624155668) (lf 48719) (lf 48719)) (lf 34560669888)) (node (node (lf 25677346447) (lf 55623764) (lf 25677346447) (lf 25677346447)) (node (lf 5912387393181747208) (lf 16795916888106) (lf 5912387393181747208) (lf 5912387393181747208)) (node (lf 17073763371208) (lf 17623906048042) (lf 17073763371208) (lf 17073763371208)) (lf 204101)) (node (node (lf 25412586125) (lf 17341499883572) (lf 25412586125) (lf 25412586125)) (node (lf 32132931271) (lf 16383609986128) (lf 32132931271) (lf 32132931271)) (node (lf 65922739) (lf 8389851421921360) (lf 65922739) (lf 65922739)) (lf 217471))))) (node (node (node (node (node (lf 9733) (lf 51199006) (lf 9733) (lf 9733)) (node (lf 16243074880676) (lf 17343125714998) (lf 16243074880676) (lf 16243074880676)) (node (lf 32132404879) (lf 16386429344872) (lf 32132404879) (lf 32132404879)) (node (lf 16808995381) (lf 17624989755472) (lf 16808995381) (lf 16808995381))) (node (node (lf 11279883) (lf 50405472) (lf 11279883) (lf 11279883)) (node (lf 32932981413) (lf 16246152157192) (lf 32932981413) (lf 32932981413)) (node (lf 126663) (lf 7331424369671176) (lf 126663) (lf 126663)) (lf 32831035)) (node (node (lf 47003283) (lf 55663700) (lf 47003283) (lf 47003283)) (node (lf 17062194719) (lf 14522669618212) (lf 17062194719) (lf 17062194719)) (node (lf 114335) (lf 17624974026772) (lf 114335) (lf 114335)) (lf 203659)) (node (node (lf 7824008685366414) (lf 66123872) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 27030030985) (lf 14525357653042) (lf 27030030985) (lf 27030030985)) (node (lf 33347193032) (lf 16241715605554) (lf 33347193032) (lf 33347193032)) (lf 212301))) (node (node (node (lf 3412485) (lf 66160252) (lf 3412485) (lf 3412485)) (node (lf 16378768215182) (lf 26893926472) (lf 16378768215182) (lf 16378768215182)) (node (lf 25469517) (lf 34423815796) (lf 25469517) (lf 25469517)) (lf 33484557013)) (node (node (lf 18427023725572) (lf 34131213336) (lf 18427023725572) (lf 18427023725572)) (node (lf 25683650199) (lf 15348370793484) (lf 25683650199) (lf 25683650199)) (node (lf 65385173) (lf 8596413043723276) (lf 65385173) (lf 65385173)) (lf 13378667731269692)) (node (node (lf 28635900549) (lf 47739958) (lf 28635900549) (lf 28635900549)) (node (lf 34544647869) (lf 16385209064484) (lf 34544647869) (lf 34544647869)) (node (lf 124651) (lf 17616119817252) (lf 124651) (lf 124651)) (lf 208149)) (node (node (lf 24607805063) (lf 17480558378014) (lf 24607805063) (lf 24607805063)) (node (lf 8177645701663880) (lf 29979867192) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 121453) (lf 15968178829368) (lf 121453) (lf 121453)) (lf 212315))) (node (node (node (lf 51726981) (lf 26220216374) (lf 51726981) (lf 51726981)) (node (lf 32527967890) (lf 17070915895380) (lf 32527967890) (lf 32527967890)) (node (lf 15725791765) (lf 11288262494216) (lf 15725791765) (lf 15725791765)) (lf 65400563)) (node (node (lf 21378702987) (lf 24200636446) (lf 21378702987) (lf 21378702987)) (node (lf 31748661) (lf 28357193742) (lf 31748661) (lf 31748661)) (node (lf 114397) (lf 6696320571557908) (lf 114397) (lf 114397)) (lf 9024618900863164)) (node (node (lf 48049811) (lf 65073210) (lf 48049811) (lf 48049811)) (node (lf 30789702341) (lf 15350793537574) (lf 30789702341) (lf 30789702341)) (node (lf 61196965) (lf 8599302482993188) (lf 61196965) (lf 61196965)) (lf 202035)) (node (node (lf 18953) (lf 24473288758) (lf 18953) (lf 18953)) (node (lf 14651005453) (lf 32807643192) (lf 14651005453) (lf 14651005453)) (node (lf 29150799) (lf 16798721298488) (lf 29150799) (lf 29150799)) (lf 205711))) (node (node (node (lf 6558215) (lf 73786) (lf 6558215) (lf 6558215)) (node (lf 7664323093) (lf 15348369744904) (lf 7664323093) (lf 7664323093)) (node (lf 45591) (lf 8597237140579336) (lf 45591) (lf 45591)) (lf 13237654830231608)) (node (node (lf 7259959083209862) (lf 98476) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 42428822580) (lf 28358766612) (lf 42428822580) (lf 42428822580)) (node (lf 25475669) (lf 13076581085204) (lf 25475669) (lf 25475669)) (lf 9024756340341950)) (node (node (lf 14863981684872) (lf 33875359816) (lf 14863981684872) (lf 14863981684872)) (node (lf 60661447) (lf 14525087119402) (lf 60661447) (lf 60661447)) (node (lf 62770855) (lf 8177090283216934) (lf 62770855) (lf 62770855)) (lf 219451)) (node (node (lf 23399061130) (lf 14596223576142) (lf 23399061130) (lf 23399061130)) (node (lf 8318658068976780) (lf 15972899016766) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 55913) (lf 17623373893692) (lf 55913) (lf 55913)) (lf 199555)))) (node (node (node (node (lf 69253) (lf 51210292) (lf 69253) (lf 69253)) (node (lf 25681548967) (lf 17066889363510) (lf 25681548967) (lf 25681548967)) (node (lf 8389164252632206) (lf 34420663912) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6705727369736931380) (lf 17624190737512) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 53287563) (lf 45690904) (lf 53287563) (lf 53287563)) (node (lf 16792832795812) (lf 16795907975176) (lf 16792832795812) (lf 16792832795812)) (node (lf 111193) (lf 8388192490790920) (lf 111193) (lf 111193)) (lf 66451179)) (node (node (lf 11415071237) (lf 66673790) (lf 11415071237) (lf 11415071237)) (node (lf 25954180767) (lf 28362960932) (lf 25954180767) (lf 25954180767)) (node (lf 51779) (lf 7329778860313636) (lf 51779) (lf 51779)) (lf 211867)) (node (node (lf 22051) (lf 34157427836) (lf 22051) (lf 22051)) (node (lf 31327621829) (lf 14527773581362) (lf 31327621829) (lf 31327621829)) (node (lf 29152811) (lf 8597929972496434) (lf 29152811) (lf 29152811)) (lf 215375))) (node (node (node (lf 9710085) (lf 27431622732) (lf 9710085) (lf 9710085)) (node (lf 7933291059) (lf 27699232846) (lf 7933291059) (lf 7933291059)) (node (lf 28105872017) (lf 8594625800443912) (lf 28105872017) (lf 28105872017)) (lf 34021427893)) (node (node (lf 27560057483) (lf 14591654406168) (lf 27560057483) (lf 27560057483)) (node (lf 13081309170838) (lf 14526153000972) (lf 13081309170838) (lf 13081309170838)) (node (lf 65385113) (lf 7331287467587596) (lf 65385113) (lf 65385113)) (lf 34023009005)) (node (node (lf 7471476828873860) (lf 27696602166) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 67207870) (lf 34418280484) (lf 67207870) (lf 67207870)) (node (lf 30724709) (lf 15964957601828) (lf 30724709) (lf 30724709)) (lf 213279)) (node (node (lf 30917876903) (lf 27426117708) (lf 30917876903) (lf 30917876903)) (node (lf 20223499) (lf 28371355704) (lf 20223499) (lf 20223499)) (node (lf 34019333805) (lf 15968447265848) (lf 34019333805) (lf 34019333805)) (lf 211297))) (node (node (node (lf 18619911) (lf 17481641819208) (lf 18619911) (lf 18619911)) (node (lf 7664330277) (lf 31999188063) (lf 7664330277) (lf 7664330277)) (node (lf 29181184661) (lf 8385168833792008) (lf 29181184661) (lf 29181184661)) (lf 66973427)) (node (node (lf 23526186631) (lf 26885001246) (lf 23526186631) (lf 23526186631)) (node (lf 8471737907) (lf 15971275821070) (lf 8471737907) (lf 8471737907)) (node (lf 113307) (lf 11427312061460) (lf 113307) (lf 113307)) (lf 130687)) (node (node (lf 6414433838244998) (lf 53575756) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 30791801541) (lf 15972892725286) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 12254361707558) (lf 64342725) (lf 64342725)) (lf 214325)) (node (node (lf 27544073) (lf 26889195578) (lf 27544073) (lf 27544073)) (node (lf 5984586550283113484) (lf 14526165583932) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 34288279215) (lf 34421659704) (lf 34288279215) (lf 34288279215)) (lf 219505))) (node (node (node (lf 27015844487) (lf 54075470) (lf 27015844487) (lf 27015844487)) (node (lf 15719492133) (lf 29966233608) (lf 15719492133) (lf 15719492133)) (node (lf 6165082517612825622) (lf 14311925772296) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34559356649)) (node (node (lf 28089588361) (lf 55662676) (lf 28089588361) (lf 28089588361)) (node (lf 25953659565) (lf 15349983509524) (lf 25953659565) (lf 25953659565)) (node (lf 32815701) (lf 16237689073684) (lf 32815701) (lf 32815701)) (lf 34560932601)) (node (node (lf 15482395) (lf 53526604) (lf 15482395) (lf 15482395)) (node (lf 102985) (lf 15350794586154) (lf 102985) (lf 102985)) (node (lf 119401) (lf 13491852308522) (lf 119401) (lf 119401)) (lf 205117)) (node (node (lf 31452649098) (lf 17350639810680) (lf 31452649098) (lf 31452649098)) (node (lf 14919441935) (lf 14527778299972) (lf 14919441935) (lf 14919441935)) (node (lf 124531) (lf 17624984512572) (lf 124531) (lf 124531)) (lf 215421)))) (node (node (node (node (lf 71303) (lf 52528712) (lf 71303) (lf 71303)) (node (lf 32128196267) (lf 28504533050) (lf 32128196267) (lf 32128196267)) (node (lf 10892384841) (lf 16799283079276) (lf 10892384841) (lf 10892384841)) (lf 34022484723)) (node (node (lf 44906123) (lf 50409496) (lf 44906123) (lf 44906123)) (node (lf 16792832788628) (lf 15343538936844) (lf 16792832788628) (lf 16792832788628)) (node (lf 23374361) (lf 17624165571592) (lf 23374361) (lf 23374361)) (lf 129661)) (node (node (lf 9716666117399556) (lf 26890768436) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 34275684015) (lf 15349987703844) (lf 34275684015) (lf 34275684015)) (node (lf 6381115388755739682) (lf 12254093272100) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 204045)) (node (node (lf 24338844293) (lf 23395333150) (lf 24338844293) (lf 24338844293)) (node (lf 31325522569) (lf 16247773780018) (lf 31325522569) (lf 31325522569)) (node (lf 62248651) (lf 8319478650687538) (lf 62248651) (lf 62248651)) (lf 217429))) (node (node (node (lf 39129733) (lf 51207226) (lf 39129733) (lf 39129733)) (node (lf 5516420955041973266) (lf 7262026287585352) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 28105085072) (lf 5991532002289672) (lf 28105085072) (lf 28105085072)) (lf 8883537143507124)) (node (node (lf 27560057477) (lf 13218607033368) (lf 27560057477) (lf 27560057477)) (node (lf 16930540702870) (lf 16246153205772) (lf 16930540702870) (lf 16930540702870)) (node (lf 63069) (lf 12251140482062) (lf 63069) (lf 63069)) (lf 34560404157)) (node (node (lf 8139287) (lf 33870641206) (lf 8139287) (lf 8139287)) (node (lf 102083) (lf 15348377609254) (lf 102083) (lf 102083)) (node (lf 28625477) (lf 34402758692) (lf 28625477) (lf 28625477)) (lf 202021)) (node (node (lf 20005) (lf 17482172660812) (lf 20005) (lf 20005)) (node (lf 61710027) (lf 31165818424) (lf 61710027) (lf 61710027)) (node (lf 31869737645) (lf 16244131530808) (lf 31869737645) (lf 31869737645)) (lf 218465))) (node (node (node (lf 52236935) (lf 34142485600) (lf 52236935) (lf 52236935)) (node (lf 8201201173) (lf 14519709476872) (lf 8201201173) (lf 8201201173)) (node (lf 8600134121530564) (lf 7329775102217224) (lf 8600134121530564) (lf 8600134121530564)) (lf 64868023)) (node (node (lf 27829019279) (lf 41467934) (lf 27829019279) (lf 27829019279)) (node (lf 16524801579) (lf 16795909548046) (lf 16524801579) (lf 16524801579)) (node (lf 108235) (lf 12251945788436) (lf 108235) (lf 108235)) (lf 13449173378055230)) (node (node (lf 7656974857) (lf 65110136) (lf 7656974857) (lf 7656974857)) (node (lf 8036632260609156) (lf 16385209588774) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118375) (lf 15965226037286) (lf 118375) (lf 118375)) (lf 213303)) (node (node (lf 27554313) (lf 50420832) (lf 27554313) (lf 27554313)) (node (lf 31864494789) (lf 16246165788732) (lf 31864494789) (lf 31864494789)) (node (lf 17486886575278) (lf 8176268602279996) (lf 17486886575278) (lf 17486886575278)) (lf 203659))) (node (node (node (lf 27017941637) (lf 66134140) (lf 27017941637) (lf 27017941637)) (node (lf 5552520258781471764) (lf 15349980363784) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 126681) (lf 16785836371976) (lf 126681) (lf 126681)) (lf 9024343486091480)) (node (node (lf 27955371148) (lf 66672766) (lf 27955371148) (lf 27955371148)) (node (lf 25819441324) (lf 15971277393940) (lf 25819441324) (lf 25819441324)) (node (lf 66435789) (lf 8598475701782548) (lf 66435789) (lf 66435789)) (lf 34560669944)) (node (node (lf 81439) (lf 54050894) (lf 81439) (lf 81439)) (node (lf 14114132489) (lf 16246161070122) (lf 14114132489) (lf 14114132489)) (node (lf 31773257) (lf 7331291494119466) (lf 31773257) (lf 31773257)) (lf 222127)) (node (node (lf 25412589197) (lf 17068247281716) (lf 25412589197) (lf 25412589197)) (node (lf 6020121941324106766) (lf 16795923703876) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65923827) (lf 17623375990852) (lf 65923827) (lf 65923827)) (lf 211867)))) (node (node (node (node (lf 99979) (lf 49187) (lf 99979) (lf 99979)) (node (lf 32123997839) (lf 34141699130) (lf 32123997839) (lf 32123997839)) (node (lf 21274185) (lf 16799551514734) (lf 21274185) (lf 21274185)) (lf 34021435061)) (node (node (lf 35973764100) (lf 28494047256) (lf 35973764100) (lf 35973764100)) (node (lf 7664854551) (lf 15346760174604) (lf 7664854551) (lf 7664854551)) (node (lf 31765065) (lf 8595176093132812) (lf 31765065) (lf 31765065)) (lf 16805837373)) (node (node (lf 28635900563) (lf 47235124) (lf 28635900563) (lf 28635900563)) (node (lf 17480567057582) (lf 15971281588260) (lf 17480567057582) (lf 17480567057582)) (node (lf 117443) (lf 8175028430464036) (lf 117443) (lf 117443)) (lf 206095)) (node (node (lf 30646815364) (lf 12390727444510) (lf 30646815364) (lf 30646815364)) (node (lf 8177645701663940) (lf 16797529598002) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62772907) (lf 8601228507404338) (lf 62772907) (lf 62772907)) (lf 214359))) (node (node (node (lf 43326085) (lf 51207264) (lf 43326085) (lf 43326085)) (node (lf 32662972051) (lf 14183617829964) (lf 32662972051) (lf 32662972051)) (node (lf 108227) (lf 7328538151626760) (lf 108227) (lf 108227)) (lf 126583)) (node (node (lf 14041896524420) (lf 8881050729097240) (lf 14041896524420) (lf 14041896524420)) (node (lf 14970393) (lf 34415122444) (lf 14970393) (lf 14970393)) (node (lf 63051) (lf 8600948797657102) (lf 63051) (lf 63051)) (lf 34021431997)) (node (node (lf 41759383) (lf 53516346) (lf 41759383) (lf 41759383)) (node (lf 5840188786643076100) (lf 15349719791654) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 26511909) (lf 8597928093448228) (lf 26511909) (lf 26511909)) (lf 204075)) (node (node (lf 19977) (lf 24473269302) (lf 19977) (lf 19977)) (node (lf 105037) (lf 31733897272) (lf 105037) (lf 105037)) (node (lf 16317982808236) (lf 16795500060728) (lf 16317982808236) (lf 16317982808236)) (lf 209251))) (node (node (node (lf 43855495) (lf 88208) (lf 43855495) (lf 43855495)) (node (lf 15717393941) (lf 15346759126024) (lf 15717393941) (lf 15717393941)) (node (lf 8600133718083732) (lf 11700579357704) (lf 8600133718083732) (lf 8600133718083732)) (lf 16271069753)) (node (node (lf 27829018247) (lf 89260) (lf 27829018247) (lf 27829018247)) (node (lf 5660817894048289818) (lf 15346762271764) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 104091) (lf 8315763772384276) (lf 104091) (lf 104091)) (lf 34560929471)) (node (node (lf 29165431433) (lf 27701320776) (lf 29165431433) (lf 29165431433)) (node (lf 27038279) (lf 34418281510) (lf 27038279) (lf 27038279)) (node (lf 61198023) (lf 7331290957248550) (lf 61198023) (lf 61198023)) (lf 198969)) (node (node (lf 20492642436106) (lf 14595418269768) (lf 20492642436106) (lf 20492642436106)) (node (lf 31867640461) (lf 34415147068) (lf 31867640461) (lf 31867640461)) (node (lf 56941) (lf 8388199470112828) (lf 56941) (lf 56941)) (lf 215971))) (node (node (node (lf 13764332424324) (lf 50405434) (lf 13764332424324) (lf 13764332424324)) (node (lf 24340417173) (lf 14311929716744) (lf 24340417173) (lf 24340417173)) (node (lf 108183) (lf 8175711867140104) (lf 108183) (lf 108183)) (lf 17625670865112)) (node (node (lf 39660179) (lf 98478) (lf 39660179) (lf 39660179)) (node (lf 97855) (lf 16383594257428) (lf 97855) (lf 97855)) (node (lf 65119) (lf 8389843368857620) (lf 65119) (lf 65119)) (lf 34560667840)) (node (node (lf 15277104901262) (lf 33341632596) (lf 15277104901262) (lf 15277104901262)) (node (lf 5912387943877872648) (lf 34415137834) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33347194084) (lf 12943168139314) (lf 33347194084) (lf 33347194084)) (lf 209221)) (node (node (lf 31859235493) (lf 25817543734) (lf 31859235493) (lf 31859235493)) (node (lf 28105870991) (lf 16795926849616) (lf 28105870991) (lf 28105870991)) (node (lf 8813030826419378) (lf 17623379136592) (lf 8813030826419378) (lf 8813030826419378)) (lf 219519))))) (node (node (node (node (node (lf 9735) (lf 88131) (lf 9735) (lf 9735)) (node (lf 16241060825228) (lf 17480564669494) (lf 16241060825228) (lf 16241060825228)) (node (lf 32132402831) (lf 16386432490600) (lf 32132402831) (lf 32132402831)) (node (lf 16271059509) (lf 8390129521055848) (lf 16271059509) (lf 16271059509))) (node (node (lf 37558923) (lf 33873272956) (lf 37558923) (lf 37558923)) (node (lf 32932981397) (lf 16247762769928) (lf 32932981397) (lf 32932981397)) (node (lf 102039) (lf 7331836686534664) (lf 102039) (lf 102039)) (lf 33355323)) (node (node (lf 7400970914441363) (lf 89184) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25954184879) (lf 15347303339044) (lf 25954184879) (lf 25954184879)) (node (lf 12391577405141072) (lf 6274247689784356) (lf 12391577405141072) (lf 12391577405141072)) (lf 205711)) (node (node (lf 25443865) (lf 66649184) (lf 25443865) (lf 25443865)) (node (lf 31327621831) (lf 15349991373874) (lf 31327621831) (lf 31327621831)) (node (lf 120427) (lf 16791473516594) (lf 120427) (lf 120427)) (lf 216397))) (node (node (node (lf 5511685) (lf 66684542) (lf 5511685) (lf 5511685)) (node (lf 16380782793870) (lf 14595959859276) (lf 16380782793870) (lf 16380782793870)) (node (lf 25469513) (lf 5216926054750216) (lf 25469513) (lf 25469513)) (lf 33484556981)) (node (node (lf 35990280708) (lf 23399051288) (lf 35990280708) (lf 35990280708)) (node (lf 33201942195) (lf 28356669452) (lf 33201942195) (lf 33201942195)) (node (lf 56994457) (lf 12250872046604) (lf 56994457) (lf 56994457)) (lf 13378666925963324)) (node (node (lf 12389946041476) (lf 50424886) (lf 12389946041476) (lf 12389946041476)) (node (lf 50691260) (lf 16795915315236) (lf 50691260) (lf 50691260)) (node (lf 120515) (lf 12941289091108) (lf 120515) (lf 120515)) (lf 214297)) (node (node (lf 31052357287) (lf 14040004859934) (lf 31052357287) (lf 31052357287)) (node (lf 8177645701662856) (lf 25523158072) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32823885) (lf 16243057784888) (lf 32823885) (lf 32823885)) (lf 215387))) (node (node (node (lf 6907426824589445) (lf 50366010) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 32528492178) (lf 17345794850900) (lf 32528492178) (lf 32528492178)) (node (lf 6128983214411523140) (lf 6625950216243208) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66974455)) (node (node (lf 23526186635) (lf 24469072926) (lf 23526186635) (lf 23526186635)) (node (lf 16255314457) (lf 29967806478) (lf 16255314457) (lf 16255314457)) (node (lf 113363) (lf 7329639273875476) (lf 113363) (lf 113363)) (lf 9024618898766012)) (node (node (lf 41758343) (lf 66123834) (lf 41758343) (lf 41758343)) (node (lf 27567426181) (lf 14527770435622) (lf 27567426181) (lf 27567426181)) (node (lf 64346853) (lf 17620146364452) (lf 64346853) (lf 64346853)) (lf 205107)) (node (node (lf 53797) (lf 17066903531574) (lf 53797) (lf 53797)) (node (lf 12502469133) (lf 67216952) (lf 12502469133) (lf 12502469133)) (node (lf 33349199) (lf 34420609080) (lf 33349199) (lf 33349199)) (lf 211313))) (node (node (node (lf 19149321) (lf 98448) (lf 19149321) (lf 19149321)) (node (lf 15718443557) (lf 18275397640) (lf 15718443557) (lf 15718443557)) (node (lf 61011) (lf 12937530994696) (lf 61011) (lf 61011)) (lf 13237654827085880)) (node (node (lf 19499129481) (lf 52516936) (lf 19499129481) (lf 19499129481)) (node (lf 21732013667380) (lf 29969379348) (lf 21732013667380) (lf 21732013667380)) (node (lf 25475661) (lf 13488899518484) (lf 25475661) (lf 25475661)) (lf 9024756338244798)) (node (node (lf 29031214216) (lf 34143796296) (lf 29031214216) (lf 29031214216)) (node (lf 54365831) (lf 14525355555882) (lf 54365831) (lf 54365831)) (node (lf 64868007) (lf 17620146888742) (lf 64868007) (lf 64868007)) (lf 220475)) (node (node (lf 31452649643) (lf 27694514254) (lf 31452649643) (lf 31452649643)) (node (lf 8318657665534092) (lf 16246166313022) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 55889) (lf 8390123615475772) (lf 55889) (lf 55889)) (lf 211325)))) (node (node (node (node (lf 71301) (lf 51211318) (lf 71301) (lf 71301)) (node (lf 23533014671) (lf 17341768319030) (lf 23533014671) (lf 23533014671)) (node (lf 8389164252630158) (lf 34420670056) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6705586425683814452) (lf 17624996046952) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 40705675) (lf 24199063576) (lf 40705675) (lf 40705675)) (node (lf 16792832795796) (lf 16797518587912) (lf 16792832795796) (lf 16792832795796)) (node (lf 25473621) (lf 8599298724896776) (lf 25473621) (lf 25473621)) (lf 66975475)) (node (node (lf 11422413333) (lf 24474840116) (lf 11422413333) (lf 11422413333)) (node (lf 34276212399) (lf 29973573668) (lf 34276212399) (lf 34276212399)) (node (lf 51747) (lf 8174203796737060) (lf 51747) (lf 51747)) (lf 201993)) (node (node (lf 26147) (lf 14041900161054) (lf 26147) (lf 26147)) (node (lf 28104297097) (lf 15971285258290) (lf 28104297097) (lf 28104297097)) (node (lf 28087851) (lf 17617465669682) (lf 28087851) (lf 28087851)) (lf 216399))) (node (node (node (lf 18098693) (lf 33874073724) (lf 18098693) (lf 18098693)) (node (lf 5514450355327091730) (lf 28504539220) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105347729) (lf 9776433994760) (lf 28105347729) (lf 28105347729)) (lf 34021419701)) (node (node (lf 23257750149) (lf 17065555587096) (lf 23257750149) (lf 23257750149)) (node (lf 16930540709030) (lf 14527763619852) (lf 16930540709030) (lf 16930540709030)) (node (lf 17071611154584) (lf 17617455708172) (lf 17071611154584) (lf 17071611154584)) (lf 34023008957)) (node (node (lf 14592727393412) (lf 28501911606) (lf 14592727393412) (lf 14592727393412)) (node (lf 67207868) (lf 14522670142502) (lf 67207868) (lf 67207868)) (node (lf 27576901) (lf 16239836557348) (lf 27576901) (lf 27576901)) (lf 215327)) (node (node (lf 30915776134) (lf 27425544250) (lf 30915776134) (lf 30915776134)) (node (lf 54368971) (lf 29981968440) (lf 54368971) (lf 54368971)) (node (lf 31871310509) (lf 16243326221368) (lf 31871310509) (lf 31871310509)) (lf 213345))) (node (node (node (lf 37556871) (lf 14595960645708) (lf 37556871) (lf 37556871)) (node (lf 7664330261) (lf 14518635730952) (lf 7664330261) (lf 7664330261)) (node (lf 32940337813) (lf 17614233421832) (lf 32940337813) (lf 32940337813)) (lf 64874167)) (node (node (lf 27821153927) (lf 27421874206) (lf 27821153927) (lf 27821153927)) (node (lf 8471737899) (lf 15972886433806) (lf 8471737899) (lf 8471737899)) (node (lf 114379) (lf 6274520420209684) (lf 114379) (lf 114379)) (lf 13449173917031518)) (node (node (lf 78361) (lf 54100046) (lf 78361) (lf 78361)) (node (lf 28642216581) (lf 16246160021542) (lf 28642216581) (lf 28642216581)) (node (lf 64342693) (lf 12941557526566) (lf 64342693) (lf 64342693)) (lf 219445)) (node (node (lf 29193) (lf 45662266) (lf 29193) (lf 29193)) (node (lf 5984586550283110412) (lf 14527776202812) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17486886587598) (lf 34422185016) (lf 17486886587598) (lf 17486886587598)) (lf 199029))) (node (node (node (lf 27017941639) (lf 55648340) (lf 27017941639) (lf 27017941639)) (node (lf 15719492117) (lf 14525078206472) (lf 15719492117) (lf 15719492117)) (node (lf 111315) (lf 15961199505416) (lf 111315) (lf 111315)) (lf 34559355625)) (node (node (lf 19498866824) (lf 88160) (lf 19498866824) (lf 19498866824)) (node (lf 34007775925) (lf 14526155098132) (lf 34007775925) (lf 34007775925)) (node (lf 32815693) (lf 16787446984724) (lf 32815693) (lf 32815693)) (lf 34560932545)) (node (node (lf 41760403) (lf 33339535436) (lf 41760403) (lf 41760403)) (node (lf 14114132549) (lf 14527771484202) (lf 14114132549) (lf 14114132549)) (node (lf 31773257) (lf 16240641863722) (lf 31773257) (lf 31773257)) (lf 207165)) (node (node (lf 25412589221) (lf 17488078765176) (lf 25412589221) (lf 25412589221)) (node (lf 10622897679) (lf 15971289976900) (lf 10622897679) (lf 10622897679)) (node (lf 30729779) (lf 17620153180222) (lf 30729779) (lf 30729779)) (lf 219517)))) (node (node (node (node (lf 75399) (lf 53577292) (lf 75399) (lf 75399)) (node (lf 32123999887) (lf 50380858) (lf 32123999887) (lf 32123999887)) (node (lf 13040393805) (lf 16799286225004) (lf 13040393805) (lf 13040393805)) (lf 33484564181)) (node (node (lf 53302923) (lf 26883428376) (lf 53302923) (lf 53302923)) (node (lf 93751) (lf 14519710525452) (lf 93751) (lf 93751)) (node (lf 25473609) (lf 5850795049756684) (lf 25473609) (lf 25473609)) (lf 16809519677)) (node (node (lf 9716666118187524) (lf 27427641396) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 34275683999) (lf 15350793013284) (lf 34275683999) (lf 34275683999)) (node (lf 118501) (lf 6626916047021092) (lf 118501) (lf 118501)) (lf 206093)) (node (node (lf 30783396517) (lf 25815497758) (lf 30783396517) (lf 30783396517)) (node (lf 31329723081) (lf 16383602121778) (lf 31329723081) (lf 31329723081)) (node (lf 62248619) (lf 8389847395389490) (lf 62248619) (lf 62248619)) (lf 218453))) (node (node (node (lf 43324037) (lf 26894752840) (lf 43324037) (lf 43324037)) (node (lf 24609384083) (lf 14045642004552) (lf 24609384083) (lf 24609384083)) (node (lf 108115) (lf 6273006981097480) (lf 108115) (lf 108115)) (lf 8742593090398388)) (node (node (lf 14038137640068) (lf 17068239941656) (lf 14038137640068) (lf 14038137640068)) (node (lf 14970421) (lf 16383592160268) (lf 14970421) (lf 14970421)) (node (lf 47643) (lf 14312731078670) (lf 47643) (lf 47643)) (lf 34560400093)) (node (node (lf 14430743) (lf 34139077686) (lf 14430743) (lf 14430743)) (node (lf 104131) (lf 28363485222) (lf 104131) (lf 104131)) (node (lf 28625445) (lf 7331290688813092) (lf 28625445) (lf 28625445)) (lf 207141)) (node (node (lf 14962213) (lf 24204833844) (lf 14962213) (lf 14962213)) (node (lf 54367883) (lf 31193878584) (lf 54367883) (lf 54367883)) (node (lf 34019318445) (lf 15970863194168) (lf 34019318445) (lf 34019318445)) (lf 220075))) (node (node (node (lf 39657095) (lf 39919640) (lf 39657095) (lf 39657095)) (node (lf 15719492147) (lf 14521856968712) (lf 15719492147) (lf 15719492147)) (node (lf 7755433910044820) (lf 8174200038640648) (lf 7755433910044820) (lf 7755433910044820)) (lf 8953906156129462)) (node (node (lf 23529856651) (lf 33327476766) (lf 23529856651) (lf 23529856651)) (node (lf 8471209515) (lf 14521860114452) (lf 8471209515) (lf 8471209515)) (node (lf 128723) (lf 6626913899537428) (lf 128723) (lf 128723)) (lf 6885977045520137278)) (node (node (lf 14955017) (lf 66158716) (lf 14955017) (lf 14955017)) (node (lf 8036632797480068) (lf 16795915839526) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 16377544470566) (lf 29150759) (lf 29150759)) (lf 214327)) (node (node (lf 87595) (lf 33873288316) (lf 87595) (lf 87595)) (node (lf 28105345677) (lf 16247776401468) (lf 28105345677) (lf 28105345677)) (node (lf 17486885526702) (lf 17618542037052) (lf 17486885526702) (lf 17486885526702)) (lf 211321))) (node (node (node (lf 27017945737) (lf 66658430) (lf 27017945737) (lf 27017945737)) (node (lf 25414690469) (lf 14526151952392) (lf 25414690469) (lf 25414690469)) (node (lf 111255) (lf 34395418632) (lf 111255) (lf 111255)) (lf 17625670871272)) (node (node (lf 27955371144) (lf 47275060) (lf 27955371144) (lf 27955371144)) (node (lf 33873296052) (lf 15972888006676) (lf 33873296052) (lf 33873296052)) (node (lf 33880910028) (lf 8599300335509524) (lf 33880910028) (lf 33880910028)) (lf 17695063011520)) (node (node (lf 16530959) (lf 33340059726) (lf 16530959) (lf 16530959)) (node (lf 5912387943877872708) (lf 16247771682858) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481412297) (lf 17617463572522) (lf 33481412297) (lf 33481412297)) (lf 198981)) (node (node (lf 31859235499) (lf 14592713467956) (lf 31859235499) (lf 31859235499)) (node (lf 6020685853485732878) (lf 15971293122640) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64349875) (lf 17623912863812) (lf 64349875) (lf 64349875)) (lf 213375)))) (node (node (node (node (lf 99987) (lf 49219) (lf 99987) (lf 99987)) (node (lf 32128196239) (lf 33317503034) (lf 32128196239) (lf 32128196239)) (node (lf 25469519) (lf 16799554660462) (lf 25469519) (lf 25469519)) (lf 34022484709)) (node (node (lf 18427023725572) (lf 39895064) (lf 18427023725572) (lf 18427023725572)) (node (lf 5588619561984091158) (lf 14522663326732) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 23368217) (lf 6274107029604364) (lf 23368217) (lf 23368217)) (lf 13378667733375068)) (node (node (lf 24333593221) (lf 33333243956) (lf 24333593221) (lf 24333593221)) (node (lf 17480567057566) (lf 15972892200996) (lf 17480567057566) (lf 17480567057566)) (node (lf 120551) (lf 8315765919867940) (lf 120551) (lf 120551)) (lf 198933)) (node (node (lf 30648912516) (lf 12390737405982) (lf 30648912516) (lf 30648912516)) (node (lf 7614145052117128) (lf 34415141938) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65918635) (lf 17623908145202) (lf 65918635) (lf 65918635)) (lf 217431))) (node (node (node (lf 51714693) (lf 26219692084) (lf 51714693) (lf 51714693)) (node (lf 24474904210) (lf 8740320219015244) (lf 24474904210) (lf 24474904210)) (node (lf 124627) (lf 8595175556261896) (lf 124627) (lf 124627)) (lf 33354359)) (node (node (lf 73231) (lf 17062862831640) (lf 73231) (lf 73231)) (node (lf 31748663) (lf 14519711049742) (lf 31748663) (lf 31748663)) (node (lf 38427) (lf 6274108103346196) (lf 38427) (lf 38427)) (lf 34021423805)) (node (node (lf 40185479) (lf 54041658) (lf 40185479) (lf 40185479)) (node (lf 5840189336398889988) (lf 14525354507302) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62247653) (lf 17617461999652) (lf 62247653) (lf 62247653)) (lf 207147)) (node (node (lf 53799) (lf 25817603126) (lf 53799) (lf 53799)) (node (lf 10354461197) (lf 31999188024) (lf 10354461197) (lf 10354461197)) (node (lf 17349179185324) (lf 34414305336) (lf 17349179185324) (lf 17349179185324)) (lf 203117))) (node (node (node (lf 52252295) (lf 89232) (lf 52252295) (lf 52252295)) (node (lf 8202250789) (lf 14522662278152) (lf 8202250789) (lf 8202250789)) (node (lf 45651) (lf 7330049980126216) (lf 45651) (lf 45651)) (lf 16271061561)) (node (node (lf 27829026447) (lf 47274036) (lf 27829026447) (lf 27829026447)) (node (lf 5660817893911712794) (lf 14522665423892) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 128667) (lf 8597238751192084) (lf 128667) (lf 128667)) (lf 34560925375)) (node (node (lf 20574709896) (lf 28506630216) (lf 20574709896) (lf 20574709896)) (node (lf 54366919) (lf 14523744937002) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 8316453383075878) (lf 61197991) (lf 61197991)) (lf 202041)) (node (node (lf 10492234942923786) (lf 26889207880) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8318658068976836) (lf 34418292796) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 56937) (lf 17620152655932) (lf 56937) (lf 56937)) (lf 217465))) (node (node (node (lf 71179) (lf 26893951048) (lf 71179) (lf 71179)) (node (lf 32930883237) (lf 15352396292104) (lf 32930883237) (lf 32930883237)) (node (lf 114375) (lf 8316449356544008) (lf 114375) (lf 114375)) (lf 17625670340824)) (node (node (lf 40708755) (lf 52517960) (lf 40708755) (lf 40708755)) (node (lf 8471211551) (lf 16795911120916) (lf 8471211551) (lf 8471211551)) (node (lf 48671) (lf 8600949602963476) (lf 48671) (lf 48671)) (lf 34560143552)) (node (node (lf 15281266963606) (lf 33878505556) (lf 15281266963606) (lf 15281266963606)) (node (lf 5912387943877871624) (lf 28366630962) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31333140680) (lf 13080607617074) (lf 31333140680) (lf 31333140680)) (lf 213321)) (node (node (lf 31855037069) (lf 17341768299574) (lf 31855037069) (lf 31855037069)) (node (lf 32132931215) (lf 34415157328) (lf 32132931215) (lf 32132931215)) (node (lf 125557) (lf 8390126299830352) (lf 125557) (lf 125557)) (lf 221567))))) (node (node (node (node (node (lf 9739) (lf 100012) (lf 9739) (lf 9739)) (node (lf 16243074880652) (lf 14043226085430) (lf 16243074880652) (lf 16243074880652)) (node (lf 8389164252632262) (lf 16798746208360) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16807938645) (lf 8601235755161704) (lf 16807938645) (lf 16807938645))) (node (node (lf 40704651) (lf 21246262296) (lf 40704651) (lf 40704651)) (node (lf 32930876053) (lf 16383591111688) (lf 32930876053) (lf 32930876053)) (node (lf 126615) (lf 8177086256685064) (lf 126615) (lf 126615)) (lf 66976507)) (node (node (lf 76309) (lf 65100920) (lf 76309) (lf 76309)) (node (lf 25954184863) (lf 14523743364132) (lf 25954184863) (lf 25954184863)) (node (lf 54885) (lf 11429459545124) (lf 54885) (lf 54885)) (lf 206083)) (node (node (lf 18979) (lf 33887942776) (lf 18979) (lf 18979)) (node (lf 31325523593) (lf 14526162962482) (lf 31325523593) (lf 31325523593)) (node (lf 29153899) (lf 34406428722) (lf 29153899) (lf 29153899)) (lf 210255))) (node (node (node (lf 9705989) (lf 13424767036446) (lf 9705989) (lf 9705989)) (node (lf 16380782791822) (lf 27430797388) (lf 16380782791822) (lf 16380782791822)) (node (lf 28105874121) (lf 9638995040264) (lf 28105874121) (lf 28105874121)) (lf 33484548789)) (node (node (lf 23257750155) (lf 13767020679192) (lf 23257750155) (lf 23257750155)) (node (lf 25683644055) (lf 29967282188) (lf 25683644055) (lf 25683644055)) (node (lf 65385161) (lf 8597237677450252) (lf 65385161) (lf 65385161)) (lf 34560407277)) (node (node (lf 14588969297028) (lf 26891292726) (lf 14588969297028) (lf 14588969297028)) (node (lf 34410429628) (lf 16797525927972) (lf 34410429628) (lf 34410429628)) (node (lf 124611) (lf 13078728568868) (lf 124611) (lf 124611)) (lf 218393)) (node (node (lf 31050256007) (lf 17063668138014) (lf 31050256007) (lf 31050256007)) (node (lf 104011) (lf 28369779768) (lf 104011) (lf 104011)) (node (lf 12815647313021004) (lf 16792815695928) (lf 12815647313021004) (lf 12815647313021004)) (lf 218459))) (node (node (node (lf 69127) (lf 51167290) (lf 69127) (lf 69127)) (node (lf 92725) (lf 8883532683341908) (lf 92725) (lf 92725)) (node (lf 6128138514200037396) (lf 7329637663262728) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65400551)) (node (node (lf 27821153931) (lf 41448478) (lf 27821153931) (lf 27821153931)) (node (lf 31748633) (lf 14525079779342) (lf 31748633) (lf 31748633)) (node (lf 113355) (lf 8596276678510612) (lf 113355) (lf 113355)) (lf 8918858818762940)) (node (node (lf 48053911) (lf 66649146) (lf 48053911) (lf 48053911)) (node (lf 30791799493) (lf 15352404156454) (lf 30791799493) (lf 30791799493)) (node (lf 62245573) (lf 17623367602212) (lf 62245573) (lf 62245573)) (lf 207155)) (node (node (lf 14961161) (lf 17479220395062) (lf 14961161) (lf 14961161)) (node (lf 14649952781) (lf 67223096) (lf 14649952781) (lf 14649952781)) (node (lf 34288293551) (lf 16386939738168) (lf 34288293551) (lf 34288293551)) (lf 216433))) (node (node (node (lf 9293625257364484) (lf 52502600) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 15718443541) (lf 28355620872) (lf 15718443541) (lf 15718443541)) (node (lf 60999) (lf 13074970472456) (lf 60999) (lf 60999)) (lf 13237654558650424)) (node (node (lf 28089589389) (lf 53565516) (lf 28089589389) (lf 28089589389)) (node (lf 21732013667380) (lf 14525081352212) (lf 21732013667380) (lf 21732013667380)) (node (lf 32817757) (lf 14313536385044) (lf 32817757) (lf 32817757)) (lf 9024755801373886)) (node (node (lf 29031213192) (lf 27702369356) (lf 29031213192) (lf 29031213192)) (node (lf 60657287) (lf 15349989276714) (lf 60657287) (lf 60657287)) (node (lf 60657319) (lf 12254898578474) (lf 60657319) (lf 60657319)) (lf 198973)) (node (node (lf 16103756617354) (lf 17070124757070) (lf 16103756617354) (lf 16103756617354)) (node (lf 8318658068973708) (lf 16383605267518) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 53841) (lf 17623910766652) (lf 53841) (lf 53841)) (lf 212349)))) (node (node (node (node (lf 75397) (lf 99898) (lf 75397) (lf 75397)) (node (lf 32123999911) (lf 27430787130) (lf 32123999911) (lf 32123999911)) (node (lf 8389164117101710) (lf 16386966215788) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6705727163172169780) (lf 17624191786092) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 44899979) (lf 24467500056) (lf 44899979) (lf 44899979)) (node (lf 16791892478100) (lf 34395432456) (lf 16791892478100) (lf 16791892478100)) (node (lf 23374409) (lf 17620139024392) (lf 23374409) (lf 23374409)) (lf 66975467)) (node (node (lf 9714463336047620) (lf 47215668) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 34276212383) (lf 14525085546532) (lf 34276212383) (lf 34276212383)) (node (lf 58987) (lf 8385310030842916) (lf 58987) (lf 58987)) (lf 198925)) (node (node (lf 84517) (lf 12392901142558) (lf 84517) (lf 84517)) (node (lf 31329718981) (lf 15972895871026) (lf 31329718981) (lf 31329718981)) (node (lf 62773995) (lf 8316592432643122) (lf 62773995) (lf 62773995)) (lf 212309))) (node (node (node (lf 18106885) (lf 26219732020) (lf 18106885) (lf 18106885)) (node (lf 5516420955310679586) (lf 17070934782036) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105611464) (lf 7328125834763272) (lf 28105611464) (lf 28105611464)) (lf 8883537143515348)) (node (node (lf 27552717445) (lf 25815494680) (lf 27552717445) (lf 27552717445)) (node (lf 16930540709014) (lf 15971275296780) (lf 16930540709014) (lf 16930540709014)) (node (lf 47699) (lf 17623361310732) (lf 47699) (lf 47699)) (lf 34023004861)) (node (node (lf 14592728181380) (lf 47759414) (lf 14592728181380) (lf 14592728181380)) (node (lf 35395) (lf 15347303863334) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 16377276035108) (lf 27576869) (lf 27576869)) (lf 218399)) (node (node (lf 30917873286) (lf 17069318926408) (lf 30917873286) (lf 30917873286)) (node (lf 61709003) (lf 28374507576) (lf 61709003) (lf 61709003)) (node (lf 34019330765) (lf 16793084132408) (lf 34019330765) (lf 34019330765)) (lf 215393))) (node (node (node (lf 39654023) (lf 33337176160) (lf 39654023) (lf 39654023)) (node (lf 15718443571) (lf 15343269451784) (lf 15718443571) (lf 15718443571)) (node (lf 29718055573) (lf 11425701448712) (lf 29718055573) (lf 29718055573)) (lf 66973415)) (node (node (lf 23529857679) (lf 27690310686) (lf 23529857679) (lf 23529857679)) (node (lf 8202774059) (lf 16247764342798) (lf 8202774059) (lf 8202774059)) (node (lf 128735) (lf 11702189970452) (lf 128735) (lf 128735)) (lf 13449173917023294)) (node (node (lf 6564361) (lf 55672916) (lf 6564361) (lf 6564361)) (node (lf 7473132551373956) (lf 16247770634278) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 60132005) (lf 13078997004326) (lf 60132005) (lf 60132005)) (lf 220469)) (node (node (lf 53817) (lf 33331671098) (lf 53817) (lf 53817)) (node (lf 31863445133) (lf 15971287879740) (lf 31863445133) (lf 31863445133)) (node (lf 17486886587566) (lf 34423760952) (lf 17486886587566) (lf 17486886587566)) (lf 202101))) (node (node (node (lf 20573393541) (lf 73824) (lf 20573393541) (lf 20573393541)) (node (lf 15717386773) (lf 15349711927304) (lf 15717386773) (lf 15717386773)) (node (lf 114393) (lf 16236078460936) (lf 114393) (lf 114393)) (lf 33484559065)) (node (node (lf 14313150027912) (lf 65099896) (lf 14313150027912) (lf 14313150027912)) (node (lf 34007775917) (lf 15350788818964) (lf 34007775917) (lf 34007775917)) (node (lf 58043085) (lf 34398564372) (lf 58043085) (lf 58043085)) (lf 34560930497)) (node (node (lf 41760395) (lf 34144844876) (lf 41760395) (lf 41760395)) (node (lf 10890807817) (lf 15971283161130) (lf 10890807817) (lf 10890807817)) (node (lf 62057) (lf 16790399774762) (lf 62057) (lf 62057)) (lf 208189)) (node (node (lf 23264578189) (lf 12531129150516) (lf 23264578189) (lf 23264578189)) (node (lf 14918915599) (lf 16246167885892) (lf 14918915599) (lf 14918915599)) (node (lf 31254067) (lf 8600955240108094) (lf 31254067) (lf 31254067)) (lf 221565)))) (node (node (node (node (lf 99975) (lf 54101582) (lf 99975) (lf 99975)) (node (lf 25681546895) (lf 33336389690) (lf 25681546895) (lf 25681546895)) (node (lf 21274189) (lf 34421712492) (lf 21274189) (lf 21274189)) (lf 33484564149)) (node (node (lf 7118946179815563) (lf 27420301336) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8470687283) (lf 15344344246284) (lf 8470687283) (lf 8470687283)) (node (lf 31769177) (lf 6273007517968396) (lf 31769177) (lf 31769177)) (lf 16807942717)) (node (node (lf 24333593235) (lf 27696077876) (lf 24333593235) (lf 24333593235)) (node (lf 34275679903) (lf 14527769911332) (lf 34275679903) (lf 34275679903)) (node (lf 120549) (lf 6697284791723044) (lf 120549) (lf 120549)) (lf 208141)) (node (node (lf 24204364420) (lf 23395352606) (lf 24204364420) (lf 24204364420)) (node (lf 31327621769) (lf 16385212734514) (lf 31327621769) (lf 31327621769)) (node (lf 65920747) (lf 8600953629495346) (lf 65920747) (lf 65920747)) (lf 210263))) (node (node (node (lf 51712645) (lf 27700059214) (lf 51712645) (lf 51712645)) (node (lf 32662973107) (lf 14183080959048) (lf 32662973107) (lf 32662973107)) (node (lf 43603) (lf 10188750858248) (lf 43603) (lf 43603)) (lf 8883330578753716)) (node (node (lf 14041896524426) (lf 14588955371544) (lf 14041896524426) (lf 14041896524426)) (node (lf 7664855577) (lf 16385202773004) (lf 7664855577) (lf 7664855577)) (node (lf 42571) (lf 15962004811790) (lf 42571) (lf 42571)) (lf 34560400061)) (node (node (lf 14433815) (lf 98362) (lf 14433815) (lf 14433815)) (node (lf 100933) (lf 29974097958) (lf 100933) (lf 100933)) (node (lf 30722629) (lf 8175715625236516) (lf 30722629) (lf 30722629)) (lf 197931)) (node (node (lf 10242569) (lf 13768100188212) (lf 10242569) (lf 10242569)) (node (lf 61707915) (lf 31197024312) (lf 61707915) (lf 61707915)) (node (lf 17349179197644) (lf 16245742149688) (lf 17349179197644) (lf 17349179197644)) (lf 221537))) (node (node (node (lf 43851399) (lf 23125368856) (lf 43851399) (lf 43851399)) (node (lf 7126927893) (lf 15346490689544) (lf 7126927893) (lf 7126927893)) (node (lf 8600134121530516) (lf 8385306272746504) (lf 8600134121530516) (lf 8600134121530516)) (lf 127609)) (node (node (lf 27829018251) (lf 33864349726) (lf 27829018251) (lf 27829018251)) (node (lf 7932237339) (lf 15346493835284) (lf 7932237339) (lf 7932237339)) (node (lf 108187) (lf 6697282644239380) (lf 108187) (lf 108187)) (lf 34560931567)) (node (node (lf 5047131659050690568) (lf 66683006) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 101959) (lf 16797526452262) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 16789862903846) (lf 62771943) (lf 62771943)) (lf 219447)) (node (node (lf 20486199985162) (lf 34141723774) (lf 20486199985162) (lf 20486199985162)) (node (lf 31864494733) (lf 16383604743228) (lf 31864494733) (lf 31864494733)) (node (lf 8953285932850350) (lf 8177093236006972) (lf 8953285932850350) (lf 8953285932850350)) (lf 213369))) (node (node (node (lf 10464723799172) (lf 27425579084) (lf 10464723799172) (lf 10464723799172)) (node (lf 25414690453) (lf 14311926571016) (lf 25414690453) (lf 25414690453)) (node (lf 108231) (lf 6909074462504968) (lf 108231) (lf 108231)) (lf 17625670871256)) (node (node (lf 27955370120) (lf 47799350) (lf 27955370120) (lf 27955370120)) (node (lf 33873296044) (lf 16246155302932) (lf 33873296044) (lf 33873296044)) (node (lf 49759) (lf 17620142170132) (lf 49759) (lf 49759)) (lf 17695063011520)) (node (node (lf 5155429569463331854) (lf 34145369166) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5911824443228325896) (lf 16385210637354) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481411273) (lf 17623369175082) (lf 33481411273) (lf 33481411273)) (lf 202053)) (node (node (lf 31855040141) (lf 17066620928052) (lf 31855040141) (lf 31855040141)) (node (lf 6020685853485730830) (lf 16246171031632) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 64874163) (lf 8319482677219408) (lf 64874163) (lf 64874163)) (lf 215423)))) (node (node (node (node (lf 13351210519684) (lf 99936) (lf 13351210519684) (lf 13351210519684)) (node (lf 13080233331854) (lf 14183106124872) (lf 13080233331854) (lf 13080233331854)) (node (lf 13040392777) (lf 34422236782) (lf 13040392777) (lf 13040392777)) (lf 34022484693)) (node (node (lf 18427023725572) (lf 33325903896) (lf 18427023725572) (lf 18427023725572)) (node (lf 5588619561984085014) (lf 15347297047564) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765017) (lf 8596275604768780) (lf 31765017) (lf 31765017)) (lf 13378667733375036)) (node (node (lf 28628560517) (lf 33870116916) (lf 28628560517) (lf 28628560517)) (node (lf 17480567053470) (lf 16246159497252) (lf 17480567053470) (lf 17480567053470)) (node (lf 124647) (lf 8386134664569892) (lf 124647) (lf 124647)) (lf 202005)) (node (node (lf 15692245060228) (lf 13218608606238) (lf 15692245060228) (lf 15692245060228)) (node (lf 8177095005538440) (lf 34418287666) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61707947) (lf 17624981891122) (lf 61707947) (lf 61707947)) (lf 218455))) (node (node (node (lf 43330181) (lf 13770115551286) (lf 43330181) (lf 43330181)) (node (lf 32528492723) (lf 8881057708419148) (lf 32528492723) (lf 32528492723)) (node (lf 108179) (lf 5851894024521736) (lf 108179) (lf 108179)) (lf 31780407)) (node (node (lf 18558289187846) (lf 45169694) (lf 18558289187846) (lf 18558289187846)) (node (lf 16255315481) (lf 15346492262414) (lf 16255315481) (lf 16255315481)) (node (lf 63003) (lf 11289873106964) (lf 63003) (lf 63003)) (lf 9024618900871388)) (node (node (lf 48050839) (lf 55617594) (lf 48050839) (lf 48050839)) (node (lf 5840189336935760900) (lf 15349988228134) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 8175853064191012) (lf 64344805) (lf 64344805)) (lf 208171)) (node (node (lf 14962185) (lf 13768368623670) (lf 14962185) (lf 14962185)) (node (lf 14651005509) (lf 32002333752) (lf 14651005509) (lf 14651005509)) (node (lf 17349177612460) (lf 16248963387448) (lf 17349177612460) (lf 17349177612460)) (lf 204141))) (node (node (node (lf 6977933276680327) (lf 47259700) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8202250773) (lf 15347295998984) (lf 8202250773) (lf 8202250773)) (node (lf 45639) (lf 12250335175688) (lf 45639) (lf 45639)) (lf 13237654830239832)) (node (node (lf 6132957785691270) (lf 47798326) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 96829) (lf 15347299144724) (lf 96829) (lf 96829)) (node (lf 8811378329097370) (lf 17616115622932) (lf 8811378329097370) (lf 8811378329097370)) (lf 34291441343)) (node (node (lf 14863981684872) (lf 52478024) (lf 14863981684872) (lf 14863981684872)) (node (lf 60658375) (lf 28364533802) (lf 60658375) (lf 60658375)) (node (lf 64872167) (lf 8386822127777830) (lf 64872167) (lf 64872167)) (lf 210235)) (node (node (lf 23533541003) (lf 17069319450696) (lf 23533541003) (lf 23533541003)) (node (lf 7754883078391948) (lf 14319174328382) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 56913) (lf 8319479992864828) (lf 56913) (lf 56913)) (lf 219513))) (node (node (node (lf 3938827) (lf 27430821964) (lf 3938827) (lf 3938827)) (node (lf 32930883221) (lf 15971274248200) (lf 32930883221) (lf 32930883221)) (node (lf 126687) (lf 8386818101245960) (lf 126687) (lf 126687)) (lf 128635)) (node (node (lf 47000211) (lf 53566540) (lf 47000211) (lf 47000211)) (node (lf 17062196791) (lf 14522132745252) (lf 17062196791) (lf 17062196791)) (node (lf 114383) (lf 8390118246766612) (lf 114383) (lf 114383)) (lf 199555)) (node (node (lf 15281266963598) (lf 34146942036) (lf 15281266963598) (lf 15281266963598)) (node (lf 28104298181) (lf 29977243698) (lf 28104298181) (lf 28104298181)) (node (lf 17073763371208) (lf 14317562916914) (lf 17073763371208) (lf 17073763371208)) (lf 214345)) (node (node (lf 31859235469) (lf 25817563190) (lf 31859235469) (lf 31859235469)) (node (lf 32132404935) (lf 16248990390376) (lf 32132404935) (lf 32132404935)) (node (lf 16807945813) (lf 17623916009552) (lf 16807945813) (lf 16807945813)) (lf 99984))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38e833201f8519172c31a045822663c8b0e0f885ca62e4a6302e8911045c1167478086198822663c8f82646991234b9ce22988e426148b0e30587761aa88823df84f66308bda3078f9e3818ed21744f9b36e8b9d3dfc8826468d2e298987601285d23b48e0638f8f9e08a858e3084c1708998f23e0991a6448d2e7388a622c385d23b48ed63818e0a3e78f7e2d38a1e305411708998f23e0991a6449ce22988e426148b0e642865e014878e3e6987601f833a13d98c22f6985e19d86d62f1811664399172ab8af9617cf82646822663c991234b8a622c38ef23828fa2305cc162f1811632b990e4d5caae2bd4f9b1e380521978d2e2988886174867e72a8ed1390c22663c8f826468b0e01d8e3a0f783fa62e99120c58d2e738833a390987613d98c2172c59e7399cca1724eeb3f18ecd390c22663c807638e83fa3e0991a6448d2e7388a620f798ba2c48b0e3908882221990a19886aa1dd8b4e3df8e0a3b585d1390c07638e83fa73883de62e839e0dc990e6298aba3e0991a08998f26448d2e2988b120c58b0e0458af632b8c223e68dfe39b9ce60ed859a0419906617843273d4e3b7268335089d8d608980760fc83362a1839e643422772498d613a98c214098763e0991a2c398520129d0e729990a1978a6e221822219f82261e399122a48b2a2dfc33600683d1089d8527439ca66428f826469c92140987601288862c384ea63098d607c98ba2df8a920cd80163908dfe38e8225390c102724850261d84ea63081f23e0991a2f6831a6358b0e39b8e8273683b61189cd62c5853264199166298ac610c8359088c1f22f6831a3ba8ef237f8e0a3a08e423e882221184b7f642985264487c21e38b7e4d581160dc84366295d0f724850261d804a13a98c207c8f826468bda0c698d62c383da0fd83260ca98ba6448b120408a620ed8e6e39c8dfe3818e1e38e8f9a3a1846204f87761e3990a19886aa2208223306857e0885c937269c91740c0760fc832d724cf826469d1e6428a6e19783320ce83da0fc83f6010807e62e985264498760c581022c4878e22183b619f8e6e3f18ee93e0ca9a3e09c9263c85060f68331724cf822a69c920f89d0d73dc0ae0d65cf30478ba973bc3520d5802628e83d5724cf822a68b0e72983320cd850e13e801a010807661d98d66309c92614990a16583d20f199062ca842264487c27455c930c681f21718ece3b48dfe3818e8238f9cd215d821d3e0ca9a2c398ba0c58f820cc833613e850601d98c263c98521679ccd3e0ca9a74398ba2a683f663c8f8216798c213e9c9600783393e0c3fa61483f663c98ba0c59cce2c3c48e7249cf23e09c9a0ce801e2c3991a7449c960f883f663098ba16798f12c3c48e726833a01f987601d98520108f82747990a72484da63c83da0fd98ba6448b0e040878e0ed9c8f72d9c8d726ca927384f8312383322a49ced384ce123e05c9312383160c698ba63098d672483da63c84be13098767269919724c31a630848e724987601f81fe7405cf31239cf62a483320ce83f601f98f273c987573dc48e747990a6449d126468b0e73b9cf662e9ce20ce804201d9852040878e7239cb60ee5ce36448a867385d1f0218a9e0ce5d1b298865e014878e19f8c122d35cef744991a123832e01f9cee61d4b0f744991a644848e2c28b0e2c4991662e9cf6729832e642801a01d83ce61487c210a9d171e38b7d73dc3da73d5d132a69d0f6448bc6045990e6478f772ab8cda2bd4a272898e123dd5d0b01f9d072a6833d2b0c66602c880a2b086d1740c33e28c848573ddcf663c5cff2db9cfb2c88b2626f5cf713098d573cc4be6355c931239c9173bc4ce6355ceb2fa8c61739dcda0ec98522c483fa6445ce32f1990d737cd663368c61736c1020eb5cd716685aa63084ea63c5cd307c84593a2ce0a3a25ccf04085c60eb9ccb72d8ecd731dcb63875cc319880862a786a172fc6620218a9e1a95cbb25188b172dcfc639b5cb30c6800a023846214a835d1f3c94a0b247c31f3898e1f04e2b3d48e2972bce2272acfa63bb5ca70218a9e0cd5ca33e98e65727ca6a0158321726c1fe725cbea1215c93635849a13398c26468a9a2fa8486007833d723ce1e0514f733818f722894b7f07890ed2decb7a28b8b7d394cfe63944af32a08af1722ca8e35f5c872fa84fa31a5c8315e858e4595c7f04a89bd71ec11e3c0cb2a0f54baf2b18b1e2eb4b073e48f012c0cb0628a8b0171dc41e71b5c731c787022445c6f2cd8ba171adc3a0c1874b0b7803d1cfc74a238873d719c6622288a961aa4b3336d8df52cbcb322cb89bd718c9520b15c5f25482c9716cf5a715cfd23c75c533f48f59713cb4a5065c4b1da881d711c2420b15c4327f86ba1d6884e2044bab2cd83d52e9cbaa28e8ba570fc9560b242cf3978f6a3fd42bb0b388ea0ae5c3b0a082da0c14b532d48b5e2945c372d58b622945c33115853970bc93e15f8cc5045d9162ed9911043c10e04589bd70ac1fe1205c2701c8169) (ReplayFast.packedGroup 6 0xb282327805d4b2819d497afc66e1ce4eef1c3891134ccd323bb5ebb03a9eb709d9c5d3cacf2a3f65eb32a18af97abc27e0b15eab061819200f5ea71cf873a29f8ab62bd5ea324b8fce3505e9f0909e117a6c83279a4d173458d122945e9726589ba3634eff3ed8efd7a4ccca3ea8fe33f989f63f88d9d3a1cfa63a15e8f7498cc97a2cc927a1cc4233b5e8334289f617f8c823675e7f3248cf579ecc4233a5d7b2f487e22d19d7979dc57a79ccc7e3325ddb2529dd979bc15e00f488f21b888d79ac6b21bd5db32519db1799ccf62ad8911798cdd6797cc8a33b5e5b19c86e9383c0123d48e0d776cc5a7765e5729e8a5122bc87227888ad794c90a0af4f2b3da8f293c3cfe63c35e4f7508f8976cc87276c5d8321c9d81738c8727385e4b1a187c13e3cf923e35e4723a890e33b5e432798d7d78fcade33248a71a388a578eca023758c8a3714c2321c89e23168c2176ccc3e76c5e37290803d776c8722789dd978cc27628182f60b282c2061822e7805e2f21c9dd93f3ccc6156c55a3f35e2b7818cc5789c24608d803d788c9e23635e1f26d87c9156cfd23eb4557155890e1565e1b3418c06785c5c23505dbf76f8cbd778cca27785e1309f9e0f25282c1778ca023769de1754c9962619d51782c0ea7175e077158fad780c0de034803d77fc9520b04ea716c8ea63b0cfd23b05dfb21b86722225df73409d3d3a8cfe63a85df32e39de9381ce063a85def7508fa93cbc6b23f98f2e2355deb3258c9e29448af25288ad779cff23c6cf923c65de33438dc570ccc7e15c9c31777c5da1965ddb09088ad775c936774cada3325dcf24a884a2825dcb0689c41771caba2be5dc3043803d76fc8ce1bd5dbb3248ced76dca061839d5673982da00f5db327888ad76bc1a67105dab08b803d769c6221575da303a8af9767c53a3aacfb63aa4e4b3ed8e49766cc8e3218a513e7cfa63e75d97280861e37189ba0be5d933478d1a2945d8f21e8d1a2fd5cbb21c9cb9762c87227788ad761c87222b5d831a088a575fc8521d687bd75ec74e1f25d7721c88a53d9cf6a3d9590b2c7990975cc1fe11e5d6f2ab9d6b29e8af9759cb8e2e48a51758cc2e3128a51193cdde187864d757c9560b05d5b15b8539755ca061839d530a382f9753c95674c5d4b0b781860bd4eb33b98eb1751cf56750cfe63f85d3f27d8c821818d9d3c8cfd23f34f1f3c88d423ed8fd5139c4561394efb1be8f1e3f48ef974ec95609d82c174dcaae3705c537148fcd74cc27e0b05d2f21c8c462cb8a5174acc2630e8a51397cf6a3975d273d98f6a3ef5d2309f8ca21575d173408d41744cc8a3139d0f2518ced739c2de0be5ce3277868222a5cd72b38aca2444b9f2cd8b9d39bcace39b5ccb29182061215c9b28e9c930288359719c3c22944e4f3da8e4d647ca7a2bd591b29f8af5644ca8271c8afd642ca7a2dd59072b18355399c0ae0d443ef2ca81120fb83d105dc12626f416f05b801a05d4d833608e65630c94e24458bb25582c5629cd6e17b587724382c5617ca9631858532c581060ed4f8702a89113b5cf863b544ff07f84fe72554fb197878e19f479f1e787b626f54f71af874553cd18644694ef0c292353f1c1fe3e8c0720924f9b1b0803d3e0c65e22186793dfc30e04183ae39c8fa639983210d8ca3a291836200a84893dec02600c836228f84893bcc0fe04d4eeb25089113a0ca7e2be48a302088a20964e6f02e835d390c0827194cfb2fa847d33accea2398cf938ec3161669ccd385c08e00f4e0b2918485381cfe63ea43cb2cd83c937fcaae3e64d930c485321174d833e98ed12cecb3a26f4d333e98f791aac6621ec86a934ac65e29b888619f4c2325088ad2c3cfc63a0411704598d5295c9b21f14a1b3a18fa639c43333ba8e81089cd822648d91045c22663c8f826468b0e53c94fa39098520458a920cc8a0e2848a1a2958a6e643990a7299d1e0f898ba04083b639b8e7237f8e063878e8634a987613d98c2167845e647852a14c8c226294d2b6148cb70408bd701281350ccd4f22c38f82646833201f9876021990a221839e643822663c865e010802264781162a494fa0dc98a63088aba2be8af61b58cae19e8eee3bc82223818e0a6308ed23e885421718c1a6418bd61668a522ca98b90ccc22663c81162a48b0e38e833a0f898ba0c5833213d98c21679ce639b8dfe3b385c5308caba0d78af602d80ba3388cd6244433339098520458e3a0f898ba040831608998f22c398760129cce16883320ed85cb39b8dfe38781350ccc22663c8f82646833234c8d2a0458b4653d94ee2c58b1a2608f423858f8a0e78bd10ccc1162a48e42614822663c8f826468b0e0cc85ca38e833a0f884f662e98760c5810201285d23b38ed23b58dfe3818e0a39b8f9e38983b60518a1e1dd8c1e22088866428c1719886a9172c22663c8f826468b0e010808601f990a61d865e22185d23b48e063bb8f9e19e8c221b58cae32d8b0264343330458a920898f8263085ca)) (q (ReplayFast.packedGroup 6 0x7518a091cac92224f916d1c2c72a1c28911834cab62ac8911521c9c62244efb2108ef945cd17224c9485833de062244d8336085d1832cc82097c25e28260c72a483fa0cf60c306882f582fca06280864143ccc7a31f90f182ec9c678a60b709a9c3182cd83234b984582bc6722235edf3018d027b78d9d82accc63fedd262824fc304183ad3acceb23fe4e9f3a78fc1829c5fe70c44e717084e5828ddee7a0609f7509e813f3cfce786609b3209d9f7678fed3f8c27e717425f3f88f55094c25e0078251825dfde1fb60933008cc5823cf22350608b047803d0f3c1120f3608719a89bd7eecc067ee60832a68c5d81fcc12785607b3248dde797861233d8dc63738c4a81dcaae76460730d1803d81bcaae29f8a5181aca8a819cb1e29460631868dc5797cdde7975e173419e152eccd0231e8d3a32f8bb2366605f72b8675816c58e2b78ccd815dcaa19d60537619d7635f823e813ca8e1a8604b1b48911811cfca34e488b2229e0632f60433418ef580fcefe3cd86f6098a02980ecf323ef60373208f363fb4fdf16c8eca3f760331d887c92f9cbe6318602f15c8cc580ac0c20b260271ae880d808c27e0b2601f7528fb57c2c9de76288aa2fe866e7c2601b10a9c6d805c0ea0ae58772399875804c6b27be5f53271891a20f86727d4600f066803d06cc6a62a387c506ac1aa06c803d802cae679d60077e88d8d800cc8a33d5fff05e9ea17fecdd63439ff73228dc17fcddbe7fbc20e03082b9794c8e27945feb3209f4576fcefe3cf9dbd7f9ca9e3055fe324382c97f7cf1a3d85fdb09d82c97f5c82a7be5fd3321847d7f3c73a19b888d7f2cb922e39d297f1cb1e2dd5fc319b8bfa75d5fbf18a82f97eec58a3315fb73c68ff23694efb19c89d23be888d78ade2a2245fb301e86a13cacf2a34e5de71f89de63665faf3d78efe1be5fab3bf86f57e9c28e328862a1575fa326c87c97e7cca218a8dd17e2cc7a7e25f9b00a82497e5cd1626f5f9324c821a7cc5f8f3408d997e2cb8a3665f871d78a517e0cc9a11b8bf57dfc9763665f7b3409f7731e8d99380c86e1d1873e1ab866e3809c562225f7300c82497cec2867ce5f6f3429f6b31e8d9d201cb2e201877179cc57e79c5f671ae88117d8c7621ef5f5f1ac87e576fcc022b69dbd7d6c8ce32f5c5b2a28b7153ec29253e4f2771688893c2cf0a3c95f332718c0a7cc5f5718b9e397d4c88e7158f5a2825f4f0a0803d7d2cc7a7d1cd023675f4318d83017cfcf363fb8da97cec46a0824c732a586a1319cc7228c8c657cdc9c63009f332829c5a2245f2f0a082097cac17a1f95f273288dc57c8ca821a85f0b7c28cbd7c7c7de3bd5f1b2d28bd17c5cada1be5f033cf9f027c1866e2fe88b57c4cb360f45f0f0218a9e0cf5f0b23386e97c1cada3335f033bf8f3e2b686ea2338cc97bfcd0e3705efb1d487e17bdccf219b8ad61ba5ec775d9ec302086a17a8c75a2045db70048e2175ecc9233c5d2f1ae8735736cbfa34e5cd303d806601b88b1733c06601b88a9727c29271ac0a62445c471a59d7553ec28600f4fe727c9d793f4cc2a74b4fb72529ec13ecc9ce7a84fa70a39db5088c49e0884f930c59ccd3daca0671a4f531369ec53d3ca6653e4f4b0c69cd13d1c316736430f0c39c9d3b9c94a71144630c68461117c31a11744670c68465116c31a11643b70c583b50ebc3160eb43bb0c583b90ecc3160ec4677197867519ec65e19e467f197867d0c8c30e0c847e727c87e5224c86e224488b21b8889282c9ee2824d9f27d8d9d0bbc9fa0bb4da327d8da1366c9f63664dab27d8da91fbc9f21fb47e327c87e11fac9f21fa4ecb3b98ec93a7cee63a74f433da8f413cccf6a3cc40133e9801138fcfa638f4e1b3e98e193aecfa63ae4f0b3e48f093cdcfb63cd4f3f3ed8fb13a5cfb63a54f3b3f48f393c1cfd23c14e933f48e913bdcfe63cf4ebf3f98ebd3b8cee23bd4e373d48e35260cf4a2604f433d389813cfcf422604f3b3d18981235cf3a2354f373cd88d53cccf3e2354e033cc88d5004ce020045dcf27b9dcd737ca7e7375d8325089de7605e7f09d82f9369c9f63695c2f31f9c2d229c9e22295d372809d35739c95679f5c872819ce534ac05a34a58530c5985171dca9a7215c4b2b19c75623c9fe71246a719886a52fdc87a2fd420b21f820922dc87222d48ab21c88a922cc87222c477319a87711a7c6621a746a319886a1204c9fe20446d319986d1205c9fe205480f27f880d206c9fe206481f27f881d374ca023744dc32808dc1372ca023724117045988d7bcc27e70f430328183010bdca060bd42fb28182f9371ca023714dcf2808dcd78ecd0e78e5de31849de1763cc967635c3b2819c397bbc2720af5eeb0a386220c1ca060c15ee71af89111bbc6721bb5ee3752803d0bfca060bf5edf77b8cc57b6ca3e2bd5ed72738d0231e9ea114fc26a14f48a721c8c522295d373279d357b4c90e0b05ecf27f86ba2445ecb0308cf22b586f97b1c4ce1379a497b0c2c2) (ReplayFast.packedGroup 6 0x4c9cb120ed463f18f85d647d463f18fa0be18f932689655b73bf9e6918fc63e28195212ebd5ca0dc95b518fe2a623f8902237863e15884f60b0463f18f981a8a983262eb8902237a23e0b282c2028850e08b835a290803e268899e266898642e814e04b83e236392114ebd80a0e7977d18fe2628a9832a2808a0618f88fe240855e4eb846e5d4839e0e697c65399c9a5cb626323f890289885653b6c5d204d8e2a3b656af5e183725ab623f88f80ae73d83522ae864a150a2860e796c28ac96fd8a1d6e28ac971d540e2aa8a195018aac3a20e6976d4e8d3a252d839a59b53a30dc837653553334cc83660dd94ad4ccd4b60e196014c9ca0228193264cc93a24e34baf2eb864a47d62870e783a2535625b5d483720e6839e8ab967d604d1165bbc30a460551b01980f12ebd51a5d1a2a65bb84f61438bae5e18d2e5dd56ef2408a0623782c2548d1168969181546c372546a2aa59d551b0e795228a98902237951a14382c24458a0616382a28758cda57a551b0e7839a0dca2a60ca8902237951a13d82c25bb95b60a891155bbc5428ab551b26788fe2fd8bae5bb98125cb9c9a5428d2e54658135a78d2e5ab572f2aea2855bbd80234b98112ebc9fe23f8a0224083e282f85622eb96ee27f8a024808b8a48556ef5cb96ee8acc59e47c62a758ea2b258e961a0dc839a580a2a652b62b30d983820e1966e8a994d58abc3560d48aba02895018a7c0a20d4581b5d1a2aa0dc96755adc59e3e455238a796b65e3839a0e79522028835a2ae98198aad7460e6839e53797a28a9c0a28a8caba0d660b382c97b98a7c3725e35537553837254d629b26188de13d84fa761629717d86498a4ccda317628f1b5885d510c92a510628b2819191837e0de04d62870d6a28300b8a5189fca02281863e23f8a022408a0618e842e158534318185fe4d053af2808a064e4932a18093ad88fc41a88f543717e943589ec0a289dcac60d6627316a852e117626f2808df25f441c327f8a0604281c189ac09a07162672c583b5070c1ca07062632808a0618f625f028803d896c30a48253a317e93a1894c5d689462572ab89fe2808b1e2e6625328085e237c96554c9ca064c9624f2d68a51892cde6891cd2617441c302681c1890cac673d623f27f8a0604780ae071563b58e976e0e2961988ec95633d623712f84c669d563b0e0839e58e5a7f69f84ca6f7623345fa22f444a22b0c291d9889c94e25580f5836c2b28366223014813b19d9cae04e621f1c69cc1886c1020ed59a788699a61349a25886c4a6128997d842c6168425e873789e85426d09a00f616f2fa848166cd9b26739a5212b9afd818ca4a85ba0622e6617b01881ca85e59b388699b21319a31886c4961269989519c846519546b20b883651a546720e884a51962172c78b6d67bd9ee6a284c66de621302782b2872620f25189e230f9d757e5c9e67e5620b1c98a8201b86a5881ca7a2a28ce5880c92a20c8a0987fc1fa046803d87ec92a87dc9ce28261f30a3860e0c061ef20e8b8a87a8d9a23088ce2829fde1f861eb3fc8ff63c68f661f888be28261e724a884a0974d932f68d91878c06e2a087261a861df2ca8a920f88b7505cc3de01d8171876cada40961d74c0a1aa46a61d38749a56686837e62461d3874836a0e398a9874d8da0db9aa5873c9e22798c1561fc38a0de83a261f43cf2cd83cd872c06603d61c714981fe12261c324b884682a61bf4278ada42461bb01aa1b72a4833586cc4b66655ad72219ad586bc41e0f25c8b2788c527229d753fecffa33261ab0c2913d869d2624a1845648e61a300c8259867cdda195619b75d8259865e1968669a421339979866c4ca13199b9865db0a66984de689619383f81a22e8618f01c8259862cab232a61872728a09860c61e7aa617f2728846282617b042816985dc11205a617301f808622a616f2908a4a2e8616b25d87e1857dd768579d85859dc3636261637619d7607fa15f0208249856c76a00f615726d8305738c94273861532508745853c07201e88a97aae1227aa874b84883020bf828a1d2614b77a8dcd851c18a065803d831c07683161433418d4184fdd9277ccdc677c8dc984eca3211f613720e825d84ccd0a097612f26c87b984ac8ea2428741849c30a46160a77a08eb282961230b682820be453b12a85397cbc2da7cb611f0b585c23418ea53abc5fa09b9c320b58eae39782ed331ccc61568d49846c9e62da8d89845c2da26f611320aa10f1d487e97d3c28a7d3610b06782fd3a9c45617e8ea670c610709a8266462610331f8c7a49a60ff185819e0c0603b80e8cc983ec41271e840183dc61e37160f318583013cbc9f23cb60ef1d48f3983acd062d28d4570cc26e70c60e71dc89bd6c4c45617e85c26c45c3317e9c313f3c9ce3f34f433d08fd9838cd1e37460df7288e213f3cc063f353eb3018c024fa60db07d82954c9d3264c886024dd532717f86064c9472b24b8729835c1a607a5f3f1ac9f3d751ddee332516f))) (q (q (ReplayFast.packedGroup 6 0x286ca8601a8335268c786473499b28e8b75237c3c20ef959e8a0835d18fd25a49f85fe4bf41c32b1835d001c00618f8a1a12388fe2378bae4eb83264e88cf213e850e24089a208288fe5809502028899a57c855e0d78ac656783be11281c24d194ae0e7962a5b854af542954d266c0a2268899a240860a105842e0d79d5e567957e04b53a34eb8a1a18f94ae18293a22ae84320d780a252f83fa53795120e68bb65df55132ed951152fd3a218f8a1a52b860a2ae835e028842e52f550b5bf96b65b054bf24088de0b281da28194b742c90de0c290a94e8d3ae52d83fa54d863e89593a20f8953e28694ae182956e0ca83262eb89fe2668902261950a52f95621c9960a1ef87824b3883a4b555632be80f603c8a42757818a76a550b27f872e074886152dd5be4eb832a52d54bf5a383725d854b74e88bca2ed94be0dc977e52d976152fd68e5a994b71cb991552bc0061928a194ebca1a00193ae18f4baf286800618f8bae4ebd63a5498aba3df80a2398835d3dfcf7e0e6838252b4f7f58683865354baf001848e3df934652d83e20fe8bae55394be58095025db80a20d78ac62ee93ad52fd6c2040a2565df8b160ed8e763b594be5e354c71cb80f152fca028924baf52d83fa0f880063df93460ca863e123839e0e6837254294be5779562572950a52d83fa2eb95364e8863e0018f7e4d194b60fe839e54283e20e6837252f848e57795623e4859e531a29a13e96ae882960a221925a15e92f5558d60255897c657a842e10c804a56693ae3bc9cc661455df17d95de58ace3a55855df8958442575caba64754bf52f965e60296e1542c3720e6839e52d83e20018f7e4d18a1a13d950a15ea29618f95d6531859e491550b13d83720e6839e52d83e20018f7e4d18a1a8a5863e57594c61679285531d70a531971e5429665575d6ce52f965e5b8950b10b956d52dc63e0018a1a0ca8f7e542850e13e8902268820a52d8902237864a0b08416103957e54095cb2ae8af552dc32a18f899a281898656f94b658295ca57595361f2878e44b92d60c29199575d3a258083de070935611155cb542850e24088de0b055bf5dd83725a754b758094b659b837656f94d552dc39a0dc94b656fc7262c0550b26789860018d8e2868a02539cde619654df5dd839a0dc950a5cb969d4d1d7460e7839a0dc97a2537980a59d4f7f001863e2868e631828649286ce6253993463df8a194d1d5ca39894e6001863e4d1963a549834a105991e10153475728e62539800618f89a22668a020c9962a0d1841610b95de143934637b92aa82c83fa04b95be08b902200f55cb39894e623f8902237855e59184f657254e72808a0618e94e657c4f7f39888fe24088de58a8f7e5d4855e13d82c2575967f0a8912558ac902237962a5724f7f0ca863e26788fe237834a0d1841610b84323df8cee7e09022267899a2808a522d09c3637c4f7f0c989a2267899a1439f3a4089d6200f8b420fe812d286c006398863e123963a54994e6591841610b854210084061458a8a3368c4e595851201c86aa286838229d805e5d196c256296fe1678f7d591d7520e0962558ce0de0c8562b23f890254984f615854e72808a0618e97520dc839a539560b5d683725a15603580966e0de976d580c3720e7969557cd7520e797c5577c90223795cb0b095bf8a295af4a8830a449559f290834e00f557f01880a203b835e0539e3555be25654f8446551caba0d7553f028809a11154370efa0714d1c99e280898637d8d85398ca064648e6228092ad001ca0217580068a2909b4ab8e63180926d286d62a0e097591f5d4364d143ff18093f5001d67e1f58a0628085d618e863e1238e620e08006426842e10584325b09786553958a5df850a0ff9852572977639c9ca20c340070e08a1a2818a02175863a18f848e5498a7214a842e105843215096c25bf958a5df8bda6148e727288e860c880061184e6359f8a1a89447d72868a0628085d618e852a18f87d6426842e10584321508e62593957e5829646142985256b8e7a012952f38a8ef1398c48e01383825bf9786562977e5b0850a61495ca39c81f27288e860c88a1211847d72868a0628085d618e863e123852a27f963a549842e1058432150834a398957e5919612586960a0418bda0e6985252b8e7239e8e8638a8e3672c846206080061f5814658c87761cb885d398c04e29c83820c896c2562977e3989cb6614552754996020e0966d549c3720d99619426c8fe240856213c96ad286ca0628085d618e852a18f848e268899a23f89020c983da0fd84ea14185020fc856289f820a10c834604b803e19889862379d86286982a2ed9839286c98626687ca268812e240820a28695be5ba953e5b588861e39099286d59e577954654b956e2869525567d72660895f25678a1b2f681f26148a1a11855df0408b120ed8e7239e8e8638a95de01497131e38145577d7125778bda07c846159fc5e2175a26d539d67e539980b2ae972f028835d) (ReplayFast.packedGroup 6 0x52263473158c362945fc31d38f39222c9222225f6b31e82d61808d0a8bf9f6a3fa8fee3b08f3e32f84c212785b1796c8427964f9b2b78cc134fc6663e64ccf3c88d3d1bacf3e3bf8cce7f086e98d0cca21898dd18cfe2ba104633b0868f1d8cdc7527ef63333008d418cbcc9e374632b37e8dc58c9cc52761632307b87fa076631f01da2a98c6db4e1349a61669d9a66929af612b99c13f7cfde7856317735835d8b6ca2a8b663136808bc667e4cab2908a4e32aa0e9348ca4e292866a348630f5f9878e6095a7f69f9b554f7c57a4f7630b2489e298c0c10a8c0630709f85658c0c09a06f4557159855632684857f9c0867f949833cd89818bfcc7a34286027a462fb0f5a2f728b8a3a2bd62f301f83398bbc72e2c060d7215a0d571ec42271e61c787185158bac1fe12162e73298c9a70d5d4731e9f6a2b79d458b8c3520d580b67355bdf6e48bc66e1426724f82660ab5b732ed9b7104ac12a0f559771b08ee91e6dbde0ba99751e4c79225887998a2cdda8a245bb0b58d0616e5f23196864a1848de56e3c7167c8541329ea2da6474f2b3ca94116dbdb8e2ef9b6d8b7ca920ce477326f8b2e1dc62db28e8b6d8b5c8e623a855d8b4c0ca0ab62cf02680ed5b8cd025b85f271849f252dec3fa2de43330cc85c58b2c55615982861215b7f6df8bba6e362c701e8c15152c54a15189118b0cca237360473419f368115b9b6e68bba6e256e35b89f498afca8a2a388b58aeca322918b6d8adc6121925f3727e9f358acc92224d94718abe1ea369419b06681e9803c18e80362ab2a683397b7cc7a7b7629b1b2881d8a2cd0e362628727f86ba3ba41b706d803d8a0c9b6204627f24b89ca3028f25874e1d23f2626f3af85b5898cc023c9625b1809f6d50dc44e50d8449895c61e06882fd894cd02097556f1ae956d80bcc7e80b4f2720f86723c98a09892c61a192623f2a68c6188dc81620786ba21961db2a2a0e3885a0e22db61d37509f491dccb961dc48933028891870c61a86761bf180a13186ddcce0af615b3018b4a34f433f0f48a2e0cf60eb199887624460db2729dcd82fca0221c89e2343810d82cc14e056803d7bbc94a08c9eed818c1960d1a06182bc8da23d82bd082c27208260a323688f60b05ed32399ed181cc8f221e848615860631b080bd599c0ea5c79665816c7461ce8a82305558b562958624460433fa8ec216c5fbf21b89d23ce5f6740c803d7ced01a00f4cc333088c23335f370b5a0413cac9223ca588f06b988d413d04e00f5f3309e80da0af5f070699e8b2159f6579ccc7a3428b8a7795e370a386220c05dab0698b962065d0b274a0ad726c9da83a4ea70b58ea53bec91e3be5bf324fa0596fbc92a7745ac724b9f3165ac92a7c1546b20e94693ddca7e3dd4653175865161fc49e364583b0a082f560ac4ce88d51731ca91715d6ca025d6505b1769059553c9c65535823027a0d905cc11205c581b0a39fbd3d3c0523d357c72fb8a4628f8ba22fc8dd15e8c50e74248a725088a55dfcb8a85a8da15ddc81a20586ca8564eeb21c8ee91f8c8321ac87e1201c9be04888055dbc0a61c186d15d8c2760b29d4a780575b21d8666255974732289115c9cd0a87b505b3788c42089505741590595c7ca4228d8af53c7cc123c756eb24689d63008f1f3c78891415cb4a41556e33fa8f2234e56d717586595b3c5f619556c33228dde88e56b7377861a19555f321695f15abdb6a0dc9ac55a9c6622938a3625288aa75d82423184d2334889bd3cacc023ca56472908c8a37796455a7c95679756970ac89115a3dbee2ed9bf159dcc7a84c566f86599da125998d591e062370509340f96463ff962a42480ea5a3967637680c241090264128c7a5a5858640585da776864a40c85f6271966e879569731e884a24b9dd63ea8fba3ef9d422c18f6679a8a0a40b89662728d9e40a82ea404885206999695a3c65a177900d5a1c9ca87056778769041429c9c6097509300b8a4258a964640496860d78a362bd96660088d4a0ce9dde3769676427909242190a6423a1be24da0a279d567700b8a4258a964640496860d78a362bd96764105687008803a09f860a0ae82ca192894a176825959dd666409884a24b802228d900e1778d4a0ce9dde7768dda192903241285f62718c7a097966f342901d599c66219989521d0565f84a9c5d591c2e6378962a19689563788662883802200e80360b89646176825a0b0564719a8876240890e33b8d5a35e89bd58ad03e0c29001582c5de1965603280887619995bf32895bd57cc66219980ea254873957ac9567a255df25188a9572c95621d866632495bf09f8911567c28e159559b1849d2155fcc422559e6155bc18e1da8811558e2162db8b22370554f2468a093cac9d63ca8891352d87e8744d3f34f8966352553724b9f35544c93e8289e71542c30a44446ab01e8a8e1aa550300191c5537c01600681c552fc2a244454af2d08a514ebc0a203b53a301da1b54d1caba0d54baf2f68465)) (q (ReplayFast.packedGroup 6 0x224c92e2245dab2159da955bc85655b5fd705ea1117f3c9ce7865e2b1d8812d774c876821596f1a59d9165ae08214450fb21290f95d9c7ca1f0875a21854632739d15516c1a64ffc8524f8c75a20553a72da8d8d3cccc0a80b489327188912f9dc52351488f1a688a906ddce213f9d8106bc1ae06d47cf1d6884e80942633288612373418f4a8888e06393e227e8262492826e2f94263223922206382622b686d632b8b02161884a6e29b6a37d81d265b82ea6d5862647d42634a8888e06393e256b89fa1f382ba0839fce25282ca0988be732b8ada1b58b0224d924a518922231f85723ef884a6da97663cc88521ac92991f3d5ae063888e09f87ce488929e2128ae71618c0a5539d2665a488f063893656b93e22f989fa776888e77493fe516826e31f886e2b9857a80e86ae1ac9456214875a8e793a5774c88e2f995ae776818e4a789c67738f5e3cf9461223d2a256b888e03780c22f993e2776818e24d86d6279929e2718ae62129dce3d78efe79a86f64a686ae2149e29770e146076590f8f28fe9223d5ae0ae820e2f993e2776818e24d89e632b92a24a789c62b6884a7738f563d68f623c39c563e3888e19b990e214929a1aca3a63f98b822e292ae47d9bef343a341643d2a221286d62c09b6a0e6990d063ddc2063929256b80ea6fb9dd17f3d2227cce0ce4a7418f56b929203a89528088be64f8885a6fb89fa8f5924a4a889c609b818e0838c7e248886e2b7857a79da03a3eb86ae7a9dc567f3418f24892a203a8952808924a8f8885a57c9f32794873a79d868a3ef803e3d9818e553883a4a6543f20e943d78ac75a06c81ca2045dd3488924a4a792a2302857231f8922271a3ba78a5dc356b827e78292916fbd5ae4f88cae2529ea64a453e34f892a150ac8f609e9dc11b1c6c624453e34a59dd250a93e289f929d50ad29624b89ca4f8883e2829dd250a8f5e3cf924a31f85726fb5dd38f69221518e00a492542b4a589ca56b93e28f6942a48892ae31e883e161892e2828f5e3cf9dd150ac94a09f88722808ca224486ae2b6929624b883e2728a0a3d78efe252a02a1bd53e38eb9fd6518a3da4f8a3b24ff826e82994297edcb8a7ed9ef98fac27a78242cf0b382ed8ecd5ae8eba3b18f9e0d22bd63af4a492968f9a3ad7f5dfd64a863e78e895ad7f5d5ae7f580ea4a45fd77f59295833c92e2718c0a83394897f5dfd68ebc9ca24ba3ad7f5dfd68f6884656b82ba083929e6b192217f5d5ae09f894a2808ca221c89121ab8be634389ca24b88462828f563c39fd647d63db4a8a3da4a595ae2f9a3e624d89ca20f8a0a3d78efe0309dda4a79f1719c9f158f9d5ae2f99dda0ae820e4a59f524a75e772b79e758f8c27208b82bd8f7cb8a4a663db2f995ae8f589224a492964a888468618f5e3cf8ade56b80ea254a022492892279d63d7776929d8f4dd8622d894273063cf1a688b58f2cec216d63c72a38c157f5e3422e08b967f55163163858645863c307f807e0964e0770c8e067755f0321289362789f017f8c8e67f8637309f8639898c8aa31c9d85818c20e7b45e9331e9e917e0c9e60588b6a8dc4b537e08b52363605b07681ee21581c5063e05a0639c41022c95208f80891f9c1da07b817a20887e57fcc3261005f0b05e9c4176ac6ba76a429303582928185ebf30ca36d788c85a8d84fe33169e21380cb063d84be74aaa26256b8be624889d64a88e024a4884a77395367fc8f5d380c92230089d627e885a03a89523f8924a09b8c7e3808ad6782888a2429ebd2f9d5ae4a78cae8988be625292a224b89ce8f08f5e3cf8efe8f1924a31f92922b6884a6fb9f0a15c82424884be72168be58f1de9e4888c0652263c32829dce20892922f9dce208f824225289de21c9ce21a080ea2f982321ce88fa34f810e1d8a3918efd48a3eb8f22856626389892a18ecd4468e8c27e78262634a5a3a28ec91264a7a26203a884654da3bb08382b9898c9ce24b929e89892918ece3b24a863b702b835d8ece3b224b89ce4a5922230188462828f5a3c89e1649b63b38e892a2449929624b89ce7a7a3af211924a8eaca0a7a3cade31f857a7a35fd77f592998e9c16247163a30c292a17a8c8527a8639f06988118e6cfee8e5cf3e32f633b275a3398e4c85a1a087bd3e1c5be19240b302c8f858e3cfda3d99dcd89be26e3d5638b026803d824c922824638703782b9802c936802638300fa0b206281d906cc1b21ef637f08e82b98dec0d282c81e58ddca3600f63731d688521f14a5f29783211a4c90a0b2408b1a49cce853a1720226013209a0118dbdd668d0636b847925d7a9dd821a080ea2169ea58d9cfd63cf94898d8c16207b4be726c899276086822f98a8a1ee60ab273892e82a635f3028cc18d6c7f224463572e5a341617c8aa6179d851bacada24d8f3e1ba88ce775635324d99772b69f69522c5863e643ff18183fd4fcc27a65d53eb52293ea4fc634f21e8c9a244634b37e9841816c6ba215a059522c48e4fa8c0a) (ReplayFast.packedGroup 6 0x918ca7a2db645f27786821ee645b18b81ba37489b226e881e2428305915c27208b9d5d914c1aa108a1218c2cc0a162a3096bdc45615b847e6bd644f176a44b3788659546c27e15982ca0b080a2546644709d82f556fca0256f539309e9c694dec78e8884a6b29a96314cad3924ca85fa4de644309f827618c542b09c94291dcca0236b877190fcab28349c721a989462c058c32be8af632498c18e6c1a287c636f0b782f58c6cc7a8e6a259684c38e0df9a113d4e36e3d4a31990ec4d668944ab12a9b4d90de43612784ca68a643769284b26bd643388e8a7e5a7642f3c39d427be88ce366642b31e8cbd909cc92157642309f855d907dd4e7bc8066096641b28a8aba31b8cf1905cc8670a640b17586498fac61619263bf714a1858b1c60e19262bf90283018abcdde3739e5e3718cf62e48a7e76461c334285fe810c4568109e81843c9ba60660ef10385021025d27749a39582ac0ba0d6605b31f8fcd3f7cd0611585c23f75fb71fb8f557d8cd8633a8cee2ac8d157d6c27a0369c5d713ce0e39e5c1f3128a7a33a5b17055816600f5a770a382f9690cc8a37359bf8af88b676187b22509fb166ec41a599caba73d476f1db8b4226e812d52bc87621e89a626a94ad597ca828b154932c483b9523caba39bce6e0d780b62444af31c98af1520c3e228644a3524948252384d612899b9524d4925979a7612d9a29597c4a61369a41524d97a66084aa663548f52099aa12c99e1520c4de13484ae6c5543b009801a03b541b2f68461503c026006835a0ef83354d4c61e8674da77508f0e2e287ee0ba8da54d3c2760b2976207482da0bd534b06e9e354cec27a427c1920bd408b03a89522778682738885a022873a08c8d3e0549f61423d08e13184ae6c3508f677849666f421f07c821d41ec7662074f2b2ee8bc67074ec3006909d3abc82e7ed4e5711e9d7208082bd27bc1fa0b847e71f98eae03a9e2271782ba7ad9fe209c827a09f820e599a0b207689ee851823a01f808284a8e56108a3da10285de5044e5705e864a19585be1779412379840a10a8dd233f8e563b0a41e4d2933a4c793513b0d41a5039c4e3ca4e574d394925058ec250e49ef03a9c5e09c827a599a0b2076827e7ad82ba3ab9e22816801a047825a17596d61928402103832a8f1907a905a2d91f9ceae03a9e225999e0a09d827209e827e82c81da07b882221587e627b908e4c4a19e186920d1f9c92e03a9e223ab9666782827a09ca0b239581ee2158822076827e1f98a0a3d58f5e3c38f3e05e947a495925284391ee2e2a1c249a547b24b9e75395c9c627292d11f9c92e07b8822282892e3d78f3e3958f563c39e8e49592524968ade1d48c027d687e54bacf3e79d4e5779d926527bd30e523817a09f82764a1926246a8d0627b82d68fb8e563948f56282954e22e947a83b9481428ce6e0d78aba1d0509f047a27d423d2624b692ea46a860632089ca1d488462e2a2ad421c5c23c7507b03a8af65974eaf5998ead414d08e421909e428907a84790513abc0ea7bb8eae8faa0b13fec92e3fe419b21581994c8dd1e0ce8a861d0531f301a3bd3abe41a03a81ee20881da05e9eee71782ba7ad827e090823e851a42216f931e4c891ee31fa41e3ab928a48785724f5cc0682a4eaf3ab91e94c8d38a4e793d63b0c5fa34182d68fb8e563b0a1a616c531f46a932246b931e15c8c7e301a0aa46964238f68649907d2363ab9281906c0ea0769eee17789e2022a1467179eb6192865a09fa41737686410cbe2de103832d749e4060be4cbf24b8ada7739d2632f64133f68f66553640f09d8dde3229d95902c956901c2ca0b0809a019a1fd8dde3760ce640301aa3ff2a183398fec87e21c82598fdcbbe2ee9bf586dc94a08fa1b58fcc27675282f607a82da78063ef0b5826e17e82ed8bcc50e8bc63db8f6841271e84018f6c07e8b7833a1038a2e04784220f55e2f2529e2d6d3db4e6909b1612e9b096d3e3da69d84966d363db12484a269847ef3c39d421fb63d76de83826a241bf20388161b281bd8f2c95633b4e0b31b95de318433f13a83da382848600c833d812da560de9a0d65fd97e12d9a6174bdcd6812484f2139d2d8eec9e23438d7d681da066e784c66a463b307e82498ebc87221e8c6d8e9cca237447ef1fb87ea2339f7d8e5c2760c04e0b007801a0f68e0a0f4636f67099da135997d78cde320b697613f3c92e3f3596b65a85195b8c9ce24b8c7a7d2825e5b88fee2f0a3958acdd928db5c472bb8aea7644c47311894671154872469485742c92e8ac583b2479d093dec2da60e412b2cf81290d8c5421058f7a0d883d580fc93680f5dbf2479dbd814c9e281460bb248a0b9339caea339639f1d78b418a6c4fa2fa8c6d1afcaea1af8735516cb82516627f103a2de1004f1f273891a3c761132ba8cf5821c66a19887c9820cd3a1308d4580ecd023515e4b2e594595dfc85a7924da736988ce5df602f1d6a29950fc84a50f548f27389c6523602b2519d89)))) (q (q (q (ReplayFast.packedGroup 6 0x718f5640b902220e8a0a773954e22e83d203a95f27ad93b2412902a401969e1d48b4a2fea0450f4c3d24254a430718f5640b903e20e954e3669dce5c98a421d4904e09f9e0a409504f41f95f24204d9b27393b1290de8220e954e2e29dce87a875240c902a0229025071d03e40b902220e8a420718b7727393bd290dd42293803a3429e824ed8b8a17d86021fb8d9a05e8c76290827e753855e12184ee1924a43008803a00d802e418a0f241341c740881c657c904a0f4ca4228d8afa5b041c740b9022255866221d866600d802e2dd83d24128dde903975a56f9d1229296462648cfe5779822195865a36f861a17c81c607683f241583860e69a65415c9f254798627c79925292c2d640143d340b902220e83d237790490f4ca3629290222dd8b6e293803a00d90765b583d241598326bc9bfe572885e12280ea717a4826ce9e46167850a6f350770088a4e28d8c6e41d9e467574b7719880222928a4228da20e378960a2dd905a41d9ed20ae9da288e53bf27193b14eec26a80d9e814edcd0a2e28da14ecc662008803a00d802e7d9a20e411539f31382494e5c946324a0e94e3cc4e252a4ed4e2c4566c25383865966e12684ae698537f26a899e244537724a9e994dcc15e03881ed4dbc9e275d536b3248ca237d52032a6a29941acb128865067273a41281f4a271858a2642e4f330909e0d2aacc125214a272898aaa1859116419861647a861e18592161858f3217d9d5a47c5067185906617591b5419d06618592122aa861641a9115429c40e452506b187861648589322738f3218585f63208d027fa825e3fd8f66879a17e20e91fa47f9dca48050679128f32185861e17d920e24b857a47c92163429d453ccc60e18591ed2aac60e185861e17d8aaa41a8f3241993764e3938a3428c7a24890a64e150673cc906a09d9e0a2aa861618785f628989c624690664dba0ca4da939d4dbc5f6187861609d9e0a41a8f322898aaa271891a41993da4dad54e3d78f3e80250674f0a0ca4e54f333cc86164049e313cccaaa220827618386163cc8956757906a0b29d72037906641d934e47b9afe47a507700e8259419c2760b2a29e0379376419936a4d3856a6859aa28ff837a5ab4f3318591f2183861647b8aaa185861e17d8f324f68c82342936e271891a41d536f18593d13cccf3218591e941dd06a0974f33185861e4858aaa2489e8277b8f312aac616481827675286164048fb5289c61648243130c48aaa289506b41d8276752861678293ba41a8822183a3f206493b2782906a3ed81ca0ae82ca0838072255803e4ef822e4dc88324df93b682e936d4dcd3824f1a0ba4dc53bb208827606882f626d82da20488e2199976141dc82218593ba06890768fc53bb09d9e0a18593ba20d93c94ecc822079861609d81a24829e0a20e884a4ec506f84e833941ad06a20c906d4efd3be20c93cd61ce50a67082aa61c650b0a8829e6325f137c4861646d5f1314a91b6281819e842a0fe7c489ae0b788ea2438e6e28e8ac60f484497c4c19e842843e11382de7c462032b7883a3fe609788086b282564ff47991c6476a4fe93da50593fd00e46d819e185a10a83fa50683c874a470899623a8c827a09112342a4923fd89324758f6685f89c6473a1e693f650746f9e3646d642f2e2a42d940c83a2e29fb593fc68a47264fb17f9d5993dc5fe4705d5b3209d5a7a064f32b69e9185ac6b220d8b8a85a9f75756ceb209a845675664ef09088b182ecc0a31f857282e6397067a39585cc2429234f433d09c9974bc2760be82f60678635741e1727414a632989d2d845c87e84564eb6ab9a0e12c9a95939c4fe15864e31829c91685da166a883666945a170e0837268564bf627836662163b327888728838c3e76c8cea74386622a0808223f8c8e321a3b22948d1692f64df1838655936ca3e329848615764d70429c25325cc9611f64d318786550a5c02e00e829683a64cf322894e7118cf5932c38a6a958a368498a16bfc45615a9afd931c85a1f160773229a4281d8dc591dcc8a91d62e328099068b889aa7fd64c310c9905774c7a681343570d58e660d48a4200587490b8c03600e82e27744aff28f8afd92fdcfa35f64bb127941992dc7aa6e340cf0a680cd92cc94a75d4f830168f812ebc1f22eb4f4f2808df5088c88601482223d364af01ba04d92ad0be30190e5929c1aa3da6003375a0015f1d7c612164a360689ba7e75e370679e35927df4e244649b32489567398e8233b649732885657eddfb655360cb342a0c925dc92e31e8976258825d601cbb62f198057dfdf7e1f864930679eaa8539cce076648f313a029922de26761648727889bd78cc95678c64830ae9ed21cba23983cc27683c647f255976191ee0d22be647718689568ab5fcb7f29ff991cc7ce10e9c4191bc94e7b3646b24187391a2c9b6265885a1a2815e1ef60072798b6a8015a9f69383666a74ba71fe8ba58f9ca868f962f32a6a2f1919c9121c382c98cbc356641a32d) (ReplayFast.packedGroup 6 0x8a8d260878cba5818c1a7df96c621e88724e896e634b91c65bc96f60ca8c5e5b296bd08ac21e3069f7e32e960626a898a08a96e65af91c60ca8b7a3638d8a80d9fb63dd8aba52b4b7b21d887e0dc839a59694ba028a0b2442488b1dd9fe508acc1a32e93a2581421f32e960630693a256e8cba5819f7e08784fa5bc822a2228b7a5b4888626a88722628d8e82891752deccba5818c1a21c9fe61aa87aa5b98bca5b6422b5bc96be0a88c1a32e96065b18d2e5b988721aa96d2221805a3499f7e123822a3918ee234a87762de488b0a896bd087d5ba5af9f7e65aa0a20a89142913821e15e913d087d5ba5ae96c67df848e32e96061468c1a65a85d23b48e3e5af82a2087805a828839e21c91363b78e123ae93a25b98bfa07ca04e2c384622848a1e2f785922d389d2222596b7df8cba581851a30693a25b9887a21c8d2665a96f63369fb5813df7e14696be12396c621e88723b385d2349996a5bd96cb33696dd0ccc52e16583323d253fb5ae96be23c88f65b2855e14b85964fe4c1b59f8c1a5afa04a0dc965a6708649812d6de5af604732e960628696df0e796dd59fd4ba0e696bd306df7e32e960630683264714c1b21c887e306824e59f60375af8372596567f30695ba59f96bd306cc1a56e9f7e32e960621c88f623696be0b191c64a7832a0e783725b7965a8828aba5b488862bd96f233696f5306d6c67df8cba58189ae269887621f84f65af8c1a7ee90ca780839e0dc812e5b7965a10b96657eec8f623682c97dfdf7e54e96be7ee839a52e600b21c88ee23687421d187aa7f95fbb32e960683196e69009fb72f196dd7dfccba58181327df94ba01a832d7dfc87a21f84865ae96c67df80c232e960623d88da5af9fb656e82c60a991197edc87221f88f6236807e0b282557dfc4925af5f7b32e960601f94ba0cd96be2a183a65b75f6701ba3c57c7c1d61024c1f2ab8c1d32ec3825af4cb3221878e4d84c1f21e887629ea065306d6ca23c88f65ae855e165852e4fd477b01ca3f919fc67e1de878a3078c1a3418cb232e89817c5c2a222182297adcd2e4785e9b018887621f810a8e25e6b57482a65385e0f57382a65364ee709f8ee577ec78e5f559e31e197dd663c91e77e582b27f88ee20089bd3d4cf52663982a66084ca6785b4f4c38c124bd44ab12aa4366d3502b09f856112ac4aa40a598f3d4982a12e84c26635def07f824d45bc9ce24b916e7de4d83360832129ac04e29a4ec30428ec15b8cd025b8492321089212e9c43a2e953732169371756c27e9255d47322a431744c572816419b03581990f4c9ca0f45b2321f9b212ebc4b62eb5cf3072a3013e0ca6e3e053a30fe93a1311c9de311596f198996d2d4c9e62d449232489f156ffc94a8145b3b24f9fb9348c8763485b2323da0716bfc9d681f5a1b277a391417da1a3778c8a90c96c22559a424178b96071a2ad417d05e81d5aa78e3a141686c61a47a59c32aea4e2602597f3238aba88e59370d2856564cc07a1aa87b2854a04d64bc436890592704193252e9cdba2e958c713c98ab0819c9561edcca2cb58630dd837292f488f277888d60cd832618839e0e698a9618d83262783a26a958330dc83760de98d95d6d75a0d98372812575b5d68382932575b683839e686566f00680360478749591db2267a849a6dd562b639987a12698c557cc5fe577cc8287955af64c9936127992d547c952039c0e60af53db10a9cf1155c28e15553d356b91914f3ca327b653cb2c5859e0ec53c72e5a4594f0e20a07853bf096803e09e8fb54e7c18e4324f173c58fee85a50933d58a0920ac82a27288c22338a0a7f79ef941dc0ea1d050430308ad679a502f2728752340a1ed3c9cc823c941c7071901d3c9cb8a7df47eb2b89e69008c662008803a25189de75d939e27795dd071c1c6410903e40b81c640887ea411883a24b89ce2828f5e3cf802200e803600b8f2679d9f393c9d03e40b81c640887ea411883a24b89ce2828f5a3c89fce405900e32ac5d67c847eb20e892e4ef8f56282954e2708966258909240c8f26401904a2818b8a7e29e723fc86b23c690261fa9076250817a09d83021838ca94efdd424e0904a4d490924014f272808f254e0cd0a7e24f274d48f2541dc9422788662008803a22a907675d509709da0fd420c61e79f507f25495bd41dcc5a0924f4334189f21d48f41415c876199894a56f4f2734382e10f4c91a3c941c70f4904a40881c6400903e41c90550a5cdde008803a0a59d120925073377a4d10a5cc8a3778a02198894622a8992371a0f61848295418d382865849e12c997d3ffc62e0f543d340883d240f906240b8ffe008803a00d802e4019f3a2819e360a3a1f24e5817a20e8b8a7ed90710f4d07640f85fe3208932342902e0f4a13541dc1c640050630719629415c30a40141c70718ffd413c642192502b6d38d9a90ea435366db4e130a4352ddcdde6904a432be8cf10f4cb7640f41c740b81c63d5903e20e83d25538d990f4ca42)) (q (ReplayFast.packedGroup 6 0x7288e860c8838a0d98a122858462383852a023966a55197690a9c5020eb82a619fc36659a42a714082a616a974e14083ae5de85c710c8ac60e19c9253345af29c9631140c3820eb446721e887681a43af11983ae114961e147850214dc39e58d45030889651119c3ae0a985aa11483aa04c887a21d88f62368aa6119850214697925eb8a9a10c8ac62949c922c782c678390a5140c3ae2a984660a985aa114848e23c88f6236850614085362b185ae157843272482c612382a6141853611488f223d85aa16b855e10c852a17182aa54594a62f6804a07c846254b8e8d171d14a175915d16bc1c2028a4c20e694e114dc5aa16b81020c5886a21c949657d97ce60d804a07c8bda17183b639c8e7a3a19caa3e78e2a506813e14d87767f997e21978a6e3e088863dc86b619f45c72c4981e0fd983e19198a5140c5060eb8aa611982a616a810238f992e57d97ce60d804a07c842e171852a1404e3f16a95a25648ac610c9c920e694a1140c50292e45c7399990656844670eb8aa60a985aa0dc88f223696a2171967259e8bfa38f969a3078cf211996b138fc3aa21c8bca2f1968a5a4800a5a0871672f4aa70eb81028998e7a38a8aa60dc8bd656c488b22296812a9c1028998e7a2e082a616a8aa60ca832638f8aba3ae83f62ee8bb65ff4ebb040a26639e8e2a2f595cd38fc1020ea831604c89ae269887a21d887221f8a5252b8b5a0fda3c657397925e5804a07c865e383808e0d68eba00f4aa7040a26639e8e722c583aa729839e0e68aa628694da53a850600295152a9c1020c5848e579979e5f6804a07c85066038bda3a1865e29b8e0e3dc8aa672c4e1b2f197710ebd6160a985aa0eb45cb172a2650ebc10223c88da57197425d385060eb932689997725de8c1e33c978a119c64636e8d6e37a43af012810217242a70a995c6040804a14081f20128102123846628785ca0ee42a70408a223878bd604082a60e095ce56a85063868e8a39d83ad386d5fa2f6848e61f845e89c95b214aa4c25744a2372d83ad0a9c2a657d97ae2888baf0e09641288c04a040850660d8bae140ce8e38a81350a9c1020ea88728998e720a98a22573838256a850657e800a576a20a1404a233a19ca20408316123804a07c8bae3d2846614a85322848a220c880120239546171d6725aa850657f42a7040a2662ee8e723a182a65e7980e141838258d42a72eb8bba579422321e887229f8d668a4413b04c898a19b89a61f2887222191564d882a61e39771033c132262866e26987ca21c950632c94a5002c13a19b81322a189a621c898a00287ca03395061e382220cd936201f88865294223541878e04c898a19b89a61f2840e83b85d608894a5033c132033840e83b85d60e68132262866e26987ca5dc95c61e382232218221033c132262866e26987ca21c833601f839a5718cb25dc40c734b94d9002cc1e087813a29b805219781021238a860c5887221f80c614085c653395c65d0977a01f84f62c5a2665be8e721678bda3a18e1a3dc84662a9800a2be86d6033824d171c13a0878c1e03185023078102123839a54394a6536a26613d8e765308ed616785c5140c50234ad5c60e694a5031cbfa014865e040887223d88da08388860b18d2a13a83f645582a20c594ce5be977a03181f2713a26534ac8da23d820e0b1810212388721468cba38e913634a977a364e2667318bd534ac8720e69e6a0dc857652c85424964cbb5d08c1b0e694d904ec48e34a8c1e04e8bdf014821e0408bd63888e1e38f9cb68999f165de413b34a8bde29b865e04e87761e08bfa364806a30684f657195e21cb9d6a2ae8cb9306c21e040813226b89a621d887e23c88f63068aba0289c92602803e1578ebb10b812d306e26639c8e7e2c583163ae8bda3064ebb3dc83122a9968a1cb9d69364cc1e08788f223d88da57d977a5fc97ae13d872e75aa2ee5ca8aba8b68cee16785625a88de214c93f504ecd2a3078bde014866e087810204c848e269898a3ae8ede13d813a1ef872e75a8aba0518e223878e8672da2665de972a5a8859e3644edf01481023b495f504ecd2a307805208781022a184f604e859e5ca8ed32c59c8e0ed413b29b8bfa01481023b486d604e4ed323c88da2c08afa33ba2da378941d3aecc1e29b865e2a1831657397ae13d8b165c083b62f68e7272a8f7219d8aa6391c6d62be4d2b2f78a1a04c840d2f7ca1a14084ea0fd85d62f74c1b5be83725984bdf3068bde22195c632ec37256c4c1b2a188f223d8aba724980a52b84321574bdf04c898a19b89a61f2887251287821e397ee5dc872e0fc8b7b0dc96990fcca86771422321c9449087c87232e9606087967e8128a1a900a20a0fc83f6141850213a96d254e96e65bc96be56e96ba29b822108ac87a21f8485087ccba581887221f88f62368c1a01d821e2f78c1a08a8cba5819f7e08796be5b1898a26a850e0fe8d8e5bc96e634b8b7a13da0364fe99c25b74bdf0b2824d08ac21e5afa0467de421f) (ReplayFast.packedGroup 6 0x21c898a7f99cbe1c587c513cc87a21d8b2a2a48a510facaba0fa839a0e897690facaba0fa94fe0e794cd119c87272991d622194e90facaba28a800a087806a0cd83e20fa97fe0e797710facaba02398050c8c3222ae83cb579839e5714323123800a08783220238d2a04c89ae26a89a621d887e23c88f6262806a72480a200f841a10583be5038dd20c195d27298a9217187ca4d6931a18093650c8c87a21d887228495aa0e2838657994a666e8aba882957a57680fe29d832239a8e2a04f85c6088cb2a79541471079c91023c00a08793da02385be05183ca04c82221048501088cc1e14984662b195fe0e29691051c3ca002821e2cd836604c81460de9635051c5be26a898a30784f21048d8e58f9eb6592408f0f2808e002821e123814658595865d080fe0fa8a6a5dc4147023800a087814686b9669051c3ca023800a08783425d081465d6851e08897890f2c00a0878b3614d808e5da83ca5d083da86b88690f2c08e0f2800a08785be2978b3614d976a0f88e190f2c00a0878b3614d808e5da887a21d83ca0ca89a229443cb10983c914dc87a21d8aae2a18a51023c08e002821e2cd887a21d85362b1841e294832a0f24537023800a0878b3621e887614d8a522a182a514dcaae0a9408f002821e2cd808e14984f214d813210484662b19759023c00a087887a21f85ae147848a02383720e6838257fa27a52a408f23c88f60234a172b1841e0d680262ea45af002821e2cd84f214d83ea0e085ad171d5ee1e395d916bd63e2f1963514dc00a0878b36051851e86b84f25d64503002821e051851113cc87a21da06d051c87a21f88f223d83ca122808f1078426159400b13c808e051800a1408c1e13a838214d450302384f200284ea14083aa04c840a16b400b13c808e05183aa04c800a17184fa2858c1e0e795e5285d5fa57389aa26295ee363840e7ad45c714084f1002c4f2171813213c81460ea887a21d800a0ca840e2c78c1e2948ac60a9c39e0a9400b02384fa0028a160514aa75e98bc65e74a1726281020ea831626a887223c88da4758a5e2858d866108cee4788c024774a5f19291c5285c872475900a012813226b89a621d887e2e9a0a204b8bd642d911238881da084806a3858011171c1320ea840216be0a252f44f302384f217181460ea813221e887616b84020ca840e2c78c1e294976a268cac621ac37a59a45c713a961516bc08e13c95c6002887258584fa475867e7f99cbe21690b513cc00a05185ae13c804e040848e5d0978a38e974e2e995863bc8a6a3888e265dc9ca23b58a5e17144f3013808e040848e13c45af013831e05181020ea8132123840a30789a25da44f313c85ae5e0400b023800a13a886a28583825d78bca5dc4a1758f8bca58b4a13013804a56a486b023800a13a8146040848e307886a0128a1628497e9285cc1e2f396360e09769222c39e585486b22295e1002c14600295e221a8c1e222cbce579486b578813226283aa269840e22295ed002c13226283aa21a840e26987c6473808e12388722858aa613e9fe62dc97ea5fd800a5f54b731e099e12a9c10221c8aa61e0878658f97de5ffa20a0e195052a9d7ee29a962d285c13226283aa21a840e26987c6473839e5dc87865d7486b0518c1e21a97ea0e7975d284d62e268e0de297486b0518c1e21a8bce5e7486b040804a04d8e263b581321238e3a21a8bce171cc1e2c797c226896360e083661719691268c48e2a4a2462dc486b3078b1e0ea887a21d84020ca8a522b18bce5da82a70dc9691023c14602383aa0a9886a5c589a23078bce5c649a35c58132269898a5c8840e222c7c6268486b023848e57081460a9970238e970601281022f58e223879cb621a972264995822e9973921ac86a307971921adca2123886a297960d21acb1e21e88762a48a522b1837a59842a70ea82a658383825be42a714196fa5cc82a65c3800a1adc39e5c642a721c9cbe0a983af0e694c10a9c872882871a5c68bce5c541470238102051972a36495c1051c3ae04083aa123887213e82a6571977a5e0804a8998e7a38a81461dd8bde7f997550a9c2a61ad83725a846b70a983ae13e81020ea88728998e7a38a8bba0dc95b25aa9692012800a222814519fd78222197550ebc1020eb95aa36496410ebc2a60e0867d0a9c08e0a983ae57395c257184ea140c38256a43af02382a60eb85021ad886a13c97820e0964921ad7420e0961d1adc4fa13a97b1140c08e0a983ae0ea887a21d887214086b613a979e2ae8a8600294ae29497967f98b5a72946b7012810217286b5140c3ae14084ea2ee86b72eb9779140cbba5eb43af0ea972a5c096fa0e0960e0eb85065cc8aba2a1800a52b970e0fd9ca5118ca720c843af2ee97190a9c08e0a981020eb8d925ca43af1238e3a040887a21f848a1508d925f342a7023887a21f95c212282a6150859a574408f023859e0a9c48e3e4408f02383ae0e095c5023c3ae01381020c5848e07c85020a9a26639c8e7a))) (q (q (ReplayFast.packedGroup 6 0xa5c26626889ba49b9222449830e4a984e636c8876492a11e0a54877139887636c8266748912521dc30e4a98d1a26e847e606884f4e79191139d222268830e4a98c0649b85c2099912634385ea3468992139a2ea16b884d139cd0e26885ea0999126488926e170830e13992224a98c06252884f3199bd5139c266449922249b8d0e26884e6115924a26a95be09f8ca22809d221588626165dcd682a44e7488926e17085ea6c6430f099912640884e61658d1a0c3847d165c4e6099912648889a249b85c24088d0e17a830e21d9249139c2664499222268926e34385ea26e8db21398d1a119847d139dd224929b120a5de7e464426713989a2099926e1708d0e17a829a34689ba4f4981a6bd9249099c596482826637782960c2a4d246346eb0c291890a5c26613985962688cfe17089328ce830a48189460a6829627386ea2fe8d423f68f667738a0a85f883a2849196467919a71186822134a133778c8a280861e29d9a411bacdde3229d0d171e43e2be45975ad8265139d1ea53b918648889ba84290bd099c4e648d84e62688d1a09993024a08c061628596843847e4e2925d165cd1a3438c6229fa23e13982664a09302162a10e11f925e1159a260e29b01099c4e62688d1a34393024a085c20998c622a58a8a2b7858a30189b22648cc23eb8f2285691da4b587ca05890dd099c6ea16584e62689302469858a171820e4a085c21628c06522931e3ef92d63939d8209980ca4af45c726892824c0a11e497861232885c23018d1a343899261788b625092be2b68cc23eb8f2285692d665b85c648246eb13989a24a09302170893e33fa33a4bc459713992a115bc21a4a744e70a689a226e84e64a9926e4889d12492981a4f444e7139a12684384e60c29186139923a486857e31f829a268859633f861e34a8bfa3e18fb1139c59624c829a2688d1a34389ba26c8992139858a0c2856e284861e34a82fa8488c622a58a7e2a288ea617824a8539cce1f2a12a30186ea491927631f96851badd127f392524938fd621186e9284d18a744918d15bc9a230189ce3478d0e26e89b2606918e42c9fce3f68fd63d98f3e2828cc22088ada85f91962849199139c29a26e84e615b9262606a1d5139c4e626e981a0a6a1d5139c9a24a185c216589ce3468d0e26e8cfe26492620c291aa1878e0e2fe82fa23a985e08384e63a58fd63504e0f0a68d2b26e89920bea12223aa15d165c29a2688d1a34382523198d2a11f859638392628699b4e15b9b09383cc061628bde6c28e0b496845649f4597346847e3438c662688cfe487923a48c921a31f857e3008fb26e79b0a36c85966d74d2b26e8d2a0c2981a4614d937148d3934ac9a226e8d2a0c2981a4634d2b24c89ba33f85c28ce830a60691a132cc30a46b4bdf162821a30299d9268cd0e26891424aa89ba4c1830a46b90e68429211268cd0e4aa89a21869211268cd0e4aa865634392aa3e189a12ebc45615c9af9268cd0e4aa9306377930e24b89ba42091ae4a289a23468cfe2648ea6499827e748a2ea16b92fa2718c0a0b082ba25480c24b18ada2128cbe7738ba72338b7f7ea8f5d2dcca8229f9d750c8c32216c4a7726e89922519d0e33d8aae3f44a6b1319a2d297cdae1954a13686a45e760816271649a3343923d222cc0248c48771159b1919fca52171c34a8b245af252985d14ddd1e75d451f7478a9a38244f301fa3fd119cd1a25583eb09f9d220cfe2ea0b0433383486d10c8ceca3db430f26a8a0209f8956739a4ce834a499088c28e0678305033cb7277e97ed023c8f223d855d012d5ee60988865f7400b002821e01283720dd808e08883e2033422301283660dc9615023c04a0dc808e5de8bb65dc40cf86e94cd012c04a033969a0238bb65a840cf033800a08781f32ca83e22a48b7d033c04a57f838259a404b023800a087848e21c832201280ce07c99ba2ae82220cc83820e194ce88297720c38bb639a95a25f88e2a03f97110cccaba08896422ed963d088c87a21d822107cc0ce07c888a58d41f30e0838a5da413b46f91e6181917d033c322002821e04c89a621c898a0fa84f207c80ce72480a214d84160d783be5039ca62a687ca04e97a65ec8cb25e5413b21e88f223d833e15740cf07c800a08783ea13c833204e94da54583da72980ce53a413b07c8332002821e0fa84f20c888f6236839a5d083da72997820b1813a5d543331418cb907cc00a08783ea13c832204c848e269898a07c846613e8a9a503853654194c2533839e53f833214094e21f294ea105878e47f446716f84f226a887a21d898a363851e294940e14d9506545846634b83c2484453721d887e01aa25d147c98a26a85be363813226988722a7832a1f291d647891ce8c3888634b97dd0c6cd2e60341f313c839a0e8851e012813213e96fa5da831a07c99ba140958614d9755147c51e5e0453703f80923bc865e76d451f26289aa16f8d8e04c89a621c976a14087ca5d5977219f8d2e1e3947d140c9a6) (ReplayFast.packedGroup 4 0x30189ce2b69dce6e199fa3d684be82343eb0c3921e268829609991224a0846621d92460fa89522c048774a18c062738c7e32f927247087e64314467407a47647c430f26e829621d9082119830e2688cfe2458a5e5a78dde2dd8bfa17d861a48285c2273a1423f68f667738a4a3f7901a933924d292c2d6292a4ce4654a5f1708a762738a5e1159d1246a82d617e85b24388ec63d99dce4b087e64774a5f2978a774c0a36a4694a5f4988a13301a3667f3491736b8dbe195829521dcd1a119847e268830e0a5826644e911e1159d1244f8dde15a9b0d119c266119913a0a586120c389a226c8a5e21d488b212906521dc9ce2dd913e24b9fce3f68f662829dce208883a44aa02644c44670a58612328830e2688d1a26c865609f83ea1198dae15788e22458952252a2ea0ae80c221d93024bc92be6bf8fd676f882220d880e4b9487727388764198a0a4bd8f5a3c89fcd21dc822212883a20392b5139cbe6282430f48d89a20c3923a24b89ce099911a0a58cfe47a861a13992267738f5a3d78f223cf9e76486864a0fa85be252888a35044e72b7923626889ce0a5826644689520fa921a31f857a3fe90be20e9daa48b43eb34686120fa430f0a582664179119)) (q (ReplayFast.packedGroup 3 0x8c94daf13ea2a934aca660148675347c83a44c4d1b2119139266ca2a2664cff3098bf5330c9e61f14cbf25186a5318c4722fd4be725189112ddc94e1ce4a770718ba284f8b991cad1721ca891a2499179297c41a0764a4b8578251268cd1a3479d66852495b249a3391c4c71225649173d4a2ea12a48770059f9916bc1621f1451f699849a6914467211a3be72643eb8bc851d0c3c01a7dc429709d933a7b8426726882660a5830e48791224a084660fa887649143eb0fa830e48789a20a58266448928211992863468d0e33f89921849d228ba85ae319891649ca3a24314917) (ReplayFast.packedGroup 1 0x2484d3329885612d3ca6634a8d322d34e3f6d68bc66d54e27125849e6a44e1b43293d224188e641d4e170949dee1454e0f2d787c936fc9e2))))) (ReplayFast.packedGroup 0 0xe8f2899e7d393df8e7938bd1248dfee))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,58550957),(2,28367464461),(4,7154040715702963204),(8,17139791922840),(18,4403831274281687125),(34,14664815948433),(35,28369841842),(44,8670640303840903),(49,3807662110110177800),(51,8318039591262733),(57,7613657560721541),(67,8811378329066123),(69,14311925762056),(74,53304491),(78,17479219887167),(81,16454869929609),(91,27425579149),(92,27425327757),(93,4511425704497862283),(99,25807876639),(102,27835835015),(106,6837815472627332),(107,7296520127323780),(108,2032968233056112547972),(109,28642218675),(111,2198916836731160961162),(112,32125832838),(113,105667),(124,62215845),(130,12252776573075),(135,55399466),(136,6697629890983057),(137,17626207213756),(138,55404723),(148,28501422229),(151,1173570163732780195902),(152,17626474054327),(153,66975412),(164,13837222617735),(165,3500398229374706308),(169,31193910329),(174,40183944),(179,13479879285156878),(184,17209723291294),(187,10066995192540174),(189,21381065870),(190,25543128214),(191,25543128206),(192,25543126158),(193,13078081645710),(195,24199113355),(196,7335878853892539431),(198,4403690527253647421),(200,6363379435918091290),(203,6627054318852228),(204,1102362877613788389780614),(207,8529485658665622),(213,13081173905055),(216,25682597543),(235,14523736027698),(236,40024699947),(237,40024692234),(238,20492646372874),(242,31193901076),(243,16447354001037),(244,7984500742729),(250,8883330576640165),(251,62215821),(252,31325245093),(255,13218600484383),(278,10770410850248210),(279,10774259678341171),(280,20081804331524),(281,4404724131723323),(296,8597929985124405),(298,16792832002101),(313,1155123067815349755964),(316,31320001173),(319,64317077),(320,8319551822711436),(327,9019453347219477),(333,8600134121515173),(334,1465024077460194977409558),(335,5588619561984085017),(338,4006810751191576243),(341,6697630563909266),(342,195449),(347,14594312778261),(357,4006810751321329302),(363,4259152931316128401),(366,5660923447027979295),(369,2153160792835913755780),(370,7633636692996),(399,17483249002559),(403,17556937472159),(404,17618139966125),(413,11406618723912196),(414,11406619797654020),(415,1163938434223496761272495),(418,14114511200901),(420,29043274376),(423,14595962014340),(424,15695473642116),(425,15696547383940),(426,31865277069),(429,15971285234226),(431,8776811894903492),(433,4439684908055109270),(436,15833181032070),(442,12528176622617),(443,3026854291336740506632),(450,4439755275993715350),(452,8740664913529496),(458,33341648985),(463,15970888681608),(466,13357121608836),(475,4295746529001019531),(476,1216004459163160929973386),(478,28367202957),(484,11688643994617868),(486,4403689086428172319),(487,4511953607518925965),(496,16245767637132),(499,31998188233),(501,8950045889560119),(504,11759152459977801),(505,8739562842305169),(506,11546532117254664),(507,14539887831195150),(513,2310156276534588028047),(515,16383207118022),(516,14321487285390),(517,16383207117966),(518,16383207115918),(519,16383071587470),(522,8192407150157),(531,50412665),(538,28363510328),(541,24199113351),(546,4404723728021045),(547,14872049166469),(548,11971014608316948),(552,16862759955090),(553,34017225417),(554,15147331848340),(555,17418832654996),(556,16796599290004),(557,16797136160916),(565,7642263195390348310),(567,1144918902468562336425092),(581,8601642183247925),(584,5914114246525096469),(598,4406441711528473),(605,4476743352096318),(608,295536007888346133676176406),(614,31870261420),(616,4620675312551296175),(635,21247109770),(642,24202299093072),(644,8606200395317),(645,62740135),(646,31317904009),(648,52225922570),(649,50691743),(656,4494257382877147336),(658,4403268665779235474),(661,8847524773337740),(663,6169038598510728),(664,2272956331818542517910),(666,1755653024442389652501),(669,4620111194644126910),(681,16248990431292),(682,11971289486223892),(688,32130567823),(697,4263986241507893),(700,17073763355273),(703,17075106334920),(704,65131208),(705,217929),(707,199475),(715,8425243860378778),(716,17694256365759),(718,4241209726855632538),(723,2237627806217439757),(724,1197068966794989407399605),(732,16042431721685),(733,8775229331048584),(734,16246160021561),(735,6362747906614922248),(743,17486885510315),(745,6363276772783460872),(746,32123737738),(747,3429006858427067957),(748,1807455655721070312339544),(757,35975862794),(759,8595173534886425),(761,4494255868762229910),(765,17212950832818),(773,15696548432516),(774,14525078206521),(775,32140284627),(776,17414668774036),(785,33480354509),(792,8813030826404499),(793,17350658468020),(796,16863704746628),(805,17556666149043),(810,8883530148702893),(812,17338547094041),(813,35981634061),(814,28369293372),(815,8776605868591748),(816,8917891906114700),(817,591413968163010435381304),(819,28672829478972),(825,4620463864878575817),(826,34425137384),(830,32931145907),(831,8918859492484786),(837,17419776673986),(838,20422367768),(839,14176638771736),(840,8954177672808090),(842,11407237199202829),(844,1163753641891093773378710),(847,13839362495620),(850,31182112904),(864,4369742287620612),(868,12428689686976604),(870,8597929985077813),(871,26267917806654),(872,26267917802558),(873,28398210555423),(874,13449173917031486),(875,32930351748),(879,17416820206228),(880,17626477227246),(881,17626477227198),(882,17626477223102),(883,17626476174526),(884,17557085609150),(895,9058839049895598),(896,181065),(897,1118156288004688996895),(898,14592978741811),(899,4565715189959854220),(900,208749),(901,4402985264509692548),(902,8706509853786270),(905,9023988833741363),(906,207629),(909,207631),(910,4337527969293),(911,16248984861752),(912,32936921749),(913,31333140553),(914,215833),(915,2292234780905885776),(916,211743),(917,7612355522146952),(919,219935),(920,25953398447),(921,24473325199),(923,4439649723683007655),(928,32944540872),(929,203571),(930,204595),(931,25945781401),(932,213813),(935,193333),(936,211767),(938,215863),(939,4476534776958014),(940,196407),(943,211771),(944,12943466241675),(948,3910693756867588),(949,204605),(950,4367061009830916),(953,14661857915528),(954,8670639898856598),(955,2273154701721233337481),(956,35974289924),(957,7444245549811274778),(958,3665026206672904),(959,215881),(960,31855302282),(961,213837),(962,174925),(963,211791),(965,28879257640521),(966,217935),(967,2256098984293591572),(968,213885),(969,6893260551313199671),(970,34422249577),(971,7444104398663094806),(972,28635902614),(973,7588219999861902358),(974,7516303143849202714),(975,215929),(976,1154581719827419788826),(977,40012109325),(978,10770410850248213),(979,34559082176),(980,16792828323893),(985,220001),(986,3501489288103136388),(988,7155734524663464994),(989,34558303977),(990,41756302),(991,58542216),(993,50691133),(995,217969),(998,50497644600),(1000,12389946041485),(1001,6839055647837316),(1005,7507623408116362),(1008,40012109327),(1009,12393570708109),(1011,2256065244640866357),(1015,1155014416064719907354),(1016,8918857738975413),(1017,456370537719475767821830495814),(1022,2183901135422660664),(1023,8988120920702602),(1034,16929599868057),(1035,8744176229965),(1040,5916930096207273545),(1043,8950118650305694),(1044,4548367573440347232),(1045,17552106155673),(1046,17419509793461),(1048,16791486146613),(1049,4404723729856053),(1050,40025478669),(1051,12531150965380),(1052,34290893471),(1054,16386830994574),(1055,8986473002528409),(1057,2256098984293329428),(1059,17616115624485),(1060,28325467697232),(1061,13286388871825),(1062,34141666847),(1063,10947105727111),(1064,3898195630326878342),(1084,17479212528247),(1086,13769702949457),(1112,13218338632249),(1115,4477021459104336),(1152,17350247147173),(1210,56537428023),(1223,8606195152949),(1224,3898195767496872068),(1226,13218612853823),(1228,29974153352),(1232,13215379258935),(1233,31320530087),(1234,27831131807),(1235,7614212821824145),(1236,34291942047),(1237,33348768484),(1242,34558804151),(1243,17418833472196),(1244,27567399557),(1245,11547633910583816),(1246,3841978187127306),(1247,17281662946454),(1248,26267917524539),(1251,17139789556377),(1252,4439367835569164935),(1253,8776193013542550),(1255,50393631),(1256,62212749),(1257,4566455713055209645),(1259,11496591528580),(1260,33471395924),(1261,26267906505787),(1262,1173064704009599479321),(1263,1792582160349298758788),(1264,4204828259722271884),(1265,17556538482335),(1266,20493318252075),(1267,65136361),(1268,50412696),(1269,2256065244646371381),(1270,62740111),(1271,6415941491520052),(1272,16383207119502),(1274,8881054486424160),(1276,8670639898833543),(1279,16383072346766),(1284,17350656381644),(1290,2309849959596811950724),(1293,1125715986284631447641220),(1294,20438914697),(1295,14183106134609),(1296,7472856573456980),(1302,14252492268143),(1304,13378805574976060),(1305,14183645102673),(1306,27432886863),(1310,50497634871),(1312,16317833628297),(1313,23380216818196),(1315,4439755276799274151),(1316,20493049026058),(1323,8390129283606186),(1325,41496720),(1329,8212340430670980),(1335,14179607584389),(1337,17488635069116),(1340,24200687668),(1341,8178677569393288),(1342,13356179985540),(1344,58556597),(1346,23125344799),(1348,4476744286105113),(1350,4439155627148522128),(1351,13833189533829),(1352,45694104),(1353,58543268),(1357,4406374609231892),(1359,16378768200327),(1361,31320526470),(1363,47270111824),(1368,4620675383697983692),(1371,27835835019),(1375,17557489019545),(1378,4439155484330061838),(1382,17549418652825),(1383,16930540702879),(1387,4401786243832358924),(1389,7587727005261271560),(1391,8986886527348377),(1394,17140997254809),(1397,33348244135),(1399,2292127782255492151),(1402,9024618750634649),(1404,2292127782255490615),(1408,17552508808857),(1410,34426159789),(1418,4401786243312019976),(1422,60931748),(1425,4402843837669613621),(1431,16040145816205),(1433,31318429327),(1435,25546276491),(1437,1173551410118320487483),(1443,8390129546743888),(1445,2272956331817456446089),(1447,17556950844057),(1449,8883533780453017),(1451,15970879459408),(1456,17556947698329),(1459,67207743),(1461,34410425005),(1464,4477021460677182),(1466,2256100635178203156),(1467,23395353113),(1479,65131203),(1481,4475093413303355),(1483,30917873289),(1489,4602447813338041494),(1494,60902564),(1496,7613177330476177),(1497,4259152724485021836),(1499,15833180768905),(1501,4294759445659458692),(1503,8319276140536460),(1512,32928516757),(1521,4600932681474989202),(1538,31320526473),(1540,23395381345),(1542,34273574554),(1544,12528190827145),(1546,8811239142405263),(1548,60902536),(1550,23376050819604),(1556,40026002959),(1560,22323204135),(1564,12939161532441),(1565,33191962760),(1566,4313724856513947827),(1571,16383070527115),(1576,3392558813812912678),(1578,32930621083),(1582,17131724417160),(1584,2153197033565141429910),(1585,32932980379),(1601,32125836455),(1602,16455825725612),(1603,6903811391202546714),(1604,2291836020967344802454),(1605,32139233480),(1606,33350341350),(1607,33348244198),(1609,40025478671),(1611,62738063),(1612,4277589541349825160),(1613,8671255282409110),(1629,2292091976854301215),(1631,17625666899609),(1635,11970670339856969),(1641,6626916070092853),(1644,7330603511881781),(1646,31317642895),(1647,8601302889474189),(1659,9021514956447797),(1665,9023988857628725),(1668,6626091413303817),(1669,27960887376),(1693,25549422234),(1695,4403689089377795125),(1703,13079023746104),(1705,2255887879003994171),(1713,4263986241497620),(1717,3536811502715556885),(1727,26130200688181),(1733,7226151114709638),(1736,28368005286),(1742,13237930111298073),(1755,16386965428280),(1756,16383181365304),(1759,16386971719736),(1763,16039743163012),(1766,34422247480),(1783,16799288584248),(1787,17557486137007),(1788,50497644569),(1791,2365749697146938036377),(1799,17625668504245),(1801,14038809516682),(1802,16654588274325),(1803,25854794034713),(1804,10915478337514015),(1805,8918308121838765),(1806,25543124622),(1807,33460399240),(1808,27836912270),(1810,32132126375),(1813,213845),(1815,27017948296),(1816,13833189533832),(1817,4367592538999970475),(1818,4439367835568378503),(1819,16454879108267),(1820,4439755275991616150),(1821,17075369240229),(1822,31859758735),(1823,4511425704489727115),(1824,13218607067705),(1825,25543126155),(1826,9024618896928981),(1827,20557327504388),(1828,30915776137),(1829,32930621074),(1830,26130198591547),(1831,4439367835577029255),(1832,203557),(1833,51730597),(1834,203589),(1835,166669),(1837,199467),(1838,17143954770068),(1839,28506688165),(1840,27432946341),(1842,31588443803),(1844,4403127724816798342),(1845,8142874722520726),(1846,13386914474809436),(1847,9059252440496820),(1848,28642218644),(1849,17625667169945),(1850,8883537139820723),(1851,24473327271),(1852,11978432912009),(1853,30915776143),(1854,8354875116201114),(1855,2328567203056293877914),(1856,25414421133),(1857,4421283068725254309),(1858,28506649177),(1860,4406374602403381),(1861,13378805574973500),(1862,3363148210608413108749),(1863,51734693),(1864,17549015999641),(1865,7613181492802198),(1866,8918790232984770),(1867,4582425149175313041),(1868,29039080084),(1869,17626477220583),(1870,33461973652),(1871,26267917774367),(1872,211839),(1873,9024756201652889),(1874,21380014731),(1875,33468265108),(1876,29712019103),(1877,25952075418),(1878,17549015993497),(1879,33460399252),(1880,8777776389260469),(1881,8988677133927599),(1882,31870799048),(1883,32140284616),(1884,24474904213),(1885,16797136956100),(1886,17143959761079),(1887,7754814357316236),(1888,32805067465),(1889,16797136956052),(1890,16796599294612),(1891,34289608370),(1892,17557215627458),(1893,9024755789545110),(1894,17144362944706),(1895,6903670653176275990),(1896,8213794818171529),(1897,8667955134807702),(1899,14252499099281),(1900,34022468244),(1902,17625670332599),(1904,3500960628496994436),(1906,14252499091089),(1907,47270115401),(1908,16314620021380),(1909,25854794568248),(1910,34013014681),(1911,34426159797),(1912,34291942071),(1913,1173570164624520418374),(1914,17556679805122),(1916,4620675243831819439),(1917,26267918560799),(1919,27017948308),(1920,6836301899043977),(1921,193365),(1922,27017948305),(1924,28636426900),(1925,13378666921752117),(1926,13378667592840757),(1927,8318657663940236),(1928,14114515919496),(1929,7507627165947014),(1930,7224499296082059),(1931,16797136153241),(1932,8774264563774097),(1933,24607800977),(1934,34291970750),(1935,25854794575928),(1936,9024618900871373),(1937,34425137303),(1938,17551303466641),(1940,26749511816),(1942,5912387944550011462),(1943,17556950855873),(1944,17557489051864),(1945,2365677497923269665942),(1947,3699787515171247238),(1948,2292091427907734587),(1949,50497630263),(1950,17626208522421),(1951,25543128217),(1952,51304494647),(1953,8918790362464949),(1954,14252096430734),(1955,47410622519),(1956,2292129433137478712),(1957,17418838702235),(1958,28357499529),(1959,28636441241),(1960,14252498297486),(1961,1009266086808154205163923988),(1962,13357121610372),(1963,14868009003144),(1964,31333126309),(1966,27019522705),(1967,1206541478492579000053423),(1968,15695473642133),(1969,2254617815286635663509),(1970,794233480274074833625584196),(1971,8670227180917398),(1972,64828052),(1973,2292234987866716216),(1974,33349817060),(1975,2292234984099442741),(1977,4439684908055106198),(1978,12599194104974),(1979,28628559496),(1980,33468265096),(1981,794233480274078956794188358),(1982,11759150178277958),(1983,17626478013678),(1984,3887604774796762845752),(1985,14252096446097),(1986,27836912143),(1987,26488166565),(1988,13285986214455),(1990,12956453654536269),(1991,4258763493333869193),(1992,17350644824247),(1993,17626477200055),(1994,11761417921008710),(1995,23932512403),(1996,7472297288165908),(1997,7444350964144305695),(1998,6413607321012278),(1999,157513921144741622433232223254),(2000,4582425151189888142),(2001,26267918593086),(2002,26267918594622),(2003,13352958760068),(2004,6677217972756),(2005,17557489016479),(2006,52769415),(2007,11757088458445326),(2008,1211263826925866708993212),(2009,16315023723145),(2010,2292093078379194911),(2011,26267917515835),(2013,26267917808238),(2016,17413864512145),(2017,8530454180632258),(2018,26267917808207),(2019,26267918593134),(2020,4263986241497625),(2021,1196884210842746260915354),(2023,17557083483807),(2024,8847524772546700),(2025,34273584287),(2027,6362747906614921224),(2028,15695473642125),(2030,55390856),(2031,7516303142908367898),(2032,7519155002404807706),(2033,16455824414892),(2034,8989434394805423),(2035,13378667594151477),(2036,17144349288627),(2037,11761421952261709),(2038,29032788616),(2039,181071),(2040,64828040),(2041,28507736741),(2042,26267918564407),(2044,6627123442292869),(2045,17626477228782),(2046,34291970798),(2047,14321488071695),(2048,17557489045720),(2049,4566241923537394316),(2050,8177301155289736),(2051,7296516234747524),(2052,22967089928777),(2053,27017947281),(2054,16454879106703),(2055,7507624214211729),(2056,29039080072),(2057,16383207118025),(2058,17143954774676),(2059,16383072345223),(2060,8318657663932555),(2062,13378805572876348),(2063,521695736133447875720623723078),(2064,1173568190860884732442),(2069,13975077886396932),(2071,9471478259026436),(2072,64827925),(2073,8531073870448834),(2078,4602447398063926965),(2080,6849877878410080821),(2081,16247378249356),(2082,6837538849098884),(2084,13237930111314488),(2085,1985003053085659662),(2086,6903987312525075478),(2087,55465244215),(2088,55390868),(2089,4476738245257750),(2091,28360124552),(2092,6837676288580230),(2093,5588725115503012377),(2094,4263986234944020),(2095,17557479561867),(2096,14246312750225),(2099,8328098114068),(2100,8213862748890262),(2101,14251955397256),(2102,47270107721),(2104,4602555018545043646),(2105,1182753896725525078029450),(2107,8315973302561420),(2108,13286388871822),(2109,9024756340327071),(2110,6626642404384396),(2111,13286388870289),(2112,34139075191),(2113,24469058071),(2114,13286388872337),(2116,9024343482675401),(2117,8811378326978195),(2118,9024618890623149),(2119,4406369501080095),(2120,49888915),(2121,12390737668121),(2123,8847524773337796),(2124,1173497366922792041531),(2128,13378666921752635),(2129,6837813727534724),(2133,13975596903566),(2135,4403268670215762066),(2136,4403268670215775896),(2137,1211263844870033907480749),(2139,16860746704530),(2140,17139791915673),(2141,14041762306692),(2142,27417975433),(2143,47270113357),(2144,8985372406915716),(2145,24202298040397),(2146,8953906156130998),(2147,14592727393421),(2148,2208609391749329658511),(2150,2254473557982238286980),(2151,34291942078),(2152,14592727389828),(2153,17066905104435),(2154,17062862832159),(2156,2995605487352047142),(2157,15146913442949),(2159,1173497366922792039967),(2160,4472546357176858),(2161,8601642183781028),(2162,13764335571590),(2163,17416687291012),(2164,26199199117886),(2165,33327493240),(2166,4602555019621144766),(2167,31863166629),(2168,31326309001),(2169,2292129226040578622),(2173,24206058500176),(2174,24206058496073),(2175,6836439740124292),(2176,4265430964280888),(2177,9024343484254936),(2178,31328406153),(2179,34022468292),(2180,26883205769),(2181,17349448419532),(2182,40024692237),(2183,14389802781321),(2184,3523669570886154),(2185,17140310936708),(2186,45104665),(2187,45166623),(2188,45169816),(2189,8388132922269838),(2190,17625670865049),(2194,34276210863),(2195,4367838971614823597),(2196,1173624206928308641854),(2197,8986265760117905),(2198,26267917514271),(2199,6837263969882756),(2200,3970782161138690180),(2201,40026002954),(2202,7259959083209865),(2203,6363379435918087194),(2205,32123735686),(2207,6627054722816132),(2208,14321486214798),(2209,16933634019990),(2210,8989432643420860),(2211,28105611337),(2213,50690111),(2215,24473325193),(2216,31318429318),(2217,58547364),(2218,32930613892),(2220,4602202074095644335),(2221,34276210871),(2222,33886689996),(2223,4492424075128156822),(2224,17626474052791),(2225,25953398431),(2227,10464725373572),(2228,5047132831443332116),(2229,29175148210),(2230,33885114060),(2231,31856872068),(2232,4620675173498576039),(2233,8918651709779629),(2234,32527967893),(2235,33347183241),(2236,64309909),(2237,65132265),(2238,17073748661898),(2239,2292093078379196447),(2241,16930540702873),(2242,2183900309168075284),(2244,8601235763554324),(2245,4006810749037784198),(2246,2292093905168004639),(2247,32930613901),(2248,16451776092296),(2250,4602555294904058046),(2251,8989220301003943),(2252,6849877880154925628),(2253,7516303142908893722),(2255,4548192270858668172),(2256,17557083483823),(2257,8918513877615797),(2258,8883537001152628),(2259,8565087184449174),(2260,4476740125354527),(2261,17557075357359),(2262,2273262788112292355734),(2263,13237652943040565),(2264,14321211220616),(2267,21380013195),(2268,8950050327179927),(2269,6344545321684100),(2270,1921962274406718053513),(2271,24333586565),(2272,1792492791837898116228),(2273,20574184069),(2275,51162429513),(2277,13080230441617),(2278,14250883759761),(2279,8812479994763946),(2280,27025814161),(2281,17557083487415),(2282,4263987183132727),(2283,17350251357876),(2284,9024618758498456),(2285,30917873295),(2286,9024756742478037),(2288,14592735267477),(2290,17625670871193),(2291,8600133716748421),(2292,8600133716494996),(2293,34414348368),(2294,3447377170028371596),(2295,27699248751),(2296,14867740567176),(2297,4475784073818229398),(2298,25953394335),(2299,19661703626254),(2301,34420662383),(2302,28367202948),(2303,31320001156),(2304,31320001161),(2305,7613176793607311),(2306,25953921709),(2307,17556937457305),(2309,8777906835777173),(2310,1192337413392882056915111),(2311,8775501788295826),(2312,16930540709017),(2313,17136699139222),(2314,4476745906698313),(2315,14539889441807949),(2319,2153215047963650632836),(2320,13219820810903),(2321,21381067406),(2323,34022458037),(2324,6837817086647940),(2325,33467740819),(2328,17349179200204),(2329,2273154701721233339030),(2330,8705411282995336),(2331,8777841881485974),(2332,14252499107503),(2333,8989152121282201),(2334,4205392174315573398),(2335,8774261609407633),(2337,4566454200288515226),(2338,2254473559152356824198),(2339,17139791915668),(2340,2033040465814479519377),(2342,9024341327048345),(2343,1163753641890543205946500),(2344,34288004767),(2345,1792763079078311431300),(2346,17341505139317),(2347,16313948932745),(2348,16797136160921),(2349,16039741299332),(2352,32128199847),(2353,4259152724754768524),(2357,14038809517709),(2358,8140671262207122),(2359,34410426015),(2361,8672216411090069),(2362,4401787484004968998),(2364,2292129430986062904),(2365,23118773815),(2366,8735306836505),(2367,34136473233),(2368,8740414987790),(2369,23127204406)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29662,get4 s29662 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29662 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b890324ae4da709889563779e5e4bc8bfa58b4ba7098927e3f3863e4b492fa276a3a27bc96024bc92ba36980c24bf892a836a1be2b88ba53f3d0da49f92fa4bd8fce496a11e48c905a51c91d5416cfce496905a192861a481505b4bd92fa847923217591d53f3d2fa3f385be7c84fcf098a3a24ae863e4b489da3f392f1266c956378905a7a196d679e899a7079da27f856532d28539590e176101547337996d54edc0de8df503303aa0d53f3e38e7264da7211884251c458b01a84010c1cc8a8819561098d27e16282624be94a24d492fe4e290329139231098d2f244d893249f858a18f92d25288262496a17e3698f5682792fd098d4a216282624bf92f218f92d240b92e28e690d9098c60e3248dde83d826226e83053e1c98e26c8d851cac2667c9458b49f92f2162872a18f92d24be92f685f8f567508f8632a92fe4688d0a7a09f6e7e29f7649685f648192e22e08fce0a393b53e1d352528458b49f913616292f21ca830a468863e4b48d26379861e3e184653f3de36481458b4bc913649f92f65909232170858a3019d123f39ed6528925a31d96524bf565b2898ec92d7c5da2798c424168b5e7d843070a3856664b8305594c28e7655637182a42518fc77618f92f1574cdde196503344da4fa4964cab4bfa25a4bd44e72738d0617084e518fd2d249f929e18f8caa58d4ebb777923132aceba32a925a57492f624b90da40c89ce74492327a39dce28292ba20e895203aa0164b8a3e208ea00e71055d318f8caa4968eba57491a2377969e2fe962e58dd2fa58d91d558bc5fa0b589ce3f791d65b59231574d03209d93521879e7e90383024be92f62738c7e90189524ae945b2128ada15e8ff93aed136528929e32a925a18f90324d4861e4be89ce36992f615f8c7e436a1823ae8ffa212883a4ae92e21a2a2553aed0322b695d24ae4da718786524754cab4a7863e40c9de24be90da369962e8e892f64ae884a87e8f5a3c89fce4758caa48c4da7528828e3ae90d918fd29e369863e44d92eb4369096481463f436863e4a78da60a38ebb83f920518fc93236992fe342925a18f8c8293e929e48c90da4ba92f691392fa273825e475882220e81623ae92e14bade824ba8fed369d2fe468965252890da4a78602342a3a24ae892a212965a4bea1fa3d59d423698da24b8945a481565b8e892ba51892f62b69f6a48c85da3989205594d2fe4688602342925a32094a2436929e51e92f659492fa273a1e647595fe4ae547b7a08fee3cf9479594d1a24bf925a18082d63428de2777865a48c85be81056435b591d558fca065729e3106ae12206a830157ac99226c87bd518cde225595ea76e9462309860a58f5603255960258b563f3249ce609f9d5e402a2ea158563727985de2daa28958cd4ee5d6562f1848956377a07a371560f0588b66102560720781c5059c1667fc55ff21680ea8d847ef20e87ed57dcb5a0f0840d579cc8a37455e30549e6d574d3727aa55c31ea841156ec9667e253b706ea15688d538b183938925cc6020b58d0a170a04125bc97225b4eab10b9cf525bc96e779453b3408c8209b860674f8fea3fb8f223aa8d3a351a08214e493b18093b51fac93a03287e956cd75a60c806a8b755ab01da3fd15bc56e44955a307a8062079559386c9a9512bd9c669384ae6be55876e19b2e12699f94f9d1624f94e273899b0e69184ca6cf558360281d92bfca322bf4e273899a6612c9b9d399ce668a781d955ed35288c552f2aea3b553bd52e53b980a0e0953b0d99ab154bda660e68372626980a68854ff53b9a660e6989953bc3860e098e9203c66619a880e07154e31159b0d52fc5da46e49d3274998d52ec9e23448c3236154ab27ca335529c8729215497326949600f54a344d91a20c292f1525c4762fd544b51291b1522c2b68fe969551fc02a0058259518c95676e827e75384fe909544b0c29145506c84a3fe540f06a87494fee39a0719ea94e9c07201d90611e4d17627b42ab7668ced0a8c84219c87910a7c2aa0a782a262d42ab61982aa667538b37886554d9c1260bd536324b8a094cdc5fe18193354d6c9e27c39d064db533b27888b54c9d3266679ade12d9acd4c9d326668849a6b45327133849e666531b28ca2e9423db1e6d6849e6f8451f423851e66451ff324856545edcd6834975945dc01a8685173127960d457c0660925157681915613284ce664515767784de699514b6d799c61379a4d29ad14a29a99ad452c4961269985429cec6420c95676e50772a18af5194cdde1948dc5402caba7249009417c612756500b09f9ef27178b013f4cca20a385663ece4a264b83013ebc9e64e94f9f01fa2ea28c83393e4e1220a38302155a4da73d4dc732282663714f83277894675d4f6f2168b6a1f04ee32da89e65d94edf0e683866954ecb09da2be79f4dab277a0310b3c80e2048b8205e82ce36a4ec711f8cfa2fba3c9057c9b6265815e21481a21ef806e0774ebb06881e53a9c8467c64e972fe9461) (ReplayFast.packedGroup 6 0x68682aa05b9bba03b9af628683fa75b995a1b587266939ba9051caae05142ab05b9a566ee416f03b9a1a2a49af605b87ae65687a66ea87760aa9bd22c788666f18a5a0cd9aea040a2221b5870e0de9ac11c3c06a0288ac672480f210c885229d43376bd9a1a03b8a9201a83e20cd42ab03b9a1a6bd816e1eb995a1e99baa01487760aa9aea5209acd0aac1023b440ef6f39a966869af605b8a8628680ee103870e2ab88662cd87c2198a20a2bc8a5230a89460aa54ab0269a2d03bdaf66868a1a2a1806a05b97b65ee816203b9ac20dc9b51219c72e688470f6c49bcd03bc0a22ae980a03c80ee1c3827e630467b02894c505bc16e664990105bc8666868a9205b9fc66f499926b3416f19e9a1a8879baa219816e65680526649bc601a83e252aa27e2b79dde79e92a505bc3fa075816d664da1a19e88665208a1a8789aea0fe9baa65699926ee9a761b599e1664c866686867a28683fa656a1e26ea80521cb9a79640d90a6ee467b19e9bba640990b2f39bc5640c67a6ee8866642990269099fa656867a6ee999201188662a483e26a49a466ba8e1e6ea810272d86627f9a2666f48aae88594ba70d59937309baa1e086de4ac467b64099fa65680466909b1a6b486d6208995a2198b466648ad61c5a1de6ea9aea04081363888e1e72a9cb6886a266283867a5539b1f3d88f8e2f45b1b64099fa65680466909a7a6b4c3a26f15a930f881360409ae969ed95a219a1de6ba810204d8e1e72da26675b9bd1642d90a695cbbe6f459fb69093a2219537b2999379671c71673048676f39a92219995a6f399c66409a7a8879baa6958bb66f49a2267e5a7b6719902219995a6f39a7a10491ce1e39baa8789ad16c4cbb66f448672199af76719901690da426405ad30e29bc56b3cbba6f148676f39a926f388661cb9a972f19bc5219c1d621954c701881d65315a932f29bb969dd95a6ee9a4f1e08052693814a2838a5a3879bc672d94828869ae9695c6d634a5a4f01487828178149691c6d634a9bce0149bba1e0814a3888e1e72a9cb619d8a0e886a1de6ba4d2b014878e34a9cae0525a430e19a7968bc1d203c5a1b69e83826d459e304080526789a1a3879bc672d9a228999bd1678d9e20525a232ab9eb1686c6da1e08a5a8885a072a39fb167edbc60e79b51678c7861e09bce92b9ba9671c39a6d459c31fea01951de3de4ab546f49b92ae17f924951ad46a51b884251d59af06392a5668d2de19c92c905dcb2a04a81760f5599b73289bd664c65a4a8598f4a98c025f55987276a0392cec12a2ce596f4c18b4a4b554ab8778a926baa21604085ca6f4493b34294aa3fa893950bd42650b8c0250c596b340895964dc37668858a78a9859561fd97e926586732999354d6c1fe86350a7378895630f935a4298e25617e162857828690958430ef844a070843d248c92260e56a701981d93c5cde2582496f31e8b8a3c586b225b4f1731e89f62b68f161aca03d5a5c94a5a9a405230c8c25a58fc960dd4fa8a1581f3149ebd601c20e79457f32779e2d2dccb722bd47ef2e287ed5fac246277a3cd5f8e37a07a567f1d3967d5ddcf1a7be480f20397753f4c62a3f44e0f2798e0d3dbc1623db54bf17794bd3e7c4f63e74d2b1e38d2933fcc8633f57df3779d455f5c2624a7488f252888d5f3c07a92d57c3254a4655e4ca3e906576728aa43d50ac90250a421b086a3095cedce21429d815cac2763cc571318b89a106ac27e18881a91b1c9fe32986c5209c752209570309da01d5bdc66619a96055bccd0e2788dbe7af9d85268c9a277c56c76d79a4e12c9af94e3c956313824285c938e0ae9ed25b156e72d0a39e2639ec6761539707189fe4e548272099f5d5b7c8727279cd15b6de02770488f08f888d333cf5a2d18ccd5b4c946313a4895b2dd8e48c56c78788cf15afd5ca3ed56bb08c82095adc81207156b32518c3e79846bf21686bd5a8dd822be56977509f455a1c1c6851567f05e881534cc27628189565d88d320b6a0c159ecc92908563f165856158bc162801446b188855e159846a0d1a4a556ac27a03482c9567c9e675f46874ff87c21f186867e14597165891134cc2762558c9258f9d4e9079eba21f81fe34c4e831889a7538dccee3a08cf505fce3605f54732be97594ffcb668935367328862a56752fb18b92f684881c650352f718b93c606e890e0c04dcf328862a0a4cdce0a48dd14bcc62e11352eb18b84492eacbaa4f693654b4c40656a840d49fc4068c7840d496c70a29852332e581c675952077649ff5416c9ae0bd4fcf40285613aecb6a7904da706893fd32ac1a27a847eb20d87e918fc19202f42933438df9088c28e088819e0a4868a3da426318f91a24ba82612e9c7662d0463f49f863e2e98de258291d518fcba64bc863e4b4884627292f624b8a0a3d58ea27508caa7788dda4969c323ae4ba743692fa49f8d060988fce18f92d227682e62e9925a17e8da64bf9df63208fea3c89c9a16f864a19092f240ba1e6)) (q (ReplayFast.packedGroup 6 0x13ac4ea282926e13ac4ee3128cce13a85d616fa2324e3826246f891a1198d062738c827a085fe879825e3fd882220e8e5e45f91ce47291d28fb86ba7ff4f431ba911d13ac5d617b84e9333c5d609a91e5312c4ee09a8df231283fe4ab93d24928d0627385be3209e828798fea3c89d162fe9e464a49e0a4324c4b09a85be4ab8d06273946e4929fea3208fea3fda1e63c88f664a49c9a4a5973a5f59ace55344ef3128a0a13b4c4b09a84ee1758c2e47785d651e91bd30bc5d647944ef13b85b721392a513bc4ee16d8a0b17591c116dd26e13bc4ee16d826a28285d634189ce16f91e617f8c827a0a1e63fa8f227459c9a30b91de42b8fd643b4c2f17585be30ba332098972a454973a4534c2f4d79eba4564a0b16d8d0609a89ce16f92ae7a08fea3fd8f223d98d462f289ce282954e24b945e5ca916916dc26a16d84ed2e3c58e78f45b716d85d617bdf1242d45b74ab92a6141cade54444ef49284eb17591bd0bfcd1a44b426b09a82fe3f6969e1418dde58094ee5b042ff09a84ea09f8ca20bf895675399aa13b86263f384ea09a895609f8ca233c850a75744eb4a892aa4f1902217b82fe09a91f6273a4564e390ca16f84ea2fe8c2e312850a14192320ae9d5e0379e0203a890a68683be623944250f9f1e3338a0913ad0ca273a4564e38c8a25585be33c977e5608aae2e38b9613a9192492926e5f5929a34182d621b883a3d0954e4a58f563d681623948ebe3c8a3ee16d8d4605e83aa2d181da7c797e1560d77e2558c8a33c90ca4e385be464924a49b97d634182d624684664a58162792929a20e954e3d58e523afa3ee16d817a0ea9582111577f464924a17e926d510c91a51044eb0ca84ea7638a514f1d1f60bf8c8a09a895609d8a0218b9d5e79f830214289ae26e8cf22448dd25f08ac11a2c5d688c426b09a85d688c868a09ad3d23f4826a4a853c326588ea924426b4f4926e44985ee09a82fe4aa893232285be34193c25f584664a591f632293c65df929a30b883a33c954e2538f5e69092916b3d0ca20e9dca4a6577f27393c618b929a20e954e3d68f5e4328f223bf816235187ea2d192925df885a48c8a5637453c3313894633c426b49b912617b82fe4aa8d0624c8c8a16f826a119929647d89ce24c93c64a6883a28290ca3d68f5e06781623c88efe35187ea2d1929221693c21f0426b47d89ce24c8c8a16f93c6492929a09a846615d883a4a58a0a923973a3d7820e4a48e4a8b45ac33139a972519d79268c9a26a581c50bfc2fe4a9507332c91411a2d0721a257f32519ef63e057eb76091290bfccae3f682fe47d4ea33a896eb3ea9e750bfccae5ba8cae3f682fe06790c90bfc62e0bf830226e890e8ca56eb3f6884d3cec86e2758f393f6c5be175868a47891da47791c234196ea24b89ce11991ce3f5a1423f682ba3d99dce47280ea42d4fd72fe8c023f556eb08382425ba82613f5d7f2098468b17591e2477911217591da2738932470900e16f84664739ac245f90b686097ea8508fda3f58f663cf9dce70b91ca46f868a60657eb2fe8c025fa82616b0c5d688a5a9b2768f4132ac1a232a890a0c05a6f0a6888269b5a972e58a756a4cc0a5f540e709f823a0395a7b0839db215b5a773408d0a4a25a6f0948c662f75a573249029693c2d649b49a318989a1691cc02275a092156a141690cefe1fa5a2f2b79f6968ae25e052422f08b8209610d84200f5a1b85197e166acc9266a493b0b5893966add3209f99a9684c2d687053bb27d93b9664c29a7208576500590f2b59991502d18615c91894cfd3124a1860246a47d7342990d0ffc3fe1f594090ffc3fe4cf59fb1808606491583755b9835503c18e4645343848940d4cfd3424cf59e318b819e656815a1d2453f31f853d66ac4ee15759932fe9d79661cb4a66159833fa8f22661595b06781d9642c9d68cc46e321190fd0f8c3e272946db1b686e163cc23630856b718d874951ac20211e46e36eb98f21b89ba12fdcd162fd9c35519d46651a466b01a8339199c66619a96b5640c01e11e46e72a186e64d14b9f2b1841e2e746e72aea2a202e86e541fd07e4f458f7343a11963bcaae1fe9c6d630c09e71a486301aa2a903cc06a219872e21880f252aa02d628dd1e3169fe55eec9462539cbd295c99229557b72649fa15ecc2f64f445ab0ae93d114bc52e16a93f51b9c0b663042ab293866a48c82a91b7c6de6289a991b7c6de0db9a1269246df622836a63246db1b69ba61b998ed1b6c6da1b798f50e9c39668a849a660439712584c666a43930e49a6e62283a669243930e5838e0e498f5458d16216091690e5db460e598c9581c8e691a4be721c8be5554cb3671b956e0f554c7009801a03d54832ab8abe33d53af2a193553b4ca0692743cf0f783cd2bcc06a4eb414b53e8561050c07602187c9000c142000814929dc6268b04a1b00295511c3d7b25e5888657343370cd98f60e69b450cdc3a20e798c90aac666581416f1b586a103bc16e6ee990a) (ReplayFast.packedGroup 6 0x52da12219285da11e8bae42f455b43090de438857a15690ba186a409057ce8e0578c92753895643485da42e860a58d951a07f84fe9079d8226150d305790b339890b9057d0e63a395d242e815e4344ec71758cef2558b5e33a8cee9009fe1057c5da05786463b190be430856a6c38456431415f05790c217690b243150d342e95d23a3864a43490dd596ceee91e50d3289965a4e38262430891a27385f64318d0643a8c827fa825e3fd8f66433c5f6879a17e43590ce91c90d1596d0c643090b342c90ea25c90bd404d01259655d33a389567978652377861a8b895d21768b5e58c55d35748e8f3a390e14f7d85e48e4e8f3a393de18290b94f7d0e6431a40a4378a1242f4e8f43090e24f790ba4398e8e185c61642c4e8f15e90c631f864a16f9a4609890b209da0f23a389965a553df43890ba0b993de618a40a5b5861a37953df24b82e643190c22b7857a626a2fe902861a43a4ce716193dd14dcb5e14d48e351f82b91a4c8e21a44cb32d59c367668ce5256cd0625646eb618898287586ea7448cb1640d26244fa4fa4c455bb4af92c2744924d4e1d2824a1924649c928a31f89ce178495b17089594e0c74e7c14fbf31e8ade332a2fe3ea8fbe7508f664e0a17e4679f82466533f443911a44f892e68b527b4a391224a199aa31e8ade3328faa3ef9d423d9a17e49d9f8249e95ba88047df1f7830a14191a9159e1a646a93124cf826e3209d9e159532f31f85e141bd90241b4d1b4e185fa4cb44ef447913e31f8ade1788ffa346883a13b5a430c2918a46ca4fa4615a07744931166ac93224f93011fbcc7a24b817a2b78cca3f387ee3ea598f451910e4468972447593718085fe46248c717fa0a62319edd63bd87a47b58b34c5926648fa4fa4504f9b43a90c242fa4fa42a455b43990e2431a4aa42f89ce786855a3e658a749992461709219626d0e642c90e2431a11e42f587b47c85fe485586718794b5618d1a64c1925e4a092368479301617d30e41992855e4c9b626587be0fe87b95dfc30a5cec84646656e784991195b8c0e207681ee21594dd1a2c68a0e19935570c7a657056d34b78b4a4c5458b162a27d5b3cc7a6ce460709b86068269df5435c83a4354d3b2768d3951cdcf2075866682c42ab07181a60aa4a6318482668e9905e3288a0209fa3a22988b96165498709f89468089e123248872182986658d84fe8ba8cf228ca1e22be97c2261a4b1290c946324827e59e9e1207f84fe9368a4145ec946617466f19b8c927b2a0211afe2a6629917a51c46871a09d821af885a30a868558dc27e58d4fb3104840e0ca9c6528dc61a37142ab28d82a9052c9560524b5f8bc88620ae499b2b7857a6e2414b2d7899900ec95656a827e9078c927538032007803a07f96360528fb20d656bf211a131590c5ea37e80ed580c87230fa20e71c8cf13bbccd63bb50ef590841118fc03e34f863d38dcc8a2559eba33d9d3638d4d3309d9d4a28190ee5728d310d4deba2c083525d6958301aa3750d4c2767529eba0ae8b0260c8352544c01600a9159525e2f2747807e866548b8f681d9198cc8e7b941ab09d860e0c09d5606a9cca864455709d860e0c0a12215580ae7549d56784a1b687f864a198a4b2359865551ec60e42581aa3e448bb6a688ba1194dc73778dc5424c7ee424545f4f08261510c5f219253c3185a0fe4f0a10950dc82e90b541b2479e594fec5da61e457f176a1c514fc57e14f44bb10a98ed0e5c4ba0e546bf25386bd059c5da0594e5b18a8e593f8c5da3f853c71769cdd148c5da148451b1768519149c5da14945171768515144c5da14445f317685f1179c5da17945eb17685e94efc7b26814cff3448cfd4e5c5da1de535f1769d01456d3be092515328b96e52d7cde22d74b531768b51039c0e67c8514f5bd943543bc27e5af4223188822142bc066522500b40293453f5cc8e7994fb332397913e9c22a61e4a4f29394952d3c78e2d343430d098613cdc6665689ea93b2c5da1924e5b0a38fb1333c91a24c9135178cada50645db03985da17891c5282c276749450b1808d02275826e320886e27d850a7cf4983463830a44847df0c291b11a2d8b2626836a63a45d758c972e53f45677a09f6e498450b09b886e0b5891e1ac8f362608e5a1f7a3ed13add42896a1d509ac996787415f83c81ba0718ec9039c15e03992a1057c5d647680e703992aa03985d647840e70398a0a49b40e713a80e6057895609a9d4e66a850a420864637c415f057868a4f444ef44b911644a9dae44c415f13a80e632484ee16f828e3f585d61839d567548302721856605e80ae3338262246846640391ce3e990b60578fdb94091d13f3cfce42e4fd731284e9333d3965b440e709a8de613b84ea33380e61759e9e09891de30096ce5b841ab18393b64fe40e733384ee13a85b67a789ce4a99022663a42a4a491f625480e606a4ccf09a8de613a8cce175a4de88c4fcf06e90d5333c4ea4f48c4b4328c2f78d91f513bc26a30b92ad))) (q (q (ReplayFast.packedGroup 6 0x377864a1908c9209fa0228e894728f681e606c89de31194961af41b321789fe58fa2ea3e7a33d060c262039895605795aa025820e1968dde060a4564ed81b240fa0b24828e62851825e07692be14280c22b88efa4b541b3060826203980961d59a760c881b2484432305781824ed80e6915800625595aa025864a17d865a3778e62098815e097858a0c88162053a0b227a89ee348458b06996850c8c15e07680c2162425f40c80ea071a38106cc15e4eda456001826225595aa19285f61968dde1908c9209fa022572a3a2030947200f825e20897e283ea00e3e7963e048946626281b1097c006572827e324895624689c656a820e553825e3d58f5a3d788ce3af9c563bf94862fe8cf22b5900a1bd856249c919613d83211d5c15e4ed80e6915895656a864a17d865a377904a82c9216398a14607680c203a858b1628b7d060c262025820e057864a17d80e61968dde00e864222c81823f39305060cdde05789c60609a761d5926654692c522cc95656a903203a9e0a071827282c94891d5c9c6222908648695de48941830609315151c84a493418324689c64908aaa7158f5a85f9dce4b795fe4b2409706080e6025894621c815e19285f61968dde1d580069238c4e22c851a1499d86730845226389c22498546393925e4c2913a4c191a615d8605393c93a3d0944a69d8e31151c8723249ac21519c7138cc9323208ec124ed146450912e40b9131249c6ba7c1854a190475706085bb039864a1968dde16e93063f3860a48245bb16e866618296ed199da4226045bb4489142663860a445418302580e64e38665047d11e5779129025c15e19285f6039865a37782620478e4e5488e62004c5ba21b930a40d903a44e9306469925e4b5928227d9a7684189264ee82d67fa893a3fa8ff64b99c567ef8e5e069874e1d582ee7a280964af818260e801238c45bb0988cce27190725128d023d085ba320910e3b0d77e0974e4f0478262057864a17d80e61968dde0588e4e4828e621f6c86e4c2913a4c191a6497928227d9a7684189264ee82d67fa8fea3fd8f3a39782ee05e87da3b081e5393c15e058811e09880e61968dde33389c65129a76604891f057864a17d8e623d08c82097882220e81e606991320c2919d047c11e098815e19285f6039865a377a45680593b67579d4e0ae890a19080c22478b7e4c2930640f925e4b5996e4af9e026868c822108ae22178e4e2e0988d2dfc15e271891a2df891a27192ca6688ae2773884a7eb491f0ae80c2039815e1968dde1929d4e190811e4eda016915826217d858a142d30a4c191a640f925e4a092be686891e1428ec321492e5162c15e271891a1628b7f69d8ec22338c824938ae2773884a2df4ec3097a1e62089026686488b49195de49c458b41292ca6868ae2773884a2148f5e56d92ed047c262039815e1968dde1928666162907222291220bf998e182811d222e126256898119ad122446888a44a458b4c1913a4a0895a48d42ff448911a0bf9065047c162047858a07681ee83e8ec221494de89f833a28b83d5162d4c616283d62ca8a2e19a8411381d28e451895a490411f0589e22216858a079811e4f687ce89a4667039815e1968dde1928956753a3860ae82c219082722eb81d607286665f84baf89f83be10884265bd9e0116ec30a32082fe09744ef338a479039d4e62eb80e687543233f4851682c845210083aa16e40e7039a24a48240e72eb90720c880e62eba24a3d089ce057857a5bb84ed2ebc322892920e484920a273815e03987e62e3d1ee31f857a17891f90c8c65a379a2b60c89862267c15e48f923a461921a2738c7e0c2911a1f9945a4894323618832226086ea2eb913d0c8c15e1f9864a17d84924c391aa86992864b085c227382d6341832277344931249266629924649389ce3019aa5124c57231f938674491ae38192c50e5d9a60e584be1249979259c9aa267a0d2345493f345a16514dc94a14d421b2718219230c93e2e3461731e892e3fe89667a4415f230815e17790ba1858649230c15e3c588c205785de42c48c3230815e177904e19282e605790e243090f209b94b643a90c64379e82342a0a624b8ff642f8f66776826227190ce553504f05788c20b985de41348c305782173769609084d9862308465004c2160848011505dab28a798e94fbc39e6484d932d28d9285f4ce733993ee15a9415546d28a377931669d95f14e6d8b24a24b3b2ce83d5439c4aa75c8f51231d30215c88c64a050d38749fcd424d26a4a39a064904fd314981fe1454fcf49791a64c2928225c92352ecd28e4878c062ec4f9b0c298613a3dafe0984d1b33a983221897592ebd142744911d261c06a5d646632538661194cc8e253a111156cd1a4e6415f2618652156815e52d860e0a3830205e90e643790ea273893242e81ba3f390d6424498705790a9194c15e1568fd252d455b156815e43194b63e68a26902455b156815e6198651156d0c2057855a43890c652d90ea17f8a26) (ReplayFast.packedGroup 6 0x17f9e820398fea3fd92263c88f667ae8d464468bca06641ab05781b206a81b6070901a447895a09893c247b41c306d81aa001802e05781b217685be070a10a0b4a1c24128e0651741c306d81aa070a4fa44541c300b921506dc1aa001802e05781b216f928e407912265a82624f091f106ac00600b815e06c85da4259eba06d98ee4048d06273909256e90d206a41b7273928e49192723408c8261ea1e506cc1b24c181b200b80061768fcd06cc02e00185da16f81b24c591ae499928a684923d06cc00600b85da16f815e27381b206d921e486924246193363419df60398fea4898f2257f9c9a48a41b700185da06d81c21918cee3b1997e58c41c300b815e070824634181b627381c6097897a0b591b24628c825c9a1e64679032465425f341815e273800600b85da16f825e49a82aa151924e419892a87ea1e609884663d68f5e31d88ce4948f223bf8e965fc42ab03a95fe835925222e9255097c45615a8fde6be8bfa75c906e452424764d926a17e91b1071d216460897247b41c3273928e4639246340853a67e8b4a22295fe49d41b7057800600b89ce1768de642487e61958d0212492c217d81ab577926100bc006176815e06a861206d802e4c1800617681aa00b90721848dc64c3923e05787e656692c608a884a298894a2b9826106ac02e00185da06a861e371815e411923e4c3921242593c24509a6e09841ab00b930600b8006176815e48f921228d930e12487e641c402f00185da057802e18481aa06ddfa68489e368e697c506ac00600b81aa07085da1848dc632885be057913a4c0928248d903e2568c064c782626fc92d64828fba7928b064b987ea4af81b67389372157830e53e41c300185da00b861237181aa5b9803726080360c28a1246a4037284913d00bc006176802e0998dde322a0f67fd8a3605799063469d3617585da4d79a225b8a3fd00bc1aa00185da099815e00b861a00da0fe4bd819e24392fa0aa8f3637499e22e480e25cb81c6217403700185da6188006176803626086ea875910e847911d00dc006176899d00bc1aa070861e0d581c6187815e0d580061768266091825e60c803601a80f600b9ea900de12203580e256080367aa425f4eb90762ac8dd1091c15e5d6971e504a182006815a8be8409071c61e0578caa071a1824dc8b022619831070c00606a85da44586ea3e6918506ac006176826605781aa3778a367fd89565f7969e5b095aa5209da20ae82ca2428272228991633b9e22554873a0c1885610281c682c41ab00185da0998a0205781c2184872a566905e8e9822a2b18a6206a894a091815a058814e27a82e209783461dc820600f425f1768ac689d9c92238424700185da05781c2566822a298894a319826209986128e9905e2b181aa1f985be0918436079882209793022c085da31993ea4698ade1e6425f2c0954e3d68f224f78ade6428c02341879a46342470578ac664b9c9207641c30578246097909600185da1f982ae414861a0998b0233981c20838322098894a08c823e0d441c30ae9ed20348dd22e581c2519885e5ab837a6a842af00185da16f83fa4a192da4b0892a119425f05787e600185da2c0825e191861e0ab8ce66e2837a0e894150fec492267425f057800617682668cb83fa09d9c868488302068825d0fec00617682668cb815e1f98b0256c82ae339855a38f42af00185da26784924834247057824679281c618690961f9800617682662c082ae0838322098894a22382320d4d5aa85198410c8c006176986200185da16f899e1248f1e34192850abc16217682ba7b480d237481c25d695b20f69d1e10f81d21f04247057816200185da39982461878276721a12232a8302097c1c60648351091c15e05887e600185da0998e662c0975a56c98322d79d1e03787c20ce88222148a2a28b8ba20ab826209786463709ed20838245097c0061768266374a06209742af277a4b1097c262091d86254d920d066c93287d400700181832898649047dd3a08ca47d039d5de486409703286f5008d6d24b7928e21184e5004c60a19f8c2a45e4007057864a0c88e62097818202585f6039865a377802200482360918c4e162894621c8006083811e40f925e4b5996e4a0930a44e93064698c827fa85768418fea3fb86063c88e4a1149986145859e0ca819a07680c2608965a0ab8cf222f89063238c867668eae3ec8b1e41e92e5066c3fa0f79ad9047d072273944a3d08e4e69d8e320479002066956e789401305780120984023057832239880e609780060608096196816257d85ba21c894608d82463138022311858a76681da33c982259645bb098815e058864a0c88e6206085f6039865a37787da33389c65129a76247450b3138f810c8c182548425f06085b906cc6666639121060c0960398182220824208c823e06c815e398895656a865a377858a097814e82c9f3a4ec904a407900625c9015097c15e1928bae07641b3025818208c824221c80e6255815e56a865a)) (q (ReplayFast.packedGroup 6 0x78d802e00e90aa16387ed00ec00683c803a05e81ba3f68261057c60e039ceca3e4403b0a38f321554023008800639891b5008c02200b94be7788006518803a8e891e6470917e477a352472402f00b8006478403b00190b500bc02e00191b500dcc465a8402f349800617c8e61008c00688c40136ab83660dd837a69898e69009b85001c006008a44e004800600b925e1778e62482402f00493024a0802e44e80e6141930900bc00600493024a08022177815e5829dda1f9864a3769d0a4af85f64c28d0a15ea4f1008c0063c58022001801217792364a0930244e99aa039930a93e925e8b19a2e46940230048006177815e58287e648d864a37693024af85f64c289362b69282342a3527a491a615c860e497401300880129138005008c02e00880061778e62483402f0048006913802e0088006177818246a402f00b801200d8022001a44e86a40370088006177815e776864a913826217d92861f992622718d0a57792c1004c02200480065828de248e402f00b8022001960a9138dda4c4402f00480065828dda490402300e802e31e802200185de00da2c606a918e4439f6e3fb8f3e23041ab00e802e008815e00185de00da2c624b8cae0c2912289684ea3fc8f563c6a17e44b9f8244c8ade20e8b8a8c689765538bfa1f897ea098402f008803600185de00b403b06a8005008c15e00185de00da2c67788cae1f9864a39885f600e9dda098921631e89c624b81b6463802246541b7776892e07081622da91f22b784128c69cbe2fe962d00ec0061778036398803906ac5de8a5403700185de00d80e6060944a06a8cae462918e1f7910d06ac92e32b830a448911e13a96e900dc03632b8006177815e1f99dda09889c606aa3ea2e341ab00180367768262271815e5828dda84085de19285f64ed8cae1f9892e19081aa06d81c246396be46641b705889e62daa08606d41c3271892e0708f563d68f5e7509c563bfa25a49c892249d41c3773a17e4ac41b777681622798b6a104840e72f83be58b87ca5b684fa14389b608241ab00180367768262271815e5828dda8408cae1f9926a51692c900dc0120398036490921e486850644640e7085800500dc00600d8cae00485de057960a1f9894a1928dda17d921e4909226342884a039896e272922e7e0922900dccae00d801200185de00ea3ea53c403b00491e900dc01200185de057960a1f9864a376921e098924248985f634289c60394023212a131004c0063c580220018036004803a00185de8b18e625bb403b177a2c6123933e44840370088d960048036640928500dc00617781820578006004802224b8d961618fbe49e40230048006177802200bdde28b19449008c01200185de0089352192914649a931217d928e24c8ea282d40230018216512801300480061778181004c006177802239880125828de219285f6483892e2b791f234285867a44023001815e5828dda177864a0048de21f985f6123802224b8ade00b8d0a7da940a7a4402f2b7924649c856a2128615008c48e498928615a8565004c15e001960a37887e637685de0048e62485401349a91b24c492ca09ba10224b85721789dd625789ca3ea92de3cb9f824bb400700493060048006176923600d801200881aa00b8006469930a4a0860200e928244e895a098894632485be0578582482860a6d897525d281b64af80ca2b898ce6d58cda5b741b70b5903e07192d62769c9a6a68fca4b993827cd403b44e91a613a93023ea96cd00dc01200881aa00b815e8e88036469930a4a092be8d4930100dc1aa057a3a200185da00e4013008801241c8006176801248f928a00891ae00b931606a815e8e892c624a997600e930d004c00600b802206a85da16f815e2738012849921e49091864468d060b586028e89226773a1e63d58c7a3af923a16c91ea1149635008c1aa00185da057860e78d8f91004c15e00185be176802e00881aa260803651281b6070860a324824624c830a119900646681622778c4645e801230a83c22d683ea10242473248d06273910e180824644a892a2129dce87984663d68f5e233912e3c88efe5fc8bfa78542474008c92071893a069983621595a1071c1622778685070c26265a866a0bf906676b8d1d06dc022604403700d802306a8006176815e8e8802200edd4e00e81b2191967a4c68a4106ccc9209f987e9399081008c15e00185be176802e06a81b20088de619585f618290d2483402306a815e8e8827e273802e41292ca24a884a773802241984e63d68f5e05882622d18f223bf894a3ed9e167868daa2fe866e4c441b38e889ce4a39272340892a7738f563d68f5e7508f223cf8d426618bb247c8c1249d928618282623118a4106ac1aa4c181aa06c802e00185da057930a497928248d903e93e9e82231913a3fa811e3c88e8d06ac1b200b800617685be05781aa4c592664a2923e4e69a7617fa1c23209eba25aa1e64b141ab001802e05781b217685be27381aa490921e4868d02) (ReplayFast.packedGroup 6 0x1d5caba41d411f0b5811d1d2c876872472b2cd8505071c1c625946eb071893d1afc1c632c41af07181ad0a5c1c60a546970719b151a1c1c68ac463f071863d19fc1c668a466f071934119ac1c62fd466707196b5196c1c63b446570719205194c1c65c4464f0719701192c1c64ff446b0718469088c1c6088464707195e1190c1c6766461f0719159186c1c68d146170719f4d184c1c6914460f0719429182c1c64d346070718b51180c1c68b945ff071a0b117ec1c653e45f3071976117bc1c67e545e7071a1fd178c1c67aa45df071874916ec1c67f245b30718fb515dc1c6345456b0719d61159c1c674a455b0719e25155c1c677a45470719d9114fc1c63da453b0719c35141c1c6294403f071803d13adf4a3ac853d139c27224444931058359114c24a09480824db443f15a85865004413104802110dc56a1609165103d43e5118836515400700185e90e9c3a65e3440715a92490fed0fa44143eb0fa96165e084b25be43eb0fa917259243eb12584ca5cc43c75e39656125973d0e9d65613298450e5da8a1329c050e3c27e4f443572558cf10d4c35265484b2652435312584ca653432308a99990c1c3060c89b0612d9b910c8c306133849a6cd430768099b612799d50bfda326a1849e69442e33228c9218d42d30b4a1c10abc3960e942ab1018021001c00617c4263264a12d097c1c6822424762b9aaa0e39a1d082c1c60099511077ca0a071d022070c00600841bf103802106dc92e59d415f24689c6364414b6e5813b2f19b89047c6021f59f6d008d1c642d802245fa50605291e693d811d008e22e04790b605791c606d802204e41b717da39651e98ed057c14a471402300891d9052c14a04785f6510414b04785f686791c5047d00e47181b6047814a91d91b5052c1b6471811e476911205285f20c2864e45f414b471957a047d1c647681b642d814a472811e478a4fe378917e06f9509047d1da04791120c2815e45f411f47689ce07091d605291ca47991c600891be06d90b6403811e4e3808a45f91ba59491cd070c1b605291ca25391c6476802246f91e632090b6271891a057917e0c2911203a9e0a0ae890a08381be37891e277d811a3fa88227a941bf47181b642d80ea0ae9e0a47680221949e465e885d5052d1c6476802246f91e632081b642d900e24a884a057811a45f91e20c2911205291ba42991d6271a1be47041b747691de471802224b91be06d917e09b81be479857a2b79e767a486163ea897e20e88462128e520bb91d24739f0a47241bf47181be18691b506fd1c686791e227391c600891be31f892e3b2864a46e85be30185724f58bca33141b7471802217b91bd057e4fe42d411b273a25100ec03a039402f05789e221c894a56f8ca209f81b68a181be18a802e04689ee08288a9046dde2432887225295be06d89e2415815e070802e04981be36e811a82f826292c86fe328827e8a1976e077402f07081be36e8626328827e06da28625290560578d0e00b89e221c95be28094a604a81c634fa0be048826292c976e808421708592d620b92e5085c83a21192cd071c15e278827e252823222a976e0b141bf343a3a63288a0206d93f209fa286229894a415815e778802e278887256f81be607923292c9d82293976e1bfa0be071880608541c700b8ca228081b64fc8d0e415815e09fa28606f981e229a3a648c8a4e82f887225295be278a4b21bf976e5bc9de287f821506fcd0e8e9815e77689e22808ba23e99d2106dc1c2375894a4158d0e778802e77689e221c95be280827e07186ca09781be36e87f21ff89be74881b6081824506dca0221c8d0e27889be776823227ba0be725a2ea92c8a327b089e21f1869606d91c506fc1c2071827e415887225295be00b9de20578dd61b2825e06f8d0e2788a02784823200f880e82f876a26f8126098a4b277489e2415815e07081c609f887225295be00b9de237586ca09781be784823200fa0be2808d0e1da89be049826292c880e0aa8a327b0885243242ab778802e21c894a56f81c61b2905605781c209f8dd609781be784823200fa0be2808d0e278876a26f81260988d8e179915292c8a522a78409098cc5230c8d621db8a5106fc02e21c894a56f86ca343815e278905620287f6200982a87f811a8d081be22b8dbe8988c323589f8229483c62d0425f373862a2b08f69091dc9622b421707790c9071c87225295be05786d22808ca2727a021070cd0e2788ca27bf905621c894a56f815e7789c8a26881c228081c64fe827e58f420b5db82b9070cba21ae81c1071c9e236294ba81941c32529c8a29494ba30c85e63ae9bfd06dc9e23588b6a1a8a4b106ac1521d88cc1060e3f67058bce700415f09f894a77689e221c815e7358aba14d9639057c27e3298a3e77685628ba9e11039d68e2ef8bca702403b2ee8bce6fe402f278827e86d402300b9de200880064794023008802e00e80e678d938a43840e7057802100ec02218380e6008860e0a38302)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc32e100418f070818d1cacbea141466b1f7866911ac28e11a45737208571163d12616392a515cd99245a40bf02f803d157d99e6b59add110d69a5aa8d2e59c431b26a89a6110831a5e74477026825d116c916439847612a43bb0b193e5003dcb62c3845a117800e28783b912cc10a02b803d12bd49a52789bd110d8025ff89bd103caae1ca43f732483550bfc57249242c71239161051c38236682b668e81460b183e62f282fe0fd839a62043f70708876432414736682b604c840a36683820ad9a3a2ed8bc668f9a360dc839a682814662043530d484ca12597350d4d64e12796110b1c3520fd42b35e184b258641b306c84420b1980a0ac42c711085da2d781c217a8c3a3568d6635e8c3e06c89560ada23a80088f223f9ed2190863a0ff879217b89be39090ca2cf876638688761039bd90acc4421768b5e07085ea3568d6635e8c3e06c8cfa25582b60888cd20b186324ca876212b82b21e490ca78287ce4e4855d1f3d6265c284965d4455f0ac895642b8fd626f86d2159812a1ff8ba50b1c4421768b5e07085ea30e8d6635e8c3e30981b233e895608885ba18e83fe1d884ae0ac87920b183c215744431768b5e07085ea3568d6635e8c3e06c89560889fe27ee82ca0aea23a240827209e8792551a18e26f844216e863a0ff84066a744430ad812a10242c716e863a0ff82c611044af29a84ad1d8d7065d38496588455f14197d283442c72ab85665f48b2d06cc95617681c209f82c617a8c2630f8d663568c3a73981c217a827e32482b61769d4e8ba947e45d902a157a2a2105893a10ca39e10281b270942c78bc88620b1474f1d38bb62f199f66ca849a6e0474f6df874e12699f22ee99fd1d3db262ee9b311b8c28e51a40f71b580f50fdd93a127993d095c95609542b70ad80050e5c22a0fa42b70fd82221768d7635787d635b915638983a608aa2ea75c8c9a1d3827e0ad89121b8936e6ff9ece1bf82160e546e30888d7635b91561768e2607f86e209642b745582b653f474f0888d6e35d8e2645581fe176824a1b8c06653f44df27fa359131c4c66629a861339a51131c4c667a84ca67344c713184de6dd46b3112854211143970e59b79199c1c24f446632ab8aba11046070e88edd0fec1c24a8435b181835a0fe460721191050d6c6060d687ce1b8460751387ce0d645af07090c90d6d10620e91010b7c3c2141429708c803d088c5da039c1c2488408b6609e8100cc1c200c8b82369947500cc1c209892a200c884a20e929276b929900cc0e607092a227392ae00c924a3209f8e3fd8f66773819a5539292449808a5f5403300c81c209892a24ab80e6273916e4a9829670082224a49a222b89bf50a5c852216929a4a49dce3d58f5e3c39d423bf8f264928d321fa9125098c1c247d40e7039815307092a9039c1c24a880e607092ae27987d6058888e4a6926e20e9d1e22287ca4a4874e1ac826279ca20e4a940e700c85da1f5816222e822626c89e63558c5a1f2a4c672f4033070815200c8ae24a4403337c803202180e605492a20218076567929a0a581aa27997d64a4947655386b27f78fe50a5c1aa4a88f963d98f8a3c3954e4bf92e24ae8b8a77389621f841ab06a92e620d92bd06ac84a20e92b5054cdf200c8086222403337c803237d885a2798a061f5888a22385ae06a8a9e269875e18586421989c722e6803900cc0322798df61f5816222381521f287c226989b61d8861637d8a060a58ce2335a0d2244909e1b442970ce8a2a071819206794aa0d69831098d7d649b92a24ab929a2719725054c9e61768c423639e9609897b60738152071c6160bd40e78838df500cca0672f8df237d8c3e5eea02a039803205481860b79e2a0a583be114860619940e772f8df637c861603987d60588a563f89d1d039cc3e5ee89de2a787a674785da3f8893e0718cf100ec03a2f180e517bca3a1d785ed257d24a4ab9126488a4fa49b495b14392027cb4647281a11600f864602187bd24fcc86323857614e8d8d24ecc9233f85620d2850524dc9560d59d7a7f446bf188866d181cc46313894621c828e6b081c68348605008c6be00845af16b8021249d792008492383e80211a5c696008491f43b8021238d5c2008466b19a8021237d8f6008464b1928021231d2d200848c349f802122ee11a00848b357d8021059c16600848ab5838021223df82008488b3db8021220cee200848777c78021217e006008480b83b8021200d14e0084603180802117fc5fe00847f7237802114ec53a00847f32d680211fbcb5600843f70fd80210c9c32600843df0f780210f9c3e600843db0f680210f0c3c200843bf0ef8021055c156008440b10280211f9cb6600847df2d880210cac32a00844031008021053c14e008415b05680211f6cfae00847d72da80211afcd1235586bd1bac6ea0084163058802106cc27e06c9d4d1afcb621af41b378281b1120e16e1208a3228f8c862be83551e6e36e00f47731908cf11dbd282115925d) (ReplayFast.packedGroup 6 0x1df872e5c543175e583ae536877e1cb9799033cb46514839e0e6831655597da53a872e03343171df878e556955e1cb94990c4c1c25d097565e096fa34b812e08783de552878e514412f070859e50c40fb059804a13d850e176848e26a898a3498d8e07c93a208780fa5d096fa552859e04085ce2888ecd03ec9aa059804a13d85da143898a36381f208793a207080f203e839e0e6837252c967254c96625a096921cb84bd03ec9aa059804a176850e2628d8e4e8887a14e8d2601f848e21f88ee2368aba1d080a200f80fa0e7979e55797da0148ed9003c00e08781f2059804a5dc88f223d84f60c4856204b839e1d597fd04bc00e08781f2059804a5dc84f60c4808e23c88f6158841614388da33c8aea724839a541400f059804a13d831214a81c214385da123800e5d097825dc96fa2f6859e0c5845e3078e8a5de8e764f2400f059804a13d85da0c4850e01f848e00397a64e883ae0ea88f223d856202389ae269887e2ae8eaa04b867e30643af0e7979d003c8f223d856214a807e00397224e886b60ea88f223d856202389ae269887e2ae8eaa04b867e0eb400f070887221f859e0e79432509800e3ad824e0a6859232b8c0260395d66094313059832a070804a13d850e17688720ec821e0c493a25e998265dc9722167852e0e7942e50c93f65f297fe2ba853252ba4c211043b3059832a012807e07c97722de887a21f88ee23687f64d1a29e1d0431305981c201284f614385da0ea880a0c4974255297565be8102014859e0c58c1e17297790c5d78221c88f22368cf250b431303c8166012850e13d831217683aa202832a12388ee23683161d0a2da5cb431721e8c1e2ae952e60285062c28c1a0eb859e0c5839a545431726988ee20783160ec8e7239d8ed630681c221c85ce50894264228c0e2ff839a3dc8b8654343130c482a70a9886a5da43130ea880a0708c1e05a872e0f2954a5d597825be966a5de81021978a6e2f68b160c48e7e89943cb17683ca0dc95320dc96625a084bf5a2859e1e0941d0f2d7ae2ef979905ac5da05c816a59c8376536417359a8376533416b070816a16793f614c839a52c416b5308376598405b4c3857a501404b059804a13e85da12386d621f816a05c821e12f9e9a4e886ea0f2872e1cd95ce5e5958e5e9979a0168a66649877e8158e711cdc16608781c213e80f21cd859e5c397225c5877e43f473707090f50f2d3a22a983ca7a6877a1c3971a2f197211c3c8ee23c88f6236870e565839e562470f1678fc239c8e863d2870e0e788691c3d76a14c969112fc16601284fa05c821e002954212f84c316784af070926d05cc16a059800a0128a9a05c954a12b81f255944af21e88ee23684ae1cd840e2ed956912bc72e05fc39e557416b26a89ae059800a269898a05a954a0e684ad05ac1660c9887e05a84b205f839a0dd966905fd4ce0dc94b105ac8f67188169024d926024817e39e416b07089ae23d97b1012c04a05a95160e6978105ac04a5f9816a05c821e4e8982629995fa01686d67a695a66498e7272a86761df97f61cb8bc6603404b05a816617689ae21c88f6012870e13087ba07581ce82b82f652847bb21f88ee23686ea1ce44c321c90d9012c16a05985da03c89aa26281c24e884c2363804a34b910a01289ae21f88ee23d88da1ba873a073996e82b82f641c417303c8171130c16a21c887e13086ea436477b8288af11bac0d617f44c307089ae21c88ee23d88da1ce90da073a0ae5ec416b05984c205a800a55c44c321c97d512fc5da286416b002952a2219555059c16605a806a23b88da900873612f83da16b89ae269887e03581d204b803d12fc16a01aa2de05981c205a806a21f81be12f80da00f83be47d44bf05aa40226b81c223b88da1cd806a23d93d20bd81d28b3416b07088de05986d612f83da087816a12f83da0ad8222237a0ae23688ee1d08a8605986d621e887231a8aea52b833a00584c210d8915130c87e21e84860239b2210ca2a112fc8da23b87422a1887a21c898a13088de32e84be48844c38eb8c6a3368aea1ba44bf13095fa12f9781130c4c213695c505ac2b6070822221e887e17a8486349816a1de87ba2c48b4d245d54a5dc8d2a5d547bb54a957212d95411ded5ee60984b65c8416b5f995da12d970d059c77a01d88ee236932223b88da900873607580f201d816a828943903cc0f223789a626289161f280f207088f6191951e8b740f3269898a24587ca07c87d607087ba21688f605980f224e9d5e19140f321c887e23c88f6236824e14382ca03c835637e978a0e7981524ecdfa0029575245c87e1a59f5a23fc1c219147bb269898a1ee93a21ef464726b89aa26988f626290ca4f4885a75282f60648645237c07e8fe45230519a25128c52212880e5223c5263d480e521dc48e12a8fc63d4483713da2e91ffd0d643740bf23d88ee21f80bd1f8c27e5f042a360e8f0a0a847cf37588dd116cfd211645ef28b85ed1d9c48e24547630709d2d)) (q (ReplayFast.packedGroup 6 0x8885da418822a0a0829e281a0d22bea46e71c870a13187fe22280f90a7c1c20048cda0a09d5e4f442830889062176831903cc2768dc408f0a0827629240475ce91a5004c5da900a3fe01f82ba176a3fe007804600493ce121401333685da747a3fe01f9cba3358ce216b804200580464d783da90081c208881ee07693d2281995a068a2a20048436023828e08a854a1c28331004c5da0a7831603c80110c5d9960dd986d03cc2b6088835a03c429f0a7855e44d40f303c83760c5435b04081363879cb60d6906a6d9435b22197d50d4c7c22dd88fa1aea0e50c6d46a1b8838d0c5d94664a84ce65042ff374a3a6325404717684f201142bf84893d10acc22210f85be4a992a249b924a24b8c7e1158cca3a784e105fc1c237d404708882b60018d660c183da4c9935e05f810201185da90081c20ac82e60af8dd67e992a649282fe1159b0a62f8092659952e0dd95910afc1c237d81c217682b24d7a40233582ba25790ca0a39e36076966615842b3176a40204fc1c216a40474d782b60f685da900822205f83064c981022c4949239c8e7a39f9caa38a8e120ac82be61b99da0119d1a04f99ca1dd878667199cd0afc2220ad83060f693264d7817e04085da90082be127986a01181350afd62a011813e1dd87861e3964667199e50acc2224d7817e0f68cb64c9417f05f95ad087c3520ac4207070821e2a08a7e2a18a3228a82be3388cd62bb82060838a3217680068baa20e09497d643291f659e9a5610592a24a488aa7d49295081c22217690620c58a060a3831a37c8d72354822a121891200a82063de982a1b4431b37585e90c5dd4e4f443138d79e0622442bf08892a60af91264a8821e2a08a7e28c85da37d8dfa0c492922129f925f5933a4f4981a7e981fa12143134a8822222997d615ba0cd0afc21e37d8dfa00b97d62c082224a992a2833820e80590c90abd24a4a9932e4a4416705990c9087c1c20888a7e2a185da28c821e70a8a7a28a82ae3388cd62bb84060c482bd0acc2b25bf43130fa836693a980a3df948d0afc22210183ea176961a6968e6e93a834288498c21d290ae1b48bb62f29a5e1379a150abcdfa087820e2c088a605a42a718e83fe5b1421f29f8a8628c821d093c1c237e421f08885da11f906106bc4ca127852105fc17e653849a654417f13384b665241270499c7d05dc176108842a0a4417707690c905cc6123de416b088924a4a992a282e97d5059d9ae08891a646891aa82e9189008c2260088d85055c8ba1f597b504bc40205d841103ed29620b929903cd84e61284ce61540db06b880d016c05a14480e5033c55637040c714580e5023c4360b1828e47f405b0ab99a5012cb362c782a9003c5c249b400b0128d26003808621c9fe621e88f223681c201687a6192808e1c9800a8bc8cf20a9887221f8ac609380ea37e835a5fe400b003808e1c9887201686aa747800a05f9549023c00e01683e208788727f9887a19287a674781c223b88f623687462ae8aea05c808e718858d023c8f223d84f61588169016c00e07088727f986460038872016a20a7ee405b003805a21c9fe621f8696070812e802405b0039d1e17681c20128d2621c9fe62a789a623c898a23685021f1871a016a2f233c8dfa031808e03b40c721e8872317a349023cd2e60b404b21f887201285da00380860969fe64d789a626282b603c87c5016c8f623682be033800d012c8720039fe62a7887a23d804a016a20a070808e31b8c5e14380c5023c00e21ca20a7f98a9e26a887a23c88f6070808e1f588ba3368c6a71d850e7188f7652b8aba158857205c405b012800e02188727f989a621f88ee23c88da03e874601681c21f58cc27a683de1a5815608780a2036a31e8bc8dae1238c4219f85725d095c61c396f9016c00e21c88ee23680fa1d19fe621f81c2016869604bc0da191405b012800e2a7887a21c8c6e14380fa002805a55740fb01288720039fe61c688f603e850e71888fd03ec00e21f88a200380f307088727f9871a23d9c6219140c762e8645016c00a2f39559012c9aa23c898a236805a33c804a36381c237e98162f1982d012c8720039fe626a87da07088da01686aa23c8cf20129d1e13d8939016c00e236804a21e805a21ca20a20d9eae03140cf21c80c723f9fe5023c3de07c8501016c87e21e848a012c8720039fe601287a602380c6016976a2f3975d016c8da00388727f9804a02380c623c8cf226a87da0708059031c1f208788720039fe621e864a8828aba05a9d1d023c8720039fe6012887a19289aa1f681c223c88f6158834a4ea404b21c800e7f989aa1f681c2269898a012a4c6442404b21c800e7f989aa1f681c20589109003c0f205985da012850e13d80fa00383122d1832a26b887a26280ce0e7839a0dc831a1108aba14180c6724808e0f094ad031c0c6545408f2ae980a724843202340cf03c8166176804a14384f603e800e0c481c203383de08781c20e7839a514831604b970e5c694c2) (ReplayFast.packedGroup 6 0x26f85ee2cfa4d610241676588bc6657412b6fa8bc66f9411f004908217682228f28cea3219ed213c9c2a38940fb2f28bc66eb408f6ef8bba6f2402f13da3c1004c00607080fa0048dd616d401303e81c24f480fa00b83aa0708d66004822216f926e4ab8176023a1c20fd924903ec02e0f681c235b8d5235c8d660048222176811e03e946e04a9a7e5d681de11e8bc6423412b00481c200b83da04780fa18d84165d640fb281802e0f983da35b8d5235c8d6608885da059862204a821a0d8831641880fa26f82da0bc85ae5a9861d086c02e0f680125d6420b636838a62141df281887e0b69c3a26f841a04a41670a382fa26d802e59ba12228183da3548d7235985da08881260f583228b590620778451049c1c278d90c9047c02e354811e37581c200b83da3548d660048166049816b1079759049c62e049829223981dd059c02e0f6801273b9759049c222176862e84882fe0a490622398451047c28e18a9f9e4f6830100bc1c249b811e359801208885be00b817646490ca66b8dd60fd92ae870924900bc1c243281c249b811e00b822216f815a17881264ab816649282d21d84167070811e00b815a1788126059411f00b81c217690ca4f4815a178811e30b895d047c1c24498d660888dd618a92a64928c7e4a8926e047821a5f5416735980120fd8df500cc93224b913d00bc16635b840a00c831e0708d66004822216f926e00b92ae05a83f649284567a08fea3a48406138416b070831e37d802f070926e4a88d72359822216f8dd64a9892e05aa4b200b843e49282b21158ada13892923a686823d9a17e4a5416b4a992a27cc822100cc16635b840a0708d6600485da49b912600c8dd64a9811e094820a8c440330708df607085da25786664a88d660049a965f59d7a25397ba4a49f524a58032220416735b840a0708d723598222083816615b9a7a8f48d66070926e4a9912604790ca00c93d1059c16608381c235988ae4a98d6e004822208285866f7416735981660048222176820e24d8bc656184b61339b01059c20e35b8d661768012088816a05989360c1416705a820609d8d6608388ae07082c225492a605997d5082c2226a492a5081c1c216d416b07093d20838d6e10281c235c8d66088816a449856e4a9a3d249b90ca047803105ac1c269e8221049c1c23758125059c1c235b8d66004822230292922b69c0d049c126193940e4a941274a9884e37d822209d862a10f92a25f5816a271820e77f82ad047c00635c82220b192a204788b676189424a49f020c28f5e464a0da4a5869a4be91f5047c0064a88d72004811e49281260c29191049c2220b185da7e981fe45781264a48ada03298d9047c00635b801208882c6176852a1159d726c18bc66c0410f04385da0ad8006088a3ba09492a64498bde5f5410f1768cfa08882c65389249005c22200481c2047820613f8016432810e4f483c629f820e176820a0518c6a059887a2f887e22bf410f001820635682b6004822204784fe0f18d7a176801a8fe80f9005c5da04780164e58012088800608184fe0f18d7a356810e01c861629f828251f8c6a0a28be28a89da6551428301c8616226a0d264640170708012088828200582c654e9a65005c5da0478006081801208884fe0f1821e00582823568d7a0ad82760a2887203e81450a2c11e08184fe29f80121768c6a2f8856253b401729f81c2005828a51fa3fa30c889a47da0d20b742830818aba646422b00a849270e421f0ad8409081c11e004822238985da00182b68ba8bf235f89e275c825209f8a320e9828105dda4e464414708f8295047c0120889156070811e29f85da2fa847e31a9e124f4811e29f85da73a8d7a2fa8c6a08a84860808a062c089428348b71047c012147822103cc36e638408f4ab92a649b811e464401302380122fa93c5004c08e00485da03c82067b6847d03ec10e03e41270518a49004c0120c580f2070820637d8af64d58b022ad8dce41f40fb0498409023c00635480123598d7205d8d6e10280f20708206088821e418828202380fa4f4408f1768b020a0814602342831768af62c081460a7417703c81c237d8006359801235480f2070820605d85560f091f505ddd8e10383e6374a2f6763822208783ea41885da1418ab60a090ae2c0895283481769104283088906217693d20c38ffd06bc5563744147254894209440fb08893a618340f33388cda00481c208885da0018d7237580fa0a081f60238a4a09f80f211e82a60ff81ae05184966a042830048cda0c580fa0018cd6338820608885da0c6821e0a0829e5969c5e2be431b0c68012336831603e80063548d7207082b6338820617681fe8ba8a4a28f83324329da23df43338ba8a3e2be8a463358ce2596960271c870a45d87924d683510c6c012336831603e82063388cd600185da28182820a797c22be431708885da0e5429f08885da28fa0d28ba83e90a0c452094801e21fa20e58085c503ec20607080123368ce23358006))) (q (q (ReplayFast.packedGroup 6 0x2882f1029c6663de814e075806217f861603580a60bda28206a416302b93a216b81d603a84520588a7a7689d6e2ad8aba685881a06a41632b882fe210816102bc5ae4e881ca07380ae11493be1049d6a2ae813902bc1ca4e884b204e81ca073873e02b9546575a2a20729ef278d866512cc1ca4e8807a0e4813a02b95465758aba12c8eaa7bc82bd0e4d3a20e445673de8799158c272199455f11e883a0fe44631358461152c6ba114437b0de9e91070c42a0a24167070816514cc1c2163420b07082090afc1c20af4177070817514bc1c215c43bb07083b90b8c1c20b8452b0709475148c1c251b451f07090990a4c1c20a4451b0709369144c1c23d3450f0709501140c1c22cc44e3070944d137c1c249244cf0708df1132c1c218c44c7070863912fc94e32f44b721c800a72f44ab0709191128c1c24ab449f0709f41080c0ea114405b08081f6016449b20ca095125c1c24a944931d68483809845111fce024dd432b0ca857d058c16210d447b0709299117c1c2449445b0c98091115c1c259044530709291110c56a33a443f1b3834e2b4400f070800d10dc1c24a5441f070939d086cabe2e640070018219104c0061b640fb00180f904bc00604b405b0018059008c00600841570018155103c006128404b0018049102c0061f344070018459100c00621d43ff001893d0fdc00621743eb00187650f9c00624843e3001891d0f6c00623840ef00180ed0f3c0063e1433700183350e4c0060e443cb0019e950f1c00623143b300188c10ebc00622c43a70018e150cbc0060cb43a300184a90e5c00661c438f0018d850e2c0066e8436f0018d8d089c006089435b0018d890d4c0066ed434300198fd0cfc0066f043330019bd10c8c0066af431b001961d0c5c00662243130019a490c1c00653642ff0019bad0bec0066d142f30019ab50b7c00665542d30019a690b1c0066d042b70019ae50acc00663242af0019bb90aac0066f142a70019b51082d232082429f09c803d094c0063d484aa07f825290784810a5c00610087ae0aa428b0018401088e12212c85dd087c16216b420b155829106fc7d6043416715d854637b413b00186dd044c1c237a408f070808e432410f00182a9023c0060439bca0239a721048bbe6ec81d60e198f9023c00605980060439bca2ef808e6ec83f21cb813a63e410f00197a65ea820a6ae811208786e61d5841e68881be2538076053810e3359b4a523839a17e8eee63e421f0019bbe00181120829aba08881be08780060e898f9088cac61079c4a0f39c928c84113001820a6ae82aa1048112012841e0f5420b001820a0d99a71082c006082837663e420b00182222a1820a5e997aa9009a2221980d61cc93ae079810e17f8cda596828308081f61464223001837a6ef421f0758bce6ec420b001820a07481ce63e81be08784ba0e89bbd087c00608281d263e81ce06f84125e997aa023821e0dd9ab9087c41a1b9420b0019bb22ef9bca001992e059db4a0dc9ab904ec39a6d2411f3de8665043c0066f3400f0039221041c00622340c700184aa03140930018411011c00606f40170e1834268340131818209001c046041820e0ae81c2001811e0b982b616b8046005801208882c66e598ea6b8809265c819e47d4107070800604781060708c49041c10e070822210f811e0b982b607085ae0118016004946e6e598ea6b89b6218d819e65c80930418091043c1c2088843e04785ae17680126779d726c3a1a604e864e043926d04ec01267782221769d726c3876e0ad9b963829ac62f08311047c1c2047820504ac1c24e792a5019dfde836404716b81c204a804604e8062004822217681ca058814e18781fa07f8f7a38993d24a58bfa01980ea5ae99ae465929e0f491a5011c13a04a80620708012088915614798c616b81ca053804607193d1011c13a004822204a85ae07599ee05881ca455851e63181c2019a44666b804504ed35e04ac12a00485da04ea4020ad816504ac12a04c813b005821d04ac28201a85da747a2aa04c82b6900801204a9c120e7813904ac2b6004828a1e381290a2c2b600480023888e2e72a8e1204a80120888b122f19d1a706428317682b690080160049aee2f19af104ec01600485da0ad840a6e5a40204e414b4f683021098ba9005c14a00583da5d6414b2858281005c14a01983da0054283004814a01983da0ad8016096414b17681c200183ba07080060f680160ad8012052425b3ca9c162ed9c11001c5da019828209680050a0c01201985da0948282449822216099dd0a0c06615b8221096c0128ec400f00392a9086ca3e28c85761f641df15a846e14541b391b89a67a2411f4f4806706c85da047806609d89562fa833d019c1de01985da004826638d81b1077c06625581de06c876217c81fa7cb41df0198d3206c406701989567f681b1019c11e0018d7606c806674e41b306c811d019c276281811e3568d7a30f85da218895600480668fe825a3f581fa3de8566) (ReplayFast.packedGroup 6 0x114418f1c88451035c0d6114411f2508451045c6c2114410b253845103cc6f6030869102ac24602a98960df9a5d02ac36a03c40236289d1e7f980862a7a1ce8f481166719cc225084b603a84f6008836e4e881e202a83fe2ba866902ac50e8f980aa0428559008c02273081162a78d0e15d8aea05f40237f99cc2250811667180862a7a1ce00883ce1d593ae80982166de83726b241177f99cc225080862a7a1ce03a818e04784962b781166e2411f6288a9e7f980868739cc2250818e03a811e072836e15d8aca60c41cb1fb855605f411f03a80867f99cc22a7a1ce047a3d20728d4e250818e144822225094f619a84f685841e307885ad088dfe60218a9e873a3d2730894206386fe3ba81f608880aa042803d088d3a203a80ad072c942063836e343817d063cc3e0ff8cf1048ca023278911042c5e60488109047dfe677680862a7a1ce14d410b0e3851252940eb01b810a03a8a9e7f9a1ce776853503ac10a01b811e03a8c71047c10a01b811e776869e7d9818d047c10a047a4ae03ac0ea16b411f042806e047818f03a83e1047c06e1a88a320fa80e5042c18e01b8222042814e072823631c80d6047423701b8251042c10a0638091088c18e042806e0f8418f7d9a4ae088850e1c1871a878818e1808eea0a38665063c9421f787ee063849630885ae035852e1568ade55b82166da422392b806e1f7a1ce7d9810a0888d623908c3e0ee82a669999de13480e5088c94285881fb0e880e5042c10a16b418f30f8771042c10a07c93a27309fe601b8a9e873a21e03598a20cba3d215681e60618665042dcc27f98a9e01b810a16b80d60ce98f217f410b7309fe601b8a9e887804616b833a63c847607940ef3949d423688d9e2e088d223282ee59f8ef502ec9f25dd88d5002c3c200240b70a4817e060407707f807633c9d7a90540772518255012c952114402b10c8221002c28a01285ae00a830600292ea01d81d604f4077012800a1118a3a01d972e16b81ea002ca3a291810e14e83062c8804a0a2810a0028d4a10b80b5002ca2e28e83060a285ae056858a067810e0428a4614e864a00a800a5589876199400b291810e28e853a0a2824e0b1800902dcdca579824d01cdeee199402b0438a4628e807221f81fa00a80b673e853a14382d203b40b7291810e28e828a01c87b614e802a03b89ea08d82d100ac0720a2810e2c881fa21f820e16b8b260128a4628e8a2e04c8b4628089be1e7853a02d802a112a0e2579810a073819e58184960c48452063919a0a891a100aca3a291810e0a2807207e887e2c88a021e7853a2c989be18b802a04280b900ac07201d804a00a844502ec0ba27a831308d82d211540bb07d9c3e199402b28e802a0d740b722786a901cca3a291804a0438b2201d828a01c85ae16284460c185fe54f80ba02d831264780110c4ca023228be67fda18e0048cda15f43070438a4628e853a01d8a3a13385d50bcccda004411318b95e501dca4628e8a2e1a1810e01d804a54f828a0428446112853a1548062044a2260bc84ce33d400b0b480090bcca3a291810e14e864a0a2810a2c9804a19e881613382168f5411304384960128a4628e853a64781122b79a8e0e09b99042c7f285e407728e801201d82f26464077012828a04380761458fd214986b201c8a4628e810a162864a709407701d82d204342f30048cda53f42d32918a3a14e800d004c0120e78ede0e098910b1ccda3f4411f04785fd094c3ca0718665082ccda09341db4f3817e8bd820903bc4ce03b41b31d0845106ac09271e8289045c39a4fb40fb57984cd02bc1da16b40a729785ad027c8ea17e948d023c556044407701d839a0e0831501dc2b20e18311002c5ae00280a6023833607580f9002c0a6023800a01d809e33880ae045813a1999ef256a9545045da220fc8bb60d083760c840af1999c3e7d680ad027c00a125818e12a40770028076027800a336866603480ea05385fe16ca4569008252039409f002809e19980af09c85fd01dcb0203a8665002c0ae2c0800a07280d63de85fd002c0ae2c08a06029808e06a831e01d9076002814e2ac86161c28bca04541ab02b80a606a88ea05f845604e8aba396991a8ed83ca0bd41ab06c82c624381aa04e42c706c80ae4f380a6043813a66e81aa0c0855236da18906cc31a0e1830506aca06523828e78d859502bccd633880ae0728f7a0188a0605385fe185905a63040af3368cd63388a06029808e7f680ae0c780762a185e2053861606a8bca04581ce3de80be18f84ed045c2c60e6811506ac3f22ae8eaa06c800a49681e902bc10e04e840266e8aba08a80ae3e8839644640af149851601c836208840a74e880ae02985ae07a81aa0b48a0604e95d63388cda335860a10080e6149851601c83a60888872150948d0b4c0ae02985ae07a81aa5f393a204e95d62ae8ce275a86668089f5a42841ab0e480a702985ad058c66609892fa13340a74e881d605880ae19980a63de82d217f8366)) (q (ReplayFast.packedGroup 6 0x13e9f2d00dc042199821e14380862a784b612f805e01d807e061861600f80363138c42256407f07980ae0e582a500dc4b614380862a784be2448cf20158ab600d831d01dd8c206480ad017c666087890e1908c8a32487f20eb80460b8849e0af8192097405733c8252244404f1fc87d6155824e0868181010c0420138201014c6f222f86f9013ca9e021831e85c972a0814043010804e09e82721a582a607b404f2a7808607e82c9010ca9e021831e7768ee685c824e0c5849626684dd00bc09a03d402b190808d000c02e62d802a63781f20048042613802e62d802a63781f2621804e2ca82b263a80526398a72135846239a8e2a00087769188d263604053358820900acbb62f198e200a98d9010c02e62d83ee0f798de004802a2ed98e100bc04200a98da004805e010802a60c83aa010802a00480462a48b1e613805663982b22b18506014802e61b84da0398e3a11ba4c2633402f01f84f607f802e039807609284962528c0605487d6008936d014c0520ac4057010802a0158011017d3a22f198dd015c0566378a8a0108b1e00a93a28bc984e61b81022f58e1e72d98320ac992e2b1985a1ca82963f040570ea82b22d1810e0ec84fa014c4c262f40430148042635405363883aa0ac805207382fa39c826272884462ed8bba63798ea63693a257598860158cda11898e5014c3aa613828a040a26639e8e2a04d8002014877663499c62ee98d9015d886017805601398d261b984e5f3821e635965e390889e0d480432ef98e100ac04203f812e621815a073985a0d9989e098843200a98ce0ba84a904bc12e03f80420ac93a263783de62d81ce616992610d8e762d28ed60f1848e174429716798bd04bc21e01040ff010821e6358bca6378a7a04b98e9010d84e01098de011809203f8bca63540ff2a18aae670985a03f83c267198d23919379010d84e2ab8b1e0ce80420ed985a1fe84ba0c88ba262d82961e9843a04098d2101805272343b70ce8a7a2ab83b60f0ce460a943b761380420008e1e72d8e2272a9ca203f833a29e8aae0f098b60a299c60ed98d2283805239186750f0ca7a88583e60ac40430ce8a7a2d182b26138b821dda2160c8985a0108e2272883c20f9e1de621804e11898e635898e90f0d84e1dd80423879cb603f88220ac8ad653294d262d828a3d199c60ed85a216998d22c6878a3bd8f8a2f443230ce8b1e6138aae1fe84ba2e8828a10e840639e8e2a613804261684ba62d828a04099c604d805263440430c88ef263480426e3433b29e984e63598ea0ce80021dd812f8858d6235a812d0ced84e07898ea2c7833a0f08e1e72d83e6101d8ce0ac81f262d859a3d143c32c7833a63382b210a98b616684ad0cec43a37f412f29e88220d4984e07898e60cea21626e812e07c802262d98d2040878229ba22221284e104bd4d653381c204b43536358aae63982b22f298de29e8b1e4e88506087815a05398860ce84d60398526145847227b803e06481e90ced4ce5358b2e2ab98d60ac8bca63798ea29e9cfe1418d1220181e24e883ee62198b60d9989e12b859a633843237f43230148ef10bed85a62d985263841bf0bf8bba0d440fb03e824d055cf7e64441436db8bca6dc400700187d60c883c208781422188091050c382001c7d6001814206f80e610183de8bc886274781560be840a336874e2e798310bec1be039840612585862b7a2f200182a60c582f907ec04a252831d06fc14206f83de74783f506fc00607e414327987d606f84120f081420ce9d1e0878e0d104c7d60ec42fb6749b0212982f9001c00662a87d610487aa7478091104c00613f800627987d608787ca80c875e1018046104886204f441333e8e820f544071f5821e0244007001848600780e6101833a0fa440703984122a18405104c4122a7821e0fd44131f583da2a8440305684590bcc19e079423b08e832653f82f214943f32ae8e450f8c27a0349c3d0f3e45600f823a03782b90f2c21e07943bb08083b90f0c98e26c836d045c27a04543737bb837202b818a00f43bb0a983810e9c7a605b43a32ab8e450e7c2027bc439b04387b20a2439763080f5018c06205385f90e4c09229e8e450e3c54a0a883050e1c0e2035853d0e0c21e07b432308783210dfc1a2159437706185650dcc19602b411704589110dac6ae1bb854906ec1ba7ba4363152881107bc1ee16b41e707985ad07ac1ea16b42a70a985ad0a8c2a216b40e303885ad035c0d616b420308085ad0d0c85216b41cf07385ad074c1d216b41d707585ad069c1a616b419f06785ad064c19216b419706585ad068c1a216b418706185ad053c14e16b415b05685ad034c0d216b40df03785ad062c18a16b4337324846905cc01e05c43231f58cc10c7c6d61a9431b1b5869d0c5c6d62c043131d184510c1c73a11442ef1c584510b4c71a11442a721684510a8c85611442931c78451038c0e211442571c18451094c70211442471a3845108dcaea11442232bb8451072c726) (ReplayFast.packedGroup 6 0x12b800e341850a5f589d60fe802e007891a06ba1f618b8f5a1998f22736835500dc05a087800257a80161f5800a060803603e405b087800a016816a0a2405b00587d600c800e0c9821e1f983ae190800a00b8b9215a8356058844100bc32608780161f980320eb86421f5800a1338cf688e810a07b802e079405707081e500dc1aa07940330f281a605e8032125800a00587d609381528fd83fa1078666273919e12683b900cc21e0bc400b0058a7a087800a64783164d58ab6000803207b8666038803500cc04a0808305002c21e002828a0ef801629e87f219087d600c8056255805a078807e065868a04e803e0b1800d016c2020348e4600f8ab62ae952621f84e5015c032087800a0a283be0058a7a07b8666067861601680560288aba08a803d016c19e10983a20e14057002866606780161f592f211384ce18894ed00cc00a005821e1f580320bc866500cc0de01f823a0038139002c21e002806a07b400b087801607c8022249802a29e800a04289560e881ee54f80f500ac18a78a400b0878a7a1fc864207c832e143802200c800a57a892600f802a013c4fa017822e199403326289a61ef402b087832e143800a0cb803e318864a0a0a0d1007c3fa2128492157401708780761f040131908ab22bd400b63080b207840030068022000800a01b8086352400b006800200e8012018800a28084ce060400b00880025d6801a000803a0048062013801e12f8022002864200a801628f834a00c839a2db403312f8032028a316008800a19083be1fd865a1584017006804e00784be0048022002864200a80a2141835e21e8912005807217e402b24288ee2b38055004c002004401f006800200e802200a807a2b3805a64c801d016c022000802a01e963a0d3801a013805a06381fa03d405b0068002013802a28f802201e834a00c8aca0d38ace244808e0a2805a053803d023c02201687f500cc02221f88721fd803101ec0225d640631f580e900ac002008802a5d6405724482565db816e06993e100ac01a000803a0138022002850600a8906326a3b65cb9932078402b008801a000963a013800a141887a00e804e02d8182105824e05f80320a28c328739bee66f889639b4017006804e305816e0478022002850621e8002240890a2438e6e0c4854e01882860a284762004003006804e008800a01e8056023a1e2305816e21c809a00085060298016240809e0ef95d6043401721c8155000c2520a4802200293321a2991e043850605983be000891200a8be2873836d000d33224385fa00081160a7400314b8016000409b006808e87880222ae9a162ef80a9023c0560c58056006804e2bd82520728292008839a015807a006804e2ae868a05f81da0938db202689e6023405700680560e0801a013807a01580c6008800a190839a0ef84be072a20a21c80d614195260e598c20a79765035ca3e39140c7008800a0e683be12f801a2ae841a14180c602881ca882803e03d823230a9d89031c21e078405701e801a01384be008800a8788c1605b887208d80c6190850630a810608d80220028f7e015948e02781de09f830d031c07a006804e05b8c1621ca1e212f80224cc868a3358cda685805604181f6036821501ec01a013802201e806e0208086026868a0768cda04140bf11384460ef85fa131408f18983be108808e02f8122183852e05040a72f88bee031409b0068022024828a023c3ee10881e1021c07a01b807f0a2841a07840730ef8399013ca8e2a0803900cc10e1aa8289007c0a60a2401b00682ee0b480130088011006c022006801e013810d007c01a008807a0a2401b006802200c801e01f8172007804e00883da024831a075807101fc3d628b83da05b403300c806e01e801a00883da02480ae8a381a63c040330068032008804e00f83da024816e6e381d628b8a322a58d4a0f58346122840d006c01a0138022053809100cc02201f97ce00c407f020804e01dc022024404f2a383a5010c51e12a40330758011009c1be2f38bbe0cf402374780220098032081402709d80267f982422a7808605b811e0b040330099fe64e380230098a9e021816e0088032054845e0fe893219982620cd804231d8c8a14884a2046882200d404300980327f98c4e19984b60218a9e05b811e1438cf201581ca0bb861605381ed00dc2f2067814e3de81ea035803d00cc026021802205484ae341853212583fa00c866600d86be0984037098866e4be85f6128837a11784a213a84dd009c21e0108086199803601d890e009819207980ae17787a68bb8046140814a0964027021890e00988e6087850e2a784b6159837e00f819e0b6807e1e9a3e6013407f011814a2ce87a227781ee882803901dc042199821e02184b601f88ea01d8027009837501dc4b60218042087803601f88ea199807606481e602b81c61e987128bb89ba0118fe2052824e096407712d8086010821e01f88ea1998076159407f199850e01f80770678261017e2f2))))) (q (ReplayFast.packedGroup 6 0x9880320fe800600684a2189800212a84ae928828e4bd83020088b827f58479000c00600684a218980020549e3a04a400300c805a0b983fa001800211e801a12880068d589b22e581a6015801e207400300c87d2003800a000817a009400f0e78665001c032004801a1288a020fe88460058042054805a322800600a954e06697d611782762f9400700c8042004801600f800600d801a12881520168c8a0fe892a09884ae18b846600380460ca8039001c03200684a2054805a2d2847a0fe8846001845e0668f5e3bf87ea00ac0320fe8f5a3d88f8e3c8801a128805a322810a00a802e33c402b00c801a1288ad608d82223a985462e08112098400709d895600197ee0008029010c01200684a201084967d58261010c0320fe884627284de24ba3a900fc01a12880124bd826100bcbfa01384ad005c01200581a200c83fa2728012005854a7738f5e3bf8f5a715892a1b2890a1ab88460bd8566265802e017845d00bc032152890a86d97d60da983a0309805005c03212b80221ab83fa211847a00587527ca402300c83fa21189ca00684a23c48f0e3c88f56553936285f97d612589325ac845e054938e0039c99005c90a00684a20c0862e098401300584de004847a152801f00c83fa2729dce3d78efe24a88461ab86662b880f1004c0320fe88461ab84aa09b801a12887d2199841e12580125ac9ffa5f58b8221b891a20a80b9004c0320fe8846054869203082022b88011005c4ae12a812a00c84aa0fe88460c2845e272801a1288016773892a3d78efe00780c22b8805219c97d65ac938e054800e119401f12a83fa0c2845e255801a1288c8a007957e3759ffa78e802e39584ca0898b9219a401f00c83fa24a8152119813e003820e4e39f525f5401700c84aa0fe830a117895605d89fa00684a20808062088801611e8752098801e0548d0604f9c3e01a827a5f5814608f814e0dc401f255957e7fe85ba39596c9005c2a200c84aa0fe88460c2845e00684a200583620698261005c202255838e0088c8a28089a61da8006045801609c946a00f80e602099b1006c03227d8d9600784ae342845e0fe89ca211806611e801a152804a12a804205d81b60a882021259ef213784c63209e8209b97be3fa9fc20b3404b00c84ae0fe806611e801a15289fe21189ca01c801e1178d9609d804a137852232081b684c849624697d62788c3e8838be609183fd012c01e117827612b83fa019847a006854a01289fe01ca34e09881ba26589ae26e86c6244853a1468359006c03212b83fa019847a2729dce3d59d427a08262137807600c84ae0fe89ca7738f567509e821378f5e3bf8f5a715892a019847a2118072007845e3428d9627d851e0b5a1be03ba25a233801a125a20e255806e5f540774d284a901ccd961338032054805a00c81522d2801e11784ae36583fa21180721378522320808a046800e246938e5f5407300c8152007845e12b8d0a753908213f8bfa59e815e17d97d60849e9e003406f00c89d2643941901ac032211954e7ef8f59019c03227287525c940630c4801a06c405f2b8809500bc0322fe8c3e0f497d5007c01e0a68665007c0320fe884624ca1863d59d42098802e007943611e401f4d2801d016c3fa125841e12a89da21184964d88f5e3cf892e098812679d84dd015c2a2120404f34180322d28d39000c0028a34047000a1d900ec0028384037000a2b900cc00210d402f34284ad007c01e137402b0809fd9009c92a07981328368f5e3bf8f5a3c18f563c3883e2728752002a0121e5817a2e08b4607a904200e401f7a084ad002c06620940072809745000c00a000801e00187d6279821e006826a5ed835a1f2a0320fd875e3158c4230d861a05f82623279232100809210f804e00f401f00082a62b882620548342208821e0fe801287e80c20328f5602b845e394817a067820612a9ef2137a3ee12b401311e83fa11fa1f9002c01208780020a981520028aae0e48012054800a00082a62a183a1004c002006821e0a983f60018c420c5400b098821e0eb800200683420a98822349800a5ed80920118a860ea83be004855637480ce17d862e093801e12b8d060fe817689ba1f9007cd260038666005c3e20f340132a18d262b58822133801e00583fa0038d2e34d850e100847a14a9c220c58e46004849a60f8cde2ae8ab605ea0d219680bd002cad600083420a988222d1800a005401f14a8331005c3fa87e852a6c7400b29e826208783ae00082a615583160028cda29e83f23918a3e00583ea039857e4d986268c18665005c1f2198844618b819606281d219983ce13c82b9002ca7a08782620eb855603386561948a7626e82662ae8ab619989564df963209e827207c832600a803d000c262002877608780161f58002009801e00881f200b84ce2e5855e0e282fe0ad82de29681022b8a22100bc2aa2f382ad007c0560094003016800200d821e57a80161f581521f980320eb86422d1800a) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1860:=zl 35 0 [34,33,39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  intro h14 h16 h20 h22 h24 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u56 (R u24 (R u20 (zu 23 0 [22,19,55] (by decide)) 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 (zu 23 0 [19,31,55] (by decide)) 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 (zu 23 0 [19,7,55] (by decide)) 20) 24) 56)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29662 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z1142 u88 88),(R (zp true [26,31,59] [] 0 0 (by decide)) u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,(zp false [51,53] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨Z2958,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2958,Z2958⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u32 32),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1350,(zp false [3,51] [46] 0 1 (by decide)),Z1350,Z1350⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u23 23) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1588,(zp false [17,18] [46] 0 1 (by decide)),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [9,53,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 0 2 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1866,(zp false [24,29] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R (R Z2679 u84 84) u120 120),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),Z35,Z35⟩,⟨(R Z1196 u88 88),(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u56 Z2061 56),(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1397,(zp false [5,24] [40] 1 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨Z501,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z501,Z501⟩,⟨(R Z1624 u93 93),(zp false [17,54] [40] 1 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z936,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z936,Z936⟩,⟨Z1887,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1887,Z1887⟩,⟨Z2731,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [26,37] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1304 u81 81),(zp true [38,41,59] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2155,(zp false [3,17,24] [] 0 0 (by decide)),Z2155,Z2155⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u20 Z1427 20),(zp false [6,24] [40] 1 0 (by decide)),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2312 45),(zp false [9,17,29] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1768,(zp false [18,33] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,30,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (zp true [22,26,38] [] 0 0 (by decide)) u23 23),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1956,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1956,Z1956⟩,⟨Z2787,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z141,Z141⟩,⟨Z1320,(zp false [3,24] [40] 1 0 (by decide)),Z1320,Z1320⟩,⟨bk43.2.1.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (zl 59 0 [58,57,63,51,27] (by decide)) u64 64)⟩,⟨⟨Z348,(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),Z348,Z348⟩,⟨Z1526,(zp false [9,24] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨Z2329,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1072,(R (zp true [22,35,62] [] 0 0 (by decide)) u23 23),Z1072,Z1072⟩,⟨Z1992,(zp false [30,51] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨(R u56 Z2852 56),(zp false [29,51,54] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(zb 59 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u23 23) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1147 u88 88),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2044,(zp false [51,57] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2965,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2965,Z2965⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1354 u92 92),(zp false [3,54] [46] 0 1 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2241 107),(zp false [3,39,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z463,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u23 23) u78 78),Z463,Z463⟩,⟨Z1605,(zp false [17,24] [46] 0 1 (by decide)),Z1605,Z1605⟩,⟨bk49.1.1.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1874,(zp false [24,33] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨bk49.2.1.2.2.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1254,(R (zp true [31,37,61] [] 0 0 (by decide)) u32 32),Z1254,Z1254⟩,⟨Z2079,(zp false [3,5,39] [] 0 0 (by decide)),Z2079,Z2079⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z277,(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),Z277,Z277⟩,⟨Z1404,(zp false [5,29] [40] 1 0 (by decide)),Z1404,Z1404⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨bk45.1.1.2.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2768,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),Z2768,Z2768⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1308,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1308,Z1308⟩,⟨Z2178,(zp false [3,17,51] [] 0 0 (by decide)),Z2178,Z2178⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z331,(R (R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u32 32) u78 78),Z331,Z331⟩,⟨(R Z1436 u32 32),(zp false [6,30] [40] 1 0 (by decide)),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨bk109.2.1.1.1.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u32 32) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1772,(zp false [18,51] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 25 1 (by decide))⟩,⟨⟨(R u20 Z1004 20),(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u23 23) u32 32) u93 93),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1966,(zp false [29,30] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨Z2831,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z2831,Z2831⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (R (zp true [7,13,37] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z172,Z172⟩,⟨Z1324,(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),Z1324,Z1324⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z386,(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z386,Z386⟩,⟨(R (R (R Z1545 u14 14) u22 22) u32 32),(zp false [9,30] [40] 1 0 (by decide)),(R (R (R Z1545 u14 14) u22 22) u32 32),(R (R (R Z1545 u14 14) u22 22) u32 32)⟩,⟨bk45.2.1.2.2.1,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z618,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨Z1833,(zp false [20,33] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2626,(zp false [20,24,57] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 29 2 (by decide))⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u112 112),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1996,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1996,Z1996⟩,⟨(R (R u56 Z2861 56) u64 64),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u32 32) u78 78),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1188,(R (R (zp true [28,31,38] [] 0 0 (by decide)) u32 32) u93 93),Z1188,Z1188⟩,⟨Z2049,(zp false [53,54] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2972,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z2972,Z2972⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1358,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1358,Z1358⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨Z483,(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u32 32) u78 78),Z483,Z483⟩,⟨Z1615,(zp false [17,30] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z908 u22 22),(R (zp true [14,22,26] [] 0 0 (by decide)) u23 23),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1878,(zp false [24,53] [40] 1 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.1.2.2,(zp false [24,39,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [22,26] [32] 0 1 (by decide)) u23 23),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1278,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u32 32) u112 112),Z1278,Z1278⟩,⟨(R (R Z2100 u112 112) u120 120),(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨Z289,(R (zp true [11,25,31] [] 0 0 (by decide)) u32 32),Z289,Z289⟩,⟨(R Z1410 u92 92),(zp false [5,51] [46] 0 1 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z512,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),Z512,Z512⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [18,24] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨(R Z988 u81 81),(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨bk109.1.1.2.1.2,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2778,(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),Z2778,Z2778⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1312,(zp false [3,6] [40] 1 0 (by decide)),Z1312,Z1312⟩,⟨Z2201,(zp false [3,18,29] [] 0 0 (by decide)),Z2201,Z2201⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z335,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z335,Z335⟩,⟨Z1474,(zp false [6,54] [40] 1 0 (by decide)),Z1474,Z1474⟩,⟨bk109.2.1.1.1.2,(zp false [9,20,57] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R u16 Z577 16),(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u32 32) u78 78) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1780,(zp false [18,54] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨Z2574,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2574,Z2574⟩,(zb 26 0 (by decide))⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R (zp true [22,28,62] [] 0 0 (by decide)) u23 23) u93 93),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1980,(zp false [29,51] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨(R Z2836 u120 120),(zp false [29,33,39] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨Z180,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z180,Z180⟩,⟨Z1328,(zp false [3,30] [40] 1 0 (by decide)),Z1328,Z1328⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨(R Z402 u88 88),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1563,(zp false [9,39] [40] 1 0 (by decide)),Z1563,Z1563⟩,⟨bk109.2.1.2.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 63 1 [61,59,31] (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1853,(zp false [20,51] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R u56 (R u20 Z2647 20) 56),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1128,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1128,Z1128⟩,⟨Z2017,(zp false [33,54] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.2.2.1.2.2,(zp false [30,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1192,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u93 93),Z1192,Z1192⟩,⟨Z2054,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z2054,Z2054⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z247,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z247,Z247⟩,⟨Z1362,(zp false [5,18] [40] 1 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 61 0 [57,45,29] (by decide))⟩,⟨⟨Z489,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z489,Z489⟩,⟨(R Z1619 u93 93),(zp false [17,39] [46] 0 1 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 6 2 (by decide))⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (zp true [14,22,62] [] 0 0 (by decide)) u23 23),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1883,(zp false [24,57] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,53,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [22,41] [32] 0 1 (by decide)) u23 23),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1290,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1290,Z1290⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,9,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R Z298 u78 78),(zp true [11,41,59] [] 0 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1417,(zp false [5,57] [40] 1 0 (by decide)),Z1417,Z1417⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1742,(zp false [18,29] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (zp true [22,25,38] [] 0 0 (by decide)) u23 23),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1939,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1939,Z1939⟩,⟨(R Z2782 u120 120),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (R (zp true [7,13,14] [] 0 0 (by decide)) u8 8) u14 14) u78 78),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1316,(zp false [3,18] [40] 1 0 (by decide)),Z1316,Z1316⟩,⟨Z2205,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2205,Z2205⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨Z343,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z343,Z343⟩,⟨Z1489,(zp false [9,18] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨bk109.1.2.1.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z593,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z593,Z593⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 26 5 (by decide))⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (zp true [22,35,38] [] 0 0 (by decide)) u23 23),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1988,(zp false [29,57] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨(R u56 Z2841 56),(zp false [29,39,53] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1340,(zp false [3,39] [40] 1 0 (by decide)),Z1340,Z1340⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1570 u78 78) u93 93),(zp false [9,53] [46] 0 1 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,51,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u120 120)⟩,⟨⟨Z764,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z764,Z764⟩,⟨Z1860,(zp false [20,57] [40] 1 0 (by decide)),Z1860,Z1860⟩,⟨(R Z2675 u120 120),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 33 3 (by decide))⟩,⟨⟨Z1138,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1138,Z1138⟩,⟨Z2028,(zp false [39,54] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨bk113.2.2.2.2.2.2,(zp false [39,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(zb 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z1143 u88 88),(R (zp true [26,31,61] [] 0 0 (by decide)) u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2038,(zp false [51,54] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2959,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z2959,Z2959⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u32 32) u112 112),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1351,(zp false [3,53] [40] 1 0 (by decide)),Z1351,Z1351⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk45.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u23 23) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1591,(zp false [17,20] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z776,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z776,Z776⟩,⟨Z1867,(zp false [24,30] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R (R Z2680 u84 84) u120 120),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1197 u88 88),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u56 Z2063 56),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1398,(zp false [5,24] [46] 0 1 (by decide)),Z1398,Z1398⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,18,57] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z505,(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z505,Z505⟩,⟨Z1655,(zp false [17,54] [46] 0 1 (by decide)),Z1655,Z1655⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 9 5 (by decide))⟩,⟨⟨Z979,(R (zp true [14,31,62] [] 0 0 (by decide)) u32 32),Z979,Z979⟩,⟨Z1888,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1888,Z1888⟩,⟨Z2734,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1305 u81 81) u93 93),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2175,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z328,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z328,Z328⟩,⟨(R u20 Z1428 20),(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1769,(zp false [18,33] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u112 112),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1959,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z1959,Z1959⟩,⟨(R u56 Z2793 56),(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u8 8) u14 14) u78 78) u93 93),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1321,(zp false [3,24] [46] 0 1 (by decide)),Z1321,Z1321⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z352,(R (R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u32 32) u78 78),Z352,Z352⟩,⟨(R (R (R Z1540 u14 14) u22 22) u32 32),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z1540 u14 14) u22 22) u32 32)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨(R (R Z1089 u81 81) u93 93),(R (zp true [22,38,41] [] 0 0 (by decide)) u23 23),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1993,(zp false [30,51] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1185,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z1185,Z1185⟩,⟨Z2046,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z2046,Z2046⟩,⟨Z2968,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z2968,Z2968⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u23 23) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1355 u92 92),(zp false [3,57] [40] 1 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,(zp false [3,39,54] [] 0 0 (by decide)),Z2242,Z2242⟩,bk109.2.2.2.1.1⟩,⟨⟨Z474,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u23 23) u78 78),Z474,Z474⟩,⟨Z1606,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1606,Z1606⟩,⟨bk49.1.1.1.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(m.conC 6 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1875,(zp false [24,39] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1255,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u32 32) u112 112),Z1255,Z1255⟩,⟨Z2082,(zp false [3,5,57] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z283,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),Z283,Z283⟩,⟨(R Z1407 u92 92),(zp false [5,33] [40] 1 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [5,29,39] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z509,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z509,Z509⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.2.1.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 14 1 (by decide))⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u22 22) u23 23),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2769,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z2769,Z2769⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1309,(zp false [54] [40,46] 1 0 (by decide)),Z1309,Z1309⟩,⟨Z2196,(zp false [3,17,54] [] 0 0 (by decide)),Z2196,Z2196⟩,bk107.2.2.2.1.1⟩,⟨⟨Z332,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z332,Z332⟩,⟨Z1467,(zp false [6,51] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z559,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u32 32) u78 78),Z559,Z559⟩,⟨Z1774,(zp false [18,51] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 25 2 (by decide))⟩,⟨⟨(R u20 Z1005 20),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u93 93),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1967,(zp false [29,33] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨Z2833,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z2833,Z2833⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (R (zp true [7,13,38] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z174,Z174⟩,⟨Z1325,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1325,Z1325⟩,⟨(R u43 Z2225 43),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨Z392,(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z392,Z392⟩,⟨Z1556,(zp false [9,30] [46] 0 1 (by decide)),Z1556,Z1556⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1837,(zp false [20,33] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2628,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zb 29 3 (by decide))⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R (zp true [22,59,61] [] 0 0 (by decide)) u23 23),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z2006,(zp false [33,39] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2893,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z2893,Z2893⟩,(zb 61 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1189,(R (R (zp true [28,31,41] [] 0 0 (by decide)) u32 32) u93 93),Z1189,Z1189⟩,⟨Z2050,(zp false [53,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u32 32) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1359 u92 92),(zp false [5,6] [46] 0 1 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1616,(zp false [17,30] [46] 0 1 (by decide)),Z1616,Z1616⟩,⟨(R u49 Z2505 49),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 5 3 (by decide))⟩,⟨⟨Z926,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u23 23) u93 93),Z926,Z926⟩,⟨Z1879,(zp false [24,53] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u93 93),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1279,(zp true [35,37,38] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [3,9,20] [] 0 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨Z292,(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),Z292,Z292⟩,⟨(R Z1411 u92 92),(zp false [5,53] [40] 1 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [18,24] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (zp true [21,37,62] [] 0 0 (by decide)) u22 22),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [27,51] [40] 0 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2779,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z2779,Z2779⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1313,(zp false [3,9] [40] 1 0 (by decide)),Z1313,Z1313⟩,⟨Z2202,(zp false [3,18,39] [] 0 0 (by decide)),Z2202,Z2202⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z336,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z336,Z336⟩,⟨Z1475,(zp false [6,57] [40] 1 0 (by decide)),Z1475,Z1475⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z579,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u32 32) u78 78),Z579,Z579⟩,⟨Z1781,(zp false [18,54] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2575,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩,(zb 26 1 (by decide))⟩,⟨⟨(R u20 Z1009 20),(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u32 32) u112 112),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1981,(zp false [29,53] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2837 u120 120),(zp false [29,33,51] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z182,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z182,Z182⟩,⟨Z1330,(zp false [3,30] [46] 0 1 (by decide)),Z1330,Z1330⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1566 u78 78) u93 93),(zp false [9,51] [40] 1 0 (by decide)),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk109.2.1.2.1.2,(zp false [9,33,57] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u120 120)⟩,⟨⟨Z724,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z724,Z724⟩,⟨Z1856,(zp false [20,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R u20 Z2648 20),(zp false [20,29,39] [] 0 0 (by decide)),(R u20 Z2648 20),(R u20 Z2648 20)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1129,(R (zp true [25,31,59] [] 0 0 (by decide)) u32 32),Z1129,Z1129⟩,⟨Z2018,(zp false [33,57] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1193,(R (R (zp true [28,31,62] [] 0 0 (by decide)) u32 32) u93 93),Z1193,Z1193⟩,⟨(R u56 Z2055 56),(zp false [54,57] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1363,(zp false [5,18] [46] 0 1 (by decide)),Z1363,Z1363⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 61 0 [53,45,29] (by decide))⟩,⟨⟨Z495,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z495,Z495⟩,⟨(R Z1620 u93 93),(zp false [17,51] [40] 1 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,24,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1884,(zp false [24,57] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u112 112),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1296,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1296,Z1296⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z299 u78 78),(zp true [11,41,61] [] 0 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u20 Z1421 20),(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨bk45.1.2.1.2.2.1,(zp false [6,51,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1754,(zp false [18,29] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 20 3 (by decide))⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u93 93),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1943,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u8 8) u14 14) u22 22) u78 78),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1317,(zp false [3,18] [46] 0 1 (by decide)),Z1317,Z1317⟩,⟨Z2206,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2206,Z2206⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z345,(R (R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u23 23) u78 78),Z345,Z345⟩,⟨Z1490,(zp false [9,18] [46] 0 1 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.1.1.2,(zp false [9,24,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z606,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z606,Z606⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (zp true [22,35,41] [] 0 0 (by decide)) u23 23),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1989,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z1989,Z1989⟩,⟨(R u56 (R u24 Z2844 24) 56),(zp false [29,39,54] [] 0 0 (by decide)),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u32 32) u93 93),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1341,(zp false [3,39] [46] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk107.1.2.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u23 23) u32 32) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1572,(zp false [9,54] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,51,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u120 120)⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1862,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1862,Z1862⟩,⟨(R (R Z2676 u84 84) u120 120),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1139,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u32 32) u93 93),Z1139,Z1139⟩,⟨Z2029,(zp false [39,57] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2942,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩,(zb 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (R (zp true [13,21] [32] 0 0 (by decide)) u14 14) u22 22) u78 78),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z1144 u88 88),(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(zp false [51,54] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2962,(zp false [51,53,54] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u32 32),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1352,(zp false [3,53] [46] 0 1 (by decide)),Z1352,Z1352⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z455,(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u23 23) u78 78) u112 112),Z455,Z455⟩,⟨Z1603,(zp false [17,20] [46] 0 1 (by decide)),Z1603,Z1603⟩,⟨(R Z2456 u64 64),(zp false [17,18,24] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1869,(zp false [24,30] [46] 0 1 (by decide)),Z1869,Z1869⟩,⟨Z2681,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1198 u88 88),(R (zp true [31,37,41] [] 0 0 (by decide)) u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2066 56),(zp false [3,5,9] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (zp true [11,21,22] [] 0 0 (by decide)) u22 22) u23 23),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1399,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1399,Z1399⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u32 32) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp false [17,57] [40] 1 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 11 2 (by decide))⟩,⟨⟨Z980,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z980,Z980⟩,⟨Z1889,(R (zp false [27,30] [40] 0 0 (by decide)) u92 92),Z1889,Z1889⟩,⟨(R u56 Z2748 56),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨Z87,(R (R (zp true [28,31] [32] 0 0 (by decide)) u32 32) u93 93),Z87,Z87⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2176,(zp false [3,17,29] [] 0 0 (by decide)),Z2176,Z2176⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z329,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z329,Z329⟩,⟨Z1429,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1429,Z1429⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1770,(zp false [18,39] [40] 1 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 24 3 (by decide))⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (zp true [22,26,59] [] 0 0 (by decide)) u23 23),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1961,(R (R (zp false [27,63] [40] 1 0 (by decide)) u64 64) u92 92),Z1961,Z1961⟩,⟨(R u56 Z2795 56),(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u8 8) u14 14) u32 32) u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1322,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),Z1322,Z1322⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z380,(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z380,Z380⟩,⟨(R (R Z1541 u22 22) u32 32),(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨bk45.2.2.1.1.1,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨bk107.1.1.2.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 28 5 (by decide))⟩,⟨⟨(R (R Z1090 u81 81) u93 93),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u112 112),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1994,(zp false [30,53] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨(R u56 (R u24 Z2856 24) 56),(zp false [29,53,54] [] 0 0 (by decide)),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,(zb 61 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1186,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1186,Z1186⟩,⟨Z2047,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z2047,Z2047⟩,⟨Z2970,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z2970,Z2970⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1356 u92 92),(zp false [3,57] [46] 0 1 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z475,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z475,Z475⟩,⟨Z1607,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1607,Z1607⟩,⟨bk49.1.1.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1876,(zp false [24,51] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1275,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u32 32) u112 112),Z1275,Z1275⟩,⟨Z2088,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z2088,Z2088⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z285,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),Z285,Z285⟩,⟨(R Z1408 u92 92),(zp false [5,39] [40] 1 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2294 u112 112),(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(zp false [18,20] [40] 1 0 (by decide)),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (zp true [21,28,37] [] 0 0 (by decide)) u22 22) u93 93),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨bk109.1.1.2.1.1,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2770,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z2770,Z2770⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1310,(zp false [3,5] [40] 1 0 (by decide)),Z1310,Z1310⟩,⟨Z2197,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2197,Z2197⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z333,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z333,Z333⟩,⟨Z1468,(zp false [6,51] [46] 0 1 (by decide)),Z1468,Z1468⟩,⟨bk109.2.1.1.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z565,(R (R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u32 32) u78 78),Z565,Z565⟩,⟨Z1775,(zp false [18,53] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 25 4 (by decide))⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u93 93) u112 112),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1969,(zp false [29,39] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2834 u120 120),(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (R (zp true [7,13,41] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z176,Z176⟩,⟨Z1326,(zp false [3,29] [40] 1 0 (by decide)),Z1326,Z1326⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1558,(zp false [9,33] [40] 1 0 (by decide)),Z1558,Z1558⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1849,(zp false [20,39] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2645 56),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 29 4 (by decide))⟩,⟨⟨Z1126,(R (zp true [22,59,62] [] 0 0 (by decide)) u23 23),Z1126,Z1126⟩,⟨Z2009,(zp false [33,51] [40] 1 0 (by decide)),Z2009,Z2009⟩,⟨bk49.2.2.2.1.1,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(zb 61 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1190,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u32 32) u93 93) u112 112),Z1190,Z1190⟩,⟨Z2051,(zp false [53,57] [46] 0 1 (by decide)),Z2051,Z2051⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1360,(zp false [5,9] [40] 1 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 61 0 [60,57,29] (by decide))⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1617,(zp false [17,33] [46] 0 1 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z927,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u32 32),Z927,Z927⟩,⟨Z1880,(zp false [24,54] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.2.1.1.1,(zp false [24,51,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [22,35] [32] 0 1 (by decide)) u23 23),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1283,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1283,Z1283⟩,⟨Z2102,(zp false [3,9,24] [] 0 0 (by decide)),Z2102,Z2102⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨(R Z295 u78 78),(R (zp true [11,31,59] [] 0 0 (by decide)) u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1415 20),(zp false [5,54] [40] 1 0 (by decide)),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u20 Z991 20),(R (R (zp true [22,25,28] [] 0 0 (by decide)) u23 23) u93 93),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2780,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2780,Z2780⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (R (zp true [7,11,13] [] 0 0 (by decide)) u8 8) u14 14) u78 78),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1314,(zp false [3,17] [40] 1 0 (by decide)),Z1314,Z1314⟩,⟨Z2203,(zp false [3,18,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨Z340,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),Z340,Z340⟩,⟨Z1477,(zp false [9,17] [40] 1 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.2.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u32 32) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1782,(zp false [18,57] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u32 32),Z1042,Z1042⟩,⟨Z1982,(zp false [29,53] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨(R Z2838 u120 120),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),(R Z2838 u120 120),(R Z2838 u120 120)⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z185,(R (R (R (zp true [7,13,62] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z185,Z185⟩,⟨Z1338,(zp false [3,33] [40] 1 0 (by decide)),Z1338,Z1338⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u23 23) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1568 u78 78) u93 93),(zp false [9,51] [46] 0 1 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [9,39,57] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1858,(zp false [20,53] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨Z2662,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2662,Z2662⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1130,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨Z2020,(zp false [39,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1194,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),Z1194,Z1194⟩,⟨(R u56 Z2057 56),(zp false [54,57] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1383,(zp false [5,20] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨Z499,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78),Z499,Z499⟩,⟨(R Z1621 u93 93),(zp false [17,51] [46] 0 1 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 9 0 (by decide))⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1885,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1885,Z1885⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R Z1301 u81 81) u93 93),(zp true [37,41,59] [] 0 0 (by decide)),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,9,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z300,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z300,Z300⟩,⟨(R u20 Z1422 20),(zp false [6,9] [40] 1 0 (by decide)),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨bk45.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1755,(zp false [18,30] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 20 4 (by decide))⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u32 32),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1950,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1950,Z1950⟩,⟨(R Z2784 u120 120),(R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u14 14) u23 23) u78 78),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1318,(zp false [3,20] [40] 1 0 (by decide)),Z1318,Z1318⟩,⟨bk43.1.2.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(zu 59 0 [57,43,27] (by decide))⟩,⟨⟨Z346,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z346,Z346⟩,⟨Z1492,(zp false [9,20] [40] 1 0 (by decide)),Z1492,Z1492⟩,⟨bk109.2.1.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨bk107.1.1.2.1.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 27 2 (by decide))⟩,⟨⟨(R Z1067 u22 22),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1990,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z1990,Z1990⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨Z194,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u32 32),Z194,Z194⟩,⟨Z1342,(zp false [3,39] [46] 0 1 (by decide)),Z1342,Z1342⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u23 23) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1584,(zp false [9,57] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,51,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u120 120)⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1863,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1863,Z1863⟩,⟨(R (R Z2677 u84 84) u120 120),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,(zb 35 1 (by decide))⟩,⟨⟨Z1140,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1140,Z1140⟩,⟨Z2032,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z2032,Z2032⟩,⟨Z2946,(zp false [39,53,54] [] 0 0 (by decide)),Z2946,Z2946⟩,(zb 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z1145 u88 88),(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2043,(zp false [51,57] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2963,(zp false [51,53,57] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1353,(zp false [3,54] [40] 1 0 (by decide)),Z1353,Z1353⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z459,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u23 23) u78 78),Z459,Z459⟩,⟨Z1604,(zp false [17,24] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1873,(zp false [24,33] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1199 u88 88),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u32 32) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2076,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2076,Z2076⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨Z276,(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),Z276,Z276⟩,⟨Z1403,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1403,Z1403⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1674 u80 80) u92 92),(zp false [17,57] [46] 0 1 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 11 4 (by decide))⟩,⟨⟨Z981,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z981,Z981⟩,⟨Z1890,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z1890,Z1890⟩,⟨(R Z2759 u22 22),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z88,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z88,Z88⟩,⟨Z1307,(zp true [41,59,61] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2177,(zp false [3,17,39] [] 0 0 (by decide)),Z2177,Z2177⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z330,(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z330,Z330⟩,⟨(R u20 Z1433 20),(zp false [6,29] [40] 1 0 (by decide)),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨bk109.1.2.2.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1771,(zp false [18,39] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 24 4 (by decide))⟩,⟨⟨(R u20 Z1003 20),(R (zp true [22,26,62] [] 0 0 (by decide)) u23 23),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1962,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z1962,Z1962⟩,⟨Z2828,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R (zp true [7,13,35] [] 0 0 (by decide)) u8 8) u14 14) u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1323,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1323,Z1323⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (zl 59 0 [57,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z383,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z383,Z383⟩,⟨(R (R Z1544 u14 14) u22 22),(zp false [9,29] [40] 1 0 (by decide)),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨bk107.1.2.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 29 0 (by decide))⟩,⟨⟨(R Z1091 u81 81),(R (zp true [22,38,59] [] 0 0 (by decide)) u23 23),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1995,(zp false [30,54] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1187,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u32 32) u93 93),Z1187,Z1187⟩,⟨Z2048,(zp false [53,54] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2971,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z2971,Z2971⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1357 u92 92),(R (zp false [3,63] [40] 0 0 (by decide)) u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z480 u14 14),(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1608,(zp false [17,29] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 5 0 (by decide))⟩,⟨⟨Z883,(R (zp true [14,22,25] [] 0 0 (by decide)) u23 23),Z883,Z883⟩,⟨Z1877,(zp false [24,51] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [22,25] [32] 0 1 (by decide)) u23 23),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1276,(R (zp true [31,41,59] [] 0 0 (by decide)) u32 32),Z1276,Z1276⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [3,6,39] [] 0 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨Z286,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u32 32),Z286,Z286⟩,⟨(R Z1409 u92 92),(zp false [5,51] [40] 1 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [18,20] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨bk109.1.1.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2777,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z2777,Z2777⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1311,(zp false [3,5] [46] 0 1 (by decide)),Z1311,Z1311⟩,⟨Z2199,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2199,Z2199⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z334,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z334,Z334⟩,⟨Z1471,(zp false [6,53] [46] 0 1 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u32 32) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1779,(zp false [18,53] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u93 93),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1979,(zp false [29,51] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨(R Z2835 u120 120),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u8 8) u14 14) u78 78) u112 112),Z178,Z178⟩,⟨Z1327,(zp false [3,29] [46] 0 1 (by decide)),Z1327,Z1327⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1560,(zp false [9,33] [46] 0 1 (by decide)),Z1560,Z1560⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 63 1 [62,59,31] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1850,(zp false [20,51] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 (R u20 Z2646 20) 56),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩,(zb 29 5 (by decide))⟩,⟨⟨Z1127,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1127,Z1127⟩,⟨Z2012,(zp false [33,53] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨bk49.2.2.2.2.1,(zp false [30,51,57] [] 0 0 (by decide)),bk49.2.2.2.2.1,bk49.2.2.2.2.1⟩,(zb 61 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1191,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u93 93),Z1191,Z1191⟩,⟨(R u56 Z2052 56),(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z244,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z244,Z244⟩,⟨Z1361,(zp false [5,9] [46] 0 1 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z488,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z488,Z488⟩,⟨Z1618,(zp false [17,39] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u112 112),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1882,(zp false [24,54] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.2.1.1,(zp false [24,51,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [22,38] [32] 0 1 (by decide)) u23 23),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1284,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1284,Z1284⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z297 u78 78),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1416,(zp false [5,54] [46] 0 1 (by decide)),Z1416,Z1416⟩,⟨bk45.1.2.2.1.1,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u32 32) u78 78) u93 93),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1731,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u20 Z992 20),(R (zp true [22,25,35] [] 0 0 (by decide)) u23 23),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨bk109.1.2.1.1.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R Z2781 u120 120),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1315,(zp false [3,17] [46] 0 1 (by decide)),Z1315,Z1315⟩,⟨Z2204,(zp false [3,18,54] [] 0 0 (by decide)),Z2204,Z2204⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z342,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z342,Z342⟩,⟨Z1483,(zp false [9,17] [46] 0 1 (by decide)),Z1483,Z1483⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z589,(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u32 32) u78 78),Z589,Z589⟩,⟨Z1784,(zp false [18,57] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u32 32),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1985,(zp false [29,54] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2839,(zp false [29,39,51] [] 0 0 (by decide)),Z2839,Z2839⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1339,(zp false [3,39] [40] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u23 23) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1569 u78 78) u93 93),(zp false [9,53] [40] 1 0 (by decide)),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩,⟨⟨Z750,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z750,Z750⟩,⟨Z1859,(zp false [20,54] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨Z2668,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2668,Z2668⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1131,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1131,Z1131⟩,⟨Z2021,(zp false [39,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.2.1.2,(zp false [39,51,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1195 u88 88),(R (zp true [31,35,38] [] 0 0 (by decide)) u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2060,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),Z2060,Z2060⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1385,(zp false [5,20] [46] 0 1 (by decide)),Z1385,Z1385⟩,⟨bk43.2.2.1.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨Z500,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z500,Z500⟩,⟨(R Z1622 u93 93),(zp false [17,53] [40] 1 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk113.1.1.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨(R Z934 u81 81),(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1886,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1886,Z1886⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [26,35] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R Z1302 u81 81) u93 93),(zp true [37,41,61] [] 0 0 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1423,(zp false [6,17] [46] 0 1 (by decide)),Z1423,Z1423⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1756,(zp false [18,30] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u20 Z997 20),(R (zp true [22,26,35] [] 0 0 (by decide)) u23 23),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1955,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z1955,Z1955⟩,⟨(R Z2786 u120 120),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(zb 53 3 (by decide))⟩⟩,⟨⟨⟨Z139,(R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u8 8) u14 14) u78 78),Z139,Z139⟩,⟨Z1319,(zp false [3,20] [46] 0 1 (by decide)),Z1319,Z1319⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z347,(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z347,Z347⟩,⟨Z1519,(zp false [9,20] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨(R u109 Z2328 109),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z1071,(R (zp true [22,35,59] [] 0 0 (by decide)) u23 23),Z1071,Z1071⟩,⟨Z1991,(zp false [30,39] [40] 0 0 (by decide)),Z1991,Z1991⟩,⟨(R u56 (R u24 Z2850 24) 56),(zp false [29,51,53] [] 0 0 (by decide)),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u32 32),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1343,(zp false [3,51] [40] 1 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u23 23) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1585,(zp false [17,18] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,53,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1864,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z1864,Z1864⟩,⟨(R Z2678 u84 84),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1141,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u32 32) u112 112),Z1141,Z1141⟩,⟨Z2034,(zp false [51,53] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨Z2952,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2952,Z2952⟩,(R (R (R (zp true [7,13] [32] 0 1 (by decide)) u8 8) u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
