import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s31349 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 1008898681950502940) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906181) (lf 7674593206973476683784) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218402152620) (lf 127554355527716) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 110511187370119) (lf 12885450816) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 9371720695450234617886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 7010528436916257636364) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 130853829984306) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5435957263) (lf 8855148803294062952464) (lf 5435957263) (lf 5435957263)) (node (lf 4362543145) (lf 9372026945722454507560) (lf 4362543145) (lf 4362543145)) (node (lf 137453719077018) (lf 8707601874500905631764) (lf 137453719077018) (lf 137453719077018)) (lf 1139548161054703804)) (node (node (lf 1946378251) (lf 92369177608216) (lf 1946378251) (lf 1946378251)) (node (lf 4362592287) (lf 139651399532616) (lf 4362592287) (lf 4362592287)) (node (lf 16040927463) (lf 1458226) (lf 16040927463) (lf 16040927463)) (lf 3547567))) (node (node (node (lf 1597587) (lf 900827138058944536) (lf 1597587) (lf 1597587)) (node (lf 128104447385737) (lf 13422362652) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806795) (lf 8560136001704948105224) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485263) (lf 103365233573926) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2885787659) (lf 13826023502) (lf 2885787659) (lf 2885787659)) (node (lf 925737) (lf 123155906297886) (lf 925737) (lf 925737)) (node (lf 729159) (lf 103363488743436) (lf 729159) (lf 729159)) (node (lf 66528440393785) (lf 129754720993336) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 801725406134829203) (lf 9150449830861283524624) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 136902151184537) (lf 9150539918246993887276) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556802128) (lf 9002839851673342902292) (lf 193520556802128) (lf 193520556802128)) (lf 1148555360443678910)) (node (node (lf 1288063580369010702) (lf 9150449835259330035736) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 106115624304824) (lf 138554572243056) (lf 106115624304824) (lf 106115624304824)) (node (lf 108807456308923179341512744) (lf 129756331606096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 116561319460892) (lf 13221601413) (lf 13221601413)) (node (lf 7315234859) (lf 1117005965339246620) (lf 7315234859) (lf 7315234859)) (node (lf 936862535504150670) (lf 6567707499954620760076) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584161873) (lf 8707664936990316838954) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652997286160605194) (lf 1135030264486920288) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094107699) (lf 9298275992726942973982) (lf 4094107699) (lf 4094107699)) (node (lf 5973385289) (lf 114358739402766) (lf 5973385289) (lf 5973385289)) (node (lf 1121531563521802424) (lf 134153036005436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 204823) (lf 9150593946049359642640) (lf 204823) (lf 204823)) (node (lf 16845873323) (lf 123158187999296) (lf 16845873323) (lf 16845873323)) (node (lf 1892547) (lf 103365099356196) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 1400995) (lf 9298086838244058185752) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 9372063014101892137072) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150666052579048063176) (lf 8781397866791225835556) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 864783498371137576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 1144052852273938460) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573321) (lf 6125057699778824273932) (lf 123709085573321) (lf 123709085573321)) (node (lf 1126035163149394098) (lf 127554758180906) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 87420906365067) (lf 756683904920027152) (lf 87420906365067) (lf 87420906365067)) (node (lf 4093943829) (lf 116559507521576) (lf 4093943829) (lf 4093943829)) (node (lf 16711885001) (lf 97866467393556) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084845) (lf 134154378182736) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84122774184073) (lf 1008889885857382424) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311917) (lf 8855446067257749012544) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 134151559610406) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 1035920284480454790) (lf 774706000279355420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 104462731952136) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 7674674287159932289060) (lf 15772246187) (lf 15772246187)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 864780748316999696) (lf 1138821) (lf 1138821)) (node (lf 3825541129) (lf 1144006672784883740) (lf 3825541129) (lf 3825541129)) (node (lf 7969930299079227113608) (lf 91268592222216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 134151425392676) (lf 1957999) (lf 1957999))) (node (node (lf 92919001325701) (lf 954870336271843392) (lf 92919001325701) (lf 92919001325701)) (node (lf 909355) (lf 7822284265248361283614) (lf 909355) (lf 909355)) (node (lf 12544308436063486509076) (lf 93467883945996) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1135043461982748884) (lf 8707709980683172020280) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 79724190736521) (lf 8855193839290336739344) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 105564659515436) (lf 8120639529) (lf 8120639529)) (node (lf 6510321693) (lf 8707610881700160389140) (lf 6510321693) (lf 6510321693)) (lf 1139544861982818492)) (node (node (lf 1269907) (lf 9371702677753190219800) (lf 1269907) (lf 1269907)) (node (lf 1040447) (lf 136353267253326) (lf 1040447) (lf 1040447)) (node (lf 16577847527) (lf 134152767569976) (lf 16577847527) (lf 16577847527)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 1080971123154092056) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 1117002666804314140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12322920481182758551566) (lf 107761266884616) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1080995317913796814) (lf 107763280150566) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (node (lf 7583670313) (lf 139648580960286) (lf 7583670313) (lf 7583670313)) (node (lf 581655) (lf 107761535320076) (lf 581655) (lf 581655)) (node (lf 13872496543863466033208) (lf 104466221613116) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5704458261) (lf 9150485859658302554128) (lf 5704458261) (lf 5704458261)) (node (lf 136352328261784) (lf 9372026947921477763116) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101296856) (lf 9002857866071852417044) (lf 15101296856) (lf 15101296856)) (lf 3482023)) (node (node (lf 105014032031887) (lf 8265042148516679974936) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 134155988795496) (lf 132506789404841) (lf 132506789404841)) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 138551552344092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538124898317) (lf 1117009263874179100) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 9002677717688710758412) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 101166478721066) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95117487743109) (lf 1144046259834699888) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094058533) (lf 9150359772062875484200) (lf 4094058533) (lf 4094058533)) (node (lf 8120967257) (lf 101164599672846) (lf 8120967257) (lf 8120967257)) (node (lf 2056315) (lf 134153170223166) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 9298239956233342550032) (lf 10268893319) (lf 10268893319)) (node (lf 16845889707) (lf 139650862661696) (lf 16845889707) (lf 16845889707)) (node (lf 1925283) (lf 127554355527716) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 9371900836136794882072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 6124949611188743929864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9150666052579047833768) (lf 6789167521225479897124) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 1008898686447255592) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059277) (lf 7822176178857304195102) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573265) (lf 6936714439023520940044) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389599349) (lf 134151828045866) (lf 8389599349) (lf 8389599349))) (node (node (lf 113810124972175) (lf 927820693310242832) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950965997588) (lf 138549740404776) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1007709) (lf 107762072190996) (lf 1007709) (lf 1007709)) (node (lf 14020088513050675347516) (lf 130857722298476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119307280490633) (lf 1143997876691763224) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 9150666030031676768320) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 103365502009386) (lf 15638241445) (lf 15638241445)) (lf 3359031)) (node (node (lf 2751782949) (lf 927828389891653660) (lf 2751782949) (lf 2751782949)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 7010609514903689986084) (lf 68727060930605) (lf 68727060930605)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 1080971122617221136) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 12885426204) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 8560090965708674318344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584211023) (lf 8560090982201348735014) (lf 7584211023) (lf 7584211023))) (node (node (lf 110512261177481) (lf 1116999922857476160) (lf 110512261177481) (lf 110512261177481)) (node (lf 909327) (lf 9298023791147809767454) (lf 909327) (lf 909327)) (node (lf 121510330671253) (lf 6936804511016068513804) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040503) (lf 107764488110136) (lf 1040503) (lf 1040503))) (node (node (lf 936828446616682632) (lf 94567664025616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8120705081) (lf 113261241024556) (lf 8120705081) (lf 8120705081)) (node (lf 15101305045) (lf 6936777493816350752788) (lf 15101305045) (lf 15101305045)) (lf 1720444884832075838)) (node (node (lf 10478164980977407000588) (lf 8855211858086892765208) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 136353669906516) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 127555966140476) (lf 15503777959) (lf 15503777959)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 1144021517937393688) (lf 4630683653) (lf 4630683653)) (node (lf 10994736873683535806474) (lf 15033171996) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858300559) (lf 129751499767816) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 8781695105466144456742) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 4362412049) (lf 8855392005370522796062) (lf 4362412049) (lf 4362412049)) (node (lf 2023641) (lf 129751768203276) (lf 2023641) (lf 2023641)) (node (lf 136905775554793) (lf 107764756545596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83572884127876) (lf 123154966773776) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819341491) (lf 7822320312737077985344) (lf 12819341491) (lf 12819341491)) (node (lf 106994141370981130044981282) (lf 107762072190996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293449)) (node (node (lf 104464276209806) (lf 113259898847256) (lf 104464276209806) (lf 104464276209806)) (node (lf 1663171) (lf 9150593983432754987092) (lf 1663171) (lf 1663171)) (node (lf 136905372803301) (lf 1949806) (lf 136905372803301) (lf 136905372803301)) (lf 3539287))) (node (node (node (lf 10134560903) (lf 900809546275553310) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 1117015860944044060) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 93467883945996) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990160) (lf 8707718980185845383210) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 94567664820362) (lf 684626310076760080) (lf 94567664820362) (lf 94567664820362)) (node (lf 7852154917) (lf 7822284270745919422504) (lf 7852154917) (lf 7852154917)) (node (lf 8120901657) (lf 9002866869972572291086) (lf 8120901657) (lf 8120901657)) (node (lf 16980599019) (lf 130855037943876) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 711652306021744664) (lf 1253401) (lf 1253401)) (node (lf 1126004373065121946) (lf 9150512907644345892928) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8929278100447367282850) (lf 93469628776486) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)) (node (node (lf 1026915284316102818) (lf 9371954879332323426328) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893181639) (lf 6936615357632695353352) (lf 13893181639) (lf 13893181639)) (node (lf 7449960491) (lf 8707628904894762926116) (lf 7449960491) (lf 7449960491)) (lf 3178861))) (node (node (node (lf 79791760533807327459983364) (lf 1135014319756378152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304812884133) (lf 9297915704756752678942) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178546321) (lf 9002749775282748817420) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104933028083) (lf 9002857882564526833714) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 927828394321764490) (lf 1116971880478375952) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512784544570687526) (lf 8265096200508301541416) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1007643) (lf 134150351650836) (lf 1007643) (lf 1007643)) (lf 139105067245805)) (node (node (lf 972861642219094152) (lf 86871619387416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980123837) (lf 9372062987713613070400) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 129753781469226) (lf 16443547845) (lf 16443547845)) (lf 3522871)) (node (node (lf 3825541159) (lf 1116979577059786780) (lf 3825541159) (lf 3825541159)) (node (lf 114912455614661) (lf 8560027915313891016712) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057873069) (lf 103365099356196) (lf 132507057873069) (lf 132507057873069)) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 878288798956634136) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 1080969471201902620) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893197963) (lf 101164197019656) (lf 13893197963) (lf 13893197963)) (node (lf 132507192090831) (lf 101166210285606) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7379454313395251101828) (lf 13423370312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 368657) (lf 8855337962174994251806) (lf 368657) (lf 368657)) (node (lf 990910679573102740) (lf 7231970430594467725324) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 17114783987) (lf 114361557975096) (lf 17114783987) (lf 17114783987))) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 136350985551916) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 97866467393556) (lf 1843297) (lf 1843297)) (lf 140204511772910)) (node (node (lf 10478164998020038557708) (lf 105563317338136) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 130854635290686) (lf 66528037642281) (lf 66528037642281)) (lf 3457359))) (node (node (node (lf 11074084997) (lf 109964249595932) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 17046683676) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 7674485122781442850828) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211049) (lf 129753513033766) (lf 7584211049) (lf 7584211049))) (node (node (lf 15944059559941) (lf 1135023667417153620) (lf 15944059559941) (lf 15944059559941)) (node (lf 11216124835160998084624) (lf 9150593953745941037086) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 2023575) (lf 90169483231246) (lf 2023575) (lf 2023575)) (node (lf 136905641107641) (lf 9003056046445689634876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 116558232961156) (lf 139647641436176) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685041835) (lf 9298059838636526469184) (lf 12685041835) (lf 12685041835)) (node (lf 1876163) (lf 91270471270436) (lf 1876163) (lf 1876163)) (lf 3293453)) (node (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 9298240000213807661152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803273) (lf 6936723459416915230756) (lf 136905372803273) (lf 136905372803273)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 1008913529518686238) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 1135039055815114780) (lf 7315234829) (lf 7315234829)) (node (lf 53331750363153) (lf 114358605185036) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 8560226092389193351210) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080514063) (lf 83572547584016) (lf 2080514063) (lf 2080514063)) (node (lf 7852236857) (lf 9298023796645367906344) (lf 7852236857) (lf 7852236857)) (node (lf 14564368537) (lf 134149948997646) (lf 14564368537) (lf 14564368537)) (node (lf 2089211) (lf 127557308317776) (lf 2089211) (lf 2089211))) (node (node (lf 10330573028832560988180) (lf 900803493189877784) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575917) (lf 8855392024062220468288) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 114360350015526) (lf 7852630117) (lf 7852630117)) (lf 3522847)) (node (node (lf 1368103) (lf 9298275989428408090648) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 91268592222216) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 7674647265562168016932) (lf 15906726059) (lf 15906726059)) (lf 3375481))) (node (node (node (lf 79791760605869320014209028) (lf 900825489529700416) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062952877763674276) (lf 7822194193255813709854) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1080987069898670224) (lf 91268860657676) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 139104933028053) (lf 107764085456946) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 7084261372214724771856) (lf 9346855575561) (lf 9346855575561)) (node (lf 532537) (lf 9150593959243499175976) (lf 532537) (lf 532537)) (node (lf 1810587) (lf 6567779561946705330196) (lf 1810587) (lf 1810587)) (lf 139104664527037)) (node (node (lf 972878684850651272) (lf 9150296712871999160344) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 103366038880306) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 57728185999399) (lf 900812289282998300) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614601) (lf 6567788562548890320904) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091565) (lf 8560226089090658467876) (lf 139104396091565) (lf 139104396091565)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 878285499884830736) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 1080956277062172700) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 8560036922513145774088) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135039063399415980) (lf 9003074047650059616292) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 84122371432581) (lf 13087801408) (lf 84122371432581) (lf 84122371432581)) (node (lf 352295) (lf 7379562407478526738462) (lf 352295) (lf 352295)) (node (lf 12544308438262711230532) (lf 7231889365801174908940) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982863572) (lf 134152364916786) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1140957193) (lf 9150296708473952649232) (lf 1140957193) (lf 1140957193)) (node (lf 4362543129) (lf 9298275998224501112872) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 9002749779680795328532) (lf 1810525) (lf 1810525)) (lf 1139548161054572732)) (node (node (lf 10671579283) (lf 8264898033328603856920) (lf 10671579283) (lf 10671579283)) (node (lf 8523358271) (lf 116562057658446) (lf 8523358271) (lf 8523358271)) (node (lf 16577798375) (lf 103366441533496) (lf 16577798375) (lf 16577798375)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 13087473688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 954873077803057180) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197523471) (lf 9002857859474782650376) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452495) (lf 8781505954281794551846) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9597722763) (lf 14228414548) (lf 9597722763) (lf 9597722763)) (node (lf 532497) (lf 131951999451166) (lf 532497) (lf 532497)) (node (lf 974937) (lf 104463000387596) (lf 974937) (lf 974937)) (node (lf 66528306077753) (lf 130854232637496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 9298023783451228373008) (lf 1220629) (lf 1220629)) (node (lf 136901614182553) (lf 9150593961442522431532) (lf 136901614182553) (lf 136901614182553)) (node (lf 193520556769360) (lf 101165002326036) (lf 193520556769360) (lf 193520556769360)) (lf 3227907)) (node (node (lf 1288063580368977934) (lf 9298023787849274884120) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953567420) (lf 139654083887216) (lf 12953567420) (lf 12953567420)) (node (lf 108807751488355205487591464) (lf 1704016) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 123158389325852) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898341) (lf 1144027563506122780) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071971074416656526) (lf 6789068428839538032652) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192107241) (lf 97867943788586) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652997285959254020) (lf 1144037461594194016) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825623077) (lf 9372062969021915398174) (lf 3825623077) (lf 3825623077)) (node (lf 8120901717) (lf 130851414065166) (lf 8120901717) (lf 8120901717)) (node (lf 9187586568371679461560) (lf 127556100358206) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 253975) (lf 9298167898639304491024) (lf 253975) (lf 253975)) (node (lf 12819259563) (lf 131954281152576) (lf 12819259563) (lf 12819259563)) (node (lf 1892515) (lf 104464611000356) (lf 1892515) (lf 1892515)) (lf 3522841)) (node (node (lf 1466531) (lf 8265096191712208519192) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 9372081032898448162936) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9150666052579048063144) (lf 9002758795676143108132) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539297))) (node (node (node (lf 1122313) (lf 900827139132686376) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 7084306415907579953182) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595529) (lf 6272631652368769122316) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007157) (lf 9003074050948594499626) (lf 2007157) (lf 2007157))) (node (node (lf 113809185431691) (lf 774698303697944592) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852236837) (lf 123156577386536) (lf 7852236837) (lf 7852236837)) (node (lf 14564270233) (lf 101165002326036) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084797) (lf 8781713156148537688168) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715094462613) (lf 1080947480969052184) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311901) (lf 9150593972437638709312) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 1359910) (lf 15906709733) (lf 15906709733)) (lf 3162411)) (node (node (lf 1035920284480454790) (lf 864777994168942620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259986953) (lf 127552476479496) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 8560118002699601379364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 878307490117713936) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 11543085084) (lf 7046897705) (lf 7046897705)) (node (lf 8560226109437932765320) (lf 7010528434717234380808) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574827) (lf 6936741474914936373286) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 110511187370117) (lf 1008913531800387648) (lf 110511187370117) (lf 110511187370117)) (node (lf 516135) (lf 8265006123018195828766) (lf 516135) (lf 516135)) (node (lf 12544308438262509764628) (lf 6789203536828359393292) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023543) (lf 103366441533496) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059469) (lf 9150341744470226436112) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639513) (lf 109962706092076) (lf 8120639513) (lf 8120639513)) (node (lf 8389369941) (lf 91269397528596) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 1269899) (lf 94568200896536) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 138552290541646) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 1507384) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 1116982327987077144) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 1135017065582231580) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12322920481182758518798) (lf 114358336749576) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1144046262788374734) (lf 8560226090190170095654) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 11476787339) (lf 16644595832) (lf 11476787339) (lf 11476787339)) (node (lf 4362444817) (lf 8265069173412979130398) (lf 4362444817) (lf 4362444817)) (node (lf 974871) (lf 114358605185036) (lf 974871) (lf 974871)) (node (lf 113643491687329514818043960) (lf 7674728343549600366652) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5704491029) (lf 9298059812248247402512) (lf 5704491029) (lf 5704491029)) (node (lf 136351858360472) (lf 9372062976718496792620) (lf 136351858360472) (lf 136351858360472)) (node (lf 15101296848) (lf 103364025614356) (lf 15101296848) (lf 15101296848)) (lf 3514795)) (node (node (lf 105014031999119) (lf 8855337958876459368472) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 9298167932724164952142) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 1900648) (lf 136904835915977) (lf 136904835915977)) (lf 3359063))) (node (node (node (lf 1006706695) (lf 139651063988252) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 1135023662652096540) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 81373255860236) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919587536) (lf 8560136020396645777450) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774698310208405636) (lf 1135043458626453624) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094058517) (lf 7379562412976084877352) (lf 4094058517) (lf 4094058517)) (node (lf 6510288921) (lf 7674692289463813898254) (lf 6510288921) (lf 6510288921)) (node (lf 8523849851) (lf 114362363281476) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671546515) (lf 9372026932528314974224) (lf 10671546515) (lf 10671546515)) (node (lf 12013887643) (lf 7822347334334842257472) (lf 12013887643) (lf 12013887643)) (node (lf 1990851) (lf 129753378816036) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 95119098552453) (lf 8855446045267516456984) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 8559919828922833928200) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 6936741473815424745508) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211625))) (node (node (node (lf 40134926016521) (lf 1008913530189774888) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884139) (lf 8264898036627138740254) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178595473) (lf 7010501415318493364236) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131093) (lf 7674674294856513683506) (lf 8121131093) (lf 8121131093))) (node (node (lf 711647915559436422) (lf 954842291477118992) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3825623079) (lf 139649252048936) (lf 3825623079) (lf 3825623079)) (node (lf 761883) (lf 127553281785876) (lf 761883) (lf 761883)) (node (lf 14020088513050675216444) (lf 134156257230956) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 119309428007061) (lf 6198817661073102192664) (lf 119309428007061) (lf 119309428007061)) (node (lf 68723570745373) (lf 9298239982621621616704) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 107763548586026) (lf 16443613413) (lf 16443613413)) (lf 3408183)) (node (node (lf 31338833174565) (lf 954849988058529820) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 6567779555349635563528) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144620) (lf 8560136017098110894116) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 1135014318145765392) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 927847081589604380) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 97865662087176) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 8707664934791293583398) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 110512261243017) (lf 1135012670153392192) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449436199) (lf 9371810767442782191646) (lf 7449436199) (lf 7449436199)) (node (lf 134705007206549) (lf 8707691942095406694412) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 8560226100085774745656) (lf 16712130803) (lf 16712130803))) (node (node (lf 114358941237388) (lf 9150359758868735950864) (lf 114358941237388) (lf 114358941237388)) (node (lf 8120639529) (lf 116559775957036) (lf 8120639529) (lf 8120639529)) (node (lf 16980386013) (lf 7674647256766074994708) (lf 16980386013) (lf 16980386013)) (lf 1720444884563640382)) (node (node (lf 10478164998020038606868) (lf 9150359763266782461976) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140200686117023) (lf 138552693194836) (lf 140200686117023) (lf 140200686117023)) (node (lf 9076870068535266164902) (lf 129754989428796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 107212987154460) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 16107044892) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967751) (lf 130851011411976) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 9003056034351061729318) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 17047249022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834153) (lf 9150539910550412492830) (lf 7583834153) (lf 7583834153)) (node (lf 1777815) (lf 134149814779916) (lf 1777815) (lf 1777815)) (node (lf 136905775554745) (lf 8560226102284798001212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 954846693886673028) (lf 131951059927056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819341483) (lf 8265042170506912530496) (lf 12819341483) (lf 12819341483)) (node (lf 1892581) (lf 9003074038853966594068) (lf 1892581) (lf 1892581)) (lf 3326217)) (node (node (lf 104464276177038) (lf 116558433779736) (lf 104464276177038) (lf 104464276177038)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 1998964) (lf 132506789388457) (lf 132506789388457)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 1135030259721961500) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412305) (lf 101164465455116) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124957392) (lf 104465013653546) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 94567463469188) (lf 5829855753602429288464) (lf 94567463469188) (lf 94567463469188)) (node (lf 7852154901) (lf 8265006128515753967656) (lf 7852154901) (lf 7852154901)) (node (lf 15101272277) (lf 104463134605326) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 134153572876356) (lf 2072827) (lf 2072827))) (node (node (lf 31337759285257) (lf 756688302966538264) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003272882405530) (lf 9298086860234290741312) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 7852597349) (lf 97867675353126) (lf 7852597349) (lf 7852597349)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 9150666008041444212760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 6051198663690790535176) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 9002776810074652622884) (lf 16040960235) (lf 16040960235)) (lf 3244397))) (node (node (node (lf 79791760605864921497911300) (lf 1144006675268616232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 9371702681051725103134) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 90169349013516) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905641320661) (lf 103366038880306) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 927828394321764486) (lf 1134986279256293392) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544570687510) (lf 8855392010868080934952) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1558312547454107674) (lf 1212436) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 139105067245757)) (node (node (lf 972878684850667668) (lf 7822131139562495524888) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091053) (lf 9372081002112122585152) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 134151828045866) (lf 16443547813) (lf 16443547813)) (lf 3309885)) (node (node (lf 2751782921) (lf 1134993975837704220) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 8781388844198808289288) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 8707718976887310499876) (lf 139104127639725) (lf 139104127639725)) (lf 3506557)))) (node (node (node (node (lf 1335435) (lf 878294296514854936) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 1116998268757737500) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 7010609499510527197192) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735783) (lf 7010609516003201613862) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7379454317793297612932) (lf 954873085252239432) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 925741) (lf 9298059819944828796958) (lf 925741) (lf 925741)) (node (lf 1098999269854716052) (lf 8560136003903971360780) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 17114783975) (lf 8707908139066776682552) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 7600923328666862616592) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 138550008840236) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401323098192) (lf 6936804515414115024916) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 140204511772862)) (node (node (lf 1302559) (lf 7600923333064909127704) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 138553498501216) (lf 4362575929) (lf 4362575929)) (node (lf 62129453998121) (lf 1556542) (lf 62129453998121) (lf 62129453998121)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 1335324) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 954876376337989660) (lf 3020251173) (lf 3020251173)) (node (lf 131405532717199) (lf 9002650696090946486284) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211025) (lf 130853024677926) (lf 7584211025) (lf 7584211025))) (node (node (lf 24740957921293) (lf 1144030866671910996) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 9298167906335885885470) (lf 1466419) (lf 1466419)) (node (lf 135254427353238) (lf 91268994875406) (lf 135254427353238) (lf 135254427353238)) (node (lf 136904835801273) (lf 127555966140476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 116558434312324) (lf 9150512881256066826256) (lf 116558434312324) (lf 116558434312324)) (node (lf 12685041819) (lf 9371846814931498893376) (lf 12685041819) (lf 12685041819)) (node (lf 1876131) (lf 93469494558756) (lf 1876131) (lf 1876131)) (lf 3375385)) (node (node (lf 352291) (lf 138548666662936) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 9298276029010826690656) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803241) (lf 7010510435711887654948) (lf 136905372803241) (lf 136905372803241)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 1134996726899245086) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 1144046255204073500) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843385361) (lf 129751768203276) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 114360618450986) (lf 16846332147) (lf 16846332147))) (node (node (lf 43432789811215) (lf 9297843639466133225488) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825508373) (lf 9371810772940340330536) (lf 3825508373) (lf 3825508373)) (node (lf 15101272265) (lf 90169885884436) (lf 15101272265) (lf 15101272265)) (node (lf 2056435) (lf 8781713142954398154832) (lf 2056435) (lf 2056435))) (node (node (lf 84628054252196339615170568) (lf 10200776728) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575901) (lf 9150539929242110165056) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 127554489745446) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 335911) (lf 9372062965723380514840) (lf 335911) (lf 335911)) (node (lf 8486430125394151096454) (lf 93467615510536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846282987) (lf 8707664933691781955620) (lf 16846282987) (lf 16846282987)) (lf 3408249))) (node (node (node (lf 84122371432583) (lf 900827140743299136) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062944631225090188) (lf 8264916051025648255006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906933904) (lf 6567806579146423091212) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 136905641205973) (lf 114361155321906) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973581) (lf 7379409277394614468624) (lf 1140973581) (lf 1140973581)) (node (lf 466985) (lf 9298167911833444024360) (lf 466985) (lf 466985)) (node (lf 2056395) (lf 6936714443421567451156) (lf 2056395) (lf 2056395)) (lf 139104664395965)) (node (node (lf 1269787) (lf 9297870665461944008728) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 131954818023496) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 114361155321906) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 57727112241161) (lf 11274616860) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 6789149491433807593480) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 114360215797796) (lf 139104127590573) (lf 139104127590573)) (lf 3441023))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212047613968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1116985074618007580) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668971721) (lf 8781397851398063046664) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930598572) (lf 129753378816036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 92918464454789) (lf 927847087293972544) (lf 92918464454789) (lf 92918464454789)) (node (lf 516139) (lf 105563719991326) (lf 516139) (lf 516139)) (node (lf 12544200349672429617172) (lf 8707628891700623392780) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1117027414004498644) (lf 7231970454783723536440) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5435957261) (lf 9297870661063897497616) (lf 5435957261) (lf 5435957261)) (node (lf 8120705081) (lf 9372062974519473537064) (lf 8120705081) (lf 8120705081)) (node (lf 6510321749) (lf 90169885884436) (lf 6510321749) (lf 6510321749)) (lf 1139548160517701820)) (node (node (lf 10671579275) (lf 8855193843688383250456) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 123159127523406) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638257863) (lf 114361557975096) (lf 15638257863) (lf 15638257863)) (lf 3195205))) (node (node (node (lf 872488965) (lf 954870333587488792) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 1008916274136809500) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12322920481182758551622) (lf 103363220307976) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9372026984762366017742) (lf 104464745218086) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403029131) (lf 14228676692) (lf 10403029131) (lf 10403029131)) (node (lf 925761) (lf 136350046027806) (lf 925761) (lf 925761)) (node (lf 729111) (lf 8707745985290935238668) (lf 729111) (lf 729111)) (node (lf 13872496543863466164312) (lf 134152767569976) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1946361877) (lf 9371810759746200797200) (lf 1946361877) (lf 1946361877)) (node (lf 105565532782744) (lf 9371954890327439704108) (lf 105565532782744) (lf 105565532782744)) (node (lf 123709823844560) (lf 8560136008302017871892) (lf 123709823844560) (lf 123709823844560)) (lf 3293443)) (node (node (lf 10551816850382935736334) (lf 9371810764144247308312) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953567416) (lf 138555109113976) (lf 12953567416) (lf 12953567416)) (node (lf 108807751488355205353373736) (lf 129757942218856) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 131954482479132) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1008922871206674460) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416623758) (lf 6936642381429482881036) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192107217) (lf 6936804527508742930474) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887652997286160605188) (lf 1144037463741677664) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3825623061) (lf 9372080983420424912926) (lf 3825623061) (lf 3825623061)) (node (lf 5973385241) (lf 1163278) (lf 5973385241) (lf 5973385241)) (node (lf 1121531562716496056) (lf 9003074061943710777406) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10268893331) (lf 9371954874934276915216) (lf 10268893331) (lf 10268893331)) (node (lf 12819259547) (lf 136352327729216) (lf 12819259547) (lf 12819259547)) (node (lf 1990891) (lf 107763145932836) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 1351717) (lf 9150539907251877609496) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 5239505895649074839560) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 91270471270436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162467))) (node (node (node (lf 22541666164743) (lf 11275624488) (lf 22541666164743) (lf 22541666164743)) (node (lf 95119232770189) (lf 7379454321087469649950) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858284177) (lf 6567779557548658819084) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389566579) (lf 129753781469226) (lf 8389566579) (lf 8389566579))) (node (node (lf 87420906365063) (lf 864770297587531792) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852236821) (lf 131952670539816) (lf 7852236821) (lf 7852236821)) (node (lf 16711884953) (lf 103364025614356) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366077) (lf 129757942218856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715094462601) (lf 1116976278524887064) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 9298167925027583557696) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 97867943788586) (lf 16443580645) (lf 16443580645)) (lf 3211569)) (node (node (lf 126455045701766) (lf 900806791724777500) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 134149546344456) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 8707691955289546227748) (lf 1941613) (lf 1941613)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 7046766601) (lf 1008900880973791260) (lf 7046766601) (lf 7046766601)) (node (lf 8560262138234951729288) (lf 8560054936911655288840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826572574799) (lf 8560054953404329705510) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 92919001391241) (lf 1080969474624847936) (lf 92919001391241) (lf 92919001391241)) (node (lf 319503) (lf 8855301933377975222302) (lf 319503) (lf 319503)) (node (lf 119311307415701) (lf 9002812825677532119052) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 8781505964177399201848) (lf 8523817079) (lf 8523817079))) (node (node (lf 114908697043081) (lf 9297915697060171284496) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362543145) (lf 8855337969871575646252) (lf 4362543145) (lf 4362543145)) (node (lf 6241820701) (lf 8707628896098669903892) (lf 6241820701) (lf 6241820701)) (lf 1720444884832141422)) (node (node (lf 33537050976269) (lf 7600833261072361553944) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341855) (lf 123159530176596) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 107764756545596) (lf 16040911015) (lf 16040911015)) (lf 3424585))) (node (node (node (lf 2483134469) (lf 1116999920173121560) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 13825064988) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12322920480632667160590) (lf 8781695088973470040072) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1144046262788341966) (lf 9002947947960004640806) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (node (lf 7583834157) (lf 9298086841542593069086) (lf 7583834157) (lf 7583834157)) (node (lf 1540295949652901910) (lf 127552744914956) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 13872496543862660726840) (lf 8560172059089269456956) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117108257235091) (lf 113259361976336) (lf 117108257235091) (lf 117108257235091)) (node (lf 1116998273120665752) (lf 109964048269376) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 15101264080) (lf 8707718968091217477652) (lf 15101264080) (lf 15101264080)) (lf 3547567)) (node (node (lf 87421510402190) (lf 9298059816646293913624) (lf 87421510402190) (lf 87421510402190)) (node (lf 1614019) (lf 9298276019115222040654) (lf 1614019) (lf 1614019)) (node (lf 136904835915945) (lf 130857722298476) (lf 136904835915945) (lf 136904835915945)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 756694358199435294) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 1144030862041055260) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 90169349013516) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124990184) (lf 8707709972986590625834) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79174300680324) (lf 1144050655733727352) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852236851) (lf 105564391079976) (lf 7852236851) (lf 7852236851)) (node (lf 8120901705) (lf 103363622961166) (lf 8120901705) (lf 8120901705)) (node (lf 17114833147) (lf 127556503011396) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671546503) (lf 9298275985030361579536) (lf 10671546503) (lf 10671546503)) (node (lf 16845791403) (lf 8265069192104676802624) (lf 16845791403) (lf 16845791403)) (node (lf 1990819) (lf 134151425392676) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 125905692598437) (lf 9150593950447406153752) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 76974940848136) (lf 5302198343) (lf 5302198343)) (node (lf 7449976939) (lf 7010528450110397169700) (lf 7449976939) (lf 7449976939)) (lf 3309929))) (node (node (node (lf 40134926082057) (lf 1116985077504344104) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125901) (lf 8855193846986918133790) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353737) (lf 8560027917512914272268) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566565) (lf 8707691962986127622194) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600770206283894702214) (lf 1008885487810871312) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228276263) (lf 8265069178910537269288) (lf 4228276263) (lf 4228276263)) (node (lf 1007691) (lf 129752305074196) (lf 1007691) (lf 1007691)) (node (lf 14020088513050138345532) (lf 134156391448686) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119309428007049) (lf 6346391613663047041048) (lf 119309428007049) (lf 119309428007049)) (node (lf 11658900736126696652828) (lf 9372026958916594040896) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15906676933) (lf 114360618450986) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 22542605918217) (lf 1008893184392282140) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 6789140484234552836104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429788193594314358828) (lf 8707709969688055742500) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 1144021517400522768) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 954868679756480540) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328513094792527882) (lf 6936804508817045258248) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523735119) (lf 97867675353126) (lf 8523735119) (lf 8523735119))) (node (node (lf 6198790635083801870468) (lf 1135014321366990912) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 368681) (lf 109961766567966) (lf 368681) (lf 368681)) (node (lf 134704470204565) (lf 9002839847275296391180) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114800375) (lf 8707800052675719594040) (lf 17114800375) (lf 17114800375))) (node (node (lf 114358941237384) (lf 9371720687753653223440) (lf 114358941237384) (lf 114358941237384)) (node (lf 8120639513) (lf 123156845821996) (lf 8120639513) (lf 8120639513)) (node (lf 16980353237) (lf 8707664924895688933396) (lf 16980353237) (lf 16980353237)) (lf 14093884496544902529086)) (node (node (lf 10478164998020038606860) (lf 9371720692151699734552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 139652204838996) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 134153036005436) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 92369915805724) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 16643981340) (lf 15772000427) (lf 15772000427)) (node (lf 114912858267791) (lf 134149546344456) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946257) (lf 127554489745446) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1155085) (lf 1080980471888609364) (lf 1155085) (lf 1155085)) (node (lf 7583637521) (lf 9298113863140357341214) (lf 7583637521) (lf 7583637521)) (node (lf 2023623) (lf 81373390077966) (lf 2023623) (lf 2023623)) (node (lf 136905641238745) (lf 114361826410556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 116558434312338) (lf 136349106503696) (lf 116558434312338) (lf 116558434312338)) (node (lf 12819341467) (lf 8855337980866691924032) (lf 12819341467) (lf 12819341467)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349)) (lf 3178765)) (node (node (lf 855771350710796430) (lf 123155503644696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940559313576148996) (lf 9371954912317672259668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 6272640672762163413028) (lf 136904835899593) (lf 136904835899593)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 927831144039825438) (lf 13355786375) (lf 13355786375)) (node (lf 4094009357) (lf 1144037459110920220) (lf 4094009357) (lf 4094009357)) (node (lf 62127843434513) (lf 103363488743436) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506990739664) (lf 8560172049193664806954) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 94567664820356) (lf 6198790635077291409424) (lf 94567664820356) (lf 94567664820356)) (node (lf 4094107685) (lf 8855301938875533361192) (lf 4094107685) (lf 4094107685)) (node (lf 14564368585) (lf 114358739402766) (lf 14564368585) (lf 14564368585)) (node (lf 17114816755) (lf 8707908152260916215888) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330428896601853558792) (lf 774702701744455704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372394033306) (lf 9371873836529263165504) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7047258181) (lf 101166210285606) (lf 7047258181) (lf 7047258181)) (lf 3473695)) (node (node (lf 1026913085091496068) (lf 9298239960631389061144) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512007) (lf 81372987424776) (lf 13490512007) (lf 13490512007)) (node (lf 16846266603) (lf 93469494558756) (lf 16846266603) (lf 16846266603)) (lf 3482023))) (node (node (node (lf 79791760605869319544422404) (lf 13087637548) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 7379472335485979164702) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670280) (lf 7231871351402665394188) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 139104664576213) (lf 8707718984583891894322) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927828394254614662) (lf 1143993478645252112) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512784544570589206) (lf 9150539916047970631720) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1810635) (lf 6125057704176870785044) (lf 1810635) (lf 1810635)) (lf 139105067180221)) (node (node (lf 7969822186296669536392) (lf 8264852997332330070040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139101174472877) (lf 113263120072776) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369543845) (lf 1392682) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 7046766631) (lf 1144001175226662940) (lf 7046766631) (lf 7046766631)) (node (lf 110514274869385) (lf 90169080578056) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091621) (lf 104464611000356) (lf 139104396091621) (lf 139104396091621)) (lf 3359103)))) (node (node (node (node (lf 1597579) (lf 864780748853870616) (lf 1597579) (lf 1597579)) (node (lf 101716168319113) (lf 1135012667535654940) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053955576127045770) (lf 7231970428395444469768) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192058063) (lf 8560136018197622521894) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379454317793767399558) (lf 1135017070347386952) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 532521) (lf 113260301500446) (lf 532521) (lf 532521)) (node (lf 1098997070629994644) (lf 8707709956493916209164) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1144050661371822310) (lf 127555697705016) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 12013707411) (lf 8265006115321614434320) (lf 12013707411) (lf 12013707411)) (node (lf 106115288604825) (lf 139649520484396) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401323098192) (lf 7674674278363839266836) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 140204511707326)) (node (node (lf 1288046537603203086) (lf 7822284261949826400280) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1441187619047702584) (lf 139653010145376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66527500509225) (lf 127556503011396) (lf 66527500509225) (lf 66527500509225)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 1597468) (lf 10000375941) (lf 10000375941)) (node (lf 4094009387) (lf 1008919572671741980) (lf 4094009387) (lf 4094009387)) (node (lf 131405532684431) (lf 78074720927756) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194665) (lf 134151559610406) (lf 7584194665) (lf 7584194665))) (node (node (lf 80999653353768227677749252) (lf 1080987068958376032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308920467) (lf 9371954882630858309662) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 93468018163726) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 9003074060844199149628) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1237015) (lf 9298086833846011674640) (lf 1237015) (lf 1237015)) (node (lf 16845873331) (lf 113262583201856) (lf 16845873331) (lf 16845873331)) (node (lf 1925351) (lf 97867541135396) (lf 1925351) (lf 1925351)) (lf 3408153)) (node (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 9372063005305799114848) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789159081) (lf 7674593222366639472676) (lf 132506789159081) (lf 132506789159081)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 1135014319085289502) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 1135043453861691420) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192721) (lf 134149814779916) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 8781695107665167712298) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 9371630615761105649680) (lf 5301739535) (lf 5301739535)) (node (lf 7852204069) (lf 109962437656616) (lf 7852204069) (lf 7852204069)) (node (lf 16711950553) (lf 91269397528596) (lf 16711950553) (lf 16711950553)) (node (lf 2056427) (lf 129756331606096) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832560988168) (lf 927825091356753944) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8389140541) (lf 9298113881832055013440) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 129753513033766) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 92370185240710) (lf 9372080980121890029592) (lf 92370185240710) (lf 92370185240710)) (node (lf 1646665) (lf 97865662087176) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 9002812838871671652388) (lf 16040943819) (lf 16040943819)) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674252) (lf 8855211861385427648542) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1080987069898621072) (lf 6789167508031340363788) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104664461525) (lf 9003074055346641010738) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973577) (lf 86871082516496) (lf 1140973577) (lf 1140973577)) (node (lf 466969) (lf 9371954888128416448552) (lf 466969) (lf 466969)) (node (lf 1663131) (lf 7010501419716539875348) (lf 1663131) (lf 1663131)) (lf 139104127525053)) (node (node (lf 2080612379) (lf 9371657641756916432920) (lf 2080612379) (lf 2080612379)) (node (lf 4362592287) (lf 136352864600136) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 127555295051826) (lf 7449927751) (lf 7449927751)) (lf 3506497)) (node (node (lf 3825541157) (lf 927833887449874460) (lf 3825541157) (lf 3825541157)) (node (lf 128107132035269) (lf 6936723444023752441864) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135039063399416036) (lf 8707908128071660404772) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473791))))) (node (node (node (node (node (lf 1106053) (lf 878294295977984016) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1134999473395925020) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 9002758780282980319240) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1135039063399366828) (lf 130852890460196) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 110510650499205) (lf 954868685058244672) (lf 110510650499205) (lf 110510650499205)) (node (lf 352271) (lf 7600923336363444011038) (lf 352271) (lf 352271)) (node (lf 12544308438262711230484) (lf 9002776796880513089548) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135041812513980628) (lf 7674692312553558081592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5435957257) (lf 9371657637358869921808) (lf 5435957257) (lf 5435957257)) (node (lf 3825541145) (lf 9372080988917983051816) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 6936723450620822208532) (lf 8389402717) (lf 8389402717)) (lf 9335178535360133824700)) (node (node (lf 1302683) (lf 9297915701458217795608) (lf 1302683) (lf 1302683)) (node (lf 516127) (lf 131955220676686) (lf 516127) (lf 516127)) (node (lf 15638257831) (lf 127555697705016) (lf 15638257831) (lf 15638257831)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 1008913529116033048) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 1080973869248479260) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12322785372643846045710) (lf 104462731952136) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1144046262788374758) (lf 8560172046994641551398) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11476770955) (lf 15033983072) (lf 11476770955) (lf 11476770955)) (node (lf 925713) (lf 138549069316126) (lf 925713) (lf 925713)) (node (lf 974919) (lf 8781532961585907662860) (lf 974919) (lf 974919)) (node (lf 13872496543863466164280) (lf 8560145037491505184828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46731190542357) (lf 109960827043856) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261800) (lf 9150666019036560490540) (lf 136352328261800) (lf 136352328261800)) (node (lf 123709823844560) (lf 8707709960891962720276) (lf 123709823844560) (lf 123709823844560)) (lf 3350935)) (node (node (lf 105014032031895) (lf 109961363914776) (lf 105014032031895) (lf 105014032031895)) (node (lf 12953551032) (lf 139654620758136) (lf 12953551032) (lf 12953551032)) (node (lf 136905372803303) (lf 130857453863016) (lf 136905372803303) (lf 136905372803303)) (lf 3490133))) (node (node (node (lf 13221798021) (lf 136352529055772) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 1080980466318344220) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071970524325265550) (lf 8707529812508821061644) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192074449) (lf 8707691958588081111082) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95117487743115) (lf 1135039060579942512) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852204083) (lf 94569274638376) (lf 7852204083) (lf 7852204083)) (node (lf 6510288969) (lf 6936804512115580141582) (lf 6510288969) (lf 6510288969)) (node (lf 1121530463204868280) (lf 129755123646526) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10671562903) (lf 9150666003643397701648) (lf 10671562903) (lf 10671562903)) (node (lf 12819194011) (lf 138551351017536) (lf 12819194011) (lf 12819194011)) (node (lf 1925315) (lf 114360215797796) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 3020234789) (lf 9298113859841822457880) (lf 3020234789) (lf 3020234789)) (node (lf 8412670170696942895236) (lf 76974940848136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150634525732254580904) (lf 6567806592340562624548) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 13087604776) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125925) (lf 92369580261406) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353743) (lf 6789140486433576091660) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867093) (lf 130853293113386) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113809185431687) (lf 9663905808) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852040213) (lf 136350717116456) (lf 7852040213) (lf 7852040213)) (node (lf 761931) (lf 104463537258516) (lf 761931) (lf 761931)) (node (lf 14020088513050675347548) (lf 134155988795496) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094446217) (lf 1134990677302804504) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 9371954901322555981888) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 101166478721066) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 1384489) (lf 10603446300) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 1114120) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 101166076067876) (lf 68726792478765) (lf 68726792478765)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 1008913528579162128) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 1116987273641295900) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 93467615510536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8523751535) (lf 93469628776486) (lf 8523751535) (lf 8523751535))) (node (node (lf 110511187435657) (lf 1080971125838446656) (lf 110511187435657) (lf 110511187435657)) (node (lf 909351) (lf 9150449838557864919070) (lf 909351) (lf 909351)) (node (lf 134704738771093) (lf 97865930522636) (lf 134704738771093) (lf 134704738771093)) (node (lf 991351) (lf 104465953177656) (lf 991351) (lf 991351))) (node (node (lf 79724123619464) (lf 9371702673355143708688) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543129) (lf 9150485875051465343020) (lf 4362543129) (lf 4362543129)) (node (lf 8389369885) (lf 93468420816916) (lf 8389369885) (lf 8389369885)) (lf 1720444884832141374)) (node (node (lf 10478020865789331144716) (lf 8264916047727113371672) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 131955623329876) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 114361826410556) (lf 16577781927) (lf 16577781927)) (lf 3457353))) (node (node (node (lf 4630618117) (lf 1135014318682636312) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 14227767324) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 127552476479496) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 114360350015526) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476885643) (lf 16913031292) (lf 11476885643) (lf 11476885643)) (node (lf 7583670289) (lf 8265096195010743402526) (lf 7583670289) (lf 7583670289)) (node (lf 1777863) (lf 9003074034455920082956) (lf 1777863) (lf 1777863)) (node (lf 13872496542763149099064) (lf 8707746011679214305340) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 1116998273120665752) (lf 7600959383852160712768) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 843877) (lf 104463537258516) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 104464276209814) (lf 9371846792941266337816) (lf 104464276209814) (lf 104464276209814)) (node (lf 1630403) (lf 9372081009808703979598) (lf 1630403) (lf 1630403)) (node (lf 128108608430249) (lf 1933420) (lf 128108608430249) (lf 128108608430249)) (lf 3490135))) (node (node (node (lf 9597689991) (lf 878307491057238046) (lf 9597689991) (lf 9597689991)) (node (lf 4094009381) (lf 1080987063388209180) (lf 4094009381) (lf 4094009381)) (node (lf 44535523123217) (lf 91268860657676) (lf 44535523123217) (lf 44535523123217)) (node (lf 1085498367919587536) (lf 103365502009386) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 774698310208405636) (lf 1144052856904466556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3422855189) (lf 7600923341861002149928) (lf 3422855189) (lf 3422855189)) (node (lf 5973286937) (lf 8781505941087655018510) (lf 5973286937) (lf 5973286937)) (node (lf 16980599027) (lf 129755526299716) (lf 16980599027) (lf 16980599027))) (node (node (lf 711652314142883974) (lf 9372062961325334003728) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004373065187482) (lf 8855365002464456196160) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1597603) (lf 1343524) (lf 1597603) (lf 1597603)) (lf 3359007)) (node (node (lf 774711505958748292) (lf 9298167903037351002136) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4899528711) (lf 78074452492296) (lf 4899528711) (lf 4899528711)) (node (lf 7315742763) (lf 8560054952304818077732) (lf 7315742763) (lf 7315742763)) (lf 3342697))) (node (node (node (lf 79790579942186610048679940) (lf 1134999476013858856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915460010125) (lf 9150341752166807830558) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085524113) (lf 8707601870102859120652) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 101167015591986) (lf 8389566549) (lf 8389566549))) (node (node (lf 927820697673220230) (lf 1080943082922541072) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437260579666500304918) (lf 8855364989270316662824) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 614427) (lf 130851816718356) (lf 614427) (lf 614427)) (lf 14020088509751603462204)) (node (node (lf 828746454143238280) (lf 7084261376612771282968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 9298276011418640646208) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 127554758180906) (lf 15906676901) (lf 15906676901)) (lf 3506487)) (node (node (lf 57727112241189) (lf 1080950779503951900) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 6936714436824497684488) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091627) (lf 9002857874867945439268) (lf 139104396091627) (lf 139104396091627)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 107212584484888) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 1008911876090232860) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772278987) (lf 8560117987306438590472) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735787) (lf 8560118003799113007142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7379382255801213173892) (lf 1144021520621748288) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 532525) (lf 8265042151815214858270) (lf 532525) (lf 532525)) (node (lf 1098999269854716100) (lf 101164465455116) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16712130791) (lf 9002947957855609290808) (lf 16712130791) (lf 16712130791))) (node (node (lf 114358941221000) (lf 7379562399781945344016) (lf 114358941221000) (lf 114358941221000)) (node (lf 66524816023593) (lf 131952938975276) (lf 66524816023593) (lf 66524816023593)) (node (lf 138553499295956) (lf 9002812830075578630164) (lf 138553499295956) (lf 138553499295956)) (lf 140204578889919)) (node (node (lf 85837127663780156267462668) (lf 7379562404179991855128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139650863194270) (lf 131956428636256) (lf 139650863194270) (lf 139650863194270)) (node (lf 66528037642313) (lf 1540156) (lf 66528037642313) (lf 66528037642313)) (lf 3440975))) (node (node (node (lf 10000343173) (lf 107215269134364) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 16912449564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 78074720927756) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211053) (lf 9003074048749571244070) (lf 7584211053) (lf 7584211053))) (node (node (lf 24740957888523) (lf 1117009268907638868) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583834129) (lf 8855446048566051340318) (lf 7583834129) (lf 7583834129)) (node (lf 1630359) (lf 6789068429939049660430) (lf 1630359) (lf 1630359)) (node (lf 136905641238713) (lf 8707908141265799938108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 954846693886673028) (lf 138548129792016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845889725) (lf 9150485886046581620800) (lf 16845889725) (lf 16845889725)) (node (lf 1990885) (lf 134150351650836) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 9150666047623862812768) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899561) (lf 6789149506826970382372) (lf 136904835899561) (lf 136904835899561)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 1008895937332641822) (lf 10134610055) (lf 10134610055)) (node (lf 7315365933) (lf 1117024657037197340) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192777) (lf 104463000387596) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 107763548586026) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 6346364587667236257808) (lf 1171471) (lf 1171471)) (node (lf 4094107669) (lf 9150449844055423057960) (lf 4094107669) (lf 4094107669)) (node (lf 16711885013) (lf 130851414065166) (lf 16711885013) (lf 16711885013)) (node (lf 17114816747) (lf 8781695128555888640080) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573011789929414664) (lf 864774695634042904) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149)) (lf 3490079)) (node (node (lf 1026915284114751620) (lf 9372026936926361485336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 90169080578056) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 6936777502612443775012) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 79791760605869320014209030) (lf 1144008874291871788) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846771849111306380) (lf 94568603549726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322158224) (lf 8560036924712169029644) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104933028069) (lf 104465550524466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 6198817656675055681552) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 8855446054063609479208) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 6272631656766815633428) (lf 2056413) (lf 2056413)) (lf 139104664527069)) (node (node (lf 972878684850667656) (lf 8855148807692109463576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138551351550124) (lf 116561655005256) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892455) (lf 101167015591986) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 31338833174537) (lf 864783491727163420) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035271) (lf 6272640657369000624136) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823917) (lf 107763145932836) (lf 132507057823917) (lf 132507057823917)) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 878307490654584856) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 1144019866924613660) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 7674692286165279014920) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 9002857875967457067046) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7379454317793767399556) (lf 1144024269602144328) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 335889) (lf 116558836432926) (lf 335889) (lf 335889)) (node (lf 1098999269653250196) (lf 9002857861673805905932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 9003074058645175894072) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 8855301925681393827856) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184553) (lf 9150512896649229615148) (lf 136902151184553) (lf 136902151184553)) (node (lf 193520556802136) (lf 8707691946493453205524) (lf 193520556802136) (lf 193520556802136)) (lf 140204243271870)) (node (node (lf 1288063580369010710) (lf 8265006119719660945432) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115691421881) (lf 136355548954736) (lf 106115691421881) (lf 106115691421881)) (node (lf 108807751488355205487820840) (lf 1605700) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211601))) (node (node (node (lf 11074117765) (lf 116559171977244) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 1080977167783411740) (lf 3020251149) (lf 3020251149)) (node (lf 1071971074416656582) (lf 81373255860236) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584194641) (lf 8560090984400371990570) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887652990688889487364) (lf 1117015865977405536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133052920774802) (lf 9298239963929923944478) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288981) (lf 97866064740366) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933496) (lf 129754989428796) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080579607) (lf 9150539902853831098384) (lf 2080579607) (lf 2080579607)) (node (lf 12684976283) (lf 116561118134336) (lf 12684976283) (lf 12684976283)) (node (lf 1990887) (lf 101166076067876) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 1368227) (lf 7822347312344609701912) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 9372081019704308629600) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835670185) (lf 8560036937906308562980) (lf 136904835670185) (lf 136904835670185)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 1144021518340046878) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 1144050653250650140) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226540187664) (lf 1146892) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880243) (lf 9003056036550084984874) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301854223) (lf 711647907975233552) (lf 5301854223) (lf 5301854223)) (node (lf 7852204053) (lf 9298059825442386935848) (lf 7852204053) (lf 7852204053)) (node (lf 15101272217) (lf 93468420816916) (lf 15101272217) (lf 15101272217)) (node (lf 2072701) (lf 130855843250256) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028832560971784) (lf 954846689523630104) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738221912093) (lf 9371900858127027437632) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564549) (lf 130853024677926) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 126455112851618) (lf 756691601501437980) (lf 126455112851618) (lf 126455112851618)) (node (lf 57729259987013) (lf 101164197019656) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 97867541135396) (lf 16040943787) (lf 16040943787)) (lf 3449251))) (node (node (node (lf 92919001325703) (lf 12886237248) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709974640019669132) (lf 9150359766565317345310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 6936741460621285212172) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 129754318340146) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44531361898505) (lf 8264852992934283558928) (lf 44531361898505) (lf 44531361898505)) (node (lf 991289) (lf 9150666016837537234984) (lf 991289) (lf 991289)) (node (lf 2056347) (lf 7674584206371291693076) (lf 2056347) (lf 2056347)) (lf 1139548161054703836)) (node (node (lf 1946378259) (lf 7084306412609045069848) (lf 1946378259) (lf 1946378259)) (node (lf 8523358271) (lf 138551887888456) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 134152364916786) (lf 7449927719) (lf 7449927719)) (lf 3522881)) (node (node (lf 2751766537) (lf 954855485616750620) (lf 2751766537) (lf 2751766537)) (node (lf 114912455598217) (lf 7010510420318724866056) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368016167084) (lf 8781695104366632828964) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p31349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41862599054a0bf17bc36886fea0bb15a40e8505b8d9640de81b8ef8a0b3131c22c851ca0af12e482ac38f1e0d414e28a849aa0a314247f0500f8eee1df43fb87c10e9e1efc807819ea09f3f8409f87c3033e1d663c08758a09b360c6ca82dd1a81412e27f8702a0930b8c6ef50478ea60bcc822c7df0ed9410e28484cb20833f840ac903f8f7640f63ef873ea07719bc7e150398d2e1a4c2a850379e223f927d0cfa1033d40d636583631fb140ce3698702a06312b439d87f70f5540be3bb877d0fee1f043a787bf033e40b6275851e9fb30dfc7ec8fe69f3f3e7c3fa501d8a124072815c61f087d40a61c981af09fe1c6a800d0010e9d1b5e36b86d50aa1409e01e81310032034a812c6d50cc11c8636c83950e41408e3e087bea0430f34263844b0a0e147c71787b7051a1fdc3c9842aa03f14347cc501d8996406e7fd851ea03305040ac5017832640563a3873c9f2f05f409f8f97033d3c5678a8158813f0f5425d409d813a001c04f50138a261c0a7d9c5b11f6517162c085630b89404606c81a2a01f129428f500b8d2a19c433b86cd201540360938748a0171c64804c6170c361542803cefd0f6e40163fb874f1df1400e2728172a0031fdc3db4fff8a3e1edc3fb874f0fea3efa0c2c18501c206b27fbc30f1fed3f0e2628fc28ee31e043b84ffd9dfa3fee1ce8ff98f7e1f043be4ff7898a04fc09481590e761cf43fb87ef0e9e1e8c0cf84eb090d3fd627085b90d893f167e287a29fe71edc7f8c7f70fe93fbe3658efd0f6e3fb63fb87f51fc93fae1b18f9a9fd31b2c7f3c69106fe1c3a7e6c12b1f993f96348838b0e1d3f8e2dc86529fc3132c28f4fdf89ae3f7628885289fb71c3c7ecc7f50fee1ddc1ce4fc9870a141c7cd8fc90fda128c3f787b90a3d3f5e348837f1f913f563488fc89fa70f442074fd18fde1fb23d2c7f10f4a121a7e7c7a70f821fcc37547a58fbe1e927e6c50d1f9712fc24385a51df93f263658f9b0e1e3f1e3f68fc58fde1fe27e1c48702b23f063d187ef0e793efe78f819e9f7b1b6434a8fbb87221c6a7dcc7a30fde1d427dbc4dd1f551d2624387a50fbe1d240c94fb58b021c62791c6eb0a3e3c8c3f64fb38d2a169c2a886d70c2e1c627d8c67b0bb615427d7c6630dd53eb633886770aa11d5e3e087568e8f1fbc3a34fab8a2614a27d4c4b90d813e9e3548fa58f7e1f043f14fa386fa3c2c7d0c39d0e9e3e7e3fb87769f3b1a5438d4f9b8d961baa7ccc17d1e163e5e0c98f958e9e1fdc3a24f93828e3c1a20dc41b0a01072601981c89f230c64268815c9f1f029c79f45918b22163c25d4f8d8bbe189a7c5cf6f0cba00842a841e3837e16440f14f89807a034a7c3c7e30e831f043a04f85814e032a7c1c571092a1a227c0c5630b853dfe2b285c28ecb1d943ad4f5f8b0e3d7a06ac6f90ad61812068c0d1001203527bec0eb00ae12ea7bdc5810c4d3de6288849a9eef13842df86c29eeb02ac11b43b987520ee27b9c0a501a53dc600380ea9edf070c32e82be8f131ed43c44f6d87a6103a7b5c6f906ed3da608e8f67807a04c27b2c3d500453d8e1d48481076d3d8608e81389e5f135425d45c58c8617120f1c05f03c51b1e0228f2e8d7f1afc25886c68313062c0c480229ebf01640f24f5d8fee1f627adc5450c4d3d660c4834e9eaf06ac0754ef58af218e42cf47d38fae1f4a3a1c3a90abe12041dc472d837a3bd2384c72d0e851c0638084f70e110f261d683c89eab16042e24f538b02170a7a8c1bd007e09bc0e74f4f80b207823b2c7e90ec93cf600981388fa3028479e82308f9306f4023857503a917ae3e885ea8e4f14c439387c89e9b0ebc02d843d0b160f6a7a5c5fd1e9317542eb85009e8f06f42b9865d03ae002c15f4f458cba1a027a1c5d9046d1cd63b187349e830eb4023857507891e0e1d680470aea0f1a3b1c7e70ec51ce63da87388ebb1f5c3ae40c38e6a1e0c061812b07713cfe2ef82369e7b17ac3b187e70fa1181e28884d30a4d180e30185350c0d3cee3fb874e9ddb15b437f40f3895a1d4c3ef87ac81e303c400880f298171974342493f927e19bc4a64b0f98163b9a564cac90b362c3a605ceeb0c663bb25ffcbff17ee0a2c6054bff85060a145ff4f398aa21874300478f815a1402395c7dd0fbe1dea394c7e10fc61ca4395878f0e820fbc254815a9e6f1f543c745cb89b611bc29345c98b9614cc2e4440189ba14a21f9c40107e612ea79ac5df0c513a6e320863f1d353cce1a986db8dba1b6c2a84f31830a008a208c3d307aa0792205c411095e102a797c3ad092a15c41e445db8bba176c2804f2d89c605da2d2c7b90b471fbc3d1452f8b4a14bc2d14f2b83221e943ef87489e5314240c88f278a3a3c963a38f238fde1ee238bc4bb0e2e1402790c4f50a493c7e255870e9e3b11841e884449e371b6438e4f198da61c1a316c321063a29ba315c62d0a7a18aa78bc4d1027e0c640d1815d1e2b1d3c3fb873a9e271c3c788c7570f821ffa0bcc5e10a0105be0bc84b302dd1e7e3c287e90f3d3c3e0a5818303693c362b285c09e1705f47814f098be617ec2a84f07830e06ba782c4d106161aa2781c37d1df13c060b881731dff02341934efd897e141428f4efb85fa0be44d04ef98286067a052c0a50152140277bc5490a6a3bd602181d69de7047415f4ef1836e0722777c03d0199) (ReplayFast.packedGroup 6 0x168c25590a28ecb137429642b99de21d9415c45a58a3a16942435183829604828c0c58d03c945fe89887570ffe45f63078712a2f70c2c84346a18d4212b28bcc567078945de2688127219645d67e08156a2e7029c0695171808e15d40eb516f8d9a1c628a9d1530e311f1e3a387c6a29b14248b65135896a1b0a88ac0450789001600280bea1fb183c1c48712800b001439b47f78fee194a87cc3d1080d430601d90638ada0f12806c0370076126202ac05509753fae331812309393f2e021849c9f631a443864f8b8ce63ec2061c3a901853ce626c914c8fef174c79c47d18ab61f423f4c50722691f9e28691148fbf14348064729899e1ca23eec69121f11f5e2828fca8f9f0c1486047c78a1e418a3e2c1c31f151f0623190fc839315840e447b58a1e3faa3d9c55b07711ec613a80d2846306ec11843b587520ed21dbc3a9076d1c8e3e08722800b1f5c00247858fd21e123adc7e90eb51e463ef87908f5f1f7c3ee47678fbe1d9a279c7f709e51dd63ba87ce8f171dd43c547318f6a1cc2298c7e70a6110563f384148a631f1429847ad8f8e14c2279c7b309e512b63d884ac8f231eb425647238f5e12b220ac791082900163918004a2db132c28e411f8cba047c15f516b828e06ba782c68f1e09439628a90e4a24f138c893474380621d0a7afc1bf1ebd3dd60e08f749e9f06fc7a74f8f83823e3a208c1bf0821075e0de81d683ab06f40ea43c1875a0f021e3c3ad078d07460de81d083a706f40e941cf837a073a0f2c1bf03c907860df81e083bf06fc0ef41dd837e077220ec3b108390f0e1d683c2878b0eb41e243db875e0f6a11bc1c1046d0afe0e182be9de7070c77951698d9a3e72812c6992049459e0a28170a0cb1b0435f90eb0d2641928b2c19d22c713bc213516187a21194207515f802604da8aec4e122b716e435e5159830a008a8abd0a10d51455601a8094a1cb19f48724fb58d363ed28a9c67d0cea40228a8c5ef2139453e2c185c6a29b05cc0bb812d215545163379144a29711b429647d385ee439a3c3c7d30f0d45063379140a28b143c1b49144a2931e9c3f9514786f23e4a8a2c6eb02561e92882c5992209450e07080e50045432e268850f219545062878369222944fe0be907c8f7f147c3df87c10fc644ea89ac4c9226944f6184913b8d1e1aa218dc4d1063601b42ce815d1f0e1ab289cc17d20b544de34686cb0a1e0da433491358fde1baa899c38920e144c609f819ea0bb06f482e512f8246126a896c12302e544a636886cf0aa11e363ef878c8f0317d4894473f8e7e1f7c3bd839c8e9b1e043a6512b8a2641ba894c5ef0aa1449e0a3808f02e1449628990928feb1fdc3fa870e9fff3ffc25284a31e25448e34786aca243125c1dd8600a23f0494286866b1f85447628690e08edb1d4c3ef876d21b5446e2e9909c961b16642ce8b0ca233048c829c4d720a5445e1be910c8e9314343a4511582561d22888d1110d79444e34a86c0a223190c1988700a21f04ac0c94725800a1ed4392474f8f6e1fdc3a78f0aa21b14240be904e9e7f070479f510b827e056284bc515212d442604784710229441e1c58ef8a20b1a3c881c3090d594406284817d210243fe264851ea1fb0f4481550fb89c6023c08b81150146034c020803d08123d0e25b81708f4f1f043d34c058b9236aa5f9cc2d17e607bc60247938fee1e4a0afc1c11e8505560af84a502a943e61c490daa1ef144c85850f58d7a40947d950f389e213a40c950f1a07a1dea877c4a509460bd2876c4c3025619ac2868486a1830dfc1ce4ff9a0ea3fe48604fa989663ea2875c6970b4e1af2874c12521cf050482150e58776125a871c3951f2543860928fc2a1b3436458450dd8e02437436050538cf2414a843c4c5210d1da63bb877d0fee1f043b487bf0a3e437e25284a321b543762fa85ef2071436e0ed82f4a1b30a7456347ef8d521fb63f787eca1af143c0929063202a056286ac315024a19a485ec4d12179434e268850f024e199c868c487219f42b435450cd8cc61c0a854c6cb2151432e09390b4a1530da433490a8a193198c38050c7825a008a862c6750aa1430e35482e502b13e9e2648efd0cd63e9a860c311217f0d6c1ce50718a0e1b2c83847a38a161e8a85ec1591f0e1aa285dc12b0a1a19ac3a447ef8fde1f6a3a5c74b0f821fca3d1c6cb0d1a130c33387a2a1731434093813f1f853c4e789819ea16f13dc27c834ea16b199c24350b3886e03c2858c4df0a5142be0478f2c8f47121c3d187a70fde1f043ed87f90fe61a9438686330dcd42b62d187daa157020c03d8022a1531324791c5071e45429e7ae82f2a14b1fdc3b450a38fb61aa27aecf5d0ed142867f887d8a13f0f343d5c7f70f5612b284ec6990d36154284dc2bb05e542662788fe4a12f136424d50958cc61aa2849c46d09b61492848c2c91a7d1dfe3c0877e8fab1ff43ccc7d50f31423e366871aa11b01a40ae508b86f60e72844c513206542160be9084a10f049c0ac505b8716416a842c5092107147c840c7b720ff1fdc3a7907d870e3be283dc6690d5141e61c8907786e20e8a83ac4c920e7142428f50718e1e3fcc28f506f88e614aa196c32d1b1541b61ca8f06a0d713342cb86ac8a37131c22b851aa0d311ac22250678d963f92832c5b120be1542819c3712065418e09283690325)) (q (ReplayFast.packedGroup 6 0x4c7698e8c6304aa372a98fc23b04a6093c726531d847e08f46344c8784760944643531b8232053a98cd2ad0b824c5e29f8684a2bf001c8af531580864c4e2b981d6a58f4b1c0ac530d89924c321efc3df0f421ea42d187ab0e121f6c0ad83e30d554c462fc82789e2b04fc78a9130891301141e443df89124c440ad873b0e121eac3f283dea6230f841f487ab0fb21aaa8fec06923f94c3e274851e9fe71c4c7f9851ca61b130c26889c2880b10141fb84baa61716142c184baa5df141424352eb8d523c1426189c2a55b15949565049a0924bba09dc13b0a39412697582cd20914c262b7827303ad4bbe6ca92ef1afd4c1e33593058d1e4342981d1491f354286365866921414c0633492ff8d96455c38752fd8d524bee7d2851ca5f319ac86852f789a24b4a97ac65f1de54bce32e8ef2a5e3002411b503b8a1640ea977c2c91a994bae9758d78a5db119c29552eb85a23502974c26d02bd4b9e27584e91e254b9611a85508ee31dc440052e389b614a2970c66b0cd2271a96fc3e91b3d434e34790d2a5bb30dc0818bcea5b70f44231840ea5b3117429052d789923ca296ac37d028640bc1ce52d38a0e19a493a851ea5a34a5420352cf85fa435a966c12520854a8609292a0a507050c94152cb8e8e0652964d2c90f411fd6262914082771fd43db41358276002c09a52c99e7649ba963d03d0f763bf2962c7bd08554b0e33386a8a58313842dc8406a077050481d52bf9dfa1ee42d190eca57b161c0f2503b85fa40ea95dc68d22ff0e348bf511b8d9a0dc41c8911b20654ae6268813f02fa0c2c86b517da4de1d5c3ff838b0d2245f27dcc19f1f72121a95bcfd10dd54ad60be905b16354ace092831520854ac60a08725824a0bf4821460b8e4a182a957c0ab00454ab62b18700a1ab050434790d48f5b1b2c8a2460b8c161eb2955c17d20fa3cec3db9050a553479421552a782520bf47e14c0b8ad6302a952d03d02ad4a8e09492a185fa056294fc0a7046d4a7677e929ba3a21eda94cc2f3252f429439d529580760f22949c3b10a014a4606f819c87bf0f7c355528fa0463bf2946cfa51df940461c69010a517141428e52899e221c4a899c69122654a1e2c086d6a50b12e40da51ed80d247b2941c38720214a062f080b1046d49fe09f812905fa05647e1873b09d63cec883527d8ede41143ab90998ff6426293dc38905e549e601f81d6a2371c142b5908f22361c7293bc56b0ba6154293acfa51e09483e06d920f085149ce2df86c4a4e3036c0ce46238f161d82310c6230c421542937c17d220d482e30686cb1fe2482c38880d706f206ca936c17d033d49ae1ed84baa4d304ac6955267a15a1a92932c66f02560da469452638e461f8a90ad2150339498606c81a0a4bf1594786925d8a7e1a0292dc571078149660a1819ca4af491492acf250a3d494e811851ea4a3196c340524f82920262832c5150cf24192926c7af0d51492e0c28f38a4931eec3d7913b85fe44ea923c7b923131d1c7e89188a48b05f40c95243a0461482920c07f0292487a8a8c5f522a148fe25884b902e148f602083c2a47713941919235247312e40b9506589ca0c8c8325237808215c41e3523589ca16ec19186c4a46716ec19186be8bd701640f245318a6217aa918c6950d8948be800851ca45b0c8c915c08d02dd48a636692278d2a1c62912c08d02ed488e348918ca44316dc2a8521f89ca0c8c0ba4689879a1a2290ec57507913e9e3478fa6a437138c1918ff5243312e40bb47bd8f321ef290bc14702ed48562548426a42716e4207840b096a1b1c8ae52118286467a907c4ef033948361e88478a4173fc43c986cb0c1a1c34253842aa413174c3004fdd89a63f728a5c4db2295481e1d98663092d453681f914ca36701a48d9517b828245ea902c5bb0d7d480e02083c4a403050434887230ffe1c328ffc4250faa1c328fec13f01b6055c8fdd03d22c947e605180cea3ef12e40d751b988c646e28bad175090d47d628581290cde121a8f9c5bf0b6e0f128f8c6d30dfd47be0278096a3db165c7c351db8d961a348ed51eb872a479a8f4c0130261479e36c871aa3cb1e643aa409f80ae027a8f1c6d30a014786365870ca3bf0c540ac91dd89561aa28edc60d0e19149628985249f833f040aa51d98f263fc48ec50cfa1da19ac86751d9884a475e276870ca3ab13c438751d3877a10228e8cf3b1fe2426684c9106a39f15448e6c4170c3210fa8e5c4d1062a44da8e4c6cb238f1a34386434d869a1402850cfe521423c127c3d1b31f0e448a8e2c1270616428a8e1c019026147060558f3ea2cb1d4c3cb9164a37f46cc7c38f04a37b1a3438751bb8c2a1c4a897c663225d10ee2ed843b0839448e1859122a3730f4422051b7a1d644a438151b582820bf40ae51b382820c2c0ae51b18d1a41c28d7c03b078546b604885bd022e045420580412357028c06951a98eae068a8d3c4dd0a493cae28781271e56432a8d2c13f02fa06728d1c1870369468637a8500a33f142428f817d233b1edc79d819ca3373e540ce5199812213842df9160a32f141433585a4a32b10ac3ea8710a3270c2c0ac51918296008a8c7c68d231b1b2c387518b830e06b28c4d0f30dd544d627085bf226a10328c3c57107894616289852a8d13184421546838d1214dc34150a3898a199c28584871f86) (ReplayFast.packedGroup 6 0x15cc0e85379a55a170a6e5c25f1b954b2e1ef832a9ddb4b2c3a84e038a2a19f477684969ba7374c1208e02a6ef0b4469b537598e60964702537398be4dc66d7824d1ae94dbe1618d4e9d8f394c11d8241047e37d476392d319454db697d86aca6d70bec0ed8d54a0ff14240be924520fe1d126edcddf04a639fa6e3cdc7048208ec6ed4e41803204e26e3ce4104a6371a632c23f0476319285dc4c3217531ee63d82511b8d4da62b781d08bd700f409c41998b1a17aa0c7c18f09d606629b3c5830d394d9628a85f50cfa1bfa9b1c42909ce147296dc5bd25b54d8605180cca6bf029c066535d8caa10dc326535b8086011c24c53598a82151c31453578a6a18a29aac3790c123c6a973c1430d1e13241c592e726a74a6c28f4f318e0a3cc438150958f5e42529a2c7af207a4d129a8c36b03294d3e26a92daa69b1d4c1e68790a69713440ac51ed89a247b29a2c4d1268a3c129a4c4ed08494d1e3d7906aa68b44bc0ac53438ad61a02992c497264a126a99dcf090e094c9e24d8497023a4c960228130a5130e2c944926ea64711c42de840ea61b44a492853098b220792975c1410d1e13441e690312365053625b814d0882106401152e3888a110c25b84fd0369454e2eb841ca2a308dc2ef85d90ca1357e1468d5ea28700f402084988367060c0d94f318d9a45448a941b3a28606c60c181b303620534798407d810a01f401152d3807e4c22668c38719a14b3605180eea29b453484352c980820f242b686549f771b647dd528d8122045293dc7750ec146b60be90811df923ae47591aca49b061c0d85191896612dc206511b9e0a3e94828504187b2039c2204fa7871e0e8a525c2531b991c269468f0487bf1c241ef904105ee3e9a3e9c5450d091efe048932287bf0c741ef9041261a1c243e9932505ee1efc1cf895f02821a3c1bc92d314961b4c8c88d9719e60b2c17950c3a1864c9c16782cb1a81430e6708d7905c234f23dfd0410f7e1a3c18e83df261a1c243e982f712be0504861911b149a1b4c1b88187069e0aec93d91918ede429481187d90a3e1aa428190cca2371efc847905721871f4c18e83df0e1241043df895f028220fc420868f261a0bdc4f586d306e24644526911b0a06430c1c38ea8a32305041c5927d05e60aec1a7817b220e3c543a982d324991efe18e83df20824c3438482f7232219a428387bea3231f4c52550c38a3e1eec3d7903d218541063e9831f14921c243e9831f063a464482041838306052c0d75041863e0c744b28505097e0bdc82051838cde1f5a820c1412081433e16682f28e131f4c1ef831f0e122942841c471022d3f0e0c1918298171dbc3ab81a497630e3c0d849c3829641523f2c6a90fda1bba384c7d307be0c744b087d307be0c7c17b8709148a19ac09489c30da60dc44f68141071e061c7e1834f0a061f9481949c385ee4b2452947098fa60f7c18e870914891f9660587048e130bdc094813f0cd64c340ac87090fca1a3c97548eb8bf219523e9cbb10fa623ac1ef831d05ee4c340be9083138643b483f87a0a10705f49714bb191d6142418e83df0fa64c340be9082938f04fc96647d3863a0c7c5d891910fa6271a5d8c31d063e23ac1ef82f7139a2ec4821c387105923ae867831d063e23ac8c883df05ee05048218b98a19f23ac4e3c31d063e26e2475c2f7063a0f7c4e3933b261a1a3c1c7897512e6142447549c787460bdc18e932507be433c4e353418f521c248bd40738b4201cc39887cc938f4d0499c930d06e2271a9a0c371261a1b6438d9057155e25cc9698ab4a67f00d4066533d857e0d3a89bc12b19e5271e4e3913713914cde0058f6ea6331a3c84f53078cc642f2982c5f90e094be60be84d125c704941c38f14a59305048fec12923f947de3068712a3234644524812912c94646092812b13891ca60a6919087bf0c7c1ef8a35063a0c7c99283df26721ca2416c127098a20ae0be8f148e53271439486630cde42244ec472992ca2714095850d105620b439485131f56446c25984bd13b6415424392c912f11ca64b289c502564cda1efc3df063a1ca44d950cf8256143426182f7260d427e26190ce91d704ac97c47298e5204ac28684c3063a0f7c47582f726093f3e234852a9477050c1e68387265123ae331908925c11ca618e895b07bf4cec8fb83df0cc619a48448a4a87bf4cec8fb81410d1e0f7c523831f09a20bdc39488eb0a524b8c2598a230b2e1aac3ec90a51f9e41544f5909f149a28ec6d9509f907e210488d4a3b948e288c2cb868f07160bcc1b882cb26323aea475c5131f9d1ca699d831f264a0f7c8fb81410d1e291c17b93370a26134429592e30892288c2cb86ab0fb21ca403488eb08d2427c51d51f7a64a04a46795029a3ee14a425884b32051498e93186aca3ef13e427b839323ee0e4c38d43df87be4cee9929339824a33ca1efca2f22962884094866b05ee0504268868f07bd4cde3418cf0a66b136c237852ca667049c67950e18a1a0504870533182fa44c2997c5f90e0146ce26891b299cf0e24673503b825240ea996c41d0a014cae3ab876ea653037c954d2a903494c9e67282c919b54c9618e8134a3fb142c7e14fcf8d0636ca770c3cd23f939ee7e784868ebb3b8473d82d11bf51cde3ae8736a64716f4238840aa64317e4140531da63a08ec128824f18fd))) (q (q (ReplayFast.packedGroup 6 0x51760738114a8b71f2420554598ae60752980c68d2601334e1c38cd2a8af15ac33f50998ea64262a2ace4f049e3752a29c6cd0e0951461e88f2ea89f13f4220544d87223c6a84dd0452135512e3f58ff120cd51261bc83a2a88f0b846a754458d0634828abc66322ad510e2f88550a88308f46ba543f8a660792906c40d241a102aa1ec4b123cd50ee2b6848881c70f44071543980a607923e9c5350fa5448626a9120a86f442ca1ad03f1fc150ce27881a0a8630d741ce8fa10ef213c4a17cfd106ba19a4375542d800e0024075542b89b611847e94419827e1a341c2841928533cec7f894289fdb05040ac8f150e7613c47f6441986321ddc1ce831909a21f6439d86a905ca1062a14c385284f46f427891308fdb1fb437354258cd219ac5ae5383875e12ea9c0d3830b3a4e02a11c5150d9a0292a10c0c70192008a8b3c4d9025a459a731cf810ac64f1a23ac3d908e9374e6e982530476398aa0fc5350a7a171a090c145024148e62589238a83b05240304f43895e3d0aa04c3d500c14fe6047940927f120fe20784090ace0f2203cc04f006a026203bc83f1082008a000c077000201e2353c6a709461abaa0dc149010205c2a0cc699057d505e26d84610a4d4a36238928ca73311a429384af0966110474dc4fd0359369e74d8da6a3fb19bc8fe52a182824a828dfc4d1237d3e1e2688f86a437024c90d443b89ea10ea8cbc4c9232d097618f825c970f2dd45c3524588a24e6287ec69121f9169628285a4a247134489144158a1249121d5c3ab08290f1e2b883c69053029c414541589ba444a8fac4c523e907260db81c88f6700bc3d954138f423cec8985411828e41529f0c4d327c1503e28991a6a1cb13548725257860a3e8a38ec12b24ad1a6e34d86990dae402438e442588960f34212540d8a0210ee056843a8fdf1a343f78f9aa81745042789144a4af141425f925690eb21d445754098a8214e42e393ed0b85501e3358669117139ee3378e7a90eb22a42f48874a80b1fe47e886e6a7fb134c28884969b830ec42a383af0a8211a49fe4c2d875a0ebc2a0853909b611bc20384090122170a5f9cc2d17e607ec1038dc0a8070c8434a82f0a8030eb42a5853909b21a0424b53ff864213948894ed782c212ea76aced50c6e3b5a9fec627087d38c6313844689ff13fc3824dff8c2218544644c2d985a38c40f68dfea7db11c49f64f7183aa2c367b88b0ca7f70b245fc53f9875a0ebc271840ca7ef12ac0cf425d8b7608aa0e2c1c504b6097412153f5868e14023a6c74d032d4fce3698704a7e304a46904fb98a1a3ee29f7c8a1089622629f6c3ad075e023c2718408a05711ac81553eb9926090463e502b87620ebc81552c1875a0ebc96053e989ae12627dcc12b02fa3ee280fc35b203d4f9e0a784baa7cb04ac1ad8ce4a03f04ac80f441986324d2a071c0e3083211029f1d3970bfa175438c50f988c643e29f0c5110931488605d8a76878f12541e347df8b5a4882377c4c50fbd1ba637484e90ddd4f7e28493529fff05f47ff53dd8a4240040d0529ba53614829edc759100246ea827c4e909e2413a9eccadb0716298a9ebc56d07914f5600393d3801203d29e8cb1f0c2a2caa9e7c0d901ba2ab29e6c1c303820d4a974c0a725d14f2e3308550a5f700fc97d53c98ad200fc0e953b98ad20884398c03903a5086e10d93b880df1d7c398806ea78f14f430053c5860e20b29e1c58d03bd4f062c381dea77f01640ee53bd80a607829ddc05303b94ee6029858703c14ede1338352a76b037c57653b387120e1c53953b19e221c529d7c4c716611cde39b80bca75b142426393529fff1b2c7ff53ab8d1a3a4a9d4c04f01e94e9e31c85790b414e9607b80cca747125424453a18bbe4e820c8c17d0a120642945c4bf25154e862c6862e85e3139436242ef85e212ac177539f80523bc29cec05f00b211029cdc02d1de14d861ff8f409bb318543884d1d879a112c21348a3914a228c0114cff99fe34746f082cf1cd506ae0d583a49a2700d40849360970f2dec2258b8699ff33fc68982db1bb133fe16182c519fd4e662268b7896eb114422b8b74a72f174c2fe539599e6353c16d8d8aa727135c28a8679092d4e4630e83d7087d4e3e2b1856b0d794766263844b0a393a5626385229d27131c1e6844b0c2a148c8ec87b69b5b1364041812f02e1100e01d856708060f126d3ce950c7a3a4a5f8c5d90ade099c30048b59b5a18f46d3482984ca00fc06941f790520c2c45a41eb83d6378c6df81f717e107ae9c781eb0406300a9c7cc1703da385a45ac8b510524384422534189a214340939341090d4e3628a83c8a717003400d80d2a7130f742e0538782ce04c29c2c56d0ae21c029c1ca270b3227e29c0ca030b2e27e27b8c2011c9b07d41068be89c97392c6f882511941392e127825518e5373e7b880cc9b97002c0664c9b9936392c11d8dea993708f41278dce98db31b46f58251193531b612a824f18d9342e23b8654982304ac6854b0d97c6356c0f68d4895932b1c5868ac9164d2fe6608820703de2fe2608ce1103da304263fcd3d1aa607bc6be425b84b6372c63f824718d1372e1268dca84b732746f682451c99090e121824904b63742121cc85048631ba9bfc009003204ca9bec01d001e034a97dc56f03a5169625f85a48d57132497d86aaa6f7) (ReplayFast.packedGroup 6 0xc1434f832c813f533404f8f2b0a26172c510409f813e2892964cbe71a9e07b46b14a2583360df4a82409fa99a027a475c10f022e119407a409fa22e066c79588eb144a138c34f9423013e0a94527409f811e027c964542394020c9ca43936aa59311c43df85bd2592045a024c4e3025e012204fc69f013e0c1496dc3271b15027e23884e3011e4a34a5992db25fa027ca1180f4944b445ca668a24a9d31de43a390f29357400483a48eb9e5623aca7485130b9614ac23982a5135553a634f831929cf0ca46c5534b9f5612c484750a78cc63de2475c8eb136a0c64853495982fa049478a48eb91d64d2c4ac51618c721c4a88bc31109920df496a94e729d1256683a895a91d723ac4ac4a3f82522932475cf2b06321a7c4758a3f20ea549251fc31909921eec81e910b147e445c1528129148d28fe2648319027e1eec81e815d00c6442c09187af0a2a135424d86630d4e16548b091170f6e3cec1c082a5147e068aa92c2a5146526a69c283c891d711c46c5832f0b7a23aa4acc31112b2429c4d449598e9e0c4485389589e571d247958b46aa4718343158db0aa43063462f551b871a0682795cf2b0e92546ca908999167e137c33384c3266a2cb4a818b430b2e050c34786a50fb23cec3d583cb079a2cf4234852709ea0e1c2208a1101ae05f40d255219fba546aa8fc0e7284154768b38022a1b7050c1c390daaa371d2497b8b40a98315b42b58496a5ef1324a7087bb0f5e45da3b6c143070e1db483e51778cd244ea795cf2b0e922d1a3cdc79b0eb20672795d51b02fa04fc97b8f2b22ee432c05a80630f423ceca60819ca5ef1d2459f8fdd25ee1d245a054b3896a12c42de94b2aa371d2450852f7a5561d2497b8a1caa331fec3d786a4a5fb023408b50b58d1e4bf27e2d18f1f8a42d2a8bc611255154562f2825927d553ee1b394fa9cf7142c73d54378a0e50da961c4c32585544e2388408aa23199c89e550f811a05dca86c22d044a052495e474f8e9e41d2a85c07b2842044aa84c1db1ac5541e06b80df022a11ac51e5505872e366aa81c4df29a1540633394b8a9ff036c0788cc4a9fb02ec0ca54fb8bd21ba2a7cd143019928fe06f8a3e80930ef4806914326b60122a7bc29d140553d6976861f08ce13d427b843f096a1c62816c7b7205a3c4aa79c4c929c142d628590b4a9e30c441c2930095cb13342cb83cd24c52b7656e8b7b0b3a2b9256ec5990b2e2b72a77c3191e2953b62378606a9cb08747a84749a8621d24a7694e4a9cf0b34347814329cd53b61888b9b09921a3c1be814329920b34a73c2f30ede408c3ab94e6a9d7028c08b472ba9721cac1ce54e5a8621d2418894e506b6294c26494e9a9721f643f18f3b2046539e8168f02a9cb0e041ce877b0f5e47745cd84c9205d5386283851ea9a7141c97ec4c925f91d26a7094e528621d2426f86070a22534c23782b7126d534e2248b7f29a628da3a4cb930e9228daa72d43129c2137c5d094d129c70a8c49b54e1a8620c4485389baa8630e04a1850a38252428aa6fc13f23f950c61ae866906220e743bd87af23ba50c42758fa0a3bb12948ee54dd886612eaa6dc74b032953662388654a9af2f9ca6ac1ff1a9d534e1828f0b0ea60fb62cb84cd0f5e0fb4253906aa6971edc79d90a5060a4d2aa68c4730a591d26261866b0e91533e3348db2a99b0d6c92b54cb86c6495a3a4c17d02560d6c3a4534b8d1e0df40a1934aa993132418292d4a98f0524a4154c581264b6a7c2c2651f09530e2b683c0a983035c08747e58d1e1f92a5fc3d108ca20faa5ece771a5e0b3c6fa4bb38cd219ac5d954b588ce181a2f0c5e10839448e2cb9122a5a314cc3144f7989a63de2903c4db07a211842044f65875e3d921f1c3e30f211e3689494b48d5f11841e884db25a250aa1f6c7af0f1a1abc90383eca85f50bc3ed4e7b825239eaa5dc23b1be152e634783050d5152de2b185c0a8bf199c3755427871a463a9a5c1a3051a0bd2853c37d027e52dc853839ca53319f424d50a78d1e04fc85382e5059a4a649a550a78d1e04fc78290a728bd411e79d8ff1284d3be609f8f151df20b2c82354b78d1e13443bb877b214a1ebc81e82f31e0a0b4c0ac54b58e0a1c0c33a8f08a967024420754b18a76153434054af822e10dc08754ad807e516292ec53324b952ae29c854b0d0152a60f283d70b1a111aa53c58d045552962c881e0a8f714cca3d54a38a82152c34e9382a9434c2c2e04f5f844a3d7c1164e318a820ebc2a383b11c61527e2998488a1a3130c868549d8146526a853c2cb214d526e02780eaa107023c841549987be0e9aa4bcff10e254876023921ca92b191438c409d813a2f9aa49d3850781524629a853d0b85523e02181d4a91b49f41c582f2a917010ca315489a6163e02a43c1dd03be01742c854859fe243f2a41c3d51e5d52060de81c104ed50f62cb8ed8a2f30e44a1e852887fb0ff48bc50b5898642d2a3fc56f03a951f62b2925d0b8551ee29e85fca8f31b94772547788d21072a3ac5350a8a1a02213c0db084d51cea349342a8e304fc18a868d217950163659404a8df14d42a2867ea873089ca1c822ca8db36c431c8daa9d3b3a8c31c8e9ca80b50148c7546b8ad615b424f54698a6e15142fe5467a7862c32a32c2ff2601518e2b781d69fdb0e2c7f654618d1e0c2ca2fc1432179)) (q (ReplayFast.packedGroup 6 0x420c08795872b120c741de836f2a7a02ac7b294d3050217642fe83bb28f63e0420654d38f9207542b4840ca8fb28dc34794d2877b023c27183bd1b5a04bc24e947d2321534e33494d29e4f13242848f270829562e264919ea7bb05f49ee558986de0e9aac3c08f022e11bc087908309c60dd4872851500920e9c1ba80d722ce0c740ea828104ee02aca0890790046052402c958115ce56165718a672b0713240a19583233e2822ac1c4c927be27eaac0d489161955fe04784e308121034238810b0b86161ca0e4faf9f5e3de2abed47f04fa073a352c4c90b2e146c7d286a4984f38940fa81f303d23b0c6138df52af700e4abcc56903a94d96915808d0e5a08928d0c6fd2341431628a9365218a1bfa64ec00901dd31a664e8c68a50b503494243ef894a12a41f744298f263fc421451fd861e47f2853c123214d54ae34b86930aa23eb4a9555778c3e48a2abac43f08860f64075557389ca1b029f4c68727d21a02ab8c263039d37b66f181f51b6d3276129824f04a23272634cded04ae31a26f6cc6f04aa37b2809c6cd202555be1cc83051df555b634882f49f2f04947cb556b828e3cb29b1c7931e764d8aab4c5150d9a1bfaab3cd371d4a0b6c7045565823604c2ab1c147231555862df955f812650aaaaec3991e5510a62158429094e475a9ccc0e9273213d427c84412ab712dc0d655498ac6171a3eac7b71fe2429418c868d02820dfc17a828f0e25139e229920f0f6e552427344ab8346068425484ab09de13c421687d50e29388e1c481db1c45556636c8718aaaf1adc2b2925d0b8d030e2ad80c2aaab099ca31515f80ae016c25d816b22be135c1945243a48643f2aa9c31f074d2cce07b95071666116c5b0555186420bc2aa7c5150cf240caaa6c4730ec9552e34a9234aa8717647ba52b3827e4aca933c5b50b561b5a907c7931e76483a291c75524ce1e64250842a89cf148429184e72a9550ce2838520884f458c3db8426a837005400d80eaa68b4b2c194443b89fa10ea977c4bf25dd01e60848078a59f138ca0d51df86164d120a6c4d123bd030e01780c28297052c0a6527f82824b3a909c4e1242545d6262927e8fa313148ba41bb83761f428f2c65d0d0d40461c68f3b28664042213c0db08a6550c29184eb09ce12840d091e5084d552e252879aa8670364a19554989d614823cdc0db0f3610a2aa3c45d2535551622c8e94aa87114c29091630f6d4fde06f87bca5ab0be496a52b79f420e7427892b70ef14c3e79d8ff10e221c4c27893f6a05f15cc3434f1f870a1ddc3be902f1fe2408c9878f1eaa831b2c1ae953f85f23f62a9ec27d28fe09da808cff11e760e3478f901098d30964634553b8d2e1b12a9cc66f29f554de3db8520a0034a0c8008520aa6b15a439655338b561b12a98c56b0d0d46a637382d90dd930e60818c38980b0e346024dd98d2a444c35e85bb064930163658dd9180a1ffc252902329c130166028dd8a263132c18192d4980b1ffc06f91a8966b0f5c2204307860e1f72597cb2f180a2cd2597c457165d0576033815ca09f408c3ab8fe109d644c2789c4cb027e0e2c3489353209e13ac7895437899650da921d2430ffd0576183815caa5f0e346ec552d802e00741d780eb088154ae2d886bea2c71e4c79d80db034606842549162a08f04fc0d1502da09e04fc264868d208e40b2a94c5890d39038e23280e29f0b00fc7c25497a92e1edaa93c68b2905541ea83891708ba2cd2a83c45908ae247aa74c5071f3541ee188907aa9cf16f420352158f263cec27884ed242924f606f893ca60f048c983520f81b6483c254842a8f7b1c6438d860906f2499c0d084eb09de14743de8428a99b1b6c280536381b64852933c7551e761e643db9362a15b19ac87690ad0d4d33fe2258cfea4b3115c0be850921021472602c457180949563db8f3b24b1440e2849255032143269338486965f11445974f2ba1921a8404f8f2b21ee2d022cec59d220552de1ab9048a96701142045435838e379a792cf25082950a68129008a43312c490c50c9a2024322a11c68f0612436a95dc127090d447e09f8315223d442e006801f02611a8604f89991e56442c89590c902fa027c3508b4925762d0a350c4d1027e3cac28985cb02fa027c9a58fdd0a560de423491310ea21d4c3ac85a3207a2cb459f8b3d0a1a049c84383cd0d42121a92bc4c927bd442e04f89992192027c9558b40a193027c50850958936127c26a8f409f231a6c38d4f0d88ae2cb2602c44b169d2bde6a781e91ac5027e04f835b24ae027a577cfdb29d20e72506c11d008604e23a7c3171b150f1e7da94b71e1a1bfa1cdd421021d0cb602283c6813f5494182809e862f0e6c6cb409f862e0cb40468f2b013e133488b912b07020a5ca8381430d1e28340d183730bf21d4c84a8700895b3c5488584eb28690cb634f94e6862f43247c88317065a027c2668f2b0e9e1a3c602859715ee050c785851309be149c3ac8469095a0f345774c05813e0f7434f8c0521933cac7c8809f099a495c785835706be1d4c86c87af0bf24324a5c474f8e9e3e4296dc499230e126a7c8c09f07ba1a7c7c885c9270236aa7c8cf2b062e44ac88b8a009f0f494c3be4a258086073a18bc3170d3e4b6a036c59d00da3e1a1f1c319027e13343469429070a1f6439d91310d5a3e441f18752865b) (q (ReplayFast.packedGroup 6 0xef638b831d27f2150c0cb808f09c62ac41ea92cf02e2051415f85370a7e0ef42cc83c887ab023c0cb85430e2e0c749fc8ab1022e119408790832822138c08e8ef30a6e14fc2e18489081a0f549e98138956303247b087a9811e138c9678171028a50823a6c74d0f51291e523828088770784a4f843a94d3308c10681f31d72387c98581e0948f51ec7c04717811e3cb40a285430292291c9fc94212ad605bc0cb8716948f023c0b78f2d028a065c2718a692a1d06460cb808f03220f7c796816f028a291c0648138948f06440478197148d29a60e58138948f0f7c7968149028a55ac0b7871791d6002409c41918a86065c04793f9032204f40a38145029250843ab8717146a2a9408b8449021e035c35547178992023c0cb854327f206440a4814528421d5c08b8449021e035c8418147027a1c5c28e87b70f721eec85285a30f5e291c87684c914d227bc88289de94d3035c5349423140529a6264910520f2560a523c4c914d2562c523910513fd29a6534910515611d5e2828509145d1c5e2648117089214743dd87af0e2e1d5c5389105157d1d5e08b8449099214743dd87af0eae4414533475794da544455847178f761ebc264810f01ae562c38b8757148e544450147578f761ebc38b87bb0f5e1a3c88289ff25860bdcac4471794b2441450346ab82fa467429041918322001c06485998012023ca0888ea8877078c0f0858708190fde055953c8323064404784e3032e52fc0b881230272004c00c89c3180228cc51a8af5232e28ba0c8c08f032e138c0b88139138610ec29990af011e138c0b881970272004c0f080190a120fdc09182f7032213242cc8ae7220516665338b0d0f92102c22484710d5616648cb8ab08323023c27181710246064406b8115021e112405a958715490646284808f09c605c40918aa5032205f405a81170892495429043f7a15e023c2718171087614dc29a8533032e52fc2b485630aca159c09c80130032078420e871707ee1d5c08a4191a20612940c84af588a228b23abd41101e91c5e271817102361654204844909764d9c3ab92c90e2d1d5e1ba87008e2f12ec34582f70a32145c803871703060e8c1ab850905ee1d5c316871d15e910ee04784e302e2065c244843b07a64c2c20646ab8d1e1d5a21dd0af03aa023c2718171032e52fc09c8013003210ec1ba839f03061aac600c0f522111aae0478197215e078427181710912048c2e18b0d081611243558ae7816a23aa355c2f70d5510ee21d93f90a86023c2718171032e04e408d811d1e6510ee04784e302e2065c24481390032046c08e8c01002607840ea94bf27f214642a1826d15ce11c488490b50a2e194421d94cca16b19442ef8c0ba0f218ba573c26d016a023c2718171032e122409190af05ee4fe42a185c3161a102c2068449021612d40d68c0b0d57401c57385090d5605f496b5007a8fa2812605d12918161a143804f2982fa401a605c2f70a8a198420e86630a02140c85a85a515e930060ea808f09c6065ca5f93f90a86420c140953d0b861764206841d0aa217f425a86cf0cc21a6e37b85008a87065c04784e30a76150c006801f10ca0f241de813902e10ef604784e3096e4644a8985c2832f0ef40cb836f0a9a07040de853b038609e42fc868120910ef6047819710ca53b41de869a90cb06f40df831d04491a6e0de81bf0a8614ec43485c316190ef6a088197037a06fc2a1853b011e0ef418e85c3161a21921dec1bd037e150c29d81c309c63cb40b78225096e048c2e19191081e2c343638449109a21b441a94b71e4d065e0cb93f9063a56220cbc08f22ce138c1de80c9018e50847b292cf029242bc18e819706ea439428a957f0d8e3c642fc9487029242bc18e808f09c650240859489081d065e0479167077a50840a490af05ee4b3c09180b529da549c600869b181628c40479167077a02d4a1092cf0246052485782f72a4e300434d8c0b29da38b40cb8369011e53b48b383bd016a50849678123029242bc17b952718021a6c6058b9a9c5b143c5cd4197811e53b41de80b522ce50849678123029242bca2e869b05ee0c74a938c01181605f40cb87451e7642940a18387034a508c9da4c0b899251f40be8f288eaf13249b6469b9802549c0479167077a508427192cf0192031c7b28149215e0c7417b8123016a53b42248115081e102406b859507761a6c26491030d1e1ab43ec90a5284627ea0c8c17d2336064234dc69b15f6294c1c39423028605f4605469b8d3628040a1838702fa143c1b481a51f2a065a34dd4832616170c0a1838728461dbc82287570ff60694a13817d14aa0e4434d4c01aa4e023c8b383bd2842138c96780c9018e3d940a490af063a534ca76941d1802112408a840900b21b1c553866914ce279c1b481db06de387a600c08f029242bc17b92cf09c656342389109081e102402c85950d8e38b4ac78a7103b63002ac7c4c90a0e14743dd87af0cd21a9a716cabb14d619a40ed8e2ca8bb1194a2e558d95421aac2848507146d1aae5338aa715461a3c33485990d55549e0479167077a508406480c71eca549aac3c50903221d1c3dc8520aa4f0524857831d011e138ca0e8aa5290e052485782f7011e502406b8ae72a4e050c1c390db0ede1d5c0d2817d1469507607294872839300660081ff1b790ef6047916709c6) (ReplayFast.packedGroup 6 0xac1f483b708fe04e400c8f8880eb315469d8cbd17b6337c0138f411ad5009e01381e70472315469d85e526e2473401f93131ae615643a187890f161f3439985a11ace054c03a83e91ade15a493c45a183ce084410f8d511ade15ec1f4863d0b411d0e11c8c551a7617949b891cd007e4c4c3a18d72997b315469d85e5047200e49b891cd2b92084c6a8828d197a04248fc55c98472316e01c81ce80eb01d4000804b01ee47e465e4c55848e35d2628c2390ae649e49b9424984923154628824b18b5571e2408d9eab8b12d435e55c38d7a1a4c15f55c18a8a1a1aadfc8d90176256aadec6f928ea1812addc935017628d2130c6a31acd09261308d710492364a130c261049a35a2adcc66911e53136adc8c5104763132adcc251047e34eaadbd5b12b6b317c11f8d74ab67151430255b184720342a77c23926e203448e65451842605ba8e6cc5b04823142868c08d2b453fee1c094ee8e570dec3958ba9054624e47fd8b9d22560a945d14ffb9ff228e21f7c3ef14d11cae51c86df07321cac4de831921a62e547ee8b9d17522d2451c836306323fec80e472b8cd20c443954ffb86f62d221ddc3d121f251448e683bb20711cae36f874915520d8c14e8aeb0e562e747c9907506f23fea395c68f0dbe1d2455483631f260de48688b81099a1caa868c4df0dbe1d2455481470a1e024c0b8812321a23f745ca55af8282477aad6c561076e188e31181c8ab570dd498255a986fa0c0c41655a78e5212eaad1c4e52b4556961e6844f08551e563ca87970b4641148778486a32b18548ca500fa01e4a2aad1c32302ed43d634a90f4a3af1a448eb55a18d1a475a97fc4c324eb199c34692fea1ff49d487f51d7a3b218543db87931fe2475c212559f824e1212acec51520a619e49c986ff008a418a9a5c3952695525ea4b9050869b1a548f3434b86960d3295dc50d2575025e01a80972b37004406655998b7e55aaacbc3730e05565630a8714ab27145428055919e7649b2ac7c6151b61563606e8428a9b7536c7cd558781b2546aac2c38d24d94d4605d9350a4c30e0493045dd8bba1072ac1c5670d79560629985810d0e1af2abfc145200555ae270840e886f10dc31555278ae6523aa89c3891411544634687128bfb158c2fe4f2d81263cb2a7dd31d04ee2c224b6c68d13c225b4a7d8a792a1f1434093866b062a4342a7dc96d13c23f749588a7aa9db198ca5b51619fe24582a5bc5152065527e3dd948da07a4a82a44c3051fb11e96260850b0f4a53ea560c66f172122dea0388b6956b02b40774ab3956a2b043378ab2956b19a43358ab480e31e2c3998070a90b052402a54258cde2c0a49fc93f16b719ac49748cba84a2dbc3378b5a916f22dc33788caa8fb0fe404c54798d960d8c7ed546b828240c681892a09e2b131409f817d02563e5c78a82d91f715176a3c8ee6a8b7521c710541d9d821a8c75d52a9879a113c06d92a8a7ff55442b293fea8130d6c7d1c2f91f454fe623885b928b62c329e9c07b011e0594935510f8a1a443a9dac455241d3d362728695028e42c427b84f90976489c7a681aca4e7139419192729f330d6c2848f98a20b191c88251938a26464a838c4cb20e14e66184876ca6db08cc011502d871a40b2994c6870d854c3e17d90daa5af1a4c77952cd879a4ca292ad4871c4942fe17c90bea4a752143db524f872a45a28d8c4c9236148362519252a327464ca0751f586c6422e182908aa3ab0d8c3659076a33b0c3c092835b23371a441bf8aee80bf017c0f051978d2a47aa8c9c6cd0d2a525480586fea2131a54aac51059f661b549134f7786463dda807c4290f6d3c7e3bb8f1f201e3fc425191d4a1cb183c98745838e061afc3608583225142d67398df105860c84745508d8282464a83bc3031fb1406675f8df1048e393a806c513200f17e47e0c6d306e61c127c0d02320e93d8680692da9ce3158c35f4e1f8d2a1c7a6eed46b093e126c26a92029baf357c6728d9505be360a6afcd5f19c60b646784d5f85ae0b946c44d2987ce0ed268bc4df0a59344611c86009a070b3c1698d4c846302842e7823099f7078c0f0805d097532ee0be876c9847462c1cb4c018c6e36c25dccbb91abe330a5dcc291051e32ea5d9c0110012026257ac26727712bb65d98aed15ea0b8c1648d1697672ecc5dc8def05a6375a5dcc2cb05ca37725d9ccf919f60b346814af595da34441688d2895db0b9c17082cf1ce1096e66280fb18bd090e12d824304c2092c6314ae786064062558c0df0286068a534c4cf211923ae2718f6500460204204409d81ee01a404e4393872641da3d4c04f25991c5e0948fc123e9170e23493988b33052407281ac82e705cc927816e8a871a44a46448989120b6c1678e6e8913348c1618d1888cb33cc1678d80881b10ec906847c87a70f4c20640cf803a003c067443b89c2137423e43f78aca1ac43404197802600640774191811e065c38b831d28220dbc0c8810f077a0f5447543bd80120fda0c8c36f07460e4499a83bd28221c5c18e93f90322150c0cb808f09c6032406387a9297e04e41ea8163087603d408d91090c56119424483530da61a0c2cc947f03aa15a45cc8bb3146229a4587836917711666ac08278891308d41a48829083a140428b8b0d26164de2232caf915da29ac06f958487ab001c0098139259d))))) (q (q (q (ReplayFast.packedGroup 6 0x574e6ff8cc2ab9f1844661528ba5162292ae6c45308a2204289ac3ad001e0ebc00b84db226a11b4ae750af828e42ba6e6d5cd1f55336606d8cd89037373440d55d19c9e090475f55cf812a1022ae6c4b126b245baa73d3e1262a4ff289ac3ad075e136c23694e69b9b01a4033886298d7018c17b91348487185445041c5838a090a633cc671b9a08fc635522fa45e49b2a84c5072a11572e3378fd690cf22bc454850f1fae3f6433182f706024814433559d931a219aa84c5090a0a5422abdc46d2581548e23892c0a5bf4b7c6d55509875a003c010801d002e01dc9c98848a9df0eb4007802102624f82a21c513286b1b4c9495401898a0d7473d53d1824e2b9a9c1c37b20394d2e8f5932aa527061c94953498d1e4b0a963c51128014af6286838d1e294a5626e9382a51f0884abd5247897e04a40a082fd258d3ffe26591329927130433787e699030e347ff4c7d810e045a633c25104763202123cc6718fa091c64944ff89f213fa8f6c61116a946d628a8496a3670dc41b78602a16702ec49c50998bee510a807c4dd0d793ac67588d31031a32a27cbc36920a204949234d678ae6479264ec21d28b12f1e07d8bc6984f516435e4b2b8272001c64e4b29809e2ecc0774b2798ce08ec63e4b1f861649d22bfc57f075a4e4a58bc5bb0c992b263068db08aff135c7cb41b9837215fc3934a7585f650d243bcac7071e21dc6b3950890ef415c0df8ac723d60e3c43b8389184d29a60ed8e3a9323089495e822c931b051c868498b86e23e9a4b6cdb12786358a4aac4510c1a403a48ac5bb0ca9244e94787fe91c72c6c18d88d722564ffc58482a5162d235e18d8b1b11c64ffc87b8b091f6e244c9a582a3122a263446b491396124d2c48990f712da1fd44c9814114d21cec7f8851312aa2cac4c5837f0e264bb49e8498d86fe4a52471cb1b0636238c9ff8b0891c70a8c471498b856e2c9a4b6c303060a264a4aac6910d1e2caa1e3c6d32b390c6e58d83c714ee0c6c7db8b1886371fd479590f71fba050c4c5868f06160c6c6c583df158d0f1e58d90f7163647b47d584b10a2614ac7ee87f507ba3edc4c683c7165225b458d8fdd1f6e1fd48e8873b12aa264448988d722f624ba4c8d26f0eb220043fa8b1b1f5612f48e8873b14ea43f44c84a7580d246d24aac955141e46cc47143c7878e45bc6d590b314ea2b2466283df01b2362c489830b11ad26368f68fab097a3edc3fa851325da26348bc8b1c931b25b48e890990d22050c3ec879120660f343318b1f1e0a26328f6cfb716123f749a44b29965624544ca91ed16514d269a2956f1b150f1e36683c69e6f04d469147e1879a11343069349238d0fbe034859708b641ac3f087e31e6e1d041f75295824a1a34188929492db25b453f52b59aea0a1c6624433886618aa21bc4371b614a561ad8aeea4fb48741144b1186f642fa585c14301b2467a488c14324fa55b23fac7f516164a545059335256a244458e90291a2e29dc23094ff16214ad699a8911256a5044a7752b5a1ee4ad294acb0b16124cd41518910a1970c8426f929522251fd658590cb0fea2c2499a82b71221477e18c90d2a197452c58b47f59616452c58b8a0b22961fd4814898b163a432c58c876508c2548c58850cba0522c7426d8fab1636432c30791c8a197136c7d58b1b0ff21fec2d190cb162614448ef90548feb282c4c587f529de572a3fad5cd02fa3f743fa8b12ab9b136c7d58b1aab974cd448854ef81ee03449108c5ea8d704d4679540388ce14b28efc13d23bd4ffe8308faaa5a30e0441651fb81b6113c1e6813f23f629a2904c4691a2d3c0e2e992d1241129f69ad931294eb29f453f859714e93bb67768f02a39f12d434991cea70b0c0c87052958eca500c85884f7244e191c7da869527fe3f7487b84692b8218a2377c17d0ddd103e2dc840e833f05f420a8f95033d103e27282f1096a1afc203840f0cf219dc94a417982f20d529b8c6970b4e1b1293bc65524ee194a183c141060d35569dd8d54a12335dc8488d82a657005c010814f27054a1e26b86c4a3f3080470b51cd833a1edc252851c9c3f1a5470f92870e3546de1c38f62a1af132c950415d828205727cbd3930cf214549c291b69ec7143c1b48f969e63436c99592829ae7077c9e1858f0e3d359e0ef93bf03ba150400381b09acb1a4465d4d5182fa4502694c53f0b8d32f69b4937b0e0131560be92a898a305f409f90d68f9b14543668f308f1711b430347338ce640222d0d2ed0c3e156e27b922684c30f34a3541539fba0f7a07fd57501e101c62b392028097012c015855b07ce34a407f807080eb136424b4031a4720bc2013c2410062359c3c58d6b0ab6315469d85e5047231440a9821d043e2f6c9b88d6f004e473403a85a082a735cc0e781d10016010c29b826119bd00c662a8d3b0bca08e40188c511ae6073c02182df19bd01d63e58cdf007e1cca018cc551a761e2c6b5855b00ea0f740f385e504724dc48e6803f262635cc93c85691ade18f4351852f0f961e140188cdf02a62f6c04894ee806300c47b1478b98aa34ec3a1c23922e11cce3c2815284c30b4c15f8d6480eb315469d85e504724dc48e6803f039e08e462a8d3b0bca4dc48e6803f262635cc2ac8cbd17b6079c03a872d0ad215d46b78d6b07d218f40a987890f9a1684130852e82a7) (ReplayFast.packedGroup 6 0x231ea7785132066198c56488311176231618590b883ef144c44790f720663f7433181f690a7151c2a086250856066c12188a1003a005c429955d01da204406d95d290a710ac1cc85470a8218940cd82431142007400b8f2b01da1cac30688c4902712c48b747e181be562a3cbc4510a12037c1c093dc885710ac4538b1f0fc212cca688853030e1e5c00e8017110603bc5d847979142090c42987970fc212cc09e88c7163e061c43583990a5a11cc4094b1f918e233e45085470a8218946ff8db0918f214c3f08871897247aa409c813105e20c43478817060a0dfca3c4813875a0c6440988c710e24f849fe868f260d231e8ea82a31009204e40982b7118e44d4975889c8fc3214c8368853030e21ac3cb82430d3e528c25e84d30fc24154783881f112a222444b8379163d1f86121869f10a6528c26984db097a061c435879711423c1c1bc87e106f20e640c3886b10e20c140078021003a005c93a882523aa01da3f0c82f0d1e227446781410c2a0f343c887fb2a211e5e42982430d3e051c3cb87e109be528a3f0c42b114d1e5e87188528e131e5c3fd87e08857214c21594110e112ac617b912c90831a3c0a087aa8e4331a456347098e120e3c92680d704861a7c390905723d622849f788b325161edc214c61508511c8682a84b318aa1c82384c2430d3e1c24420838f030e22a62a58021280e1b4c1b8933c91331204625470984861a7c384884198aa1354390c3ad001e008409894ab09391c2612188230e421c241214721a2362102215c85304861a7c450842b113222a444b8ab1103e315441b90510f6e3fc430a8720915310ac45488b29563051c26c94a29153226462a842b04861a7c45484d51562051ca514ab195621edca79907510912ac67f88fe9109220bc3ea90749153226462a8243156222a444e4c558a2a50d2558c8a12756090a454c38323612266121883d257e2292438c8971176233c42591df10611c8634691c90e260e0c44a442b90e21b6494985030486132428f87bb0f5e10ac8bb8848885710ac390887121c620ba390c243085622a436c92930a06132428f87c30efe47d2215c8990db24a4c28182430992147c3e1877f0f7640f43d787b70f2621c41d68ab108563c147f5908c88570e540c384b10966135439081b50c12035c2154ab1917247d444448998db24a4c28182430992147c3dd903d22f62264454d0e3103d226636c92930a06090c264851f0f761ebc43890e32a0220ba438c6d92526140c12184c90a3e1eec81e8515107a22948bd90e3104510ae45093ef08560f3444c486786e21c02431c31d24491c7e87b94ee8487090c38f885290370d8c7eb471f91561c7c450886310e2206c44b8695069a5564433929506f21824abd813d2a9a20dc43d8c551015206e4558fbd10e222ca403c81b100d21c600e8871002e090c076870b1142185445088a9118b037c66148a98a8e150431748718e3e22ac38588a10a8e1504aa686252b1d21ae1d8851323c5219e45585470a821a543149558834305f40d044258a161092431c83d1142037c1be8143073205f478587591002219c7f4829d116622ac38f84dd1142151c2a086952ab24d2c3048629246a5534abd88072552218a433c8ab0e3e137412185470a82219c43586952ab24d2c31492352a9a21c414f881290d7007400b80f51142151c2a0862f072e333c46748678e3e3edc45548278d9620561c58691276249ba212c35d2b95090e12188a7104e10944558ab1102a0adc7db88af0d963edc41e836310cd20567db88132bbe200c8cb881523aa2012413c4251106007400b80ef241d1c7e12188a689cf003c00e80cc884b090c45588a10a8e150400b842509ce222ca08838f1f7a209c462862f03ca18541c48e2310d60c7c17e8e8c89cf139c45990291105139eaa688a10a8e15043858625110622a41c7860d0e3d109612188ab084a229caa68fb7115222bc41e91d510460accace44259166465c45542439156090c21284e69b3310a4a9b44259b32109274ac0d72ac53666450845127de548c4544425884a2ac68cb88b2884b22842a385410e163664454952311321094441862f0c2a2ac2212ce950f6e1e4c7f88615084936666cc9242a6b3035c2144d998a06141ca1a88ae95630e3c38fc3891b31139e45584e710a6228445484510c22578c9ac88b301be1a5438f83790a462ac2273c24311562284a9193ef27ee214caf084c72bc6139aaf0d5232212578c44f53f790a6548c44c84c727de22842a3854109ce1c2c31744e791661a5436c93f6848722ac450880d0486578430488a109ce214aaf0d5e52bc2442442f44278702109aaf2c4532bc6214aac6c64501f632aa121c8ab232e22cc45595e5075a4e4c3ab880d1142114c29087b704865632af2c8ab2bca22baaefc147003a005caef55e5abca220c450880d0a0e114c8cb85210f6e3fc47f488b2abcb5044450880d1046141c229916d0f7640f486b883cabc7037c30a838d0a4612aaaf0c453070e109aaefc0ef231546ee1bf91ba9f6318347d846e38dc643ca936c37924d9577606f951a884b10942768fe6ab9f18a4ae75291827e05f4948538386c60c0c9c1520f830e2ec2667c6150712333a8e6c50902fa114c06d8523241e4732aedc2bf06a957663338db2abaf1354aeac515075a003c01081310931)) (q (ReplayFast.packedGroup 6 0xd52002c18f03260554012818102fe019c0328004a3f30b0c1638e08a3eb08dc940818b0a0147a60be90ba9b9334e46a182ed1a79097e123824d04be37228f1c0a51f11477ea0681b4a393145494c515b89c21a548ad51c38bb640e28c4c50f231145ee233876481df02ac0774bcf979e30ac07e8cc0979f04040838bce9de3155c1038ef0a2f314cc9e351598ce219828a2c1c106864f2a8a0c4d709753d5e25d80571ead44d638086b10d6a12ea204c4e1081144be9928134a25b0a246ba4e779bea0b0c73b511787d2305a864c745094a5642846c00723d137a66f382c51bbd2ff66f48bfca0b704ac092899ca0af00248e1502b8b32456224bc4d7092d403e1d7809f117633bc30f8446892f125c33d86bc9ff755f4a7d4e7b898a39ea50ac12914293fae18a81290cd6348224bc5670aca125a7edc4c724b13f5e79d87b720e53e5e00580989eeb142482c4f1f8d2a1374a0a85650d8937a66f48e1c9e2b42ac0b84ef98b160f6a770d10b21853a9e753801303c93a9e098800703c93a3602c93089c8b143c36484f70e8e3f440c9912f0dd538c602195789c371f2424c4de9840e36e260dce1b03d207d40f98de91d4e306c01c8dc09c5b0e747ed920d0ef938ae09a92689c470b6416b87d69bff079c9dd4df983ce077a6f6c2112785378e1138dcd845a014c8c040bf8e6a02fa6e0c21f2af136fe01d93d6990b043413d4b218cde19a4590479f876a1e7c22f4c6faa2a4fac11f8e4698c7318c1288259047e3742631cc6318de08ec6424c638482094c6314dbd8e562d226dbd54516ed189e29985350c4d2dee22c845d16f533be00b801d01d52de6493845d16f1336627a843e999f10e4280472b8e562e9a661c0ab01d532761ee90629923144c9cb434986924fd2593cb2704a208fc6e4493d81b224f21e0c3c124b6560a624c62124510ede1f483b698830e1478f4c2d8a1a3c521dec0a307791aae28486aa83ef133c0fb4c17806656b2601c4c52b3d06ee12681ba877315841dc4bb18d2a403a58fc10929392b2626292ba87ef19641fb4ac18a1238b2467c51325d922be1d888ae918f38c404f48c59b82027a460c039193922f613992fa8bc302c42f048bba056027a45cc2a305322c2245acf4f0a7a3dd2459c2fd1df1173e26190c88b3b13342ce44ad899612b22a1c1430a8506ee2e781ba915f54b404f48a981224c8a452c513260922860218130877300cc1dc489d8a6614fc34b85ad11374a1c34348898a1248ba435c17d26a1214e1af94fc905f051c6d681b29047050c0cf47b3806a029c08680ca8f0f087ca2c45ed8aaa1ecc31e87870bd920866f181fb1b6d207e40f81e903ea37e240fce2b040236f2408c811103e082c1048c02903f20445fd820d1c2d20460f881f303ea305a407c80f03d207c46f6480f901e07f48fc480f9b6e082c6df480d8bb20352401c5352b811f869bb8d048f2f19a45604749988631241638c408abb15749cf4637916a18dc31c8da48c6b127428b462589c6022c0b8442b9b62368c31a8dae884f0e3c074924c8487023490f4133897e4512076c1390046052479c409f8856050c4508243085620f43f082430856027c41e813302fa03b42138625112a20bc18c874925a222e23a4c82f09a20eb49f081231ff51896121842b013e20f409980ed084e0eb4312881f0e924f849fe81230cc651823a4c81f1112199c4624625848610aca65883c884f1d2444540ed848610ac04f883d026603b444594cb118103b645082430856027c41e813303361a7c2a5801d0a72005c963867f1e5603b421388951112202c3338cd8884f532c4574133848620f409990750f6e3cec89f842a87c736041768d62826704cc04f82430d3e2304a5594ce863714247cb4133813e090c34f854b0a7204cc7ee867e8267027c45788a1048610ac099831b002e066c00e869f229630b4076866719b22032099c3ad27fa10ac41e817d013e090c007854b004204cc1f188b920b622ec36c839122f23eec27c88a902720afc91c8cf1216e35fc1aa831d2ae2340a1f1c83d1142090c215809f09860f8c1e6868f02861eac3d090ec87c7130c0be9141113904ce1d693fd280e0c6c00783ad27fa00840998823024e33c218dc3ad27fa22920fbc44f1dc1027e04f81f70856090c453888320f24b9c459409f813e144c837842b0336027c0fb82431142007400b80ed107a40349be819b0dbe0c6c21383e301b630f21f1c513101643dc81994ef1006198c9a0892e83ef027c36f842b033607dc1f1900d06360aac4064427817620321f1c2430856027c0fb883d0a2621ac0bd912508e642c430384270e560e141f18821063218921f1c3e31045189644d882d1041109e0fb809f08e6149425885132162090c215883d224a1b4c43586df0336003c00e8017211e0c1407a8335068e4c1418d937d06be044498e809b043a324411f8e4483ef229c21591170485027e2158243114207dc46790790c4a22f4447809f102257342134625919e41e40fb842b048622847958625111620dc40584c901b64842312c8cf20f207dc215819b0486151c7958017003a03b445085410c4a036cae74625885622844078797100907de12188a10a8e15046e6862510a607dc4638ac91095231e2158243114243dc007802129de04cc4638897103e2224306812719dd) (q (ReplayFast.packedGroup 6 0x1ecc578d455047a52ea3d9c4230f66190c2f78af117972b1c57b821b29ad2bc652092ad07be16a49d5938b0aa129061d783b1087e027a3d9c7010d6e0cac9b283de884702c43248423021a0e9c38a87b3267a1f4680c931f047a095c6e847b388460e9c324846b013e4ab41ef85a90a2a1c149c591288e2b087c9e444238c921c04235809f08e202c412483a70d6e108c10f832a88471c041d392ad08460f7c3e88ac70b0e2bda211c7010d6e4ab428a870506563b845e540b195e20bdc8958a410162108c1b8898b26a21c0428a83df268a1c545578cbd0d6e1ae49e394870f660e82578c371074d2abe92c8af0868f0ebc1d8809f08d626fa058c371155e145405887010e2a11c41a3864d255a20943e883a6904b14fc2d38684868f177c1a3471588461c521a3d079131602c43808aaf0a2a0d1c0e08824955f1b4c058870494830dc405849c9814e4d024e2c31f0d7d26fe34d843e92bb279c9738a3890cf12bcae2469ba3824a04220434786e20d1c21180b10d361c5632891c11f1e044a34dc701074e11c434d80a7046e14d429e86d10bbe1c1432685150fa11a6e38083a7141631a465e821f118219348e0810e81630e9c21185ef25d208dc05580b1022611c44df83df0a2a4dd4057c6f1015d0e866bc9332868f0dc438a86d310ce11ac32485e1138a25741d086bf068e1a6a4aec7150bde219c238846b0bc2257421183df137d271638a85ef10ce11ac2f0895d12e526fe11b92e900220024055809b021d25ce9a283a692bb1b4c2118515015e08da444c6d323e9219e21187150bde219c11b80ab0225219e97487158846070438a837126a21c0427a88890ca219549d885df23824ab49bb92eb0aa2197411b800910cd22261b8844928922222433d31321851c569b28714815f02bc280471590ce142426587150bbe1944224949f0a391f461ef86b70b8d1c5638a83711f4e2a7a38ac663024e1694224865108464704284812702821f44031929f0221108e0e085f906ea1c043318fa7201a41e47e0823509ea140c28a8aaf104a108c38a93dd153d1c5626583750bf21c043318715172a49bca4687528e2b04fc85c8ac905ee1e841d08f3b24d9108e2fc83750e02209451c83750bf20504380866308464a9c4f544238e02198c87f81410846194432a93b10c5e410438a83af0042211c0a791348e2b198c6e591752059108e1c5866321fe1a44265844908d6147404f87b71e763fc4883904709e21eac38a8609084619346e58a40904b20944b4881712a24b9c4b28dcb0caa112423595e312b920969e589c912e6209497389c51b961954224846b2bc626fa9e5c663097e4f2c4be838702863ee29e5c971097e198c0a1838b1f712abe33193cb136a198c9eb8aaf13da4f7617e90e0a7af198c518813f2b0a1d442d18ac917194f2e55e8bb513a229540be838728262b229e3d4670c992bc65788a6b140220b44c1495989a225629d8c6510b0219529d5c5150d9e19d4381539f9b6a08f46dc4e0b849e08ec7055377875e4c1c04f5375a0ae00640048515264a4a2c26a9062a6cb14549a8c37127e53b860e18ee0a05b2924816895ea6970e344e847f788d61fda5e5c5a922512f265e481f503e62f2a5e4cbc9041a31da97dc23f047a32826f4d2d325f6518a680c0191bd133de67b823b1a014d0601a80d2a5d704d488592eaa67b535c5635333958e358c57b81f520ba36aa991cf51039e4bee01c810e848309046ea46f58df21bd497d530788d61102982c00d003e04e287dc47121f54bee3308780a5d744a486252d189ca4dc47d6952b2ae53b5e0b48ed6a58f004c0038138a57735c40538d788e9b04ac286874d21d94aa626c91b4a533073c51291029ae3009c94c8d70a54b1934238941e9ae3009c6b852998476352a94ac13526654a4e01c93b926261afa8dac51522e229f48da528b8a2a127a637d46318dd090611d82411c093dee2e986431ef537a600580d29a0333dc1208d00891312246f48d04a4f30b0c73f5091812616fc116504d84a634d27add30b0b8d394600c800b019539060048e409be7029c7c44dcb8b4e3eb26c4d5671b120b7416f8d049b13348c1738de69497292c6f9823b1ca1292e1208a4a9aff15cc93c4d0d9c9208ec120823f1bce3a849698c9699ef34341298cf69873041c07e8c389af34dd41298251196135de82b9565265933861c883a299b720b4538481390263eaa444c13f09962222484c18706a11e8e484892f0f46243a171cce105c6336c99b8dd69a7b3dbc00c8dca85c7338477992f30a6e523c1714ce38c1e209a670cce31aee35e467082d505b234f4a938d7e9aef0b0c16382c1058a36546a0952719c9338e6c18d7721220b2c1668ce32a4e3622670cd771af20b5c6704cdb9bae516466d4d4d8a7e3d6a66dccdb1b06350416d8ce499b7336c69fcd3f05c2338a66dc2d505ae336a171d04d1a9a0b8c16c8d3e9a9b362416a8d4ca50f29ac1c68afc9b0b351c6bdcd85058635ea93ac53703a949a63ac880121f9496e1648d80a4b30e1c535519fa2d613e48585103810605ba07cc13f20a2467c88187bb01f24a922acc2e5227514c62ac8530a45f0e248d84f918db23e42595c08d26ca08942b4822a832f065c5955225811a137c18e8863245605240a28991008648467ee8138a41b0c8c0b740658db2) (ReplayFast.packedGroup 6 0x12f434687910e110fbe1f78fb717210fbe42083ef171e44ac49793ff05462cfa420d0f7061626ca1f7c7cf172a1a3428983ef108224ba1f7c7cf172a1a3487b89b307de2ddc26d8faa9083170c2e58b8316ee4d1c38447cfa0f21b342898b3f0e222a7c3dac187072a47ac9428f1a8ef314643da877917211ed65c690750f861dfc1ad908a8ef32e342848711153e0d6c3da892f056e2e3c8cb8b9506fe1a44aa0953f172642fc27887770ef21df47f8874720461c4c4298db70a42182458985b9089217e432547b58f6a2e4c5178b8d0e222a7c3e78b9506f63fe49278b908f9f28bc1ad82f9171a1c4454f837f0d22407457789b30246558c89380e916ee3a4c5c147b58f6a55045ca47b58e222a7c8718a2f13664e0c5c6430d861a2e543da954117251ed6348837f0e222a7c2e18b831f6e44ac5c88b8f0f9e3e7c8fb430d861a2e4c7d58fb7097a136c5c887b516ed0c363888a9f061a438c8cb89b309a22e42186d3350e222a7c1868b9516ee1ed48cb8b908f6b1c4454f85c317060f34347830521161ddc3bd87af20d62e3ca81884113651c46a048a2e8b0b2e54151892f061b0c34304860f0c2a2e3c2c28b82861b1b2c5178363061a2e3483b89b3228e1c443fc8fd10f6a0a945c7954d0f2d0c3651786cb061a26cc82887b71fe20e0c388430d945e0d8c36591470e2246c44008b910efe26341ce830d15c1379657485e915ba2e7a5fdc1ef17f50d262f08348975f0f343658bae8dcf1b2c348814307163f943fc87fb1fa2411437386ed2352433a667c3cd175f0e3406f9194956b183c3088bae942b0d0419f897f8bc21402458c4df028e05c2311c05b0a02333c55a43b98c460ee2456d0510f6e429418181410d2255b4147949691470d6c1ae8a3690c30afc5764825807e55e23d9c1c3037a2bb22f7c2fb093113f682d8a1512ad052e074846b0de2052a123cfad0e01052e12380e9179611ac0a585ef096e4c1c27d84fd2799097e0749562848f03a42358bcb04be091c0a586f1822a00d408946d18eae147a24cc2f905fa25fa213c1fd101d097e074846b0c3e0e54971424781d211ac2138112848b097c7238247048a3792213c42701d217bc25984b7028e4c1c27a86d1037a06fc24c928d064a1bc4407887310c2550443746f1837a070c2dc94b118f51266458853b2406442c24c800d002a22b443f842511451b461b9938a8bdf03a48c5458581d211ac221906909fa556a0a5c0e90046052c74d9040834f34042f540b18da61ecc819407d834e01f41b886d10bde19242c28117074e0c7419080b10bea171c2fc93690de241220d3c07d0da217bc3248585022e0dc41d38321063a02c42fa85c70a7e17e40d346f18bea17e437b86f11d4a20922c2c5ef00fa0dc41d38321063a02c436885f50b8e16148a7816502da12ea2f7c07d06e20e9c18e86d10bf237bc2f78423266537be2f786d10bf201f41b883a7063a4da47254c7198e2093c1288c9e98e337bc12a8c708bdf1b442fc807d06e20e9c18e936925d217ba7a3c4d902ce3d82752c4d91ad3450c7b945ef95e217ba605c6590d391b461b8870100fa0e9c19086d10a2a1f4c6b4865508d63a94605864c8da301f41b883a7064235a432a846b1d4a193438294530da218ba770c16d27a53a9638085330a7e4d943424d6986e21c0403e83a706420c7405892ad0b8e4d944124c7b98f639bc6ef82dd1d0534a629b8d289a7707f45634cbd863a48aa058c07d08e202c4190840e816301f40c890fa80fb01f405883750bf209f4064870126223f0428a949928b101f61b8807c991336cc1738cf298f747e46f382d11d4931966328c7a985f17d49c99039008a45748314423a77e4eec08743459b5e317c6ba81bb1b3d01f603e8345007e518c9898700868b0d140588c2f1a750d16211807d068a17bc617823d1a8130be21180b100fa0d142f7823b049e35a23fbc1e10cfb001c00880d280e701342bd80728bdf2b1c33e820103fe07a461785ef1c6919f6700820d03ea2fd46e285ef821a014c8c08652868b0e9c1ef93ab00fa409c86181a79a020afa03ec4230162322498e8345197a4eac89a8ef31e8e3b8482b90490cfa123caea81a70de24c34823864d0232163403e8228834f3224058931d068a108c65e93ab1de63d1c824848f2baa19f482b8ee10a2a1c142f787f70f0210746bb8501000e002c04282290b22053c0d383a2a08f1bc4986864d0b16162425d4f4788463224058931d074e32f489a832a9ba337441d0ce01041a2fd21a2cc8901624c7421183a1197a3b849d585150bde17d41d190c3057e0d1400c80210da61fdc9964cbd874e0f7c56389739a9e08046d543a19912108c32689732aa64f0c1d04973a6ca25ca644c0b119123d1c65e84ff1c9d32f6644857303ae00e40078cbd037a108c2f783a7022e0f7c1088645275646d42a884af0962164a644d1710e02522c6444e4f8da60d4a644ccbd251652625e5c3b126ed1ece27c83528e2b4bec72782551911108e21187b327720e9c38a81168f6702c43d9931d208e2f2a89acee10afd43fe9e08e52a08f0e9c3d984230446045a729ce531c4a0a147074e5385060a2c72941fda08e374410d81fd03d23862823cde7041207c45fa821b1b891ece3d983a6a05b2b1c80ccdd11bce08245fa4dd183fe07f460c47b38162)))) (q (q (ReplayFast.packedGroup 6 0x4a3c1ad8ebf1d6a3094758804b199930560a88281019a00d41ad8c151ce60bac7104c15982a3a247428e870096331a0b9cae71d3605cc23f93050a9a14ec1cc954b09ca143461e8ea58d0e07040de800d00363a942fc86f901a64c7486c4ea583823a941b98f3c9d4b07040de8ea4987b07040de83990db2489c34a86bd0c8630f438083731d4b4e2c63190d8987b0e6436c92270d2a1af4321915b0a9a07040de853b0c363a940be87b310a209ec1ab80b51dd91ece1bb87b282e730f45738e9b09ca1a54aa5817319fe1af4331834d06f20d6c3f3472186ee1c8261ecae71d36552c34a91eb0db2489c30f809f09ca05cc67f86bd20160a7461e4f0b8a2e0d2267fc6d9244e0d349e1861f013e16c435b864321ea0cc41a1870110a207443e88b1b158e0d8c6f881e91c41214613c882504f905ce36c92270c36185c30f834d06f2552c34a847f2ae60bc4331864310a205cc0de81c11e160d5c3f3417388fe05ca428c6d9244e1a5417886471fea187c30d8617069a552c8f5885102e70d6c0b94851838606f442b930510a233fc42a417385e2190c2d88ff52ae6027c272839925a234ec7a68d97066a145ca66841d001239040b94f61802605149354f4d813e145c1a48f3d066a533420e8009018e075413d4f3d84f252b413e4d3b86ee07447858d3b1f1e31a2785c2790fa234ea783c0cd0132318c13d902c9d4b1a5488491eb0c12187c30b8647290e32042a8885710b6215481088508823104493e455b8c92190c2ad91a68f7b037c22587bc9d3711fc749c135226d32061d8900e95cf2b9c64082a5203e11fc6f78aa28fcf05f488790c90fcd391e29f85449bdf139434a81471e9a345c858933508c213e425d81ad07f236de0cb88b099cf1b5c9134c81854a320457390e3097e143428f87b71e763c2c5514c81854a2b9c871901f156d30f65358a71172704ac8c145458a8a18a2573d19717251b8e1b18127098a14340a0830315ce447439e87471fa21b8c3764baf8a2e50325c9cb9322d20de4a048971172b131495090f1217d2e4e5c982a5136d2e4e26281272b522a9c1b1834d06f21cfe181873f15cd2e462fb85b30ca9178e36f900d11c5039606e95a480c303940304417882e178a5c7c0371e7a02625c6d35f04f105de0a48176970753ac08a4b7782864b3259fcc3d020232aa589c0072b352b86230852c953f1a549c793e2945f1a448bf49b386de3e9a456c4f509f61c0a438c15d252e0c1a429c6bf0d261a1a420c4cf10370f3430692008f9f561c78894268f8f02ec62f47b588ba4002309c093241917362a480228a63184c2e685308d13037c34447639f4a52e2061c76301851da61bd82f90ed242fa3bcc7770efa429481190ef0a3d1d5e2b485730d851c967258711a5d22bc2368c3910749161619083a6886f14246404393871e0c361c48ea884b70dfc45641f786fe132c1ce839320ed03e622e924280db02ec0c7406980d22e34517806d00d22e3407c8b91099228bc36887bb207a07dc54f941121ae26ca0fbc0f9172207dc5ca806925ce2e3207cc069171a096c0348b8d145e03e454f838f28223c1c4d9813d0e4903e6186892f00d22e34517875703ee2e5407c9547171d0b8e05d8365032903e60be830d125e01a45c681f7172a03e44d983212b0e3cec3ac87b710023dd421b8b7706e2486c17140f980d22e34265812501f110de0fb8b9520ce2e4a186c1f7172a28bc1868a9f071e50444d98135024a339a186c069171a1d5c1868437171e146c28f8fe10a422ddc25e89b3089211440478321170605bca5f83d1296510de51781f7172a01f489c8b9287df0e34872439389d23e1a0fbc069171a07dc54f8711167e41e45c98fbd172253cc186c7b71e7644fc517425b80da28ba0fbca2f00d207dc1c98517012d07de0348b8d00db1de459f406980da2a7c0fb8b9300d22cfc2c2806d153e0276438906c812f1b643da406980da2a7c03490610a5901a60368a9f241e01b454f8069171e40a45ca860f086d01a60368a9f03ee2e4c034892f0b864cd4aa6847317062ddc5c88d17145e0f3426689b3012e2cfc1b1830c812f01b454f81f7172640a45ca86cb0c2a4802034ca2f22962ddc07b83ef1366027403481e717ce025c8d78c5f1b3e02ec1dc8d4f007247bc12d43efa2962ddc0368a9f2162051c68b84f90892119c0d68b8301ae0f341f78b3f0f8e438c5ca47c783ee2e4c1b1850f0d96206ca448fd90cc62e4417b8301240a2b821f7c06d153e45ac1bc81f7172640a45ca86cb232901b60cd83ef125e01b43e3846729fe2e0a3e3c3ef125e0a9c5c7406d80da345c4d943ef80da26cc26f94d100da26cc26f83ef0a5a4cd42348b8302862ddc1e68b910d1e2e3c2cb84cd05fe498a1f7c711167e01b44d981f717261d948659335089211a45ca8b77175e2e0a036c7c715c20fbc497806d172255341508b8e80db1f1c57083ef125e4cd40368b768f8f1c4459f83df074a0de40fb8b931ec628ba1f7ca2f03ee2e4c0be80d9234a1f1c3a841f7a1ee26cc1f78a9f0e222cfc3e78b8f224a01f45bb892f10822e44a078467145e2e0c09281f690830fbc54f8711167e1f3c5c7912516ee43dc4d9851300fa24bc03490330cc646fa3e7c3ef153e43dc4d9813f0f9e2e5428982a7125e3f3c20085cb17063eac5c88b77079a) (ReplayFast.packedGroup 6 0x2aa21f9c35f20a6048ca0486e315790d7e9c983ad20a619e428a84d70d2a45a491486cd2ad2444c24b86bd0e06174c7da833122b21544885832302c60fcc2e24015802a096c025835f0ed11cce34a91090e66456a1afd40906be1de4034835b154e142456f954b22120d3430b861b06f232045324779998e552c5d5476984b60054a0488fd056e2a8a1afd40900d21de41af835b07321da45d984d70d2a44246ec932b03b2187c33980f12012331406e885486bf135c1cc835f10ae216434a91091bb21cce0ec87328ef3502455087691d120adc4bb47699d12234a00ac35b1f4600520ecc4d70cf616c435e401584b6346c4958c3d002a331c12d835b03b21da43bc8e2d053a29c2716c5090d960be4716477987061da60ec85090ed229ca0ecc5bb0646023411581d90a120be41bd8779217d331e55d9541157930f600a940906be0d6c5d9cc3d2a822eca61ece8912f92ece0fb897a86bf25d41af8abc802b50241cc80152a960d341bc91090c36185c45d835b17561424532c2f9073a1ddc3be90a52046147c2638a6522b619cc33d855121be2132532d0df14c92eae14e8a6a802b442430d861f11761a5426b8dd90ce619ec80480150036007c07a814f09760f6c7fa928d06492ca630f91089257096ca04892a95bf5504554492b854a2a8a277c08d0455096e025825b1fbe01a212dc4ef0096096c0348613a0a60c0609186e284b713bc1808adf04b65504495837f0a121b8c17c90bf02461ddc3be90a52046416428f90ef16fe184c594492baa820dfc28486e305f242fc09187770efa4294811851f094a131c3ee892b0c26243212dc30109de2b7c5d5825b13752eaeaa084ee95bf0a8caa089429383187c91349ad80b610f407744ef860213ba1ddc463077513be15191971271104e27784131c8a140224cc58b09750c065d983011f6e4674aa08cc713750c065d9804b00d23a1c61e835b17560c044c68f9306f2550417c86910a120e7457787770efa048c8529023224e147c26390ef03b62b7a180cbab09320c0414e898689330dfc34885092a8242fc3bb877d1fe2408c8dd851f1382131c8cc89ac86030e6481a830109312eae1ad8e9b04be3e4c17c8379073a1ddc7f886911fd21c4c30a8baa9d37273c17c9034987b315461e4e87a33a2ece5d98fdd1a3534eea608f4a9a37012c0344c3da0a64e4c0228515078e007c20e910a8b9b17ac08743c7a0a619e428a81870da60f1c38186ff06e63d246179120883b051c0c281870da6097c2cc85010b9a10725d9d1971766263414e8aea97672e7474489bc9653076c574492d8882027a46bd1711f9506e60dc8760831f048c0c7404b987a012a3dfd1ab0229104604688a90f7e16f420848b189f2412a130c4e32989012e02582610e551ece11a885086c70e0c7fe43038d2e1a4c84c426184c2012c61e830286bf475455d4303a03e2aa2130c04b04c20c0c61e90f717650c0e1308e8708fe0c0c0a390b109f206b468b8467229655340cb88b124762ca2181c04b187a2e745c98ba884c33a1c181836304c21b7caa6900d0f662362130ce8706060d8c025940f08ce4494aa688d7098a0d7c493892d0d22098246bc47f026a1b7caa6900d11ae034409390b31895310e26087ac972b16e487c4363972a310c21289ba86030d8c365830098872e5402589bc972b012c5ca8ba90282310a370c5b909c243e2181ce870dc2012c1818d1b136a04ac77e87b90e8e1edc7f8835b1a75346e370804b1d0e2e54181c9bd06b62e74095847f026a0504181914d08920c0c14b8b1d0bf20dcc32a87010d6e346a370c04b187a1b844ee8bbf1d130c3c87446e197262744370940086bf1b4c28986df270a0d7c33195969d0f012c1528c3d17452ece5d98b9c9d0b1a449444def810a26423d9c2ab11ad0d7e07b81270f6640541af41f7860607da69dd0f31fcd017e25d859100bd2e561bf8b9486bf0d7c03688d695cf04ac5734cff80c65662672d13911fd0c061808fd8998f263414e8ae8996f4c0c2434c43a3fa26f2079c69124de050c0794c3d82561b8e1ad86e28f6713149e846e385f2466a370c6cb13a21b8c37093848097407c3d990e300962a9260ac373265d2ece77e8b118f861dfc5884ae78cde46221afc35f06c6238a3f3c5330b6650e23d9c04b02560e64194956f08fe3cda390c47f0dbe19bca224689889a1a222d0c37b0e7d156e78782be878333946c684811b2905ce1ca818706a9012e1cc847f15ce3a6caa581732a06012c29d854d260a0f047528bb08783003400d80cd038206f400a86d9244e16e42ad86471e0e09eca0786b70f65012e57381730db21a5402594950ec9012e23f8e9b02e637bc573804b1762198caa5834d06f20f041ab829d0b4100d601a8bb3019916863f38a66878305cc5738e9b0096552c5d883c10ae6523c9f243c182e62b9c74d804b0caa11b45d8954b073211fc36c922727861a542d0809f2326186c30b950309ca42c427c8f611ede0d4c1e082810bd6430a1e0c0d1046e1c845d98b0c8097168404f91050d2a13941cc847f1bde1b64913861b0b723ecc7b083c10ab616c48c9950301e20d341bc954b19fe4f0c69d94150cc61974025835706663054a56952705f203c409587e7188632dc14e80fb11ed305623f827b0bd61222025c15110a208cc60a94ad2a4e)) (q (ReplayFast.packedGroup 6 0x135c33c8f19264e4edc824460b802a182c58446658c1e18545a7460b8a2604940a886d306e60bf474583290e0634ac209c67902690c360a886ec800b0e4c00283cf08262c6c55d830d177d104e2098393000a0f3c3058a7b157a1b2c73d806909ae199417b831f14d605041b7866d14d60e24a438c1a8cdb0de491187fb208a1f72332c2fd06de3a2a305c60b0cca0c7c43b4665871e0e92305c30d173915f600381cb1bdd0c361c7836f0619104e1c983cf082514c655d8abd23962ae2209cb9b029a2e621e7c1511fba063e94a806882ff1a34a87400587261f6c7838015000a2a120aac1192649001600280b91dfe1b2c73d8068800b001405cc015168d001677f8511002a001405c818102aa172c48c4155802a2cb400a81550b8624620aac015167a133c365881a81730054aa691a72126119c48b81410d22246c26783cd2061001677f86cb0a1e144409284dd002a14c40c0887d11021a4417e818701722cb40bf8b3d08c20f44307870d0ff21fec3a3903d000a055467f8acc82ff1a44365817e81731a440a086cb024a133c05c4181802a2d0a0bfcfb10c1a11543fc87fb082640f48ff84a1254102e6950927f0e761cf40bf81811fe21eac8c4818f0e1a15f41e786650cda02e430545318a2218c48d3909308ce1b2c0928015165a21f44408b3d099e1a4429892a091ff1314a0547db8726005447f8b6516ce472c5b1414d8cd204948c487db0e7a053247fc151002a0ca47ee8069026a232c34181271a421bb61858efa8a63143c39d873d1fe23f448c4870d0dda199429843938726264c47f8a811e6e265454bc3750b092a0600a899f1502263a47fc3931326310c79b941114f62af455c868d05fe3c0403486d30a2a56ac55b8ab90d1a43f43fd87af20d62a5c0c882a711fd3cde1c989931e0d310e1c9899312ea263c00a899f06ea38ac1c786d306ea061c1a7851520aa270c2598f6f264d2a061ba8a79aa9e38aa4c9c6df11c643dc77883751b2d0e4e00a83931612264c4c78995a82229ea4c9c393163600545848993132a3f743fa94111502310c53c4995932a3f7c3fa8c4300d1264e58d80151612264ca0887f514fe2a0426687ad0ef1264e4c987e713292f0e337866b17853c563378f0f8a1e3e6a573cfc71f610e4e7878ae706de0e4ca088aa0872727441c989749e1f2b9c783c015168138ae71580689e030bfc84f4ae79c5a00547808a9115261a441c4918d0ff22b9c7ee8a889e033bc47c98eff06f200547ee8b4724461fe457380689dff00545a44ef1802a2662716c36f1b2d2ed628786691fa91f9e28786690b430e247ea435b839a1f9a00ac35b0b4200523bfc3951d1d00561ad877f06b63e8c00a4b1188d64bf4a8f8eb4862313349a64015862200545504aef890201a23e3c0d10f8d251626c948685570dcc2fc8f18802b0aac00a477b813e03a45e588c685eb3bfc49d42ab87060d6c15583050d1a2bbc1ce87770ef642947f887af2a220a3c17782f505a6477249dcdad2a39230e05d89308f87449c0968f6488eb520c23a84ba802b2c4400a43ed88b60fb200ac93b0f86097c04f81870b32438c1558311060a230c3478147030a00541cc909f176a13646d690c717651f0e3e18f9312751f0e1888395054625123bfce2d0f861dfc778493b852e24ea778d08b055524ee49d83111622263a49dcef112760e0c7224ef1862226d249dcef11e020dcc155835b12753c061558311073250c40be89cf1c5a1edc7958f3b24c2236a778cef116232c447164ef18622274404e89749ddb14340344eb5aa16045265bc4c30cce32da758c46f080d0c4615583111fba4c6403445a1824a0aac26885a09d4b134c28895ae9d37134c7d54911871624421dbc555076d05ce36c81729be709a46f94e8980523bc2743c69322b12036135880c980714346014e459ff20aaa716d0750555005634f80149b33186c30b861f013e154268dd2290c2e186cabb809f1f5932060f393f8987b1a5c8e745ed84b217b25e3c36919252eae2b595bc90d7143c4354adfa5ba03f45e3493b8d3e0e6419483051b0524ae05294f892534294ab648cda2e2539a155cd1b1fba0aaa371c7471fa2064c85386e8831f143c3a38fd1031e3eba072c61501c919d67e18c90882f186411a841688a7114c30a8d988603450c9ad827a85572eac466870b1902346c26c8015028e528c0c38301187a1a441bf892b0a122b7c28a86d305f21b8c85f81230eee1df48e4849b214a3fc481186750e26148428f86090892129426382f3057624a41558b190bf20dcc9e68353046a1544985864e92531a4449491bb0fba24eca62890a95bf0054aa08ba486032eac4668c811a36136400a839906022eca466cadf1902346c00a8399175613640a3818721c606145d994a30b3236b446690c6998f131ca704c91828e061478a4c81990200544dc4c81a56224aa61ec2a5002a2e7a617cbbd157244e45dd4bb3828e3c025d5c01528122a9256fc2a3002a24d2532c08d2a1924ae00a8b9890ab0a2c70c43f3a4321b0a0ecc67907e5012e34a81d90ce6215200ac04b0ef2005242ad00922111de67ee80688ed3144485846138d2a13749c78c90892f4e4c33c83ad07e7135c875851520be414c61786d32189096e1628d80802b096c00a804b00d20fcc24b905302463e6224bc61306be) (q (ReplayFast.packedGroup 6 0x2f243bcfc728bd218e289945290b30a9c15288e48feb136c570466d8c1e19b23f3d24517091f7679589648f571eac06c80df12351eae47c80dd150d1e9e50292ff140d1d5e51b92ff14691cee470895313fa47ec4fc470f81b2037c474466d94b6184452143f38cce01a21f1ca33146e17a450543cf817624da1c9c0150a1e2d1a0bfc50f29b50016002817f02a205340928d2b04720e4c8138e4a8727415c11c948b1dee08dcae8430d846e009a0c7c4931e9105360bf8151029a063a128c6cb1cf50536186837102fe0bf41c9814d09ae00140bf830d024a0544128831f2672423498d908d073e366c1f9811d294a0f8a128c12502a208e469183cf04a2379a1e7d535262a1afa128c23904a2409c64b4393800a0c340bf8151024a270c1f9414d82fe0f3c09282fd072619b4617814d09a23fb455d466d977a2af495c8bbe872705fc002830d079e08e40928151071e0e4c4e1924d01c22e741c48d2f1d8e2284098815f007a35e21f9ccf3114204c46a7803d04a2317a1c9c005061a05fc092815107260fcc05d89c319e63d9c62f43f39286472c4a04393977a05345df430d800a05fc783823906ee3edc0928151061a0ca46918fdd02690b6e06887ab192d066e62d81cf008605ba0c0d37b11ae073a0bfc19b0cda00141c9870f02fe0c842728239030232f40468863243205243ab899083030c84272823903024dec62d905d07e5060619090b51d1637c416e82db1d824bcc695417f872619b4387819b02fe0604002832109ca08e43d38cbd011a486439d87578eae1cb239dc7a70642139439d47a78642504411c92990f4e0dc41d28333066231ec686866305f61fd457d47a794ea29aa1c9c66d10ee0e4a386c5372b650e4e0c0817f0cda1c34a0887a717360e4c5cc47a782fe06043d38aba8e1b27343f389ce8337066c336817f000a08e406888c310b1066e0bf8181000a230c3ee819b0e1a250a0cdc8c30e1a066a3eec70f02fe1f74550419b833633923eed4110cd91e9e3f38ab88e1b2b040be870c8e7b13648b88a7d00e91c3e0bf89b48ddb04c4244466d82fe3c1a245c38d27b657720bfc181000a122c0bf870f0e7a1f743b284491fbe01a4200850302fa19b499a950324121bb45d08ab516fe2e2c0a1838b259919b6336887d12661e9c49b487da29624dc3d684c1124d1f767ee80691dda21f499a88810fba2e92440c12b0f5a32dc2608b7c90fb01a4095823901a23bb4341866d127e32ccadd8cb7126d1c3e387817fa1ee3f740bf485986e23282387c73d1fba1c3c42c82390c62180c034812b0a1a19bc2f48cb710fa0c8469a8eeb1d424c5497992791c0921f6a088aa48e1f1c3c42cd411154d1c3e7ee80690d961eb478a84a309821fac7f8870f06f2467c551914b15291cf611c8fdd00d204d439e887d0c0636bc42c89b690fb08e4aa680d12b7e04ac62548598bd226ea39ec0690d0604d40958d370cde4b844ec46e78f5a25ea245c181000a122c3738fb71fba01a40be801521762d12386c73d03291b9e11c801506ee1c3443e954d11023f7c00a8b471dda1b9a3e3c11d0bd51e9e2f486e68e1b005447f860d9e562d12305c60b10d5122e0c080050f8e21647db8fdf047200541bb893915222a2428786cb0f5a19bc78a812b094613043f587f315063fc43d3870d091618241d98993151a183454392072ac23c740458c5b2356180c6344993aa9a21f249cc8ff2a9a170c00a8b4700d22d0c59e86cb15ce3c5247fc23906ee21f2440cb430bd22d1a43ec23901a21eac6504859847200547ef813509fa3edc1bb8d2a8f8f00143e38ef08f5700543d547c7a1ee3f7411c801506ee232c3418d948f5702ec48c47a5802a2a120c0c00503022e7239dca6510c506064de81810cda3f7c03490f70e7624e499a8ba9025619bc5d187a517011ceeaa689388cdb08e407b87c6830343dc7ee868300d204ac5e181810cda2ea45d38ba321da4524a9c466d80d2540c3d54181847203dc05d8cf118ba39442f5417f86e238aa002c0050302216439d887d002a2c240a8817f164619b458d837114f105fe09280151612472c0bf9471163653b4034487d8cda238a39dcb2511c623fc3bc466d871a3d8a0c0c87d0cda06044408b25000a44e439d8b1b0256553c03448818cda21f444083212b112206002818110fa2e745409139139d21f63368181000a21645928b2307162ed458d887786e2365a42cce2d0cd916767ae859c90af1a4487e8771261d1cee0be881b23a21d14879466d9e0e0606002873b0dbe238c336818090370e2c81b466d86ea43dc33641818dbe238c0c0881a8fb705f43ed910e830340348be818090373edc6de47f5a8963c3a3eec68d1e011f6e8e887448ddb05f4376473b800a1cec7ee806902fa38b458d8bc70fe91eae4a7874b8d1e3c0239ed0110e891cee77f801522722d1a376c66f221e182e3a58f0e87270e2c5da40058726001430586ed0e7629ec1ba8abd10b2215c09281510d221b4c7158d2b27561454aa7908d26363bccad58fc120662ae47398ab71e12198c24785911e0a4c2c71087d91d760bb48b0473b87260014305812502a21b4c1b8838f030e0d3c7158d2b27563bca376c6df11c605441ba866d9fba38aa305c393024a0544a358393000a182c00a8a8b161214540a882fd0da6061c1b98d830652) (ReplayFast.packedGroup 6 0x2e2406f817d028606943a88747236e21ac15640bb812e0dc40d58245012e53d41ab8fbb289a1a2c304854506223f74a8180692296345c2618449017635445c540bb82fa1d340be80bb1476249a188c17d29ea26ec4d880df070e050c0d2875106221d1c2d189a710d643b499a878b125d151688f877887c7025c1b881ab012e40a4552824529ea2a7411c8aa70cd20f8c4b88fdd2a061a0c06888fd01e2488406e8c3a87c71de41bac15108fe1a0c09a93451fd5025e12281ab04720ddc2898097224a53d404f801510762cf45968a852326050c06f838702fa2d140d2868f06210ab64dc9503126909160d586d907c609147ee82ad0a260dd403e88131f6e3f3c78186ff0fa618a42999316855b0f8c1228fdd03561b6415684dd0d2a55341a692270eca0e7c2348f1f282a1b143438fb50a890ab699a9029055a4824a818a3313ce28d45108a2d05fe1a3c0a18ae4855b3f740349345026a1a0c4ad8feb146909165088721048a0ab437146f586e61b8c28981ab0db2181c26991b51ad211a450a8b26855b0ab45194245835653d439083e30a2642c429484b1211e1b648b783490c3611cca078fdd11761b8c1b9833506624d1428085dd0012006c05486f50dfe4c4c50882f904891c861f181ab0e42549450849e58c0e144423784690bb60c046bb92da8e43027423995030c0e1c8426e834d1bb20de433189e1142201a47fb895a93c327cc4f5903b12a11c8609a8329178a3bec3908a4887c706ac6c183e313c22792507c39f0eca191c36249e186de3ef450743e39b0637c41f1870f8dbe0dd447143e3835637c4814869f1b060dbc1c888e30cd21c3c30183e31dd63f74341470f93c253d438780f119a537c66c18df10dc71b7c3714df183562f165088a37013a2f126c1c29911cd34866ba8c578506358a0d5cc57035628e2667c76508923edc51089e7146e239c3658469199e28b22d0cdf112b506ae62b81ab0802140c7ee806909ba3eac1ab8a370cde16825e8c46f1a2d2e86091905309f9279650882a311cd21de00a8b448fdf11fc00a84fc8357315c51a89e506e23f740d583571472394451b41ab947234844f28fdd00d21fbc2e183570356540c43b41ab9fba483c82a934503551fbe47a87ef11e5279673889e50a2642c46de8a1113ce10644ad49e59a4239c44738e4513ca181c2378dbd0a320d5c6c18ba093cb310c5e889e51e5627d24f2d3351e562792738cd2111ce36f47ee8e71146e01a42128a109ce33eac25981850a2614ac7ee81870da61404a3b87d30bae1bfa728c0690cce310c7cd87eb1fe2509c4f34e4591e63cac548482b89a2049418a882a9a433f7462b8d209c5b33ccae38db29a43348451a4e1d86e22e92690cd2121ee1a0c03495d91c391fbe1ab82ff0fdd387662b8d211be343dc51b4d2198ae34841b88df1147121de0348a37145a28cc3658c4310ee476a6f8c06906ae256c1288a369bdf01a48f48a849733344c62f49e5802a27942668b989b07005451089e7099a53c2690c2a30a3234361ab8ba099ff005451a4ce5802a28823cdc4ed0f35332e06d8cb7879a13340a1868f0f224592650d16326aa4ed25b7ca5d002a2dba64ccb6b002a2962548ca91002a27ca637c30b178d315e28c8c5386ae0532622c4b11f75310e2858068985f31bc5934157898a049c0ab46e386e6238a287c50f0dc530864418c1f802a20f241dc87f002a20ea4f5ca89002a27aa47cc8f9002a237a60ec2ff1df5306e33291ec97c3315c0818be097fb2f7c0818c5297df0e2c5484b5b96b624823cdc45526c61f648ee86a70c661e6a465c8cb0d0604d4690472194ba2594094872097a33cac4f14bc7827e05f42868127202e421a5e2c0152862279a4bfc01514650d061a0897e8fcb19a43f24bb5857a0d525d0c00514212e761c5946497331b2c346942f20f52e1e080810517891fbe285866709861fba5bad03b12092186005803d10c126564ca8b748a7b14cc29e4b858ade09cc302453d8a7a18121dbc02b076d1ea608487a897032e1c5cb49438616267a0d8c1c10362250c6114b759d66307c1f48eaa8cc344a43308f088fcf2dd43f34b79807207525b0c4d70ce61af2496c3af076224b2444c5d911112b9e369959295c3311464c8481193d2b562c98fac958315ac73848c380a605944614ab58b0e4de22aed2c7248101be35c870080ab08e411b4029805201bc2ae405180a20152550c01515992a5601c9458950704848554a81823e12ea53ec1d1039e14d49784a7994662d0c7228b968c9711dc3254a6595aa005450149d996c2005452749c38ad23d524dad5a71ef9116e22d8b78932b265475683eb183926561f283e71841264e27283248af715ec2ab859f24f64e6a0f6cbfd03da07bc0fd8bee83db37ac61081ed1c392396a7b8a1890b32164472473b8e76277a4a1c2330e5125060858654927314fcac0489d913a1afa499cb6520762d5a47fc4e111fe011c27083d3007223fea2c90ea836b1ca40da40fd8b1218ba062c5810ad2171a060c0fd183e04045e840038182000c062489b91ce284415889fa8dab1afc91386950daa226a474c2531d6d0f161ee83c481fb041c07e8cca91cb23bc1518a1891af0f94510473780521cdc74448c382da5292440cb7b1266115c493487d8ada480a39aca3314220acc4fd40bd8e6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eda1dac70b134e232c00a8001110a221c4468e9512a9000646587a5076a097c00043b5934e00544978b5b1f990006465851b09c60f744d381510a1200547c990af224e023c1bc8069064e048c25f81e7082219943158c3300021cbc3c286910e261fe42d1848525de157c01583b48a37269c284801500d21d2c28d47a590ee1e9243dca3b0c1e3fca3d2c7a51226027c46589a7002a2634ab1887b011e035c0348a6912aa2a745a14a69959e29a454ec471242529a61508b4e9227269c2848015165a475c59e487b89ca051c4c695631f2619d4648817106620d0c00581091ff521de465825f0f4b269c3e14795828e40aa28dcb5123ae2cda1ddc50924a6146a030c9a7077601846de43bb934e00545a38061245e269c43b413380c2269c465801502660eec44b82f512490eee09989a700c2232c00a87a507760bd60c38147030a3ce42cc82f48267269c030801502662dc43a58b5e8777248491789228267269c03481330e962dba099c8cb12263e4c1bc922280c3269c00a8b4914d2269c00a8061153a01a45a380151196269c272814702661e542dc83ba8f2b1e5400a8b2c8f2b131c8994133875a44cc2638b9510f5018603080798a1203744d380151679018653488cb09ca269c28480150f4a01e45b98925131a558c7c9825f00c22b6ca4380d706f22d545af82fb03b604ac099866f09da1e5468e8b3b011e320256ec25f123101e600a89a70f4a29a454e88cb134e0054034891900c326340c38599028e06148c58f9300c236b479c893b00f2008c0b38fc306620d0c7fd4a9d934e00545a38a79897e1eb2229c9a71dfd0fb64d3801507da2d1a06ec0dd08a529a64d380151692269c28c8a69071229e2534c89d134e005448c89a7002a232c272898d04be521c3158a9d16da2b6c3c98a68953b18ac4d380150cca36c2454c66321b91f0e00a891880c3449c096808f27da051c6d684d9030a1f0c03088a9290d2a4e2288b3c9477117448c4a15971a0a02030c0231eca0182507c1db182127ae01083ad272604e24f2d36f1b0127766c58d8105d6358a076c007002603b24ded2d3295a1c024d8d52119e5269ea0888cba5623bc495888ca9343388c6914971a40a16eca1c857303ae4a4c003825d83ca09720e6c1cd0aa101b61b2806c919702744654943a5ee2c6a493ce9300d1232e4de838f0712366a461c4c9114b41d43319248913b142407c488b8c3a1864123486b8b725362409c691071256523f7c36913b91f9e89988928fa7005444147a58ef6202a3cdccad192e1a8c6594797a83a3a2a3c9c63118351e2e18a90a2860b0c144a1457b83de15ea3a6c31d11851c862d6889c8e1f0c8c84846dd8fce2e0222dc0f708b5105e36e84168dff025c1d346f58d262d82375c09711491b3e3678e868dc7025c80940ed81da04c220ed435083907ee2ef914480e707ec03941798dba05e2345c0971d510f1e62a83c68d13382c9cf40b186e202c2306c31d16550b6e1c282da8a8b07dc4b3450f9086005444544c193ea00545494487802a28e2230cfff12ad0fb6122806886270324189439383be109a189c47118f90c46545801513d90b6e3bb8c411e763fc427584e91f7d0abe5b9801514c10ab600a89ee848b12fc89941ab802a279a0d2d0ef29c1068625f93ae8327116459640dba9e61eec3d784c92a0102ee0138dae812f02ec0d58fbd01760dc405d824501b606ac04b83571fba01a477693352052064c5d28b9f154a2df43cb812b09821bbc24389b90f4248243c986891711064e7ee868300d24cd481481a1244a172456e819315d20c4c85641938f2e3b9a06dc0bb06e202ec04b819306de036a0c9c1ab017609147ee806920520d5c341819323d22a9a0c9c7971b65036e49a8b9f055e2c6205dc0db1f6e036c87b80db048a06ac1ab81930176307419486f4817701a404e81a5002a02ec542419381b609143718373183a0ca416d40db848a06ac36c8097002a0d5c1bb80db013a0ab41a6922706f20cd41998609032648245e88d1708922a140be8b3d16ee2cb20c9c34d06f21b6491384dd153e0e4c4f2831107da064c00a91b71339064e0be87ef032640143a243ed802a268c6168b5c855b027400a860d1509036e0d5824506ae0ab48cb87a51fba0d341bc8015123201a406c80da862300544b78a91207627aa156c245012e06ac1ab8545055a151426f8393002a2d0c5a28b4712320bfc54286690622050c30385110a1e2cf42308b2d07da1d4c941450f8c0e11240be927119421d443f5850f0f361baa2a2cc1d06521de400a847f0fde232a05dc01518de266204bc24503560d5c04b80bb20521c3c2a28fdd00d2452c3458aa502fa2e946498b7c8d1709147ee806906ae47a405d81ab2052025c1b78a768a8b02ec0d584dd0d2a0d34507910886eb3114a6841a18986068488f8d511375068634f837512e1036e0be910f1f2a068205dc0db017606aca818245002a24645a2954b07c70a7c56640db81760ab40d59503048a0d5ca7a8015167a2464542831101b6181c3c58449196e2cb2188c0151bdd0ab687181aa834b005454789a11df62f1a05dc1ab29ea027c12280151076266405d8b450d2a0d348c98379168e3d8c8f58a848177091400a89990ef21a7c04b86e306e9025e0d580971f7a06ac122809707c602ec70e838729ea) (ReplayFast.packedGroup 6 0x4bdc530445394aa25848508a52834725a45ce896682f705ec0ec89e682f7076418f817b14a20c7c18e81d912ca0dbc09f84cb05ee2974a1b94e1070e1edc6cb8f3b214a0b2c0d1828d05dd05ee36c839103b20c741b782f708a611e4268813f14a61a3c1c391770fb23cec85282f305760d3c0bd907c88f3076418e896088a7114c1b784c9070e413c6cb84ad0fc61562229d2f712cd07661ef84791d360f7c23c85150da656ac83c845303b20c7418f82f70abe0e3c55c85310009157e1ef84790a2a1b4cad5907908a6076418e831f06de0bdc2af8bb7177a2ae44e690fd0d220e240c381410ff6426c1a7455f88f241e40ec800507be145436995ab08a60c7417b898b0a631a3c4ba8abd156e05041c490fd0ff61ebc82290cf1e0911e622981d9063a0c7c2d8838f0722054c298897488a7114c1ef8e9b07be114c28a86d32b5641e40be81d9063e0bdc2af812508f2198c2d28bb7145e2ef22afc3df08a6145436995ab20f2076418e89cb22fa2742229c1d9063a0c7c229839102a600141b4817d0abd16c61b783a288a705f40ec831d07be0c7c229800506d23f742afcbbf1776273c1c5869109a222ca229c1d9063a0f7c18f836f05ee114c288855f25f2183a229c1d907be0c7418f836f05ee114c3318fdd0abe16c4307d1b7177516c609285a5827e1a3c85e455f939e146e1b48d9688a71b6418e845307bd07660ec831d063e0bdc28d831d063e0bdc0be89c7210241d44dc451b80f243a44bd92f712f1114e6228452886333c46ca818d18b9076618e83df063e145483c86d32b5610c403c81d920ea41444bc41d980f21edc3dd8ff1207a435c0ec4479a96e0f7a229d3271eb24c92218c3df0a2a1b4cad59079063a0c7c84284c90996274c8be89da8853365c20e8d4f1de6496a20ecd97288e33ca208ccef118d103e22286dd041a3b621f6d13916390f362658f22877701a425f85090776147c3dc85a3079a104420790ed097e142428f83ed0f6d104603484bf0a12147c3dc85a3079a43b403c8aa4881f41e403643eda0222e9a0ecc1d912f90f360368069039a0dc449384e5064204ac1e687d7260a0fb4454440980263e5a1f6c00f13d50f363eb8d2305b234aa0e6c1cd00da41e41dd80790a120fb4551406d80f201a41dd812b079a1024036840f0d0603dc2088391289a182430f91cd01e224f45d6866b19a1104609584bf0a12147c3eb87b720222f0a207cab30fad01b603484bf07762c2c204807910b621741e6806902560eec25f85090a3e1f5ca3587b90cc6139419092330e8e4dc436086bf00da1a4c2d88b1b213215441b787b288132e4c03443cd839a01a4284812b07762e4c3eb807915663ef41e643ed81f22aa21e6cabf01f22b121ddc069079a0fb4204840f20f212fc95f83ba881f01e495f890288130fb41e68069127e3f321f6c3ed00d204ac38e87d71c46198c166946b064255cc69192d71cdd0fb603c83cd11f90f8e16c90ce879b01a48d6806900f20f343a58aa4879b01a425f80791f7a0f8c03e83cd0b0a1394190836f26e225c40ef9299084e29cc3d68a7087c70f8c1b88585026a0f8c1b88069025638ac4d082f7063e01e48738977054225aa1f1cfbd00d201e41e68aa900f2142453c8abf02561a4425f860f071243f47f987f90892114422b85a3155a2a6c242808f07a20ecc20443cd897e01e428483cd0a3e527c37343cd80f204ac8c18ac487774f7c4a743b58eda261a185c38727890aae30a8ff283b343f44bb41cda35a01a20d0d527152a05ba099c30b21cd037684c8417039901e646590e3000300042294061811e2a748934001919601840998001134e142400a80dd167a09841f140018002232c03089a7002a01e40d089188267269c2848015082200044658061030e051c4d385090a32005403c86d30a2a564c02481330342247c4908a3b0c1e1324346887b06f2468c8ef8edf086211e20d0c5150092023c8b3841c82671454829812d083a247c51d924280f31c2c4d3801510fe04ca000c0691dfa1ee42d1806100f20f4446583ed134e00540008b4308c609840d090ed1689068600a8acd0b7255ac20793bb02ce283a000c89d000101e603c800080db04ac036400180c21c2c46589a7002a0004006801f101204e489340618342018428a8c55076a00544d381930a36131c28485210f761ebc3dc87470f6e3fc443f80f9168607645a28389227646f433184f105560eea030c70b002a269c28d84c700c1068600a89a7076a064c21481a1134e22e460a8663079a01a228dc015134e2cb223dc32325a110a61da8509134e0054208c0f916850f3609585a48343269c00a81a10e1601863f3806087770b8c58443b59196269c00a8add1196269c2848015076a221443c844b23b2558c3db80d708510ed61dd809f076a1c2c4d388cb0a12005400081d905ea248448b95a112350eee38589a711960054099888510f2224c22583cd1f26558c365837901ae46521dac9a7119600541da825f07750ed638588cb134e142400a8b2f076a221443c888d23b2558c3c993590f6d0ed61da84110a2a232c4d38015165e146423d939320a60114096841d077511ee36984d9013e051c17a8e03122e247c23d8921294250f21ddc9170776247a208c9a7002a2cbc38588cb028e1424099888510f2223444991d92416)) (q (ReplayFast.packedGroup 6 0x189c7b8415ba41e054c0ad81df27760774299800703aa535a0adc15b0642019c2d88fb72a9e04d483c88c702a60dbc5dc862b1a9a189c0f182ef037a1f244de81d504fa002c01c8f7b1e120afc206858b289e393a177c27704f22c4c7bd91551619078e31381c1046a0d0c7c690390b16430c13381d50e02001c00586b927cd056e0339079118e1b4c0a9836f0656078c9e18d4d0c4e54a47a9815b0d0a136428a892b1f825204784858b097605940b18e1b1619056e0a9806720f2189c7a98d4d2a524f0c19586d306de22c438093cd1e12162c0ad82ef0161078e033815306560dbc5dc90f7156a077c9dd81dd03c614cc29f8945000e01a41ea92c70d0a0f2423e840f03490bbe1338af682b70afc005814503aa12ec0b68b0c81e73e043f14067936603cc0a9836f05ee019c7ee806919c2056c17783212a9a4ecc4fd830b19b6261a185c30b098a20b43d68a72861726244b58ce313090bbe7ee806905ee0bbc7ee806905ee0c2c98c8b028617146437342efaa261e9a0adc36f01e6019c6708fdd00d203dc0a982f705de05440ad876509ba11bc09a83a3290e0de41858127105a2a9c1b492651a0e1adc0fa8d248617333c51c415b81e6019c7ee806905de13141b78ce105ee107409384330616146c0a08691060e1dac3b790450b461d0439187fb1806056c1e583e121fa018c54d8abf08de0c4c26d883e86170c2c562443388f210ca28dc38d105910ce82190d31585107651b8fdd00d210743c287d713e1107652f89f5284642943ec934885df0dbc079806719c23f74034815305ee0bbc20e832109ba04d4a4384330a361e144dd451b8fde04ac0ed8d06883b054c079806706de33841778fdd00d2107417b9319174910760a980f300ce0dbc67082ef1fba01a41b780f31fba054c19586830322540c26f85c906d219bc9328eb902ce521c0fa820d180d0bbe17783212a9a146a177cfdd00d20bdc2d0841d13ea0bbc4f8441d883a1e1452f441d94720e3497f41a5986a30a42408bd480cf03cc0a982f7083a3f7c7de832109ba01a409a85b106f20694033862d105a0a7c81d8a708c5b2604a438a0e80cf3f7c0348067229645ec14f873a80cf146c033903b140d019e262872f00ce1c5a28dc9530863258c4a8885712d106961bc8fdf00d2146c21881a5105a2dd228dcfdf00d2237c47994df11a110ce28d897a834b23740d288da8863235441688f6883b03cc2d88fdd00d20e441bc815306de0bdc195868309be345c20e87a30862058c72092c71dde523c021877115be14cc29b856f0ad2484449f869d097610cc8a594031ec110ce2198b0f1296252497f89468863054c07985b107220cac26f8d17216210743d184f909ee3f74341836f02e205240a287710c5a2b7c49f843111cd18b6132803f0c5a0d4a3d1c32b02ca00e40ea85330a6e1a74a42947d097510760a980f30656137c2d890b1290e140c68b8fdd0d0601a41c8837906de0bdc20e914b280603c43d187a51c823bbc56f8281127e17943248b0d121a242ca02890e8f4b1a0c1bc92c90f4e499457447a382ce00d413b834315d9107619584df290e3f7420e812302ce39049638eef0f4a1dc456f8b0d121a1e8c48547a78f4e28223d2ceef148d1dc61de80ea8edb14dc15f462da4ea0afa2cec1df03ba14fc256c013057d0bbe1c492fe834b1e1446940f3936603ca0d1c68d0d96199c3f692c281e7068c0a981a505de199417b80f285df06940d1815305ee28044f68a530f0a29520d2c1a50346054c1b782ef095a4ecc3f38a7314e23ffc4b544ad85de01b425684d7034a054c1b782f70a3613a4874897a8a37076c2ce44ad834a05ea177c1a50346054c1b782f703b20bbc4fa895108f227ca177c2ef14c23c4c4b342ef8f0a25a40ed8387286e365c82782cb0ede0bba23cc30707121dc491141a58346054c17b8321034a11e407987b288f312b450041a585ee0dbc0a981a3064211e40d2862d1b2e146c21b92e71605146e1b48b06834b0bdc1b7815303460c8423c84e90a362a9c0ed838924461fec3ff9045204606922cec36928b5146e28d8ac489d305f43b6913f09463f5a23cc59d09d227c44fa89f3099211e22ced3b30f4913a640d878514ba13a40c8859c9037298452f86690992508c7ae913c9013215c52747e7a21a365c1b489868faf0c1c1c490450ff6463a3d9c6e715f518b63168a73215229c23d2ca09140a281c26493008b3b279c3d28a5d0d1e28ac2ce930e8f4b28e43c2c6cb1fca1a443fd904521b5076650489531e26277a079c00503b2001465d83690946129c0798bbe895b12b4528472f91e6298443889668dcf0da4002466595fa29ac500913915f512b64f68a53095a295482287fb284d13a626484e913ea44cc4f944e98d1e132427487bb0f5e1aa479895b889d3132428f94f309d613a440d8a608c1f2be403c8a048b4b2be41dd8a048abf07d45ec41ff840207fc5f1455988a60eec298d2f7140d12b6a1189ec88a71d2c50041d986d22aea0d1c36f19c105ee195815382a626cc0ec831d063e05ec83c845302f60f7c28a86d32b5641e40ec831d05ee1a3c0d18a55149e2584268903322ae43f20d1d07903b225720bdc1d9063a0c7c0bd845305ee068c4a889ed13e627d4265847987124c02229ca5f13e225947898a508347114c26481a31e26) (ReplayFast.packedGroup 6 0x3c2a08017012a07845ff869d08c61924342469d802e15040f0800f0436025452092c11ef61a1658688068ccb1914305462d846e182e03380f3001e14e4273c1d718c5086e61084e70642003c2a58021057e27ac91c816f2aa2086c4ee44e79842019c07984e7001e151c00e853903ae08dc3028c628a874d4c41944658a72019c2a3860501e6003c0eb8d7884fb092413e80f284ff09b48b941c584fe071407943ed86fa4ada1dec4c90ec653ca1c2c14125450b6e16d838507390c562328d4e81f30c5433487e881e703e458a8a0b002a2c2407983bb2a9e2c6c7de83ed0cca282a07cc8e31416005458480f30a320ef2079ca0b01e6150c58d86e70a8603e47ee8b1b0d062c846d940f99416150c58d860b01e62c8c31680f900d118b6079860b0a86282c58d8b232572263c00a8b0916462c6c1c88669070e3b241c38b2305fe13641c88fbb1d1e0fdc18e8ec3158e07d492a454394160054584907901e61b7c4718b230c16282c00a8b09000a2c9417f874b071601a44ac8515131e1cf417f91d11222150c3ec82c9059a379c353831d03ea2b1a305c0f31416005458486850d3a182c3168b228c17282c079874b0ef2182a34ec6e716351a1607986df11c6182e3058a7a81e7282c00a8b0907762c644a185150da60dc486680f28ccb01e453b462da05229fa313c09719c107fe0ed81fe895754bc78884aa83531e540d481b28c17282c03c8b1488bf117c23745b1aba208f412b8e648b430e641ae8c988a3713cc281cb41002a28c2279c451152613a600a8a2c89872b2c4fb8a6315a62b5c22b8f2689070704972447994c600544ef447584d24a7a237ced50c7618fc771445f8c72190476d445b80f20012229ca1f071a278a068c07d01a110ee6a7823b1ae910c662d81cf26d2417401f84308867093c12b8d4a8863092408788b51792095412c8d9288530d940e38d4087574da41d542dd85ba36ca213c20d17bd10868598c9e879b096462f43ab9ea24dca0bfd1b31b5d02de1b5817d0a0e1b2c305817f29d23c8c05b87eb0fe6128c2638ff1204613cc8f0943308420eac3ce845e82931b2c1e6413b897e141c3338a390d961a340a4918f02761fe42d188d7090510760a3924a881f19aca12418b831608cc727440d8a124acc34789d70d4a26ba1eac427277640621decfbd0dcd0e86a43880e86df043c08b843501e9080e101888112610db628a878c869f44a499d432b89b21f249ad945900e90c4e3a580688617296c52792e714ad0bbe934928284072dec22d8b9683ff386460482031b89078e29f85ad0d2e4ca20ecc5ad2a75068642986c482ef01fc0bb417b8d2e1384a99415b85f613a20acc4e503421afc360928f2431054e0be815280db01b433241538d1e4e62033c0672b11052634686672a32463a079c4c901e644ea07cc4c31aa102c622e8a3280cf0524033907902a60bdc058817b2a9e262c7db815a81630524058866301f2019c17b817b1f6e553c034898b00fa41e40ac83bb03c643840ec41e3869e42e45648abd0f42076c0a0892882b310c4195814102b23bf20bdc14902f506460ff83a0829302c40a9836f02920644a5695271b2e26c44fd41918642019c87b815302920dbc18993ab08510526190806701f201f40a981910b9243dc05880f720f21b7c1b78239073205244de94592a4e00e42118d97179226c41b6877300071ce4001414983c606fc0ef81dd277e163c299853f0a82004c0a48eb50d0a136423a41e38b921b4c5868167010601ec0b6816529460bbc0f186850a2a3d1a0f1c0830a6617ec34e87051e7a078c27a8109021a0c2c77042ef8a9a19740c4812126da393a058c06701f241e40a982f70b620e3c81985130a2a01a417780b102b62bdc3e481351c590d3e15089ca865727b44048a5485df019c2d890330a2a01a4289836f0e0203e40a98a970322530c058831305de51fc0218e2c86270c4c03440b186de1c04211859d04da02c2177c0f900ce2a5c03e815303221724369836f11624f3481985130e0222b483c8b0d02ce01ec0b6816529460bbc0588121046642aa177cb0d068609dc0849421021a0af440f82ef1e110c4e4fd83bb08a62be2185c44108860f5c7c64159898a1eec81e812902b10bbe59a86dc83b34d2c4ba415b955e056c0ec4291a776535a146ccdd03ea33aa0adc069077629ac4c19287105903e603386d302a60dbc07c85f92b5630540ad800b1ede42dc1c7830a82b7516450a40f980ce1b4c83c815302b60a34185818727fe0a4407c862285230c2c03382ef06de0e3c3698187069e056c0a982910d721acc5404291a7fe41e481980f98a060a444708a09140603e4500430b85de0c84033954f026a0dbc0a9828d077a50b42d880cd2a7a078c1a1826721850bbe1b78153051a0ef4033832b282250b46cb80cd2a7a078c13383a30686496c6a7429180022b8a146c153198a0a44146896c82b70dbc7d3815a83c71c04a2c828082b70dbc0a9815b077a4efc0339079285a1dc4208941b01e2526c02d8057019a54f411a82ef2a9e0c8409a83a303c60d0c367830b20f210441b788ad0e0255d41338f0908764c2c586430b8d6e1acc56a42efa85a4efca4d805b20f20cac87b83130b920bbc185431389c60f54a6394d327564d9c586430ba93650b42e4847d161a03fca2c88ac85df))) (q (q (ReplayFast.packedGroup 6 0x31ec08e8139006e08b4198826b19f6394a1d0c1e70741063e007846509ae0ec4013837704e209ac00686bf0dea2b0436290391de6174c206818e88cb009c1bb827128d251cc7798c7a881b0cd4206444793ca362a211d50716662472206c40d08233a3c1428e48881b0fcc1618e810512390a1d8d46907610fce6ea82891c0d0f3604b835713be27dc5048a071f9228021d8c00f1de6158c013837704e209ac006947b0db60f341aa84f918f64d0ca9886b507610f36779802706ee09c419a83cc831f063ca9843cd98f64d0ca9886b5092634ea16ecd8b05ba353a1d8c02706ee09c46c58d4f1a760b0c19d8d80875f29541c689ec84770d5c1dd814c845f019c079822f189a3774034823b1c1237dc2408d04875b32cc44c8ca8861b39a468784811cad09067798d8883073134079417f83060cc47e1402782fe019c12080f3004e20a413c42eb80ce09040e7800903a214d40bf830d01e509e603383cd01e5092e12582791cda0b4c74f427984960b7c1628e7c849734cc68a82c71a3d09068d9827905d6092c6f3837100ce03cc1cf831d064235e46fa82410cfa0ce46f98ddb1a0a340c176925d03c23712125c24b00ce094c079424b80ce03cc7028d790476399419c8df30496376a175c2792366019c07982f705d635c46f989c902dd09e68d9806701e602ec03380f3236635e4813833904f10c3e249851685d746cc22342799bb6353c125c2cf20990926191824a838717e4079413189960c3c80d40cb9a9e36041688db2801b003441d401f9a061f8200dc2790fa203ca006c24906e2019c079854d038206f429d81c3075a007c0068c65075e0bac168831f0d02321a006c3ad04921534006801b0a76032c18f831d0d021ec409840cb874a007e1d6824900ce06f400f800d003606fc0e1839f05d6032c30686ec85d706f40df822700ce03cc2a685490382003429d81c318c6319461785ff05860bac16385bb0d02370a1d7c1c1037a06fc0e18c6718ca0bb46da823f18c10eb603380f3037a06fc0e183ad075e071c6e443af875a092404b886f10d220d403c884d086e4bdc439834d10d90eb6124809700ce03cc1cf83ad075e21a41c8838f106a21cc21b884c875f06f453a43ad837a29d4437424b8b76089a098c06701e607040de801f001a070c6e38dd305a604c467b424980ce03cc0e081bd15e1091629993568437003c0e092ae82674da40e7803f04f903b60338af101e5036e0ee867d0845033e0df807703b90256aa1810e80ef019c18e8cbd011a025403b8991287e1cb204ac00f002203b203bc22b2a6a089200ec00f0e022b0428984dd0b05005e7898a5a801f005c04a8515001e00740078c21012a01dc421907910964b9c122400f802e025428a8245075a033c264800f114a01d2007c0cf00f202541228017075a04cc091928b0cc6003c88d8818801f036c04a8017075a04cc091928b0cc6575c0678079184241e40078245081a217a099c017012a575c61080cf048a132483c800f026641cc06d87bb1192227c41887af224504ce0678079048a04cc40c40db819e495c12240cf812a308483c809f80ce03cc010c36500090076a1a8832801f0254007807d1841003e067809f012a0084007801d019a14e406d84e701e5036e04f83730129033e04f8095002e0ec419f8ae6813f00742a3809f046e005c04a8515200d027e007801d012a033404f85f904f9027e007801d019a1c540794095983e220c033937d08c901de38f80168043005c28a83ad001e0ec437c91a100ea559424f4017983e005c03b889500ce03cc0108097013e003c2a38539012a11a44968a41235647043028248812b005c03b889500ce008404b809f0762151c1d78539012a119c4df8605019e09f204ac077002e225403385470a7217fc43a821a80ef036c01080970a96025429c80170cfe151c00e888300ce03cc11b86051d8239a41258eea8043008403b888281b702541f988aa80ef005400b8849048a01dc06d806887df0e0c8c74245812a22aa03bc50f00431044421841100ce03cc0108077048a17a4422424580ce151c29c801700ee17fc10dc54b012a14e400b867f116e3baa03bc0210822152c29c854f00ee3664a26407780d2091442540218822212400bc095004201dc00a8017117e0eec448401780ee005401080170c021504287884f112e41d40be87b71e760fbc808951b111e086c06b8bca8a8301dc01084118776229a03bc021002e180404a884b108e20cc97388428043180401088c5002e1042010c5130a82005e00b8067003a151c1b886d30a85005e00b94430a1d005e300800f0042007400b8079109601dc04a8079108e20dc04f8efd0faa205c12f82a30435180641e90790fa5150e11b838f1211150604f846720de22ba04acc2100ce007404a85470a7218049be862c888f019c1a3cd7901e5025604a954d088e0254441806700fa0d1c03385470a724df4302860a888f0254a9180151072005404a88bb109600541cc809511761dec28784c72a12150a10dc805002a202a04ac83d002a220c04a854700ce007411b85390c02019c007801d0196182a04ac067001e0074065809f0762151c1d78237012a22bc6778665088d02562a38067003a08dc00780cb071e182c2a38067003a08dc7de800f0a8214e40eb8095063e25c204ac21b013e) (ReplayFast.packedGroup 6 0x3c4454429801e198220ac00f136906c600781b0836b003c0da440f801e339a206c00f16210f56007893a877f003c648439b801e0e6a1dac00f0e65012e007804a8607003c1814247801e091a1d5c00f1b950e4e00794288723003c9684367801e40e21a0c00f238507ee00781fa861b003c62442eb801e426213fc00f0f0109460078c3c8477003c70f4237801e49da117c00f0f99073600787288367003c87a41a3801e23aa0cdc00f24cd062600794208303003c3ef416d801e06220acc00f0365053600786208277003c8324109801e44a207cc00f1f5903b60078f8a81b7003c84e40d3801e1b5a05bc00f0db502560078f3280ef003c7844075801e1542011c00f004501c634686cb06ce03e2036c06d147201b47ee86ff07be01a4032806701e601c47db829512a6281c1b3825080e301b47ee86ff07be0bdc034809700ea01c403e94490f4d01c60368fdd0dfe0f7c03a82f7140a4cd44fc868d00d2019c0798a0320d61ebc38489fd08d24614503850b0bd2068a036c0651fba01b47db92cb0dfd01b603686ff00e201dc7ee83df05ee0194348809512f605f41da4095812e3e9a03bc6ff00da0bdc7ee8069012e0e8c1bc882d1f4e2a9a03ac067052a03ca038cba900db019c079836b012e365a032c065011a219403b406580e201d405b809500da019403c850920f2034c26480db14da4d4c58040db80ca01b405b809500ea073483c806701e60d94069868f099201e417b90750f6e1ee43dd8ff10e8e1ebc35486ad0cc618e484b8123082a43cc8e38a7281a7142403c832115fe29bc5828e850c764a6a05bc09500da019403a8321016e019c0798365004e365a05bc2f700ce03cc5018a07140a0d9c2f4850701b5025603289fb00ea02dc19080951fba1a0c034806700da180c99a809700ca03cc2e48365081e3af46f28eb8816f019403380f321ee280483c8020812b0194571407580da0bac1d3406d80da0c8403a950300fa019403485590b4901b61d2837900ea0194a0886d100da08ec4fd406d80ea01f4034806721f6540c03285850b4a01b4503813b140101d603a8095016e019c0cd40b780ce03cc95d8d7901da3e24881409580ea019c87d84d900fa0254881816f20c612742b5873100ce15ac30285d9087603ca04ac07500ce289407983a508760ccc1d3407580ce43ec26c807d0642060405b80d320c604243869343093a01d40b38ef309ee13e41aa827f0129042603380f3073e1c92069c0b709b2019c0c0832100fa03cc004812f01a6057c57840d380ce03cc5d5849d077e010430285d9189902de26c806703020c8403e80f3016e1f4463480a701a63e24020849d28ea033a05bc4d900ce060405b80ed80ce03cc95d80d31af102de007800d073e20bc038807d00ce0d5c26c81810c6201940798083025e36b491f8fbb1af20534020849d0cc6047c6d780b7160e29c41c594bc816f179c53380b715d5036e26487e480e327ec032c07100ca009a038c071064201940f3806701da398c03380db00e2079c076905d01e631a405380650642524411b40ed81b6079c0338a7d00e20c84032806701e605640768191011e1d340b681c7021207d46dc416d82da23a46f5416d849e095c6fe410986ca04220acc0db00e20c8403281e700ce03cc6368159161a22d40874159811e10a4084c1e72702295c2cd8a2881db003c06d800d00ca019c05380ed1a0242aa076c1e700ce2c348bc87f681b7079c03380db00ce03cc0f3807102660194190801b1cc6326c0fa8688819f019c94f407183ce019c94c83d480cb003c0f3806701e60034a08834100e20e447dd8f1b0c3e0e8c0678159021201ec0c48065283200649d480ed0032019c0694109801e50440388fbb07223c6c30f815900ce079c1d180cf001a3e446b98341021203ca0acc4b90016020c9ea8dad0b9a48fa084cb0d0ac6191c3df8c6281db0e4c63140cf839e4f54991407180e20eac1a080ec80e30eac21880cf00e204249644071801e0eac0ac8431081a019c079834103ce01f487d80cf02da08bc5258d011a520afc038867d2822003423286f1061a06242e383550aca13dc6e98075093d119608692c8861b05641a083ab0862079c067816d00ce01f487d93b1045f14f4aa4416d80ce43eca81807d101e2c340b3816d0106043432a9063175612740348517045e0c32067c0670cfa033a206c39f081910c61d5834103050eae1a081e700ce03cc1d581328683079c03380f3068210c41a0815903ce019c25892e9014e3e3c23282368963019c72580f286830ccc1a083a4893f01a4559838b17850d1e007816715050d060ac806703ce127c841833f2a0601f41a3815f001202ac089810f08d6059c0b6880d20c6127428b8340868f079c0338a7d068d127e23a80a725d23e3c232d2a522a10e4e32281128307019c0c1415983ce0c840ac84e526e20e4a206c1e707a90ec61b38359143906ae0d58a8480af003c02b81890f1e008a0b4c02702d20ddc1389394831f15ac8f24169804e0ddc138809706ae048c1d8818f026a103425884e502d2138c341822d203231ec532833123ce3e4c2618015079a103c4ff440d831e0ec4013837704e210342328ac10341119634192f518f51036013837704e20ec40c786c50d0631ec206853f1de51036013837704e2063c1d886c50d06)) (q (ReplayFast.packedGroup 6 0x5456844a395421baa211c09708460aec25183108c6b18d42804285850a35d20c8c191090f0d5c24386eb002a41fc53146eb93be0aec4fb40718dba01c40b5816304d64ad46ba8e8d18ad1b9e13880ca80e31b740068067026a0ca419284d700e21be429c854727260d9c02291f30d7901c636e813500ce0ca426b86eb211a003403884f9023605b489780370dcd1baea348ef28dcf019c36e83250652423413886b7045251ec0f2407184e2032c36e8067026a0ca424980708dbb0dcc0b446d58cb24d0a1c2d16d207e0e12301c2710629170600680db0e321b54928451ba25a36c2275ce552746397a00fc01f1bbe13ac74145199d9237d41738d2e8a1732246a74017866215ac8f293971e3651b400b44ef9cd637841688e9689d70b9c68c40fb98b203ec66044a38946117422c8a98894723ec22b8900890f025c53582bb15a511be1ab871d00d10fb604b8aab05762d3216dc9e30e962a3a15dc2bb05b50e762ae81e486fb16ec19184ee86bf04b401142f39c7a37141688e1485770d7c00a809705760bcc528943106e6294a179c357299233fc15dc015012e28c41be82f906be050c1b98357073a1df48118777214a3e84275801522621484243895b001a0d5c96a84bd06fa050c17c84a305e60aec23784c70732005404b83ed25b2288417c80150732025c28d88e72332436c4fd448786fa0be41ab8ffd00d10d7e17c837d002a0e641ab850b0b82146416d869506ee0d7c96a839d1ffa128c26387771446429493990db13fd0b6e1ab82f90a160b6c243451986ae142c898850b05f20df41ab86031ffa1462301c35705f2142c16d801512d1146630185c1002a14641af895e8c07142c1ab91308b830d5c28594c919fd1516a438dba8a330e641bb450b8732139e04b8502897f1f0427d89c088df012c0d944618eca1fd42e042fd85f20bf44ab445f9266267a0bcc1790c050efe27283be87c7117c31e846e87770d9c8a0430b84421952171ca1708c2287a0cfc54514c104262d494a68163098c5da409fa882365a039c55507d201ca03bcc8f18960b4c659407189ae34ea002c6930d2e042403b87068003001404f800114b6005c034807128224a744f740718002001400b806914b6027c0388a591fde0b8c4f74071800a027c0008a5b12c63c4c4c589ee802f000452d8005013e019c00b89ef2822258c0588a5700e229641c781870da60dc4ac985cd06a102c6002954f000a027c0008017033e27ba00bc005013e000452d85190616005c4b1806511de553c52c850701624a6a00bc001000a005c04f42e38002001404f819f94b2296ca088fff12c50006002809f00022a8c002809f033e2e8c955817d0a12019c8e891390e8a275417180651291067e002809f255605f40cf85090776019c82983e323a24b9c3a289d305c6019449a43e3800a027c1dd90532556275c5e088c3212d067e002809f024600045518005013e067c033400592fe28641f18b6b06d200144bf8a1907c62dac2858001086e2a321f1c97f1432142c369869109ce0004546817d0286441c1c592e70ea21d4c5b48747208a10cc5ac84bf1f720f8c88744338a2a414c33c81230e060d5c4114239847210ca0c5c2390e1904ce11c813281e7062c079457d8afa03ca1b6c36d01e5120e24180f286b70d6c07940dd81ba03ca36dca1501e5019e03380f28a7b08e429e46d7847225c2368c23914f910a621480f28d4b08e4444469d84721cc20d8c1b101e51a6e11c872c8d1308e49544417882e03ca342c2391199103620680f286030c04079439b873603ca181c30301e519fe60a80f282bf08e40af467d90a203ca33acf3d01e519965c880f2834f08e40d346618472340231cc2391bd118b611c869a8c4308e44df461f84724c8a306c23923c5182e11c95348c0b08e46bf4603847247d2300c239252517fe64280f285d70bac07945fb847228922fcc23920b917de11c95428be708e47b545f184722eaa06ac23901a917a611c937a8bcf3f0407945cd84724a022e4c2392625171e37580f28b4b08e4a3145a18472522a0c4c18901e5166e11c93b88b0b08e49e44583847247022acc2391e7d154611c93688a9f4c84079454d8472409a2a5c2391f11152611c8f8e80ef01dc07945478be603ca2a1c2391ded09c613880f284e709cc07941cb839603ca0ebc23903ad09d613a80f284df09bc079437386e603ca132c26501e509a613480f284db09b4079426b84d603ca133c26701e5098e13180f2846b08d407941d1847207420e9c23903a5073e11c81ce8a8317c4079453f8472180a29dc2390c090a0614080f284f709ec07945398bf603ca287c5f701e509de13b80f286ef08e41bb40c7818e03ca064c0c901e508ce11980f2869f0d3c07944e7813e139a285cb6d002a296a273c97f1685027e04f8a3287db276464c8a190b422864283869506fa050c17c92d507da0e7425184c70cc61ddc51390a51eee436c532419f82860d940cf838b1745132e1b386c2898701a424fc49f04aa095c6528caf0902311a068c06701a2009a24fcae104b2349c75784811d7910ce53e813284a710cc6c982531a810bb667e8cf905da33d20d4c3330749003e00781a886db003c1b6434f801e0d3a241c00f09051076007841c81bb003c06e447b801e19d2232c00f08f50bd600782f48863) (q (ReplayFast.packedGroup 6 0x3d46118499016e120c1aa405180ae000c056864d0caa1acc35c80a900a208a42c68ea701633dbc18a405180a2053c25d83f929ba3be2056c057044e000c6e6864c81530c8c05481452006047422380a906460514801812d02363cb4aa584e500ae000c2b980ad016240bc0f186591ec102c600686fb246a0d0432640ad8006003405683910c321932056c067205e196c1cb80b08153015c07680a9015a139419181770006003405940a9801a1034272832302ee09bc124822d1a264cfc05494a881db0c8c272817700ae000c006809701da09bc0c4870f1a1503b6272832302ee015c001800d015a02ce116827b011208cc01140ad83960c8c7b784e502ee00340118067006208cc0b6954b00ae000c1ad839701660d5406b80a3015a02dc13d869701da10349c883d70c3a112425d8593027a51441cb8ed70276284415d837b17c223e2076c0ed01e102ce2728177001a05b4119835509f602cc1378249091208b40b0930881db552c2728177001a025c03390d1011a0df41cd813d1706038406b844901da04dc09dcc530d5606aa09bca17143e28745098c0513c503b615d81aa8063015c00184470ae6072c07684e502ee00c409b86372212000209bc4e5001a0dcc0b682f10342124c1a040ed81da04dc67940ed801a04d4ab28679092604ec000872101da18da09dc4d72461015e02b833902630cc4029405782621adc02b816f251e122202bc00d0b5a16dc05b81310b7616fc35b86b500ae124c22381cb251e04e408c95a280af025c033842302ee0034868808d028a0e6c2be8056826316ec2d686b50b6e000c0068131026a19cc2498181016e120c1809565027600046d785db180104ee2ed922682631adc2448263042a04c409bc25b1b1504c666e828319bd034e27283230aba034a070c4e50646003409d93710739034e0f181e48007000c1358053850a366a016c19f0a0e00b41bd81308093025c529954114a900b6aa08968802f37d409b8ec280231afc4c986bc80070cc400b850f0a820034016800301b60044321858701a61c62008c00304e2005c0e180110a1e150402485c118f501260018271002e00b400886030a1e00341c980532301000e00b802d01c21634321827504e218c400186450a8218bc20f8603002231ec3638e0118e637ec6fb810507ca00bc2aa879e802300b4301827504e2005c2a0850f00060044024826b07e5012600686430c8a16341c9862f18e61d747048e01020a154c02482172779012620f8e010c622fd401283eb0f3e37dca1d934f2229004617b802d0006180c0918017038609c42f283570cc61b1c02482e90022521c3b382190fe20384322840b1c022fd43748dfb07d62dfa070c00304d609c41f9405f864e0ca40b3822880bb079c383880e805b000c13582711b8a0a0c6ea400380061b9a008c217290d000e02e805f0c06005c36380110aae070c318826b04ea0384001857724ba163434f859f0f961d6c9cd8c830512329a001c01701c2017402f86030d8e0044318826b04ea068c0ef8ed10c8a155c0018e5719523b2c10b80a1005a041461482b9002a1cda0d1c2891cad038602e805f002e00442ab81b7038609ac1d481c90ec21dd407085791dea4e9c34f83e924ba4d0c32b87270ba2303c72193bd0586085c72440e180be07243af878900ba005c30186c70022070c318827503721a7c92e868308fe077c60b83b701c20f940d141b980be07243b0877500ba005c30186c70022155c31882750b3e14bc2bb83e907ca077c07081a38c8a000c10b8c2a81c33a0461982c3042e3a8a02ec05f002e017430186c70022155c2ca826b04ea07a407081b905e2068a0dcc01703864d0c32b827100221654070822700ce017c341850f24a2017430186c70aae18c4135827500061914a4a82010bde38647488e491d460ea40e485d1037108067298397001a0d5c22d82f511350386301827100221654070822902ce080403383288403180c13880110b2a0384114816704ea09ac363805f03d2155c0d141e98aae1f2c3ad81c9273631d41418c8283471a7c00b8631001a167c2bb82eb0ce604d2070c05f01c104de712857b1945038603380170386180c02e804904d6025c187832502c6394c25d8603024609ac0338335066e140424392b50c4610e4070915280bf0804008405d8386003418186d480a7070c006805d00a608b409b859100be196417541378026001c247868309ca04da024c6b9091e1a0a008c1e91b56161c6fc860304e2019c0088c7b0432521c0b586bb065d004603380170386161c32486030c6209d400686c700061adc10c86832aae0cbc9de81e1092601248b380110345000e0018d7a83d30a4c0f4400385a20b0c64780031cf10b467488003192d0a4e00b864304d6146a0f4c2930c06005c318827104ea019c0f48e1118ee0b441618e331c2e1b1c713800303ce1c1e58684eb82ce0c920f4c2930c06005c287863104d607a43838003050638fc16884ea80070414016856103920ae43af801500051c1e13a8cac85271c1c00b86491c5e005c321864904d63b7c1498e5a8e0f38d400b826b05060a3c72c86451cb91b7650f8957143a3ffc50b407188b6226a00bc0710dba09c418a8cf31a9e0b9c6d986f90ad63d1435b80168847108c23e8da28deb167472946f18662394a376c6eb0256) (ReplayFast.packedGroup 6 0x19c013871500cb019c9698711000656c406a80650a9a4b4c244800301a2062c33082be81ab0ba440680d485d3000cad880650a9a4b4c28540d5873e009c0688003031656c433080650a9a0354a3a856b0baa174c1748f6f10fa0d5427c93e886d756c40334271812e314c1d741d3a79e24f448241b98ade010c0e940cf80ce025c725806704e256c2057c097074e02bc1ba806c815f033c7ee80af012e0e8c1bc836b0c4e06e21b5c0af211106e603395b100d20bdc47389370cce0dac97f8420819f019c07b95b11fba01a405783df2296025c33581b918e217ec2a8849e815f3f741c0869f00ce025c057946f06fa006c0678c6886fb062ca2b40af80ce025c89595b1035e233c28985e126a202bc1be43838bb215bc29d438180ce17a434283de86fb1764124436589ca4dc21a0c1cf03a2002c3b6415f82be0024aaa431b8c92042218cc6e10b72118c2708fd3007615fc4d44317814e0152180c61d0c3203e217ac5e122a6006a175c1c3162d0ba62388fe285a3003426542c384ba114a14ed41105e90a4e2278cca851300fc43042858b5623fa039d57d035d00ae015807285030d941d842778292180213ac541082d03ce1b980f284e3189c036426b98c609ea06ac0d50005092602a806684371b347ce8d1b0366489c34a91108363019c0d842018a7210a20f1c0651765077e2c48938839319b400041b9a986487491e8108835f1c5413b4179854604f600a88e72a9a04f209fc0df0c2a12aa09ec70b012e04fc10a84732a06181c895813d20de13e429684b3035e0de418b870b002a0e640f18068827b005409e8950827f085467f8419002a540c4ad410998d20a0207dc0b7083601d206ec1090c5d035e06b88cf01ba005ca7a80fa81ff28441b48b4681f72d1c50880eb86d2116a06ec46701b9035e06b801701d645ec5a240eb81ae233c00b8b4701ae005ca7a8b4912322a143e7817d1421039e07d8101020a30da06bc0d708ce025c03385cd0c4212bc1ec85251986110c2ef95b10caa14ec2b78e4a81af119c06b80dd80ce173431084af2805035e467846729ea025c06e80e701d602aca1686db1ef6035a075c01729ea2d2400b8a85002e233c13a8609168e209c50840e78392077a06ec01708ce3e1406e85cd0b3618841ec8cc301cd037606e928f1f0a005c23380e782f2246206ec8cf08ce53d404b81c1015603ac07385a90b76087c06e80ff09a61a0c9638dd681ff03ac02d942d012e105432f8397216e149a073d42d2af1005e00b82a30429035e07f84f50a55005e07394f50402097400b80d72a06119ca7a917b225600541cc811704e2018c09e8f171469039e2338017040202ac6e7912b22f62c7ca7a80e7019200f42e686211e8604fa073c467002e08040558dcf0c0e44ac8bd80e710522c7ca7a8097043604fc26f814502e21f1c3419048827f00541cc8271027a3cac51a413d802a0e6409e84c0802f0a5c10094f504ba005c39594f50402097413583cb0732119c142868d03721824a8887fb035604fc68b8248850b53d4100825d002e33fa09fc13f09a21e4200bc467234e13d4135869f07b208041cc94f50c620a142dd8915072e52a413392e9002d0a1600a829d13f509d623381b884e31f744a8413d827a27c2135c467088213d4976425d87320e0412dc3830981092600a895a8403233c8bd8200842b0054473420188ce53d4100821509be149c30384f922d609241bc84df00d200540a38a3925fe2ac47e2424988ce181c00a94f514be10945244215842a00542e182a311e1085610094f50b86005415188d111ea0c641c183ef25fe1fec752892e8403170ca7141e988ce345a0f1c7571b79077e04b95b118d107262ec85630a7506e62228443095e3c820bcc179187230aa0dbca1b00f22d8a0a6c605029a068e62f82591b5d068687193d482f330e45c3414d82f2172401c8007029a17a20bcc6f90a7d053637c85f10be614f412e4149843a572209ec68d063200544f9839907064bfc83880691fba0c42059c0b30c1904ee21785dc826f0cfc0bc40ed8bee0442059c515034d02a617b8c7a80af019c97b8b44809b0f3400a8ad914c644e456d40319cee3a3a014c04d0051004e0098057064600c47b792f32afd015e0098057002a0aec15289ee80af198c04b835700ce04dc02b8311133e1bbc5ab867916ca3d8c1bc834d18a5015e03380b312de004c4db813700ae000c1ab8dab1b5e1c74319899d1b6219cc33c80ed015102ce09b80670cc60494059841319e504de03380131432015c001812d9b5618f46d740ed812e198c006835701da0c444cf8b650dde04945ab91890cf61d440a6929107d903b6331800d06ae142405989b712de268c38e899d0cf605344cd845101be148435587b7094a485479140b386ae0c6c09290511e4a2a42056c96f0153269421b89a280a7025c1ab8957142e287c0a48a1c80a3025c1ab801505760c444a884c1029227ca009c3730026072c2b9826f04c6019c054863100060034028804b026a02b427e805319bd02b600a82bb13c1014e6768c3f03760f2467440518026098c033839700a5004e0548057000602b435c86b30caa19340288013003202cc001864d0caa460411480ed01eb0ce418a40ed84f617fc99f40b3801600640098067001a047409a9565023219cc025867b29ba))))) (q (q (q (ReplayFast.packedGroup 6 0x9aa070c097251e11f41018edd0c7a3b62069c37704ee1be4ad88d78816f00f4191921f028e05140098f6f029a1222054c02700ff0ac401e92350972090c349921b0b760764191800d046e01fc054835b06cd02a604b827508ed01fe2dd832306ee05340708226807b0c8c01e807f2431022637e8f4880ff01fc01e86931de60764191808d0126022405b92330d7e08840548390816f1a5400680970d6219e437d80f90df204e408d85db0c9a11f41a7407f807a1a4c77981d90646003405b808900fe05b406986b1287240bc2b9849301f60eba069c3230d7e088463d40b7807a0c8c90c403d807a0c8c17885b709ca1b040bb921700261a6c4c8403d807a0c8c91a83bd02d21394360800d011201fc0c5816d04d60ccc8b583a500eb0ddc009403d864600341de923502d21394360803d00ea01fc0b0818b02da02dc05380a3035a35c400940b7873e01d619182f10b6e00340ec83bd09ca1b0491a80b700ea19cc1b2826f01a6089205bc32305e216dc00681d9077a02dc27286c1246a200c2498365002606140528eee877b139419186c124e60cb49c99235012e0ef40468089031611f409c8203023a36121ded27309ca0c8c360832d27264b1c1b9814d13210ede10e869c87633de490e84c300cd0ebe09784d902ed0ea65fe83a88093043c56f839a805b01241ab845b012e00b436e418183d608140c043a98d06236449f93f1125d056e0ad84a2830b061c0a3800d0b3206147c9841d07aa0cc41a34353825601a2010c015004211bc1a9439d89fa00541ce405580aa415c3448e40873b0aec1ce89508747255c03c899e86bf0dcc0fec2dd074615947c186831e8a1a040fe83a8825f04bc1af41fd88fe07f469481e713ca0e9e6f383b91d2107f603383dd0b7a09140fe83a687530e8c341847f07ee49747c1925f1efe0f740f383a700ce307404994c713210e9e6f38c171d210e8e6c48565000612247a286fb0bcd0e7e046933e83bf00fc2b481d680b7016c202843507b50346068801503bd0e760948068873723e415d891887330be417f8a1a8727025c00a82bb13e20c441de8a908703025c50b80571439096604b8b6300ae2dba125c24b04b20e043a44391812e11f410184ee871f025c03c85310c1d0e360ed8486839f415c02a402b84b2095411f8ebf1cca0534775802b00860ce40fd402b84b2095475f87431d9e0534775823f1cca075c0e7856906723b9473f82c71d4205241088c31005638e209ec13d11e90e2e67f8b4487030e0464682c519290e0616f82d319150df6125821107020df471b828b1d890e06696828b1a110df61698e13051639d21bac21f0bf10d96013837686a7025c5458a8f13c64afc034434f87c60002068c0d111e906560878adf03be0aec0ca42fb9a9e367ca6b8be7222e36aa174cad3002a280209bc6d306660ce409b41d989ca0762159c5df09060d9c24c41d98646076200ec51309ba025c0ec801d0ce20d3a144c2b3056a24620e0c1bd0382006a06dcf1b0e36174c06d413f871a04fa062c655018a1942126cbef16e5091617c82fb05fe2b5a0c9c193168108ee7268e00841f01dc1268eeb03f739fc1698d3483f3390c68782d31cd1077e0688924832b0344483418183f2083c5f440ab89ba1a540c0828903161004288823b048a13dc91381df1f3a3ef40fd8195012e0ba413e8f3501560d4c56f87c283174a3c0c54353832a07ec7de8858815710f40558f5685d31004288823b048a06041448d6709ee13e40fd80971f0a0d4a144c23b080213dc7ce81fb012e042400d80a71dde0d0c8614245812e218a11dc401032a13dc309922683f73f740fd81951f6e060434a95591c8e0914343419b8f3210b20c0c6952ab2025c0068bb1282a13740ca86e3153e066c1748bb1032a06042ef85810c5207ee234876483371a5410f85ad0b6e1b641a6801b03f6103a0c0d4151762003404b819b043e16b42db840f0302177c2e9801a830300345d8819b0b6e08eca0a821f0dc6065426e8097030240941a183648337066c5d88195012e1b649138f550b8a270c29b81090036152414486da83371a540ca8bb10b6a16ac006819b0476103c0fd85bf09ba1b8c54f809705d3006c174827c86cb2a7c00d41d383a60d743d541959f7a0654aa6821512310656151919701ee53d47de87ab01e2065436f809701fe3332174d4ad104a2ec20cac4dd001a086c7de8b4681a30ba41ab821511ce01e41b2837501a223e4491871d071624bc88c882281a30ba4473836500f214241ab806706e224148e8817d0e8a03440ca437585d2239c1b2807906ea0dc448292e712990dd6174821511ce01e447c92e712410d9617488e700f244e447e43559242005447842e9812e1c2c62988ec856f177c32642b186420d9436b8066853719245f8424984920ac415a8b5884932b4415b8af283172304362402b82060a6c015418388ba239a068c3cf146d01f66f38e090d463802032c07d0bb2019c068853b0ad615bc03280d58672032a032c07d0bb2019c068853b0ade019472540d180fa03440138bf101a9034603e85d904920dc400485f501a2035603284b081a3075c033407d80fa01940c1407d81a2019403385a5007201f4adb81170c7211ac9ea407d80ce034403e80670b4a002c2b7818b0a7617541c781872bb501f603e95b681a3) (ReplayFast.packedGroup 6 0x17c04e8e8d009100b6028802f007a014c00a80110059014e00683c680a300bc6868079001a00f41e38a1d012e0044171403d805e004404b835708b60144029807505ee01ec041803d1499020e1ab845b012e13140418a5506fe1cfa041c35708b6460c0cf829706e501ee4b0895f06c625a203ac011026a01441ab802f08b60bf4691405386ae00bc22d8011012e0e8c0349247142d014600884fd06ae00bc22d809700a225844af896905fa0d5c1b1405186ae116c04b8129147e00f60fb8a44805f00440178135073a33ca017c03d00ea1bac008808306ee00bc6a780ad19e60b9c0288052805f000c6d787c91ea2098c6cf8c5f1aea02a415a802e80eb006405b905319e60ddc00982631b660b7c1698d8b1b02084437840198032414c03a850a803300446a781e709ae11fc00c403d89ae11fc008807b007a079c05b8d4f003300646cf939306ee0ee205bc0111142010c08e8d81016e172400940b79b660b1c6c582111ac60a2ca82403d80f600440568e312a4e00f2056c011015a4bcc1928446815b004419282dc8107135c00886790a2a4e4c99387c9019501ee99c801120a6005404b80ad133d01c60218dc080db2a44157817916ba287495e89a280c30adc13e403d864a1afa014c0cf00ce3f74014809729320742014c06700521a1401e85fb07be1bfa01ec627012e00a42b9856f00ce01b4ad883b08053019429a8067012e00a418b87d08053019c04b8c688033125424893270195004601e801106620ce437a4011802200a42b9803d03a2000c13187c91ea2006435b812d068901361ab919708b500a600880190d6e0c8401e8029062a048c0b38190805300a400c8321007a0d5c8cb807080531394006802908f6018407b801100321adc1908663007a01ec0418f510f9215cc0e8945904c6001c0ee80bf009a2f2405b82830006038471440b7816e07d40f98c0c817f00f400894591ea21acc05240b797ee083470640a5aab2043ca5781a08107006419084e5001a00a423d803d012e020c174847902b61baa041c011003200a403d8321001a139423d803d0d6e521c052823b059e2fe203dc00d005201840088019064200f454a808300f605b4090834706ee000c0c4823304d500a6030801902ce004401e952702461adc359832109ca00a4a4391eb090e02961c6823b1812081c71a402986420ddc0b38011007a549c35b84e500520c840088663007a01340b3952709ca521c9644029800603dc0a883571f26558c12f948706660234315845b0392381c71d8c331dd22fcc014408d928209aa030c00d0022023468d80190cf20c8401e84e506e617a4052847b016e1bb403040b785ee071c05b80bf002a04ac5af8d65151102fe1cb82c303b6151205bc397290e0bb2052c011007a0dcc2f486b70cf20c8409192c703ba0174030c00d00220c8401e809705d2346c33c8357090e3e4c12f806108b60de44fc8a0913fe27f426386910a0a112c155408d80221be433c8019064200f4272808d00020dcc2f480a51c82152c6bc40a5801a11ec1cb94bd05524eca046c0110ce219dc01e800d245245a418686f30df21bec19a833306e617a41358501014a177203fc00304f50066008803d003205bca9384468033004401e8a95088d00460088067007a0c8435f85f92ae61a4c12080670d7e17e463d4011802200640654011807a01fc00892f50032142a03fc339066200f487f401980fe0234198834d06ee098c01e87c91ea2000c00c80f701864a3c5f080bf000203f405b828927b1030e00c808d007a1f24272801125ea127407d80c281fb0d5c03840fb807a1f2403f837704c63d4400180bf8c620d1200cc07f011a0cf419d8377007a1f2400184e5012e02fc07d80112b86193432a92f5003204ec31a40fb86620ddc13190fe817f01fc0468331069a0ddc01e8263000243fc03f8377000600f47a887c904c603ec07e811b005e36ba046c07f06ee098c01e87c91ea2000c04680bf1c621afc00881670d2e1a5400082a701a2043c7a780fb01fa038408dccb10c7a32b207ece650c7a398207dcecf0c7a3b32070c02f01a70a0c71c40bf811a00f43e484e5093a02fc061ce2d049102fe03f837704c600f43e48f510167000c0fc8077016607ec0178d3105a639e2017c02f014202fc11840b38142000c7758ed31a6e030c118408d80fe0ddc131803d0f923d440018631011a38c4059408d80fe0ddc0018867007a004435f800d09ca06cc31882630f923d4404680b383f201dc054cd9f037636ba046c377000619347a8948f0086059c29a94d30152023406840a98caa025c07b847726ba2b7a046d4af01f901fe01e808d0da60dcc03f83310666007c0598c4c80ff0dcc054807f069a0aa400040b78576096a054c6d3007a0dc404b835705d202a41a68f930dd611e400a871d27b210cc56840a98662032a03fc0a9001a139410d90eb007a0dcc24b807f04fe1b3c15e833906623b1c62695b1034e0efc14a93b280ff003424b83730152139410d8371016e56c40d38661077e007c198851900fe0b0a05bc3731af202a601e808d9ea20dcc2a883410bf6083c36881f880ff00541ab806903561f6c5a4403d89ca0c8c01e807f0d7e3ea40ba82211b1101fe01e832300fe02a405b808d0126034c0018013232e000407084890cba0ce4198855b1a26)) (q (ReplayFast.packedGroup 6 0x1f12010c0031c95007e001806e8033000c6c84013800600fc0eb8535062e027a008c0030e01003e00182528013112c1c24007830207ac0038bfb17d9001e1038820800700dc003805101ee002400980190246000c137800f0022051c0b8912709b21e0c7c9837306621a0c059400f8012019c003800f003e012460e8410803f003c0048067003e30746c5401f8012004c033801e801f00240098067001e0ca400fc3950059003e004806700bd000e00c80130012019c028800d012e0d5c00f8003002a116c0928353005e10741d14003803e004c028800900a6031c00680c9039a00640918067006e0e64001832900b605c40ac84d9001d007e009800900ce007a00cc0130012019c00c801fa32e00b2001c051000e39240048003006e0a1c664806700a60d7c085822d011a369c4724019802600640048067073233cc00180210062007c750832902c605acab18e8d01a500c6009800900ce0e6401b8c190652058c0b595631d1a00961418c088043004c00c800900ce0e64679818706e60144003800d012e3924194816302d60a747c995631d1a0cdc707828f175e399a00fc0130012019c1b9805101ee00341438021003e0ca40b1816b053a3e4cab1868306623a341418c7904de0bca00fc00900ce0e64664801f192d00860508025017a08c200fc009006e09bc7af835f1ba227ea007c0510026002400683732ac605fc1988683001e072c00f4019802600240338007012e0d5c00a845b0db200640db82ff005e348c01083790e361a647798172805f004c004806721c60ca2010c00900ce004c04b835708b6005400c81b705fe1dfa00cc04d002700240338051006e0084008802f0d2a1b6438c801319e604d482b908d09ae460498d8d6309760e3400c826f06dd004e0048067004201241988d8105a60b146d98d8b0026016a010c00906e600240338031004201544f18a910cd20e4a02ac00900ce00c415d8373070100c6018800900ce139a018c0150012019c02b803106e62a42018d10100120054033837304b1002603a800900b21684029402193e20aec50d400980ee00c41988049067601d41bb86d300a2001c00680590dfa1be46268ec70112468402a856f212a002400580db1a22454c0a58021058500c603a807706ee068c37c8007006101de0328077034501ee033806503450146028803718be2f9c03d810301a202741cd407b800e56d4033405180fe01ec0288011006e56c41b9868308fe020c18a80a90d8e49442b282fa81530144008868309b201ec04b8315061e24aa041cd3d00ff001c09880cb00f756c4137405186d6014203ac00701764b4c03a4051800e014403d826f25a602ea03dd395062a0cc402fc0490651014682b8eee806f014401b82dd00a200dc02f844680ef01dc03392d300b3001c05d403780b2539401b807780ce01d6003843a806f001c03a80370662012419782171ca500de02c94e5006e0c5203ac011064e001c10b8d2080b3016462f4053800e01fa01bc03702ce0ca40038067029210ea01bc167000e00dc033831f2b9201d201bc07702ce00dc03d8f67211a04d4016811909ae1a5435e84bb07f6014a03dc167064a001c10e807e80ef059c4608077063e01ea03fcc4d00fd01ee09a802d00920e5400c40779182059c00384eb00ce01d62a68c4c80bf4bcc9ca405980a202d40038c4d00b1016e1928011064d016602880b5000e01fa028c059007201440ea8533277a315a02cc0071ae9014600380511ae901562d281a280a30a0c1098d62807b08745bc403183f208fc03b4027834a040c1d64007804e0dcc003402b8c9a18dc0004007800e009c03383330092098c19c802b06521222015c007004e019c19980490652009c19980670092098c0fe802b0d06123c24a800708fe30741d083a6800f0ccc013806700920ce4131803d000e52f402c814700a9001e199802700ce0124015868309b2497401e8c0b00620c9c0038051044608cc134800d025e3e4c8af819480b30ccc0138067009200ac34184d924ba00f4605800700a20ce4131800306ae52f425d80552346116c0f189ad00b6194442c405580ce0dec13880570499001e199802700ce0124015868309b2497401e8c0b00620c9c119833f04d2003410b81e5000e01640da819480a30ccc0138067009200ac34184d924ba00f4605803104c6017c0284031804e019c01583330092497419c826303fa00c4a1c824519f6215201ec02700ce00ac19980490d06136419c8263012e479c78d83f7007a12246f183a102460ba41c78486807b009c033802b0666479c1fb84b900921a0c26c826304d200f4028c0270672098c18a4027804e00ac02886fb026d01461bb802780ca0144013814d1af1014602a8051029a029c2a580f480ab009c0a68d79004e0dc4a3a8474804f009c6bc80270672007c053854a80a7088c04d40278056019c0298375004e160c02a40278c9a009a02ac02b00ce01d430f805480eb01d40158339066620a413c837c80eb00ac02980670bf6150c18e81ce80ab019c7c281a280a706a401540518056014402980670672015435f860b04950156015805100ce0c7c368405380ce3d440ef89c480a300ac19c8067003e37cc6bc402b81aa098c015854300aa0dda015c0d504c6057c01580d5067220a403b4049869a00b201ec32902ce) (q (ReplayFast.packedGroup 6 0x2c3411480ae803f007c2b780550a1d00b6133802d0a75007e23386070d5e36fc00f405180ca2662016c1c30a261a9200fc4670276038200ec79b04aa0342009c00f0026068a003c007003a04f402c401d805a070c0088679001a16ec17580610caa0c0402480b7003a007c46080510bc611da028d21d07a500760e1800d00220bac18085bb0caa19dc094801d1fea11da016c1c30022001c024802d152a0874021402d80ca070c01b8049002200340678677001200b42dd82eb039604a403080b701ba162c00f84bb023e179c11980a1039a0e5a016c1c3006e003400886770ce202bc01680510b4e120a028c0610c9a20442c680b6805b01941928007805a070c00681490022001c028806b00ae03dc142806101f1001e03281c3001a001c0a480af002219dc3388009152a09ac05885b901fa020404580ef277605340b281b11846016412e807f1a8502c60e18011152a02c2035c1490386004433b80b500a21acc02b810303aa002c7b7806b0179040e0e1805100ae0044359826b00d7178c03281c30bce004433b867109061394004800d00d602841cb814709760acc1eb864a80d73bcc0854051829213940e180110cf24dc4057816f2a4e4b1c0f081fe805b05240e180110cee003401640078292070c0088677001a001c016c0cf0092549c0ea8a9500160efc9ea810e800f178c0328919029202bc27281c3002219c4016805101c201ac058800702de015c08594870205042e09281708207042c9fd8beb05962f4a003c065029200b40e18051016202bc48c80e100d6139400886790ce24b1c0c9800700ae3bcc0ee810b27f62f5a003d3711856078408180068163070c008867908122e3c0e180b10021014603280af0386004400680b50b7203f40a593bb00a201ec02c87ab00fe32e20a6c17b0905052e032800d01fa02bc33c814b25e64b1c0cb81dd0216001c9fd8163035a1eac65c414b89ca05c408f8314805b05240e180110cee549c0ea8a9502de015c01687c923221892016c065038600440a49527152a19dc0ea800b1ede02bc48c802d01c1052600681c30b760184232413f80ca287c03c8b668087362c02c804305aa353a021c05905ae01640068cf3211a415c0218023023a0b046c0413d827a362c16a82d905ae353c6d9952719e504f60328324827736ac6d183e51b3d04ce09f84f1026504de0be85090a46067425284a9258a1472099c0df027e577424584ed0eaa129c0cd408789aa021c8e9413180ca0e2a046c6d3011904be7ee806529ea02740708131025e2cf4032802901560a4c5a2413180ca04ac04e8069150a0194a8180ab168a447c4cc412f80ca2a12096c0651e5504ae0328a108167003405940ff80ca2d0a07ac0650e69038667280651659033e23581c301a61942057c065154227ea052c4ad03c100b6035802c80bb02fc06186bc8097019400a80fe805b304c5ea82cb00a50026006800904361a540558b2922120d3430d861700ba3fd491886c10b76190c016804b014a04d424480f51e16030a052c6c1005a3d8405284890bd60122052c6c11c62062c0b7405d869a44240048695001a017435e81b30b76190c1a1801b01c2030a02ec059001a002410d804b069a442459480ab0256017409a83151bda145c1a48d2080bb0c8c35b800d0012086c5949197069a012c09580cf0d2a017461394ad0316029202ec065001a002410d834d009604aca43831500ba02bc566412b8686359c0c7801a819f019407881d3197e0b2c1648cb52a4e32e2057c35d15d101fe03f82c905c207bc63f92f319d501fe69c82c905c2354c9798cdc801304b40068009052e04aa004c009025a02ac5cd835d025a135c17c80830d7201fc337806880132ca436c84d700d23e741bc812d09c2139426b84bd001a002468d80af025604d41ac80ce801304bc1ae8b7f0a0a26ec0048b8a825f0be47fe412d89c2139426b84bd0d2a02ac8cb86d9138204b402c8065026604bc5988b392076265a097c131025d04ce032845e8263019436c813116961ef4544413180ca0da481d8956825f01944d18b6516ba2d4c2828008825b1a54aac86170c36479c0068d1b0cfe02dc13f805b06861b3a095c1c31a360042094c30300c20d9a092c145057d01ee0328a1100f2140a03bc0650501019e0328f0d08ae3392032c07b00ce20a4032807680cf019c091c055001d048645e80ba8007000c4ca40618006018208dc0030e9d046600181c08217000c0f64109800626a2081c003063503f6001831881f7000c17a40c18006030207bc0030a9d0016001800481eb000c11c40e1800604ca06dc00306d9035600186da81a7000c21840d180061e5a067c0030781030e001867c817f000c33a40bd8006393a05bc003048d01ce0018072816b000c27f40b3800608ba057c003292502b600192ac8153000c0d740a1800642da04ac0030129027e0018702812f000c6c6408d80061c1200dc0030035022600183508107000c745407f80063b0203bc0030b62019a03ac01500f22d32037c1450045017e0018d8e80b7000c04f40598006365a02bc0030d6e1c0202ac0030e4900a602a802900ae02ac1aa40579232005409e4055842a02bc48c405380063092028c0030f52013c07781c4809b000c71040498006042201bc00304f900c61ee832c805f1614132402d8aca) (ReplayFast.packedGroup 6 0x531c037403d802a03f201dc0430afa04e2015c16b002a45f4085402388a2184406f8136800b005c0238575271a487401e867923e200ac6e081bd000a008c7a084d5007601741f8809f1e5d00f60158023023d00ae01585751e8248740de80170f9216bc06d402b9e8215d490e81bd002e036c023938d09aa00f4011803b0f9208ac2c7858d029a45bc01581c31d3a0002015d16f0055017600b84d5037a3db49938200807b005c33c80050d85008e01d8047243a3d042ba938d007a42540de8017259e459c7b780f3004500f60238575271a1b1c02e403b807600f40338575243a3d049c680930655019e01e84030076005c03986c70ae2461c1e4808f01260ffc82980af00fa070c0948607004e019c6fd407d802e023c06a4073807a100c00b80110a8e14e40e18dbf2182425c26c808f01260ffc0b380af01fe181c098802700fa019e74c82051db100f601d81090a2a00f403191f10cc619e409891bf003d00f686083f50076005c29c938d1b7e00f403386c70cf201cc0a68d3f010501ce33c811e80cf019c26a849b001a005c29c8547023e05541dd406789aa4c9c63d403d8806005c2ba921d1e824d8426a80670a8e01cc01e80e3029a03fe33c82d081c7005c0e18607004e3a6204fc155212901ce00b806704ce09cc7a0803b012201ca033cf4100ce02443e44067a6c2487420186070caa009c6d1405d8da6027a00bc01700b9015603380e301b9005e02a801681db093c6a240d3849e3522067c24f1a8d005e00b81a2811b001c0984017802e1a94ada407789d2040a02ec0170119009e02e801502c2060c016402188aa03fc00a8102802f005c03b81a2803b195401640178a2a048c01085130dee007404c95b1017e038404c921d089256d45f880170ca6166c2de81b9004e01a200bd5b50b06005a05fc45902c1007609186f70042144c02a95b517e2001c09880bf019e166c10e801c819f56d422480ec817f1544091406780ce0582010c02104aa0162010c02100b620a40914021834602fc28985150dee32acada8021053648745f8856f195a32a40038471026203843cd83e9076e2f3205fc299013101de091807710521bdc05d407782464b4c008405781ca0382021c07700b1001e003811900860484359814f001a19e402b9235022602fa02bc099026a33cc1518158800f046402180570caa053c00381210cf221ac08680e1246e0442021c14f000e04640908679008621ac0709237019e16ec48a810d0221033e00380cf017d010e0a780070232048402180bf295a02bc053933f2031010e0a78119001a16ec175865501a611dc90d8042829f046409081230c0a068a02ad2d300a9048600881198386048c969815f2b69033e08c80cf001200443388677046a20a424183ab2762193408693a100c1044e0e180110ce219dc0038235046620a424183ab267e01842c6864c82234b7c5f3410f9b4619046d540ff88aa28b207cc22d1ba202ba077cda30c7e36ba073c01500f5014e029820d003103760b1816081a3034400a8a3c81af05b404440cd8706099a062c05317ba0b345f240c18226039c04c40b9821e2b7c04c40b7824210ea04bc05f012e0f9400c40a388e20382050c3d101c1026e2ca85972abe038204cc21501f101ae26d80e080bb03f407c845d01fd013e06e801513d1012e4db80351056028201bcea5172d00d6156808a805b28cc00a80fe803f256c00a8050802f2cfc082958d19a9002e521801501dd000e00f94b50006005ca7a8467280612bc26e84df0c5a04c403485e30096165409e80b71886199c34685cf00a2049c09540038016000c00d4029817228da005c00b0052000c06b8036801700a497685110a26000c23385c32a06002c48a8037002e00b2005d50325da13d423390410b86013c01a8029037a000c32a8651018a04442b4843d09ba094425d95790016053a027d2ed09ea119c027844107b20172027c04f00bb00e401a800308ce0c2c04d9503013100d69768511243a119c1e884db240e4a3c2034029a5da144490e84f5005246e46899206805300a42e1917b00ea04c2014c4670052000c1858034805300a441492ed0b8613e427b94f500d500a6414803f2b62033405181e908ce4bb427a8441096a12dc257802901821444289800326fe19540b785bb00b905be2b48f5b043e1a0c6af4075825a05aa032c06500e905b603283a28173019405c416b80ca06aa0b4c0650621059603282da82c70194279416180ca140a0adc065098105660328ba082a30194350414d80ca30720a5c0650f2505260328304828f01943d5413d80ca36f2094c065064d0496032881c823f0194194410b80ca2d22081c065167903f60328b4081f3019448c40ef80ca2d5206ec065150d03460328b4c817b01945ab40b780ca2d1a05ac065133d02c603289a48143019450c409580ca2a2a045c06515190226032896e810301941cb407f80ca2d62036c06516cd012e00184670ca900b6032813129ea01b4034878b00a1007e233801e8007119c0018643003f14b429584af19b1000e00f84670ca64bb427a800300c24e748c04003a5da144c27c84f7003e01fc23386530c3a174ca1580e10c0e530c001856f005a2e1403284670c0e53d403580951a2e170c506804b05fa45ec9a283a880ff06fc0de806080d701941cb808880c3)))) (q (q (ReplayFast.packedGroup 6 0x64008806f00364a3c012406f83ce01d445e806e80eb00640128011251e02a2012c011005e00945ed401180222f9c01781f31ac501ce05393a480230044037c02f15ed00460088039805e4daa008c03900321e1c57a801100520164036cdaf0dca36ca017c01900de00642c381e71e9e006405c806d03ce00bc95a406f8b0e079c9de406d83ce0a42029cbcf00ad00664b980531bfe0062029c01900de079c029806d277e02e2036c1e7007e5164062820d1b520b346be401980da01e403988c100ea006403e81f500f6357203ecda500f71b94008802880f301cc01c81e728fd01be03681e70b3a01cc460803900ea51fc03740759ac207d46d4406f80da079c037859d0cc6079c3e4801900e600e403a8da51b3a1b94014807919d64a2c5774079823a4e1a03ac01903ea313c6ab8d5d0dca17b423f8481141a0a32037c1e7007e0754299806f00ea01ce039820d0abd01d629b8533014901ce6ad81f317c501be03681e700de4ef414682e5003301340fa801880df059c7b4406d83ce01b4105842703ea3552036cd87041207c45f193bb1ab5019e1f1864f0059015602a802c80cb045c04c4057822a026202ac0a301310036006809880a311ac04c404f821a0262025c0850131011e07480988087031c04c403d81920262013c075004d00ee0698018806f033c02f4035816e56d2015c01701ed008e00b853a8043005c29f401f87ba0f0a00ac5bd01c1003604880e08007000c230400b86c20162004c5bf01c1000600a801f00160024000812f08da345a000c01f00120034ab18001083e002ca818099002a042c0108813053e1ff4057879901ca038423680930c0e36da006c16b0002002c00480150216185401088148013002401e807902d5002600a80fd0002037c0a1800b002a562c01b81310012042a005c00d00590006006802d00020384011802b006a0344032800b009e4f7c21b84c9011a00a201ac01f04c202bc27181db01ce020403392548057008c00080e1002a00ac25f803500f600540238094806b007c13080af097e054c098402b80460344032804f001244fc4d5813080030034015803500760004001800a807700d41ee800d002a04bc01640358056003401d8035099a131c0988009172d00d6015803b006a003400a804b012a2e5c0048131227e1d4c3d780150e9645dc02180bc80971424015803b006a003400a851f0f6e3cec89f808b0012011e098801502ca4bdc0348043816600a201dc035002a01b40ad84c7210900d600a809d027d00ae01580e702d64eb401e402b801a1c2c0008023802a008a010c6c90d9600a400b85c6803f008404e80470042039c00a801f001a1c2c00080238006040a00fc01f0c2a003438580010d220e2438987fb0ffa1ebc3cc802b0052005c0e18035000e04c40118f04806b44ac8928057013100ae38580eb0043008401580ab09ba14a42898029006a05aa01bc615026500d600a9139021500ae010800d002a00ac0148035136e035c05a8125070e44e489f8f2901623cec03487b7076a331c07040358052005495891b7012900ae003802c804300d4010813102a2026406c8015028644fcac58753016a40f40154021806a008400b8131001a005404581690112070c011911a806b008400b800d002a00d42f1808a806b008400b800d070e178c098801500950086098800d002a00a40108099007626dc01a8143227e471406c958b0ea600dc03f403b8042005401d800301e2051c662403b804202640b580d9005204c400a81432b1602d40a484d118a100860148131002a00840a890d501ad00860148131002a008404491c50ef100860968130801b0084006831302610036021800d002a02ac0b5803b00aa026201dc051004200347db806f064648b48688145007501be021800d0156019c04084dd015e076c92a405585de042a028c00d01560084021801500a201a4044815b098a050434890fd0ff21fec2d1903d208a1e446018307079602bc02a80e107c2055a02ac7f90b46300c1d9850d09ba01542df8eb101310146021800d0156019c00a806f26621d64400805080df02ac00a80828043010c006801500420384039807d026202ac0b5806f010745f4058406f8156133ca46806e80fb0084070868f0d3e01cc021816b227e1d4c3d7814d20d501ce3b4800c80bb4cdc18a4021801a14442e5808300ba010c03e8379001a02ac098868f00e600a42698511013205ac0a1913f0ea61ebcad7801f0cd20bfc06c817d002a1a9c354809b09420084a8b810281070174021800d015604c434780af061232ec0b5407d808601f41c3816a80fb01cc014800d06d21a2a02ec00d0a22010c00a805c80e73a6c006406f8ea61fec89f90fd02b5019e1c4838702b5017631885cb282e03c40a3814b0c56335a021c043054e026202ac127098a05043fc87fb0b4640f4564848502ba055c8438663076631ac0574047802a042a021c00d266a00342e180e1013a010c0988fb7008e01da028d0fd0215011e0148015054202bc085898d0d962104028404381c202740218597099a1a3c3ec82ff0d59010e34f8ff121fa04f2015c4d12541008e3318010801b039c00a802b02d60e1c01e85090f6a3f6c011910d1e520264070913f1e761edc83a852120e6007c0818069001a04c42248055097a0f4404386950976) (ReplayFast.packedGroup 4 0x7400c8d9f0ac20f9c0198be70572088c08d4019878a00f400c40139b4608840e58be707ce0f146cf400d800600b46d18011002602bc007850f003a008c032801902760032011cda3003a00b4009800f0a1e0044057865304da00f46ba8023050600346b1819900a5008e1e2813a803b041c080810517ce2e646624003821e368c001863b1b61000e00e8da3230a03743188131004e02b42c08f532712000c006804700ad000e22e845500ee000c0b0401d81de00a408780250c624e5c2fe85d7026200a400e8da301ba10fc01180a0804b01642b1856500d9008e098801d1b46008622b8160803b368c303852b0a5a13d4257806b0b2e11346d5807700d210fc33385811b6615940014001800204aa00cc065001a012c1e24013821e0072007c00f00b64ba42fb80c0801f003c00c81a30176029c2ac842b00ce0054016400f803200bc009843b001e176401080230b660092009c013005e005c066856f2b6a00fc1e28035047a016201acd6b07ca0f9c6b7859b17b500be00b805f006e095c11e8da1019a35b2012c56d0076025c1f280ec803302bc008c1e7003200bc012806329aa00440f98d59020e2094032401180320094a6a803900e2079c01781f3009a33740088d5d0c9222f4627818d01e9004600c801103ce00d42f280c2804b)) (q (ReplayFast.packedGroup 3 0x19a003c007000a00242b8805d07890026002850b000f00340048045193a001400380430091001e64e8006801b0114248801e8013011464e8007008a0f14299801f091a0ff40188c9d23e200140048051000a006c07d80310696032a004c02d0052012402780f900c2521c006813100120162006c3231d4d00262cb945c800f0014024801b008201ca002c0050002003401440038002000c3b2800d0052001c004802c801b0d7402c4009801a000c008810f001202ba006c0030eca368c00680210059003600187651b4602fc008800f015e19942dd80190275000e0068003005a368c0078011015e199400a80131a9e) (q (ReplayFast.packedGroup 2 0x2bc0038017000a00240304017801a367a003cd9f000e159c032803d0789002600380090332015a006c3b3002e368c00c8111001a36c200cc011015e0ecc0888001023608641478d62802f112400140098012006200ac0550005002e00b800b0051004e090802c801f00ac016400d8c8e00b2004c56d0ace) (ReplayFast.packedGroup 1 0x3054a0002001c00105460164000811b1146001400988c1001e013c0014005802a0004005800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31349 : (runProg 6 (evenMask 217) (s31349,get4 s31349 0) p31349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h38 h64 h78 h80 h87 h88 h90 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u24 := (R (R (R (R (R Z7342 u16 16) u64 64) u80 80) u88 88) u128 128)
  have good : Claims4 f s31349 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1002 24),(R Z5083 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1877,Z6800,Z1877,Z1877⟩,⟨(R Z2783 u102 102),(R (R Z7482 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z176,(R (R Z4559 u38 38) u102 102),Z176,Z176⟩,⟨(R Z1147 u88 88),Z5221,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,Z6963,Z2175,Z2175⟩,⟨(R Z2994 u90 90),(R (R Z7731 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u24 Z363 24),Z4780,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u27 Z1418 27),Z5414,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7198,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u45 Z627 45),(R (R Z4944 u38 38) u102 102),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u23 Z1580 23),(R (R Z5795 u38 38) u102 102),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1031,Z1031⟩,⟨Z1999,Z6851,Z1999,Z1999⟩,⟨Z2827,(R (R Z7538 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4624 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u23 Z1208 23) 24),(R (R Z5287 u38 38) u102 102),(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u43 Z2212 43),(R (R Z7008 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3056,(R (R Z7765 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R Z455 u105 105),Z4865,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1458,Z5496,Z1458,Z1458⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7255,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5018,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z5833 u38 38) u102 102),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨Z2651,(R (R Z7384 u16 16) u80 80),Z2651,Z2651⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4168 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1099 24),(R Z5175 u78 78),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2044 u111 111),Z6906,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u24 Z2859 24),Z7584,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z271 u38 38),Z4704,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1308 26),Z5310,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2244 43),(R (R Z7062 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3101 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4895,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 Z1501 93),(R (R Z5763 u38 38) u102 102),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2513 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5040,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1778 u102 102),Z5870,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2675,Z7408,Z2675,Z2675⟩,Z3763⟩⟩,⟨⟨⟨Z139,Z4274,Z139,Z139⟩,⟨Z1115,(R Z5192 u78 78),Z1115,Z1115⟩,⟨Z2080,Z6932,Z2080,Z2080⟩,⟨(R Z2942 u105 105),(R (R Z7626 u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z328,(R Z4752 u78 78),Z328,Z328⟩,⟨(R u26 Z1324 26),(R (R Z5391 u38 38) u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2276 107),(R (R Z7177 u16 16) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3163,(R (R Z7842 u64 64) u128 128),Z3163,Z3163⟩⟩,⟨⟨Z593,(R Z4916 u78 78),Z593,Z593⟩,⟨Z1534,Z5779,Z1534,Z1534⟩,⟨(R u49 Z2532 49),(R (R Z7318 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩,⟨⟨(R Z985 u87 87),(R Z5058 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1841,(R (R Z6771 u16 16) u80 80),Z1841,Z1841⟩,⟨(R u113 Z2726 113),Z7447,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4010,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),(R Z5087 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1885,(R (R Z6805 u64 64) u128 128),Z1885,Z1885⟩,⟨Z2787,(R (R Z7488 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z181,Z4568,Z181,Z181⟩,⟨(R u24 (R u23 Z1152 23) 24),Z5271,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R Z2179 u41 41),(R (R Z6970 u64 64) u128 128),(R Z2179 u41 41),(R Z2179 u41 41)⟩,⟨(R Z2998 u90 90),Z7737,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z380,Z4795,Z380,Z380⟩,⟨(R u27 Z1422 27),(R (R Z5465 u38 38) u102 102),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u45 Z2333 45),Z7211,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4951,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z5820 u38 38) u102 102),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2612 113),(R (R Z7360 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4108,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1038 u88 88),(R Z5162 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2020 u47 47),(R (R Z6868 u64 64) u128 128),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R Z2836 u87 87),(R (R Z7551 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4636 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1214 24),(R (R Z5291 u38 38) u102 102),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u43 Z2223 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3075 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u26 Z475 26),Z4873,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1462 u90 90) u91 91),Z5505,(R (R Z1462 u90 90) u91 91),(R (R Z1462 u90 90) u91 91)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),Z7263,(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,Z3335⟩,⟨⟨Z764,Z5024,Z764,Z764⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5837 u38 38) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2661,(R (R Z7390 u16 16) u80 80),Z2661,Z2661⟩,Z3715⟩⟩,⟨⟨⟨Z87,(R Z4184 u78 78),Z87,Z87⟩,⟨Z1103,(R Z5180 u78 78),Z1103,Z1103⟩,⟨Z2049,Z6915,Z2049,Z2049⟩,⟨Z2878,(R (R Z7596 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z285,Z4720,Z285,Z285⟩,⟨(R u26 Z1312 26),Z5324,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2248 43),(R (R Z7136 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3105,(R (R Z7817 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z547 107),Z4899,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1507 93),(R (R Z5767 u38 38) u102 102),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u113 Z2517 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3454⟩,⟨⟨Z906,Z5046,Z906,Z906⟩,⟨(R Z1782 u102 102),Z6717,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2679,Z7413,Z2679,Z2679⟩,Z3774⟩⟩,⟨⟨⟨Z159,Z4294,Z159,Z159⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z2084,Z6937,Z2084,Z2084⟩,⟨(R u26 Z2959 26),(R (R Z7632 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z335,(R Z4761 u78 78),Z335,Z335⟩,⟨(R u26 Z1333 26),(R (R Z5395 u38 38) u102 102),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u45 Z2300 45),(R (R Z7181 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3180 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z606,(R Z4920 u78 78),Z606,Z606⟩,⟨(R u26 Z1538 26),Z5783,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u113 Z2552 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3572⟩,⟨⟨(R u24 Z990 24),(R Z5066 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,⟨Z2749,Z7453,Z2749,Z2749⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1017,Z1017⟩,⟨Z1889,Z6834,Z1889,Z1889⟩,⟨(R u23 Z2797 23),Z7517,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z186,Z4580,Z186,Z186⟩,⟨(R u24 (R u23 Z1158 23) 24),Z5275,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2199,Z6992,Z2199,Z2199⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7753 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4805 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1426 26),(R (R Z5481 u38 38) u102 102),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2356 109),Z7239,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z693 u16 16),Z4962,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1602 93),(R (R Z5825 u38 38) u102 102),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2617 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1067 u29 29),(R (R (R Z5167 u38 38) u78 78) u102 102),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2026,(R (R Z6880 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2840,Z7558,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4646 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1218 24),Z5299,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u107 Z2229 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3080,(R (R Z7781 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4878 u38 38) u102 102),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1493 93),Z5755,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3357⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5029 u38 38) u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5854,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2665,(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),Z2665,Z2665⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4218,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R Z5184 u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2057,(R (R Z6919 u16 16) u80 80),Z2057,Z2057⟩,⟨(R (R Z2890 u88 88) u128 128),Z7608,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4733 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u26 Z1316 26),Z5376,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2252 43),Z7150,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3139 109),(R (R Z7831 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z565,(R Z4904 u78 78),Z565,Z565⟩,⟨(R u93 Z1516 93),Z5771,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u113 Z2521 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩,⟨⟨(R Z931 u90 90),Z5050,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1815 107),Z6739,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2694 49),Z7419,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3810⟩⟩,⟨⟨⟨Z163,Z4308,Z163,Z163⟩,⟨Z1139,Z5206,Z1139,Z1139⟩,⟨Z2094,Z6944,Z2094,Z2094⟩,⟨Z2973,Z7703,Z2973,Z2973⟩⟩,⟨⟨(R Z350 u87 87),(R Z4765 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u27 Z1382 27),Z5403,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2311 45),(R (R Z7186 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3189⟩,⟨⟨(R Z613 u80 80),(R (R Z4929 u38 38) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1549 93),Z5787,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2556 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3579⟩,⟨⟨(R u24 Z994 24),(R Z5070 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1864,Z6788,Z1864,Z1864⟩,⟨Z2764,(R (R Z7460 u64 64) u128 128),Z2764,Z2764⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,(R Z5153 u78 78),Z1024,Z1024⟩,⟨(R u109 Z1931 109),(R (R Z6847 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2816,(R (R Z7530 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z190,(R (R Z4592 u38 38) u102 102),Z190,Z190⟩,⟨(R u24 (R u23 Z1204 23) 24),Z5281,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R Z2203 u105 105),Z7002,(R Z2203 u105 105),(R Z2203 u105 105)⟩,⟨(R u107 Z3037 107),(R (R Z7758 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4860 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1432,(R (R Z5485 u38 38) u102 102),Z1432,Z1432⟩,⟨Z2435,(R (R Z7247 u64 64) u128 128),Z2435,Z2435⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z697 u16 16),(R (R Z5013 u38 38) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1625,(R (R Z5829 u38 38) u102 102),Z1625,Z1625⟩,⟨Z2646,(R (R Z7374 u16 16) u80 80),Z2646,Z2646⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4156 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1095,Z1095⟩,⟨Z2035,Z6895,Z2035,Z2035⟩,⟨(R u24 Z2847 24),(R (R Z7563 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z258,Z4688,Z258,Z258⟩,⟨(R u24 Z1227 24),Z5304,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u107 Z2240 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3094,Z7789,Z3094,Z3094⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4882 u38 38) u102 102),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1497 93),Z5759,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5033 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1756 u38 38),Z5864,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2671,Z7402,Z2671,Z2671⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4236,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R Z5188 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2067,(R (R Z6926 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z7618,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4743 u38 38) u102 102),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1320 26),Z5380,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2272 107),(R (R Z7172 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7836 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4912 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1530 26),Z5775,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2527 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3467⟩,⟨⟨Z936,Z5054,Z936,Z936⟩,⟨(R u107 Z1828 107),(R (R Z6765 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2714 113),Z7438,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3858⟩⟩,⟨⟨⟨Z167,Z4554,Z167,Z167⟩,⟨(R Z1143 u88 88),Z5216,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2099 u102 102),(R (R Z6958 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2984,(R (R Z7717 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z354,Z4774,Z354,Z354⟩,⟨(R u27 (R u26 Z1414 26) 27),Z5409,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u109 Z2317 109),Z7191,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3202⟩,⟨⟨(R Z617 u80 80),Z4934,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1572,(R (R Z5791 u38 38) u102 102),Z1572,Z1572⟩,⟨(R u49 Z2576 49),(R (R Z7344 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨Z998,(R Z5079 u78 78),Z998,Z998⟩,⟨Z1870,Z6795,Z1870,Z1870⟩,⟨Z2775,Z7474,Z2775,Z2775⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3976,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,(R Z5084 u78 78),Z1003,Z1003⟩,⟨Z1879,Z6801,Z1879,Z1879⟩,⟨(R Z2784 u102 102),Z7484,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z178,(R (R Z4560 u38 38) u102 102),Z178,Z178⟩,⟨(R u24 (R u23 Z1149 23) 24),Z5268,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R Z2176 u41 41),Z6964,(R Z2176 u41 41),(R Z2176 u41 41)⟩,⟨(R Z2995 u90 90),(R (R Z7732 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u24 Z365 24),Z4781,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u27 Z1419 27),Z5415,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2329,Z7200,Z2329,Z2329⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4947,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1581 23),(R (R Z5817 u38 38) u102 102),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2603 113),(R (R Z7353 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4092 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R Z5159 u78 78),Z1035,Z1035⟩,⟨Z2015,Z6854,Z2015,Z2015⟩,⟨Z2830,Z7543,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4626 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),(R (R Z5288 u38 38) u102 102),(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u43 Z2213 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3067,(R (R Z7767 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z459,Z4866,Z459,Z459⟩,⟨Z1459,Z5500,Z1459,Z1459⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7256 u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3321⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5019,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R Z5834 u38 38) u102 102),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2653,(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),Z2653,Z2653⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4172 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1100,(R Z5177 u78 78),Z1100,Z1100⟩,⟨(R Z2046 u111 111),Z6907,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2867,(R (R Z7587 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z272 u38 38),Z4706,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1309 26),Z5311,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2245 43),(R (R Z7065 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3102,(R (R Z7811 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4896,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1503 93),(R (R Z5764 u38 38) u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u113 Z2514 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1779 u102 102),Z5872,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2676,Z7409,Z2676,Z2676⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4280,Z141,Z141⟩,⟨Z1126,Z5198,Z1126,Z1126⟩,⟨Z2081,Z6933,Z2081,Z2081⟩,⟨Z2946,Z7628,Z2946,Z2946⟩⟩,⟨⟨Z330,(R Z4753 u78 78),Z330,Z330⟩,⟨(R u26 Z1325 26),(R (R Z5392 u38 38) u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2277 107),(R (R Z7178 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3165,Z7843,Z3165,Z3165⟩⟩,⟨⟨Z594,(R Z4917 u78 78),Z594,Z594⟩,⟨Z1535,Z5780,Z1535,Z1535⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3517⟩,⟨⟨(R Z986 u91 91),(R Z5063 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1847,(R (R Z6774 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2731,Z7448,Z2731,Z2731⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1886,Z6810,Z1886,Z1886⟩,⟨Z2789,Z7492,Z2789,Z2789⟩⟩,⟨⟨Z182,Z4572,Z182,Z182⟩,⟨(R u24 (R u23 Z1153 23) 24),Z5272,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R Z2180 u41 41),Z6982,(R Z2180 u41 41),(R Z2180 u41 41)⟩,⟨Z2999,(R (R Z7740 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z383,Z4796,Z383,Z383⟩,⟨(R u27 Z1423 27),(R (R Z5473 u38 38) u102 102),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u45 Z2335 45),(R (R Z7214 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4958 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u27 Z1591 27),(R (R Z5821 u38 38) u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7361 u16 16) u64 64) u80 80) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4110,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),(R Z5163 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2021 u47 47),(R (R Z6873 u64 64) u128 128),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2837 u87 87),Z7552,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4640 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1215 24),Z5293,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 Z2224 43),(R (R Z7026 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3076,Z7776,Z3076,Z3076⟩⟩,⟨⟨(R u26 Z478 26),Z4874,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1463 u90 90) u91 91),Z5507,(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z7264 u64 64) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,Z3337⟩,⟨⟨Z767,Z5025,Z767,Z767⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5845,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2662,(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),Z2662,Z2662⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4188 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,(R Z5181 u78 78),Z1104,Z1104⟩,⟨Z2054,(R (R Z6916 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2887 u128 128),Z7600,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z294 u78 78),Z4724,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1313 26),Z5373,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2249 43),Z7139,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3108 45),(R (R Z7822 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z551 107),Z4900,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1509 93),Z5768,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2518 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩,⟨⟨Z921,Z5047,Z921,Z921⟩,⟨Z1784,Z6726,Z1784,Z1784⟩,⟨Z2680,Z7414,Z2680,Z2680⟩,Z3794⟩⟩,⟨⟨⟨Z160,Z4296,Z160,Z160⟩,⟨Z1130,Z5203,Z1130,Z1130⟩,⟨Z2085,Z6938,Z2085,Z2085⟩,⟨(R u26 Z2962 26),Z7691,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4762 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1362 27),(R (R Z5396 u38 38) u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2301 45),(R (R Z7183 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3181 u64 64),(R (R Z7851 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z607,Z4921,Z607,Z607⟩,⟨Z1539,Z5784,Z1539,Z1539⟩,⟨(R u113 Z2553 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3574⟩,⟨⟨Z991,(R Z5067 u78 78),Z991,Z991⟩,⟨Z1856,Z6782,Z1856,Z1856⟩,⟨(R Z2757 u38 38),Z7456,(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z5150 u78 78),Z1018,Z1018⟩,⟨Z1890,(R (R Z6838 u64 64) u128 128),Z1890,Z1890⟩,⟨Z2804,Z7518,Z2804,Z2804⟩⟩,⟨⟨Z187,Z4582,Z187,Z187⟩,⟨(R u23 Z1161 23),Z5276,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2200,Z6997,Z2200,Z2200⟩,⟨(R u107 Z3028 107),Z7754,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4810,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u26 Z1428 26),(R (R Z5482 u38 38) u102 102),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2358 109),Z7242,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z694 u16 16),Z4963,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1608,(R (R Z5826 u38 38) u102 102),Z1608,Z1608⟩,⟨Z2626,(R (R Z7366 u16 16) u80 80),Z2626,Z2626⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4124 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2028,(R (R Z6882 u64 64) u128 128),Z2028,Z2028⟩,⟨Z2841,Z7559,Z2841,Z2841⟩⟩,⟨⟨Z244,(R (R Z4648 u38 38) u102 102),Z244,Z244⟩,⟨(R u24 Z1219 24),Z5300,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u107 Z2230 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3082,Z7782,Z3082,Z3082⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4879 u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1494 93),Z5756,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z7288,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z5030 u38 38) u102 102),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1731,Z5855,Z1731,Z1731⟩,⟨Z2667,(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),Z2667,Z2667⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4224 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),(R Z5185 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2058,(R (R Z6922 u16 16) u80 80),Z2058,Z2058⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7611 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4734,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u26 Z1317 26),Z5377,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2269 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7832 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z579,(R Z4905 u78 78),Z579,Z579⟩,⟨(R u93 Z1517 93),Z5772,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2524 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨Z932,Z5051,Z932,Z932⟩,⟨(R u107 Z1818 107),Z6749,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2708 113),Z7421,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3813⟩⟩,⟨⟨⟨Z164,Z4310,Z164,Z164⟩,⟨Z1140,Z5207,Z1140,Z1140⟩,⟨Z2095,(R (R Z6945 u64 64) u128 128),Z2095,Z2095⟩,⟨Z2975,(R (R Z7704 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z351 u87 87),(R Z4766 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u27 Z1383 27),Z5404,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3191⟩,⟨⟨(R Z614 u80 80),Z4931,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1554 93),Z5788,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2557 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3603⟩,⟨⟨(R u24 Z995 24),(R Z5071 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1866,Z6790,Z1866,Z1866⟩,⟨Z2769,Z7464,Z2769,Z2769⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4060,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z5154 u78 78),Z1025,Z1025⟩,⟨(R u109 Z1936 109),Z6848,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2818,Z7531,Z2818,Z2818⟩⟩,⟨⟨Z191,Z4600,Z191,Z191⟩,⟨(R u24 (R u23 Z1205 23) 24),Z5283,(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R Z2204 u105 105),Z7004,(R Z2204 u105 105),(R Z2204 u105 105)⟩,⟨(R u107 Z3042 107),Z7759,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4861,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1433,(R (R Z5486 u38 38) u102 102),Z1433,Z1433⟩,⟨(R (R Z2456 u47 47) u64 64),Z7248,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z724,Z5014,Z724,Z724⟩,⟨(R u24 Z1636 24),(R (R Z5830 u38 38) u102 102),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨Z2647,(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),Z2647,Z2647⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1096 24),(R Z5172 u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2038,Z6899,Z2038,Z2038⟩,⟨(R u24 Z2850 24),(R (R Z7565 u64 64) u128 128),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z261,Z4692,Z261,Z261⟩,⟨Z1254,Z5305,Z1254,Z1254⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7054 u16 16) u80 80),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3098,(R (R Z7790 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4886,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u93 Z1498 93),Z5760,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5034 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,Z5866,Z1771,Z1771⟩,⟨Z2672,Z7403,Z2672,Z2672⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4246,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,(R Z5189 u78 78),Z1112,Z1112⟩,⟨Z2068,(R (R Z6928 u16 16) u80 80),Z2068,Z2068⟩,⟨(R u113 Z2924 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z309,Z4749,Z309,Z309⟩,⟨(R u26 Z1321 26),Z5381,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2273 107),(R (R Z7173 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7837,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z589,(R (R (R Z4913 u38 38) u78 78) u102 102),Z589,Z589⟩,⟨(R u26 Z1531 26),Z5776,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2528 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3489⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5055,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1833,(R (R Z6766 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2718 113),Z7440,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3859⟩⟩,⟨⟨⟨Z172,Z4556,Z172,Z172⟩,⟨(R Z1144 u88 88),Z5217,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2100,Z6960,Z2100,Z2100⟩,⟨Z2986,(R (R Z7722 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u24 Z356 24),Z4775,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u27 (R u26 Z1415 26) 27),Z5410,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u109 Z2325 109),Z7193,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3203⟩,⟨⟨Z618,Z4935,Z618,Z618⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z5792 u38 38) u102 102),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2579 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3616⟩,⟨⟨Z999,(R (R (R Z5080 u38 38) u78 78) u102 102),Z999,Z999⟩,⟨Z1873,Z6796,Z1873,Z1873⟩,⟨Z2778,(R (R Z7478 u64 64) u128 128),Z2778,Z2778⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3980 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z5085 u78 78),Z1004,Z1004⟩,⟨Z1880,Z6803,Z1880,Z1880⟩,⟨(R Z2785 u102 102),(R (R Z7485 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z179,Z4562,Z179,Z179⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R Z5269 u38 38) u102 102),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R Z2177 u41 41),Z6967,(R Z2177 u41 41),(R Z2177 u41 41)⟩,⟨(R Z2996 u90 90),Z7734,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u24 Z369 24),Z4782,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u27 Z1420 27),Z5416,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2330 45),(R (R Z7201 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 Z659 109),Z4948,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R (R Z5818 u38 38) u102 102),Z1582,Z1582⟩,⟨(R u113 Z2604 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R Z5160 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2017 u47 47),(R (R Z6855 u64 64) u128 128),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2834,(R (R Z7545 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4628 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z5289 u38 38) u102 102),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 Z2214 43),Z7018,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3073 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u26 Z471 26),Z4867,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1460 u90 90) u91 91),Z5502,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R (R Z2482 u111 111) u128 128),Z7260,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3325⟩,⟨⟨(R Z750 u47 47),Z5020,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R Z5835 u38 38) u102 102),(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R (R Z1676 u80 80) u88 88) u128 128)⟩,⟨Z2654,(R (R Z7388 u16 16) u80 80),Z2654,Z2654⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4176 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,(R Z5178 u78 78),Z1101,Z1101⟩,⟨(R Z2047 u111 111),Z6908,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2869,Z7588,Z2869,Z2869⟩⟩,⟨⟨(R Z273 u38 38),Z4708,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1310 26),Z5312,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2246 43),(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3103 u128 128),Z7813,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4897,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1504 93),(R (R Z5765 u38 38) u102 102),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u113 Z2515 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨Z883,Z5044,Z883,Z883⟩,⟨(R Z1780 u102 102),Z6713,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2677,(R (R Z7410 u64 64) u128 128),Z2677,Z2677⟩,Z3765⟩⟩,⟨⟨⟨Z149,(R (R Z4282 u38 38) u102 102),Z149,Z149⟩,⟨Z1127,Z5199,Z1127,Z1127⟩,⟨Z2082,Z6935,Z2082,Z2082⟩,⟨(R u26 Z2953 26),(R (R Z7629 u64 64) u128 128),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z331,(R Z4758 u78 78),Z331,Z331⟩,⟨(R u26 Z1326 26),(R (R Z5393 u38 38) u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2278 107),(R (R Z7179 u16 16) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3176,(R (R Z7845 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z599,(R Z4918 u78 78),Z599,Z599⟩,⟨(R u26 Z1536 26),Z5781,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2550 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3546⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5064 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1849,(R (R Z6777 u16 16) u80 80),Z1849,Z1849⟩,⟨Z2734,Z7449,Z2734,Z2734⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4020 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),(R Z5097 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1887,Z6813,Z1887,Z1887⟩,⟨Z2795,Z7496,Z2795,Z2795⟩⟩,⟨⟨Z184,Z4574,Z184,Z184⟩,⟨(R u24 (R u23 Z1154 23) 24),Z5273,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2196,Z6990,Z2196,Z2196⟩,⟨(R u43 Z3005 43),Z7745,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z392,Z4797,Z392,Z392⟩,⟨(R u26 Z1424 26),Z5477,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2336 45),Z7223,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z688,Z4959,Z688,Z688⟩,⟨(R u23 Z1592 23),(R (R Z5823 u38 38) u102 102),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2614 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4112,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z5165 u38 38) u78 78) u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2022 u47 47),Z6875,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R Z2838 u87 87),Z7555,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4642 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1216 24),Z5296,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7030 u64 64) u128 128),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,⟨(R Z3077 u64 64),Z7777,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z489,(R (R Z4876 u38 38) u102 102),Z489,Z489⟩,⟨(R Z1464 u91 91),(R (R Z5753 u38 38) u102 102),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),Z7268,(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3339⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5027,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5850,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2663,(R (R Z7392 u16 16) u80 80),Z2663,Z2663⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4190,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R Z5182 u78 78),Z1105,Z1105⟩,⟨Z2055,(R (R Z6917 u16 16) u80 80),Z2055,Z2055⟩,⟨(R (R Z2888 u88 88) u128 128),Z7601,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4726,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1314 26),(R (R Z5374 u38 38) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2250 43),(R (R Z7144 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3134 109),(R (R Z7826 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4901,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1510 93),Z5769,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2519 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨Z922,Z5048,Z922,Z922⟩,⟨(R u43 Z1789 43),(R (R Z6730 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2682 49),Z7415,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3799⟩⟩,⟨⟨⟨Z161,Z4302,Z161,Z161⟩,⟨Z1131,Z5204,Z1131,Z1131⟩,⟨Z2092,Z6941,Z2092,Z2092⟩,⟨(R u26 Z2964 26),Z7693,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z348,(R Z4763 u78 78),Z348,Z348⟩,⟨(R u27 Z1371 27),Z5398,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2309 45),(R (R Z7184 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3182 u64 64),(R (R Z7852 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z611,Z4922,Z611,Z611⟩,⟨(R Z1543 u29 29),Z5785,(R Z1543 u29 29),(R Z1543 u29 29)⟩,⟨(R u113 Z2554 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨Z992,(R Z5068 u78 78),Z992,Z992⟩,⟨Z1858,Z6783,Z1858,Z1858⟩,⟨(R Z2760 u38 38),Z7457,(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R Z5151 u78 78),Z1019,Z1019⟩,⟨(R Z1913 u38 38),Z6839,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R u23 Z2807 23),(R (R Z7521 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z188,Z4584,Z188,Z188⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z5277 u38 38) u102 102),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2201,Z6999,Z2201,Z2201⟩,⟨(R u107 Z3031 107),Z7755,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4812,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1429 26),(R (R Z5483 u38 38) u102 102),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2361 109),Z7244,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z695 u16 16),Z4965,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1614 93),(R (R Z5827 u38 38) u102 102),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨Z2628,(R (R Z7368 u16 16) u80 80),Z2628,Z2628⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4126 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5169 u38 38) u78 78) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2029,(R (R Z6883 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2843,(R (R Z7560 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z247,Z4680,Z247,Z247⟩,⟨(R u24 Z1220 24),Z5301,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u107 Z2238 107),(R (R Z7037 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3092,(R (R Z7786 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4880 u38 38) u102 102),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u93 Z1495 93),Z5757,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3372⟩,⟨⟨(R Z776 u111 111),(R (R Z5031 u38 38) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1754 u38 38),Z5856,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2668,Z7398,Z2668,Z2668⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4226,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1109 24),(R Z5186 u78 78),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2059,(R (R Z6923 u16 16) u80 80),Z2059,Z2059⟩,⟨(R (R Z2892 u88 88) u128 128),Z7613,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4735,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u26 Z1318 26),Z5378,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2270 107),(R (R Z7162 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3143 109),Z7833,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4906 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1518 93),Z5773,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2525 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩,⟨⟨(R Z933 u90 90),Z5052,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1819 107),(R (R Z6763 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2712 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3830⟩⟩,⟨⟨⟨Z165,(R (R Z4340 u38 38) u102 102),Z165,Z165⟩,⟨Z1141,Z5213,Z1141,Z1141⟩,⟨(R Z2096 u102 102),Z6952,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2978,Z7708,Z2978,Z2978⟩⟩,⟨⟨(R Z352 u87 87),(R Z4767 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u27 Z1385 27),Z5405,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2315 109),Z7188,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3193⟩,⟨⟨Z615,Z4932,Z615,Z615⟩,⟨Z1560,(R (R Z5789 u38 38) u102 102),Z1560,Z1560⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨(R u24 Z996 24),(R Z5072 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1867,(R (R Z6792 u64 64) u128 128),Z1867,Z1867⟩,⟨Z2771,(R (R Z7467 u64 64) u128 128),Z2771,Z2771⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4082,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1029,(R Z5155 u78 78),Z1029,Z1029⟩,⟨(R Z1939 u102 102),Z6849,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2819,Z7534,Z2819,Z2819⟩⟩,⟨⟨Z192,Z4616,Z192,Z192⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z5285 u38 38) u102 102),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R Z2205 u105 105),Z7005,(R Z2205 u105 105),(R Z2205 u105 105)⟩,⟨(R Z3047 u91 91),(R (R Z7762 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u65 Z440 65),Z4863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1456,(R (R Z5487 u38 38) u102 102),Z1456,Z1456⟩,⟨(R (R Z2457 u16 16) u47 47),Z7251,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5015,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5831 u38 38) u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2648,(R (R Z7378 u16 16) u80 80),Z2648,Z2648⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4160 u38 38) u78 78) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1097 24),(R Z5173 u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2041,(R (R Z6900 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u24 Z2853 24),(R (R Z7566 u64 64) u128 128),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z268,Z4696,Z268,Z268⟩,⟨(R u93 Z1299 93),Z5306,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R (R Z7055 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z3099 u128 128),Z7792,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z512,Z4887,Z512,Z512⟩,⟨(R u93 Z1499 93),(R (R Z5761 u38 38) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5035 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5867,Z1772,Z1772⟩,⟨Z2673,Z7405,Z2673,Z2673⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4248,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1113,(R Z5190 u78 78),Z1113,Z1113⟩,⟨Z2069,(R (R Z6930 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u113 Z2928 113),Z7624,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4750,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1322 26),(R (R Z5382 u38 38) u102 102),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2274 107),(R (R Z7174 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7839 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4914 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1532 26),Z5777,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u49 Z2529 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5056,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1837,(R (R Z6768 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2719 113),Z7442,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3860⟩⟩,⟨⟨⟨Z173,(R (R Z4557 u38 38) u102 102),Z173,Z173⟩,⟨(R Z1145 u88 88),Z5218,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2101 u102 102),Z6961,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2989,Z7728,Z2989,Z2989⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4776 u38 38) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u27 (R u26 Z1416 26) 27),Z5411,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u109 Z2326 109),Z7194,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3204⟩,⟨⟨(R u45 Z622 45),Z4936,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u27 Z1578 27),(R (R Z5793 u38 38) u102 102),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2587 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3618⟩,⟨⟨(R u24 Z1000 24),(R Z5081 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1875,Z6797,Z1875,Z1875⟩,⟨(R Z2781 u102 102),Z7479,(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5086 u78 78),Z1005,Z1005⟩,⟨Z1884,Z6804,Z1884,Z1884⟩,⟨(R Z2786 u102 102),(R (R Z7487 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z180,Z4566,Z180,Z180⟩,⟨(R u24 (R u23 Z1151 23) 24),Z5270,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R Z2178 u41 41),Z6969,(R Z2178 u41 41),(R Z2178 u41 41)⟩,⟨(R Z2997 u90 90),Z7735,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u24 Z372 24),Z4783,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u27 Z1421 27),Z5417,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2332 45),Z7206,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3209⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4950,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z5819 u38 38) u102 102),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2605 113),(R (R Z7357 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1037 u88 88),(R Z5161 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2018 u47 47),(R (R Z6862 u64 64) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2835 u87 87),Z7547,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4632 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z5290 u38 38) u102 102),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u43 Z2222 43),Z7019,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3074 u64 64),Z7771,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z472,(R (R Z4868 u38 38) u102 102),Z472,Z472⟩,⟨(R (R Z1461 u90 90) u91 91),Z5503,(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7261,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3328⟩,⟨⟨Z762,(R (R Z5021 u38 38) u102 102),Z762,Z762⟩,⟨(R (R (R Z1677 u80 80) u88 88) u128 128),(R (R Z5836 u38 38) u102 102),(R (R (R Z1677 u80 80) u88 88) u128 128),(R (R (R Z1677 u80 80) u88 88) u128 128)⟩,⟨Z2659,(R (R Z7389 u16 16) u80 80),Z2659,Z2659⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4180 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,(R Z5179 u78 78),Z1102,Z1102⟩,⟨(R Z2048 u111 111),Z6913,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2872,Z7593,Z2872,Z2872⟩⟩,⟨⟨Z276,Z4716,Z276,Z276⟩,⟨(R u26 Z1311 26),(R (R Z5319 u38 38) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2247 43),Z7128,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3104 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4898,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1506 93),(R (R Z5766 u38 38) u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u113 Z2516 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3452⟩,⟨⟨(R u26 Z894 26),Z5045,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1781,(R (R Z6715 u16 16) u80 80),Z1781,Z1781⟩,⟨Z2678,Z7412,Z2678,Z2678⟩,Z3773⟩⟩,⟨⟨⟨Z158,(R (R Z4284 u38 38) u102 102),Z158,Z158⟩,⟨Z1128,(R (R Z5200 u38 38) u102 102),Z1128,Z1128⟩,⟨Z2083,Z6936,Z2083,Z2083⟩,⟨Z2958,(R (R Z7631 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z333,(R (R (R Z4760 u38 38) u78 78) u102 102),Z333,Z333⟩,⟨(R u26 Z1327 26),(R (R Z5394 u38 38) u102 102),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2299 45),(R (R Z7180 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3179 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z605,(R Z4919 u78 78),Z605,Z605⟩,⟨(R u26 Z1537 26),Z5782,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u113 Z2551 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩,⟨⟨Z989,(R (R (R Z5065 u38 38) u78 78) u102 102),Z989,Z989⟩,⟨Z1850,(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),Z1850,Z1850⟩,⟨Z2743,(R (R Z7452 u64 64) u128 128),Z2743,Z2743⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R Z5099 u78 78),Z1009,Z1009⟩,⟨Z1888,(R (R Z6817 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u23 Z2796 23),(R (R Z7500 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z185,Z4576,Z185,Z185⟩,⟨(R u24 (R u23 Z1155 23) 24),Z5274,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2197,(R (R Z6991 u64 64) u128 128),Z2197,Z2197⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7747 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4798,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u26 Z1425 26),Z5478,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2339 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z692 u16 16),Z4961,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1601 93),(R (R Z5824 u38 38) u102 102),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2616 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1042,Z1042⟩,⟨Z2025,(R (R Z6877 u64 64) u128 128),Z2025,Z2025⟩,⟨(R Z2839 u87 87),(R (R Z7556 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4644 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1217 24),Z5298,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u107 Z2228 107),Z7032,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3078 u64 64),Z7778,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4877 u38 38) u102 102),Z500,Z500⟩,⟨(R Z1465 u90 90),Z5754,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u49 Z2490 49),(R (R Z7271 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5028,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5852,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2664,(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),Z2664,Z2664⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4216,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1106 24),(R Z5183 u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2056,(R (R Z6918 u16 16) u80 80),Z2056,Z2056⟩,⟨(R Z2889 u88 88),(R (R Z7604 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z296 u102 102),Z4732,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1315 26),Z5375,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2251 43),Z7149,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3137 109),(R (R Z7829 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z559 u91 91),Z4902,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1515 93),Z5770,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u113 Z2520 113),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3460⟩,⟨⟨(R Z930 u90 90),Z5049,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u43 Z1793 43),(R (R Z6732 u16 16) u80 80),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2688 49),Z7418,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3800⟩⟩,⟨⟨⟨Z162,Z4306,Z162,Z162⟩,⟨Z1138,Z5205,Z1138,Z1138⟩,⟨Z2093,Z6942,Z2093,Z2093⟩,⟨(R u26 Z2965 26),(R (R Z7696 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4764 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1381 27),Z5399,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2310 45),(R (R Z7185 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z612 u80 80),Z4927,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1547 93),Z5786,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2555 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3578⟩,⟨⟨Z993,(R Z5069 u78 78),Z993,Z993⟩,⟨Z1862,Z6784,Z1862,Z1862⟩,⟨Z2762,Z7459,Z2762,Z2762⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5152 u78 78),Z1023,Z1023⟩,⟨(R u109 Z1930 109),Z6843,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2815,Z7526,Z2815,Z2815⟩⟩,⟨⟨Z189,Z4588,Z189,Z189⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5280,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R Z2202 u105 105),(R (R Z7000 u64 64) u128 128),(R Z2202 u105 105),(R Z2202 u105 105)⟩,⟨(R u107 Z3033 107),Z7757,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4859,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1431,(R (R Z5484 u38 38) u102 102),Z1431,Z1431⟩,⟨(R (R Z2381 u78 78) u102 102),Z7246,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3250⟩,⟨⟨Z696,Z5012,Z696,Z696⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z5828 u38 38) u102 102),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨Z2645,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u128 128),Z2645,Z2645⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4152 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5170 u38 38) u78 78) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2032,(R (R Z6885 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u24 Z2844 24),Z7562,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z255,Z4684,Z255,Z255⟩,⟨(R u24 Z1221 24),Z5303,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u107 Z2239 107),Z7043,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3093,Z7787,Z3093,Z3093⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4881 u38 38) u102 102),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 Z1496 93),Z5758,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5032 u38 38) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5863,Z1755,Z1755⟩,⟨Z2669,Z7401,Z2669,Z2669⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4234,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1110 24),(R Z5187 u78 78),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2066,(R (R Z6924 u16 16) u80 80),Z2066,Z2066⟩,⟨Z2893,(R (R Z7617 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z300,Z4736,Z300,Z300⟩,⟨(R u26 Z1319 26),Z5379,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2271 107),(R (R Z7171 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3145 109),Z7834,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4911 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1519,Z5774,Z1519,Z1519⟩,⟨(R u49 Z2526 49),(R (R Z7313 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩,⟨⟨(R Z934 u90 90),Z5053,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1827 107),(R (R Z6764 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2713 113),Z7435,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩⟩,⟨⟨⟨Z166,Z4366,Z166,Z166⟩,⟨(R Z1142 u88 88),(R (R Z5214 u38 38) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2097 u102 102),Z6954,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2983,(R (R Z7711 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z353,Z4768,Z353,Z353⟩,⟨Z1413,Z5408,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z7189,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3201⟩,⟨⟨(R Z616 u80 80),Z4933,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5790 u38 38) u102 102),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨Z2575,(R (R Z7343 u16 16) u80 80),Z2575,Z2575⟩,Z3614⟩,⟨⟨Z997,(R Z5078 u78 78),Z997,Z997⟩,⟨Z1869,Z6793,Z1869,Z1869⟩,⟨Z2773,(R (R Z7473 u64 64) u128 128),Z2773,Z2773⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5156 u78 78),Z1030,Z1030⟩,⟨Z1996,Z6850,Z1996,Z1996⟩,⟨Z2821,Z7537,Z2821,Z2821⟩⟩,⟨⟨Z193,Z4620,Z193,Z193⟩,⟨(R u24 (R u23 Z1207 23) 24),(R (R Z5286 u38 38) u102 102),(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R Z2206 u105 105),Z7007,(R Z2206 u105 105),(R Z2206 u105 105)⟩,⟨Z3052,Z7764,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z446 65),Z4864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1457,Z5491,Z1457,Z1457⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7253,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5016,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1652,(R (R Z5832 u38 38) u102 102),Z1652,Z1652⟩,⟨Z2650,(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),Z2650,Z2650⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1098 24),(R Z5174 u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2043 u111 111),(R (R Z6901 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u24 Z2856 24),Z7583,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z270 u38 38),Z4700,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5308,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2243 43),(R (R Z7057 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3100 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4891,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1500 93),(R (R Z5762 u38 38) u102 102),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2512 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5036,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1777,Z5868,Z1777,Z1777⟩,⟨Z2674,Z7406,Z2674,Z2674⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R Z5191 u78 78),Z1114,Z1114⟩,⟨(R Z2072 u38 38),(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u113 Z2934 113),Z7625,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4751 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u26 Z1323 26),Z5388,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2275 107),(R (R Z7175 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3158,(R (R Z7841 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z591 u16 16),(R Z4915 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1533,Z5778,Z1533,Z1533⟩,⟨(R u49 Z2530 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3495⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5057 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1840,(R (R Z6769 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2720 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩⟩,⟨⟨⟨Z175,(R (R Z4558 u38 38) u102 102),Z175,Z175⟩,⟨Z1146,Z5219,Z1146,Z1146⟩,⟨Z2155,Z6962,Z2155,Z2155⟩,⟨Z2993,(R (R Z7729 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z360,Z4779,Z360,Z360⟩,⟨(R u27 (R u26 Z1417 26) 27),Z5412,(R u27 (R u26 Z1417 26) 27),(R u27 (R u26 Z1417 26) 27)⟩,⟨(R u109 Z2327 109),Z7196,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u45 Z625 45),Z4942,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1579 27),(R (R Z5794 u38 38) u102 102),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2588 49),(R (R Z7351 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3619⟩,⟨⟨(R u24 Z1001 24),(R Z5082 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1876,Z6798,Z1876,Z1876⟩,⟨Z2782,Z7480,Z2782,Z2782⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31349 ok31349)
