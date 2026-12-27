import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s28625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 10551960982613777399822) (lf 91270203203622) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138551150198964) (lf 90170691747876) (lf 138551150198964) (lf 138551150198964)) (lf 16040911047)) (node (node (lf 84122371432583) (lf 109960827043856) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 14161510504) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899512329) (lf 846774597486788644) (lf 4899512329) (lf 4899512329)) (lf 137455262646450)) (node (node (lf 43432789794823) (lf 98967321215016) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304812884109) (lf 1062924286635638792) (lf 130304812884109) (lf 130304812884109)) (node (lf 794697) (lf 882802290967740464) (lf 794697) (lf 794697)) (lf 3211529)) (node (node (lf 117110136283283) (lf 138552156323916) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 846767998940528654) (lf 1482805) (lf 1482805)) (lf 6510321693) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 13087637548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 1004396186398179364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 1062942981286101034) (lf 140200551866527) (lf 140200551866527)) (lf 1941613)) (node (node (lf 7379454317793297612932) (lf 86871619387416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 6493884492663606050824) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 8707628905994274553894) (lf 15772278987) (lf 15772278987)) (lf 8389615675)) (node (node (lf 26939175854093) (lf 102266124582956) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449485327) (lf 882793497290637324) (lf 7449485327) (lf 7449485327)) (node (lf 120960574963908) (lf 882809993186279486) (lf 120960574963908) (lf 120960574963908)) (lf 3375389)) (node (node (lf 10671562903) (lf 8265069198701746569292) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680295) (lf 747685509006147604) (lf 34638307680295) (lf 34638307680295)) (lf 1040479) (lf 3359063))) (node (node (node (lf 10000375941) (lf 13691543628) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 116011094556710) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 104466222415934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1135037413930598572)) (node (node (lf 13624500363) (lf 11274616860) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 87970057977864) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1071947978162110502) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1711436585663037532)) (node (node (lf 97316510998665) (lf 123157382692916) (lf 97316510998665) (lf 97316510998665)) (node (lf 401449) (lf 7010528436916257636364) (lf 401449) (lf 401449)) (lf 1630359) (lf 3326245)) (node (node (lf 10268893333) (lf 116011094343692) (lf 10268893333) (lf 10268893333)) (node (lf 1499289) (lf 8707610881700160389140) (lf 1499289) (lf 1499289)) (lf 1892581) (lf 3162467))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 116011094638640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 846768000416923684) (lf 1630279) (lf 1630279)) (lf 139654017663182)) (node (node (lf 112709673787531) (lf 1008916274136809500) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577771) (lf 846770197561163784) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092016033906830) (lf 1062942977796407338) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1148555359906676926)) (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031319406406334308386) (lf 103363489103884) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1810643) (lf 3227955)) (node (node (lf 3959644171) (lf 116009215361044) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648923) (lf 1062952876085444628) (lf 103916399648923) (lf 103916399648923)) (lf 7047258181) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 10939990040) (lf 1138821) (lf 1138821)) (node (lf 88521357615247) (lf 116010423418930) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341815) (lf 792724804620124198) (lf 4228341815) (lf 4228341815)) (lf 7047028777)) (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128485) (lf 14161510516) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 882808892064038948) (lf 110514274869385) (lf 110514274869385)) (lf 68727329300533)) (node (node (lf 87420906365063) (lf 102265856147496) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 639588119879991308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 696403) (lf 96764808724528) (lf 696403) (lf 696403)) (lf 3244301)) (node (node (lf 810731505810817156) (lf 138552290541646) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 8781415869095107444750) (lf 64324987297813) (lf 64324987297813)) (lf 8389369933) (lf 3211591))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 1004400584444756004) (lf 123705863905425) (lf 123705863905425)) (node (lf 1144019321196298398) (lf 103365905481776) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 8389500973)) (node (node (lf 1006739467) (lf 98966247473176) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 720654014831771656) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8707655927592038826022) (lf 42336231399437) (lf 42336231399437)) (lf 16980599027)) (node (node (lf 3288473615) (lf 116559775957036) (lf 3288473615) (lf 3288473615)) (node (lf 4228210703) (lf 6272631652368769122316) (lf 4228210703) (lf 4228210703)) (node (lf 729171) (lf 107764756840516) (lf 729171) (lf 729171)) (lf 3490077)) (node (node (lf 12282159251) (lf 950352988990685192) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 103364831641620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 2089183) (lf 3359067))) (node (node (node (lf 13221666949) (lf 13826023502) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 116009617752102) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 130854501482606) (lf 112713432342661) (lf 112713432342661)) (lf 1135037413527748780)) (node (node (lf 24740957888523) (lf 12214255644) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 846766899026231304) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 846773498377797674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980484285)) (node (node (lf 720655664502898824) (lf 7822320306140008218676) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3288670225) (lf 765688910251900940) (lf 3288670225) (lf 3288670225)) (lf 5973385241) (lf 3457321)) (node (node (lf 88520954912905) (lf 116007872823308) (lf 88520954912905) (lf 88520954912905)) (node (lf 1384601) (lf 8707628896098669903892) (lf 1384601) (lf 1384601)) (lf 1876131) (lf 3211625))) (node (node (node (lf 1122313) (lf 9663905808) (lf 1122313) (lf 1122313)) (node (lf 3691307015) (lf 116010288742448) (lf 3691307015) (lf 3691307015)) (node (lf 5302181895) (lf 6494019616045590200356) (lf 5302181895) (lf 5302181895)) (lf 909421)) (node (node (lf 112711552868493) (lf 98966650126366) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 8707655911099364409352) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510207049) (lf 7010564485504485965872) (lf 6510207049) (lf 6510207049)) (lf 2072801)) (node (node (lf 15944596496389) (lf 123157785346106) (lf 15944596496389) (lf 15944596496389)) (node (lf 133602945179827) (lf 1062926485121990668) (lf 133602945179827) (lf 133602945179827)) (lf 1827019) (lf 3408183)) (node (node (lf 12550627475) (lf 950350790772703252) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610987) (lf 8707718968091217477652) (lf 138001528610987) (lf 138001528610987)) (lf 7315693605) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 1335324) (lf 1138823) (lf 1138823)) (node (lf 87421577519247) (lf 14161281128) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341883) (lf 1062940782262845478) (lf 8523341883) (lf 8523341883)) (lf 16846266603)) (node (node (lf 110512261111941) (lf 7822320286348798918672) (lf 110512261111941) (lf 110512261111941)) (node (lf 10920940892388331929608) (lf 1062965523690389572) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13490503816) (lf 103365099814948) (lf 13490503816) (lf 13490503816)) (lf 112434676543674628493180980)) (node (node (lf 113810124955783) (lf 116559507521576) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228259883) (lf 846758103201513484) (lf 4228259883) (lf 4228259883)) (node (lf 1990867) (lf 103366039240754) (lf 1990867) (lf 1990867)) (lf 3277077)) (node (node (lf 954862087049461892) (lf 139652204838996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996995749) (lf 855787292823371790) (lf 103915996995749) (lf 103915996995749)) (lf 15101305037) (lf 3359055))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (node (lf 123156108132496) (lf 116009483436068) (lf 123156108132496) (lf 123156108132496)) (node (lf 581699) (lf 1062946279820984368) (lf 581699) (lf 581699)) (lf 139104127639757)) (node (node (lf 9597722763) (lf 112160387203096) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 846758102933078024) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939107644646129676) (lf 8707664934791293583398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114816747)) (node (node (lf 3288473609) (lf 7527172396562072010796) (lf 3288473609) (lf 3288473609)) (node (lf 7449600015) (lf 6272640659568023879692) (lf 7449600015) (lf 7449600015)) (node (lf 974919) (lf 12617416808) (lf 974919) (lf 974919)) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 1062965519663857672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292327) (lf 6272631656766815633428) (lf 12819292327) (lf 12819292327)) (lf 15101304993) (lf 3318163))) (node (node (node (lf 1006706695) (lf 14228676692) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 122608164356138) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 104464343007294) (lf 117111747289221) (lf 117111747289221)) (lf 1040495)) (node (node (lf 42334217707533) (lf 13825064988) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416805) (lf 6494001586253917896712) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532717255) (lf 792727000690589738) (lf 131405532717255) (lf 131405532717255)) (lf 14093884496544902529118)) (node (node (lf 792721505079361672) (lf 102266795671606) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879678096) (lf 792710507210866700) (lf 11879678096) (lf 11879678096)) (lf 1007709) (lf 3260715)) (node (node (lf 720660063086346376) (lf 950350790370050062) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11584834533905444192282) (lf 8781442893991406600212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1892515) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 1134986279256293392) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981128999074) (lf 116011094655026) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503794375) (lf 8707628904894762926116) (lf 15503794375) (lf 15503794375)) (lf 909361)) (node (node (lf 7527046280383705464964) (lf 112160789856286) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 882808890184990728) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510206993) (lf 882808892869345328) (lf 6510206993) (lf 6510206993)) (lf 3227907)) (node (node (lf 46731190509573) (lf 113263120072776) (lf 46731190509573) (lf 46731190509573)) (node (lf 102816619585683) (lf 1062926485658894348) (lf 102816619585683) (lf 102816619585683)) (lf 2056403) (lf 3391803)) (node (node (lf 1279072873654468628) (lf 950357387842568212) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9224227824150619963546) (lf 1062930883705405460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906676933) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (node (lf 8191075032088930599054) (lf 14161281140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 103365502828586) (lf 69823216672799) (lf 69823216672799)) (lf 16040943819)) (node (node (lf 110512261243017) (lf 8265069165716397735952) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653543) (lf 1071986467847127148) (lf 11879653543) (lf 11879653543)) (node (lf 7181295691) (lf 1071946878650482724) (lf 7181295691) (lf 7181295691)) (lf 8523800631)) (node (node (lf 927828394321764486) (lf 7822320299542938452008) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288653839) (lf 765699906978791436) (lf 3288653839) (lf 3288653839)) (node (lf 102762089264516544363790356) (lf 8707718984583891894322) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3424537)) (node (node (lf 3691192343) (lf 7600977402648716738632) (lf 3691192343) (lf 3691192343)) (node (lf 12148056213) (lf 1062927584633618446) (lf 12148056213) (lf 12148056213)) (lf 16980353229) (lf 3391829))) (node (node (node (lf 9463472261) (lf 13087752250) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 116009483534372) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 855781796473192498) (lf 1663171) (lf 1663171)) (lf 139104127590573)) (node (node (lf 10403045515) (lf 138548666662936) (lf 10403045515) (lf 10403045515)) (node (lf 1053944578930204834) (lf 792721504474628104) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306960629957) (lf 1071960076548161574) (lf 130306960629957) (lf 130306960629957)) (lf 2072701)) (node (node (lf 88520417992841) (lf 109963242962996) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450033) (lf 8781397853597086302220) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 8781713133058793504830) (lf 1728711) (lf 1728711)) (lf 3178789)) (node (node (lf 1261056275853262868) (lf 950350790235832332) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12282405017) (lf 8707601874500905631764) (lf 12282405017) (lf 12282405017)) (lf 942187) (lf 3473761))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 1071972721200316458) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 1071986464424575084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 140203773452495)) (node (node (lf 81000834017446539126980612) (lf 17046683676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 747672311913824264) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071978770998051014) (lf 1062952877561839658) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 115457101795695841518534718)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 801717706465624076) (lf 32439284441139) (lf 32439284441139)) (lf 614427) (lf 3440943)) (node (node (lf 1946378251) (lf 950363984509779982) (lf 1946378251) (lf 1946378251)) (node (lf 11585104749883086422042) (lf 8707664924895688933396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1990819) (lf 3178869))) (node (node (node (lf 40134926082057) (lf 94567664025616) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 1062965522482430002) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 7231916400593078714404) (lf 15503777927) (lf 15503777927)) (lf 860209)) (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 855758702970912776) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167980561) (lf 103365905121328) (lf 5167980561) (lf 5167980561)) (lf 3326211)) (node (node (lf 83418980840616371454885892) (lf 139651399532616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6863008549520194945170) (lf 792721504877281294) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2056347) (lf 3350935)) (node (node (lf 1302559) (lf 1071972719723921428) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 801730904363253796) (lf 139100906021045) (lf 139100906021045)) (lf 1892455) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 10939924496) (lf 155655) (lf 155655)) (node (lf 10551960982613777367054) (lf 116009618112550) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 138551150198956) (lf 1062939682751217700) (lf 138551150198956) (lf 138551150198956)) (lf 16040911015)) (node (node (lf 92918464454791) (lf 112159850332176) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128487) (lf 129756533588076) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 7010564478907416199204) (lf 57729259970569) (lf 57729259970569)) (lf 68727329415253)) (node (node (lf 5301854223) (lf 7527082322370501181480) (lf 5301854223) (lf 5301854223)) (node (lf 6936768500368374268044) (lf 720654015100207116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510157841) (lf 8707746005082144538672) (lf 6510157841) (lf 6510157841)) (lf 3293449)) (node (node (lf 117108257235077) (lf 139651667968076) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 747675610448707598) (lf 29140480991253) (lf 29140480991253)) (lf 6241820749) (lf 3260741))) (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 950356289404665892) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551833759) (lf 1071950180540858410) (lf 140200551833759) (lf 140200551833759)) (lf 8389501035)) (node (node (lf 7379454317793767399558) (lf 92369177608216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342749833) (lf 846753704886501384) (lf 11342749833) (lf 11342749833)) (node (lf 13893197963) (lf 846773498109362214) (lf 13893197963) (lf 13893197963)) (lf 8523833451)) (node (node (lf 1140973581) (lf 109962706092076) (lf 1140973581) (lf 1140973581)) (node (lf 4228210727) (lf 87970326315020) (lf 4228210727) (lf 4228210727)) (node (lf 990909030104334484) (lf 104466221957182) (lf 990909030104334484) (lf 990909030104334484)) (lf 3391773)) (node (node (lf 10268893319) (lf 9371900865823608832078) (lf 10268893319) (lf 10268893319)) (node (lf 11437260579116744491030) (lf 765699907515662356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 778271) (lf 3424599))) (node (node (node (lf 11074117765) (lf 13690830915) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 950363986120392742) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 107764757299268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1067481769849749676)) (node (node (lf 7453250302387237781643) (lf 954855485616750620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 6125057697579801018376) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 8781713119864653971494) (lf 990904631520952460) (lf 990904631520952460)) (lf 16980599021)) (node (node (lf 97317584773261) (lf 138550545711156) (lf 97317584773261) (lf 97317584773261)) (node (lf 401425) (lf 765688909446594572) (lf 401425) (lf 401425)) (lf 122059885166742) (lf 3162407)) (node (node (lf 88520954929289) (lf 122608164110348) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148088985) (lf 8781397857995132813332) (lf 12148088985) (lf 12148088985)) (lf 1925349) (lf 3195235))) (node (node (node (lf 11208417415) (lf 684626310076760080) (lf 11208417415) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 122608164405296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302198343) (lf 7010510435711887654948) (lf 5302198343) (lf 5302198343)) (lf 139654017630414)) (node (node (lf 112711552835723) (lf 1008919572671741980) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460059301) (lf 8707628889501600137224) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510207053) (lf 1071950177185366058) (lf 6510207053) (lf 6510207053)) (lf 2089213)) (node (node (lf 1220629) (lf 112162668904506) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 1062952875548573708) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1810635) (lf 3277107)) (node (node (lf 10671579283) (lf 122606285127700) (lf 10671579283) (lf 10671579283)) (node (lf 103916399583387) (lf 1071960075340202004) (lf 103916399583387) (lf 103916399583387)) (lf 7047258149) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 10201096216) (lf 1204357) (lf 1204357)) (node (lf 105014166282395) (lf 122607493185586) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576148511) (lf 103365234393126) (lf 34638576148511) (lf 34638576148511)) (lf 13282128667113555558440)) (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112224777) (lf 14966816884) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490503876) (lf 103365099716644) (lf 13490503876) (lf 13490503876)) (lf 68727329169461)) (node (node (lf 113809185431687) (lf 109962437656616) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709974640019669132) (lf 8781289767206029213708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 680003) (lf 8781713125362212110384) (lf 680003) (lf 680003)) (lf 3293453)) (node (node (lf 954846693886673028) (lf 139651802185806) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685058227) (lf 846773496498749454) (lf 12685058227) (lf 12685058227)) (lf 6241755165) (lf 3490121))) (node (node (node (lf 4630585349) (lf 12214255651) (lf 4630585349) (lf 4630585349)) (node (lf 88521290481808) (lf 116011094540324) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044446) (lf 855780696961564720) (lf 139650796044446) (lf 139650796044446)) (lf 7315497005)) (node (node (lf 2885787659) (lf 100065759117336) (lf 2885787659) (lf 2885787659)) (node (lf 3959791659) (lf 6493893499862860808200) (lf 3959791659) (lf 3959791659)) (node (lf 5167947789) (lf 846774597621006374) (lf 5167947789) (lf 5167947789)) (lf 16980599019)) (node (node (lf 26939175837705) (lf 123156845821996) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449436175) (lf 6493992581253686394892) (lf 7449436175) (lf 7449436175)) (node (lf 974937) (lf 1062957276816310340) (lf 974937) (lf 974937)) (lf 3522845)) (node (node (lf 10671546503) (lf 950356287525617672) (lf 10671546503) (lf 10671546503)) (node (lf 12819292339) (lf 855771900063236116) (lf 12819292339) (lf 12819292339)) (lf 1826975) (lf 3391835))) (node (node (node (lf 13221798021) (lf 14227767331) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 950356289807319082) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 12617777268) (lf 125908377215173) (lf 125908377215173)) (lf 1957999)) (node (node (lf 15944059559941) (lf 12482723868) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964965) (lf 7010501413119470108680) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097415308) (lf 7231916403891613597738) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16980353213)) (node (node (lf 792713258540826760) (lf 7822338320538517733428) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318390276241) (lf 6567833600744187363340) (lf 97318390276241) (lf 97318390276241)) (lf 6510288969) (lf 3506473)) (node (node (lf 10805780629) (lf 116007872921612) (lf 10805780629) (lf 10805780629)) (node (lf 100067639099544) (lf 6567833605142233874452) (lf 100067639099544) (lf 100067639099544)) (lf 1925351) (lf 3309929))) (node (node (node (lf 13745036271623) (lf 918813493921284112) (lf 13745036271623) (lf 13745036271623)) (node (lf 6912663591) (lf 1062965522348212272) (lf 6912663591) (lf 6912663591)) (node (lf 6912794631) (lf 6567806592340562624548) (lf 6912794631) (lf 6912794631)) (lf 7449976881)) (node (node (lf 112711552835717) (lf 100066161770526) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884139) (lf 8781442887394336833544) (lf 130304812884139) (lf 130304812884139)) (node (lf 647241) (lf 8707664940288851722288) (lf 647241) (lf 647241)) (lf 17047716064)) (node (node (lf 29139004497941) (lf 138550948364346) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816485367955) (lf 1071933684510949388) (lf 102816485367955) (lf 102816485367955)) (lf 2056415) (lf 3424567)) (node (node (lf 12550627467) (lf 950352989795991572) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 855765300845985812) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7852564549) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 548892) (lf 1204359) (lf 1204359)) (node (lf 105014032031895) (lf 129756533358700) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705567) (lf 1071947981517602854) (lf 69823216705567) (lf 69823216705567)) (lf 15906726091)) (node (node (lf 92919001391241) (lf 8265042144118633463824) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 129756532932712) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490487432) (lf 855774096133701668) (lf 13490487432) (lf 13490487432)) (lf 13724936101521842143284)) (node (node (lf 711647915559436422) (lf 123156577386536) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288686607) (lf 666609717644263436) (lf 3288686607) (lf 3288686607)) (node (lf 1728659) (lf 1071960077353467954) (lf 1728659) (lf 1728659)) (lf 3293461)) (node (node (lf 954862087250813060) (lf 138553498501216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 99517816152213) (lf 103363623321614) (lf 99517816152213) (lf 99517816152213)) (lf 16980386013) (lf 3457359))) (node (node (node (lf 2483200005) (lf 12482723875) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837821472912) (lf 1062965521542905892) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 614467) (lf 1071953479075741744) (lf 614467) (lf 614467)) (lf 139104127639725)) (node (node (lf 10403029131) (lf 113259898847256) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 8707529810309797806088) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 855787294433984550) (lf 130305886871749) (lf 130305886871749)) (lf 17114816699)) (node (node (lf 79724190736521) (lf 7822320301741961707564) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328842870677880846) (lf 6494001588452941152268) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 581655) (lf 1071986466303623276) (lf 581655) (lf 581655)) (lf 3473695)) (node (node (lf 1253401) (lf 950340894631034892) (lf 1253401) (lf 1253401)) (node (lf 12282290327) (lf 6493992585651732906004) (lf 12282290327) (lf 12282290327)) (lf 123709958095008) (lf 3375457))) (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 950367284923760682) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311429) (lf 129753110380648) (lf 125907840311429) (lf 125907840311429)) (lf 909391)) (node (node (lf 24740957888517) (lf 14227767324) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416781) (lf 6567788562548890320904) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 8707664936990316838954) (lf 113813078204559) (lf 113813078204559)) (lf 14093884496544902398014)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (node (lf 11879645328) (lf 8707655913298387664908) (lf 11879645328) (lf 11879645328)) (lf 761883) (lf 3391789)) (node (node (lf 1269787) (lf 950352989393338382) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 792714906062684180) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1990891) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 86871082516496) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035920284480454790) (lf 122608164421682) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512007) (lf 765702104391434276) (lf 13490512007) (lf 13490512007)) (lf 893033)) (node (node (lf 918828891648401546) (lf 113260301500446) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577765) (lf 103363220668424) (lf 130304007577765) (lf 130304007577765)) (node (lf 647185) (lf 103365905023024) (lf 647185) (lf 647185)) (lf 3285391)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (node (lf 133603213631667) (lf 738678309348737038) (lf 133603213631667) (lf 133603213631667)) (lf 1728667) (lf 3473723)) (node (node (lf 1279072873654468620) (lf 116011094409236) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9224218816401005428890) (lf 747687708834709540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15906676901) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 11275624488) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843104918) (lf 14966587508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 855777398426681386) (lf 8523341855) (lf 8523341855)) (lf 16040943787)) (node (node (lf 6198790635083801870468) (lf 10200776728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 129756532998252) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 1062939679798427684) (lf 13893214411) (lf 13893214411)) (lf 7986798647)) (node (node (lf 927828394254614662) (lf 7822338313941447966760) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449485351) (lf 792721504743063564) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726248130400632852) (lf 855781793520402482) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3473689)) (node (node (lf 3691241495) (lf 7822338331533634011208) (lf 3691241495) (lf 3691241495)) (node (lf 103915996881045) (lf 1071934784022577166) (lf 103915996881045) (lf 103915996881045)) (lf 1135030266232471756) (lf 3424597))) (node (node (node (lf 10000343173) (lf 13423108168) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 122606553301028) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 97867273142322) (lf 1613893) (lf 1613893)) (lf 130307497500845)) (node (node (lf 11476787339) (lf 139648178307096) (lf 11476787339) (lf 11476787339)) (node (lf 1053936882281627786) (lf 801728703729385480) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 103365234032678) (lf 121509793800333) (lf 121509793800333)) (lf 1711436586065756268)) (node (node (lf 97316511015049) (lf 112162266251316) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288703017) (lf 6494019602851450667020) (lf 3288703017) (lf 3288703017)) (node (lf 1728663) (lf 1062953973449588798) (lf 1728663) (lf 1728663)) (lf 3227941)) (node (node (lf 10330573011789929414664) (lf 950352989259120652) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499317) (lf 6494001592850987663380) (lf 1499317) (lf 1499317)) (lf 876611) (lf 3490145))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 116009886187562) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 129753110446188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144045712696983758)) (node (node (lf 81000834017453136196747268) (lf 918844280247222300) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292645) (lf 8707610875103090622472) (lf 97318390292645) (lf 97318390292645)) (node (lf 999912930287337614) (lf 1071960076816597034) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114816751)) (node (node (lf 12013707411) (lf 123157516910646) (lf 12013707411) (lf 12013707411)) (node (lf 32439284424723) (lf 8707664920497642422284) (lf 32439284424723) (lf 32439284424723)) (lf 1007643) (lf 3457327)) (node (node (lf 3959660571) (lf 950367283044712462) (lf 3959660571) (lf 3959660571)) (node (lf 105016045559987) (lf 855787293226024980) (lf 105016045559987) (lf 105016045559987)) (lf 8929278100447367282850) (lf 3277173))) (node (node (node (lf 79791760605864921497911300) (lf 98965710602256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 116010423058482) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 792723701350400036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1657385143260479536)) (node (node (lf 2080514063) (lf 139648580960286) (lf 2080514063) (lf 2080514063)) (node (lf 103915460010125) (lf 1062924286098735112) (lf 103915460010125) (lf 103915460010125)) (node (lf 794701) (lf 8707718983484380266544) (lf 794701) (lf 794701)) (lf 3350935)) (node (node (lf 83418980840616371656237060) (lf 113263388508236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8929061901273753084066) (lf 103364831592462) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 9224371956932425629850) (lf 3547567)) (node (node (lf 34636696870927) (lf 116008409792532) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021037) (lf 103365100175396) (lf 139100906021037) (lf 139100906021037)) (lf 7047274535) (lf 3441023))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087408144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 116009886548010) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138551150149804) (lf 90170691846180) (lf 138551150149804) (lf 138551150149804)) (lf 15503777959)) (node (node (lf 110510650499207) (lf 113259361976336) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112241161) (lf 129757338894444) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028745) (lf 801730900605157412) (lf 7047028745) (lf 7047028745)) (lf 68727329415221)) (node (node (lf 87420906365067) (lf 7822230227550390878248) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 6493893502061884063756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 598033) (lf 1062946276331290672) (lf 598033) (lf 598033)) (lf 3326217)) (node (node (lf 117110136316053) (lf 116562057658446) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412517) (lf 846770197963816974) (lf 64324987412517) (lf 64324987412517)) (lf 8389369941) (lf 3293509))) (node (node (node (lf 872488965) (lf 12080930868) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 1004399484933111844) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015844192414) (lf 93469226729514) (lf 105015844192414) (lf 105015844192414)) (lf 8389501029)) (node (node (lf 7379454317793767399556) (lf 7822176175558769311768) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879653513) (lf 630578721601978376) (lf 11879653513) (lf 11879653513)) (node (lf 8634004080183119200394) (lf 7010555472807673069606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523833403)) (node (node (lf 26939175854089) (lf 112161729380396) (lf 26939175854089) (lf 26939175854089)) (node (lf 2886000655) (lf 1062937482385784844) (lf 2886000655) (lf 2886000655)) (node (lf 120960574963860) (lf 1062953978281427006) (lf 120960574963860) (lf 120960574963860)) (lf 3440925)) (node (node (lf 12282175639) (lf 950337595827666952) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 792721505279934484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1843423) (lf 3490135))) (node (node (node (lf 13221601413) (lf 13691805772) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 116009617653798) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 12617777256) (lf 117111747322053) (lf 117111747322053)) (lf 1135037413930401964)) (node (node (lf 1155085) (lf 11543085084) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 6493992579054663139336) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1062940779310055462) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980598973)) (node (node (lf 97317584773257) (lf 139650057355316) (lf 97317584773257) (lf 97317584773257)) (node (lf 3288703017) (lf 8707628891700623392780) (lf 3288703017) (lf 3288703017)) (lf 6510288981) (lf 3375401)) (node (node (lf 10805780631) (lf 950363984375562252) (lf 10805780631) (lf 10805780631)) (node (lf 1482921) (lf 6494019607249497178132) (lf 1482921) (lf 1482921)) (lf 1990885) (lf 3309923))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 950363986791481392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528711) (lf 747687705076613156) (lf 4899528711) (lf 4899528711)) (lf 1144045712696983758)) (node (node (lf 95117487743109) (lf 92369580261406) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 846773496096096264) (lf 95119232770189) (lf 95119232770189)) (node (lf 647245) (lf 8781713122063677227050) (lf 647245) (lf 647245)) (lf 17114833121)) (node (node (lf 15944596496403) (lf 113262180548666) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 1071960074803331084) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 2056413) (lf 3309875)) (node (node (lf 10671579275) (lf 950349691261059092) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 103364026073108) (lf 105015911276715) (lf 105015911276715)) (lf 7852630117) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 13087473688) (lf 1335429) (lf 1335429)) (node (lf 88521357582479) (lf 14161510560) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705591) (lf 855775199403425830) (lf 69823216705591) (lf 69823216705591)) (lf 7315742763)) (node (node (lf 110510650499205) (lf 139647641436176) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 1071972722542493758) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514207752328) (lf 1062952877159186468) (lf 110514207752328) (lf 110514207752328)) (lf 13724936101522781798452)) (node (node (lf 113810124972175) (lf 112161460944936) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 6272559594774731063308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1062946276868194352) (lf 1745107) (lf 1745107)) (lf 3178773)) (node (node (lf 954862087250813074) (lf 123159530176596) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148170917) (lf 792711606722494478) (lf 12148170917) (lf 12148170917)) (lf 8389369885) (lf 3457357))) (node (node (node (lf 1409392645) (lf 12215148598) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 122608164306980) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139650796011678) (lf 882802294725836848) (lf 139650796011678) (lf 139650796011678)) (lf 68726792233005)) (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (node (lf 3959775243) (lf 639585920856735752) (lf 3959775243) (lf 3959775243)) (node (lf 7315496973) (lf 7010564480006927826982) (lf 7315496973) (lf 7315496973)) (lf 16980598971)) (node (node (lf 1140957193) (lf 138550008840236) (lf 1140957193) (lf 1140957193)) (node (lf 4228177935) (lf 846766899294666764) (lf 4228177935) (lf 4228177935)) (node (lf 729111) (lf 129754989428840) (lf 729111) (lf 729111)) (lf 3359007)) (node (node (lf 12282224791) (lf 116011094310920) (lf 12282224791) (lf 12282224791)) (node (lf 12282388647) (lf 1062937482922655764) (lf 12282388647) (lf 12282388647)) (lf 1843297) (lf 3490139))) (node (node (node (lf 7231862348606289805445) (lf 14228414548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 950357389318963242) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 1062953976402378814) (lf 117111478853765) (lf 117111478853765)) (lf 8523735147)) (node (node (lf 24740957921293) (lf 13422362652) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 738665112659066888) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 792726999885283370) (lf 1695823) (lf 1695823)) (lf 1139548160517701820)) (node (node (lf 792721505079378060) (lf 9298113875234985246772) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318323159184) (lf 846773496364531724) (lf 97318323159184) (lf 97318323159184)) (lf 6510288921) (lf 3162411)) (node (node (lf 10268876937) (lf 950340894765252622) (lf 10268876937) (lf 10268876937)) (node (lf 1531963) (lf 846773496901402644) (lf 1531963) (lf 1531963)) (lf 1990887) (lf 3342697))) (node (node (node (lf 22541666164743) (lf 927820693310242832) (lf 22541666164743) (lf 22541666164743)) (node (lf 88859811120682653817520134) (lf 116010288840752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 846770199440212004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 909417)) (node (node (lf 774698310208405636) (lf 102265185058846) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 801715507442368520) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302198289) (lf 801737498480230448) (lf 5302198289) (lf 5302198289)) (lf 3162371)) (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213615283) (lf 76973599424524) (lf 133603213615283) (lf 133603213615283)) (lf 1826971) (lf 3522871)) (node (node (lf 1279038238836817932) (lf 950356288330924052) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150620029098) (lf 8707745989688981749780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7852564517) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 1597468) (lf 1335431) (lf 1335431)) (node (lf 105014032031887) (lf 129757338665068) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 792727003643379754) (lf 4228309023) (lf 4228309023)) (lf 15906726059)) (node (node (lf 110511187435657) (lf 7600977371862391160848) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766245) (lf 130856044576872) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 855774096939008036) (lf 1663051) (lf 1663051)) (lf 8523800691)) (node (node (lf 927820697673220230) (lf 138549740404776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449485355) (lf 8707529812508821061644) (lf 7449485355) (lf 7449485355)) (node (lf 1744981) (lf 103366039339058) (lf 1744981) (lf 1744981)) (lf 3375385)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (node (lf 12685058213) (lf 1062952875682791438) (lf 12685058213) (lf 12685058213)) (lf 14832804045) (lf 3490127))) (node (node (node (lf 4630683653) (lf 12483584058) (lf 4630683653) (lf 4630683653)) (node (lf 123156108083344) (lf 1062972118612672548) (lf 123156108083344) (lf 123156108083344)) (node (lf 1614019) (lf 96767761612848) (lf 1614019) (lf 1614019)) (lf 130307900154029)) (node (node (lf 11476770955) (lf 116558433779736) (lf 11476770955) (lf 11476770955)) (node (lf 129204227498123) (lf 738678308946083848) (lf 129204227498123) (lf 129204227498123)) (node (lf 112713566560397) (lf 103365233934374) (lf 112713566560397) (lf 112713566560397)) (lf 16846315707)) (node (node (lf 88520417992845) (lf 100067638165556) (lf 88520417992845) (lf 88520417992845)) (node (lf 11142328850567661961230) (lf 747674510937079820) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 974871) (lf 1071961172301643838) (lf 974871) (lf 974871)) (lf 3490079)) (node (node (lf 1261021641035644936) (lf 87970326142988) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855784546461073558) (lf 846766899831537684) (lf 855784546461073558) (lf 855784546461073558)) (lf 876645) (lf 3408225))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (node (lf 95119098552453) (lf 116009886089258) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182341) (lf 130852622024808) (lf 125908377182341) (lf 125908377182341)) (lf 8523735119)) (node (node (lf 42334217805837) (lf 15033171996) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 846767998537875464) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 855787294702420010) (lf 131405532717199) (lf 131405532717199)) (lf 14093884496544365527102)) (node (node (lf 3422724115) (lf 112162400469046) (lf 3422724115) (lf 3422724115)) (node (lf 97318323159184) (lf 8781442889593360089100) (lf 97318323159184) (lf 97318323159184)) (lf 679963) (lf 3457325)) (node (node (lf 2080612379) (lf 950357387439915022) (lf 2080612379) (lf 2080612379)) (node (lf 11585104751532957909018) (lf 846774596413046804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1925315) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 92368640737296) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 950363986925699122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 6567833613938326896676) (lf 15503843527) (lf 15503843527)) (lf 7315726385)) (node (node (lf 918828891447050372) (lf 116558836432926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511117) (lf 1062952875280138248) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510190665) (lf 1062952877964492848) (lf 6510190665) (lf 6510190665)) (lf 3293443)) (node (node (lf 83418980732527781374738436) (lf 123158724870216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 133602945163411) (lf 747685508603494414) (lf 133602945163411) (lf 133602945163411)) (lf 2056395) (lf 3506491)) (node (node (lf 10478164980977407000588) (lf 950363984912433172) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 765702107344224292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15369543845) (lf 3359103)))) (node (node (node (node (lf 1597579) (lf 13087604776) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104910) (lf 950350791846445092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911309471) (lf 882798996190953514) (lf 105015911309471) (lf 105015911309471)) (lf 16846250155)) (node (node (lf 7379382255801213173892) (lf 900803493189877784) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766217) (lf 5239505895649074839560) (lf 11342766217) (lf 11342766217)) (node (lf 15772262603) (lf 6494019617145101828134) (lf 15772262603) (lf 15772262603)) (lf 2056315)) (node (node (lf 1187857) (lf 98967589650476) (lf 1187857) (lf 1187857)) (node (lf 4228259855) (lf 801728703997820940) (lf 4228259855) (lf 4228259855)) (node (lf 102762974726246480931749908) (lf 8707746006181656166450) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3490073)) (node (node (lf 3691175943) (lf 8265060189303468556360) (lf 3691175943) (lf 3691175943)) (node (lf 846776247694688404) (lf 8781713106670514438158) (lf 846776247694688404) (lf 846776247694688404)) (lf 794719) (lf 3490133))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 950352991003951142) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1062947379332612146) (lf 46734412161093) (lf 46734412161093)) (lf 139104127393965)) (node (node (lf 13624270987) (lf 7822320290746845429784) (lf 13624270987) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 103364831543304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 855775195645329446) (lf 130305886822541) (lf 130305886822541)) (lf 1711436586065756252)) (node (node (lf 97317584773263) (lf 113261777895476) (lf 97317584773263) (lf 97317584773263)) (node (lf 401453) (lf 6567806579146423091212) (lf 401453) (lf 401453)) (node (lf 1827015) (lf 1062957271984472132) (lf 1827015) (lf 1827015)) (lf 3260709)) (node (node (lf 1261056275853262856) (lf 950356287794053132) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12282306713) (lf 846767999343181844) (lf 12282306713) (lf 12282306713)) (lf 942147) (lf 3514795))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 950357389721616432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 6494001601647080685604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139654017663206)) (node (node (lf 81000834017453136398098436) (lf 927851479636181020) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511147) (lf 8781397851398063046664) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071978770998050958) (lf 103365502468138) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 17114816703)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (node (lf 63225878470707) (lf 855787292689154060) (lf 63225878470707) (lf 63225878470707)) (lf 104576584825608356753915930) (lf 3506479)) (node (node (lf 3959676955) (lf 1071972719321268238) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559979) (lf 882808890990297108) (lf 105016045559979) (lf 105016045559979)) (lf 7315726437) (lf 3309941))) (node (node (node (lf 79791760605869320014209030) (lf 100065222246416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 116011228954686) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 8707655926492527198244) (lf 1646665) (lf 1646665)) (lf 7852679219)) (node (node (lf 43432789811215) (lf 9371900839435329765406) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304812884133) (lf 1071931485487693832) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510190609) (lf 8781505959779352690736) (lf 6510190609) (lf 6510190609)) (lf 3514795)) (node (node (lf 99516071190675) (lf 116561923440716) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 855771899660582926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510321749) (lf 3178821)) (node (node (lf 10551960965571011592206) (lf 116009483894820) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139100905971885) (lf 855774099891798052) (lf 139100905971885) (lf 139100905971885)) (lf 7449927751) (lf 3473791))))) (node (node (node (node (node (lf 1106053) (lf 10200834072) (lf 1106053) (lf 1106053)) (node (lf 88521357615255) (lf 116010289201200) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 765703206855852070) (lf 1564735) (lf 1564735)) (lf 130857387475110)) (node (node (lf 110512261111943) (lf 116557896908816) (lf 110512261111943) (lf 110512261111943)) (node (lf 26940786647049) (lf 130856045215854) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527523827993837576) (lf 8707664933691781955620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 68727329300565)) (node (node (lf 113809185431691) (lf 100066832859176) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707655931444491223180) (lf 846754804666581004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794641) (lf 1071953475720249392) (lf 794641) (lf 794641)) (lf 3195149)) (node (node (lf 117110136283269) (lf 123159127523406) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412501) (lf 765690008958222350) (lf 64324987412501) (lf 64324987412501)) (lf 6241820701) (lf 3342661))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954577) (lf 950357388916310052) (lf 123705863954577) (lf 123705863954577)) (node (lf 139650796044470) (lf 801737501433020464) (lf 139650796044470) (lf 139650796044470)) (lf 8389501005)) (node (node (lf 1138699) (lf 94568200896536) (lf 1138699) (lf 1138699)) (node (lf 792726454291169416) (lf 8781280757807751200776) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 792724800862027814) (lf 1679437) (lf 1679437)) (lf 17114833147)) (node (node (lf 1140973577) (lf 113261241024556) (lf 1140973577) (lf 1140973577)) (node (lf 7449436199) (lf 87970326413324) (lf 7449436199) (lf 7449436199)) (node (lf 117112082825364) (lf 1071961177536184382) (lf 117112082825364) (lf 117112082825364)) (lf 3473693)) (node (node (lf 10671546515) (lf 950349690455752712) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578646) (lf 801728704534691860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1827023) (lf 3539287))) (node (node (node (lf 11074183301) (lf 13825761358) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 1062965521677123622) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 129754989854828) (lf 125907840344261) (lf 125907840344261)) (lf 9298226494919463764140)) (node (node (lf 15944059559947) (lf 12080021532) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 6567779555349635563528) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464460) (lf 6567833617236861780010) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16980484317)) (node (node (lf 6493974569610265067656) (lf 7527172400960118521908) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288702993) (lf 8781415867995595816972) (lf 3288702993) (lf 3288702993)) (lf 5973385289) (lf 3424553)) (node (node (lf 10268893321) (lf 1004407179904008204) (lf 10268893321) (lf 10268893321)) (node (lf 1482905) (lf 846770198366470164) (lf 1482905) (lf 1482905)) (lf 1876163) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 7822104113566684741648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691323431) (lf 950367285326413872) (lf 3691323431) (lf 3691323431)) (node (lf 6912860231) (lf 8781397866791225835556) (lf 6912860231) (lf 6912860231)) (lf 7449976937)) (node (node (lf 112709673787525) (lf 94568603549726) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 792708308187611144) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302231057) (lf 1062942978333311018) (lf 5302231057) (lf 5302231057)) (lf 2089185)) (node (node (lf 46731190509587) (lf 116560715481146) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816619602099) (lf 8707718963693170966540) (lf 102816619602099) (lf 102816619602099)) (lf 1810587) (lf 3359031)) (node (node (lf 12550660251) (lf 1004392886789505044) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 855765300040679444) (lf 105015911211163) (lf 105015911211163)) (lf 7315693637) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 286748) (lf 1597573) (lf 1597573)) (node (lf 105014166282383) (lf 14966816928) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 91270203375654) (lf 4228341791) (lf 4228341791)) (lf 16040960235)) (node (node (lf 110511187370117) (lf 7527172381168909221904) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940892388331929636) (lf 116011228364862) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 110514207752328) (lf 1071960076413943844) (lf 110514207752328) (lf 110514207752328)) (lf 13724904574675183108148)) (node (node (lf 113810124955787) (lf 113260972589096) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288686631) (lf 6493920523659648335884) (lf 3288686631) (lf 3288686631)) (node (lf 1728707) (lf 855787295239290930) (lf 1728707) (lf 1728707)) (lf 3227925)) (node (node (lf 7822230218758660702340) (lf 138552693194836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170901) (lf 8781442890692871716878) (lf 12148170901) (lf 12148170901)) (lf 15101305045) (lf 3490125))) (node (node (node (lf 2483134469) (lf 12214362166) (lf 2483134469) (lf 2483134469)) (node (lf 123156108132504) (lf 950363985986175012) (lf 123156108132504) (lf 123156108132504)) (node (lf 565315) (lf 96767761514544) (lf 565315) (lf 565315)) (lf 110016824868412175078228012)) (node (node (lf 5033517067) (lf 109961363914776) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 8781289765007005958152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551661581) (lf 801732000116785190) (lf 59928551661581) (lf 59928551661581)) (lf 17114816755)) (node (node (lf 3288473613) (lf 139649520484396) (lf 3288473613) (lf 3288473613)) (node (lf 7449403407) (lf 8707601870102859120652) (lf 7449403407) (lf 7449403407)) (node (lf 778263) (lf 130854501073000) (lf 778263) (lf 778263)) (lf 3408159)) (node (node (lf 12282159239) (lf 116007604387848) (lf 12282159239) (lf 12282159239)) (node (lf 12282388631) (lf 87970863284244) (lf 12282388631) (lf 12282388631)) (lf 1585320401457348696) (lf 3539291))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 116011094589482) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 1071961175657136190) (lf 125908377247941) (lf 125908377247941)) (lf 8523735119)) (node (node (lf 42333143965709) (lf 13690830876) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 8781388844198808289288) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 8707655929791062081578) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2089087)) (node (node (lf 792721505079378056) (lf 9371900851529957670964) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11879678120) (lf 7010555458514021908492) (lf 11879678120) (lf 11879678120)) (lf 5973286937) (lf 3244331)) (node (node (lf 10805780617) (lf 950349690858405902) (lf 10805780617) (lf 10805780617)) (node (lf 34638576115755) (lf 8707655917696434176020) (lf 34638576115755) (lf 34638576115755)) (lf 1892547) (lf 3178861))) (node (node (node (lf 40134925950983) (lf 1008885487810871312) (lf 40134925950983) (lf 40134925950983)) (node (lf 819747502366670982) (lf 122607358607408) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893181639) (lf 7231889378995314442276) (lf 13893181639) (lf 13893181639)) (lf 7449944113)) (node (node (lf 918813498284261508) (lf 109961766567966) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511141) (lf 8707664918298619166728) (lf 103915728511141) (lf 103915728511141)) (node (lf 794703) (lf 855787295105073200) (lf 794703) (lf 794703)) (lf 3195139)) (node (node (lf 46732801155093) (lf 112163608428616) (lf 46732801155093) (lf 46732801155093)) (node (lf 133602810945683) (lf 8781713105571002810380) (lf 133602810945683) (lf 133602810945683)) (lf 1728715) (lf 3359035)) (node (node (lf 10478164980977407000588) (lf 1004399483859370004) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150620029082) (lf 8781713109969049321492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6778560549) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (node (lf 105014031999119) (lf 130856044986478) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 801734202898137130) (lf 8523341879) (lf 8523341879)) (lf 16846282987)) (node (node (lf 110512261177481) (lf 8265060158517142978576) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 14160920680) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 8707745998485074772004) (lf 5302231115) (lf 5302231115)) (lf 8523800679)) (node (node (lf 927828394321764490) (lf 139649252048936) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228259879) (lf 738678309214519308) (lf 4228259879) (lf 4228259879)) (node (lf 64327135043605) (lf 855781792715096114) (lf 64327135043605) (lf 64327135043605)) (lf 3408153)) (node (node (lf 2080579607) (lf 139654889193596) (lf 2080579607) (lf 2080579607)) (node (lf 12685058197) (lf 1071960074937548814) (lf 12685058197) (lf 12685058197)) (lf 16980353237) (lf 3375445))) (node (node (node (lf 4630814725) (lf 12482797626) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 1071972720797663268) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 103366039699506) (lf 1630403) (lf 1630403)) (lf 139104127590605)) (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (node (lf 837764100167843978) (lf 765699906710355976) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 1062952877293404198) (lf 130305886871693) (lf 130305886871693)) (lf 16846250171)) (node (node (lf 97316511015053) (lf 102266661453876) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567661928462) (lf 8707610877302113878028) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 103367511432038938879508502) (lf 104461390118974) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522847)) (node (node (lf 10330573011789929414664) (lf 950349690724188172) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282405033) (lf 7010501419716539875348) (lf 12282405033) (lf 12282405033)) (lf 942181) (lf 3440993))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 1062965521945559082) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172896167502018) (lf 10738368616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 140203773485263)) (node (node (lf 80999653353768227677749252) (lf 16912449564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 7010510420318724866056) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131405532684431) (lf 103365502369834) (lf 131405532684431) (lf 131405532684431)) (lf 14093884494345342271550)) (node (node (lf 10134659219) (lf 113261912113206) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 792710508016173068) (lf 1466419) (lf 1466419)) (lf 1007691) (lf 3359023)) (node (node (lf 1946378259) (lf 116011094360078) (lf 1946378259) (lf 1946378259)) (node (lf 11585104751532957843482) (lf 7010564470111323176980) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1925283) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 7822176171160722800656) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 950367285460631602) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165191) (lf 846773497975144484) (lf 13893165191) (lf 13893165191)) (lf 892977)) (node (node (lf 918828891648401540) (lf 123155906297886) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812916909) (lf 1071960074534895624) (lf 130304812916909) (lf 130304812916909)) (node (lf 630857) (lf 1071960077219250224) (lf 630857) (lf 630857)) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 138551887888456) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133603213598867) (lf 765699907113009166) (lf 133603213598867) (lf 133603213598867)) (lf 1663131) (lf 3522875)) (node (node (lf 1279072873654419468) (lf 1062965520469164052) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399665325) (lf 792723705108496420) (lf 103916399665325) (lf 103916399665325)) (lf 129757741613220) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 11544059948) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843072142) (lf 950352990869733412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866551) (lf 93469226631210) (lf 140200551866551) (lf 140200551866551)) (lf 15772246187)) (node (node (lf 7379454313395251101828) (lf 954846689523630104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653541) (lf 720652915320127496) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 846770199574429734) (lf 13758980235) (lf 13758980235)) (lf 8523849851)) (node (node (lf 9346855575561) (lf 100067101294636) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449600049) (lf 103364831576076) (lf 7449600049) (lf 7449600049)) (node (lf 121510330671253) (lf 1062947376379822130) (lf 121510330671253) (lf 121510330671253)) (lf 3522841)) (node (node (lf 10268893331) (lf 8265069196502723313736) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 738678309751390228) (lf 1499191) (lf 1499191)) (lf 778319) (lf 3539285))) (node (node (node (lf 13221568645) (lf 13690830883) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 950357389050527782) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 97867273240626) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1135037413930598604)) (node (node (lf 11476885643) (lf 10603446300) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578863022218) (lf 87970057879560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 1062940778773151782) (lf 130306960629901) (lf 130306960629901)) (lf 1711436586065690716)) (node (node (lf 88520417976457) (lf 116560312827956) (lf 88520417976457) (lf 88520417976457)) (node (lf 3288670225) (lf 846770197829599244) (lf 3288670225) (lf 3288670225)) (node (lf 1826967) (lf 1071986461069115496) (lf 1826967) (lf 1826967)) (lf 3309861)) (node (node (lf 1261056275853246472) (lf 950357387305697292) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1499305) (lf 747678908983590932) (lf 1499305) (lf 1499305)) (lf 106994141370981130044981282) (lf 3539297))) (node (node (node (lf 11208351879) (lf 17046986878) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 1004400585250062384) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 6567788577942053109796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407344877774)) (node (node (lf 95117487743115) (lf 954873077803057180) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 6494019600652427411464) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998018190) (lf 8707746001783609655338) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17114718399)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (node (lf 92484965266054652776169490) (lf 882808890453426188) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1827037) (lf 3162419)) (node (node (lf 3959644179) (lf 116008007139342) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 103364025974804) (lf 103916399648939) (lf 103916399648939)) (lf 7852597349) (lf 3252619))) (node (node (node (lf 79791760605869320014209028) (lf 102264245534736) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 116011631607876) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028805) (lf 792723702155706404) (lf 7047028805) (lf 7047028805)) (lf 16846315699)) (node (node (lf 5301739535) (lf 94569274638376) (lf 5301739535) (lf 5301739535)) (node (lf 130303739076749) (lf 8781713103371979554824) (lf 130303739076749) (lf 130303739076749)) (node (lf 630801) (lf 855780694008774704) (lf 630801) (lf 630801)) (lf 3547567)) (node (node (lf 117108257235091) (lf 123158993305676) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929061900174174208146) (lf 8781388847497343172622) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 8389402717) (lf 3195205)) (node (node (lf 10551960982613777399830) (lf 122606553661476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 103916332548268) (lf 882795697656070180) (lf 103916332548268) (lf 103916332548268)) (lf 6912794663) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p28625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ac24d89230af601dc0e789aa9d7316ac10c8c0900be09ba75bc1a111fe247c13385ab103e088c10c810d0212249c13786550cc2304a6fdc1990a9a0ea43b387f70e2a06e40b1816d1c0a24a24dec92511fe107448f82670b56207c0d08eb710f20d34079833f019e2ccc4de8dfa9d6f06840f385ab0446086408684e3124d3ad613383a89d670cdc758c7fd0eb71f5c3ad4eaf82da07c2756c58d1d5705ac73c8e4903713aa62098d5b8b42356a753c163036d3a960c3818100413a8e2d581ad03ce0882750c4110da53a7e0ed8e789d3b165c3664e9b893615ea74cc7290f7a1fc26adcd5b03fd3a5e2b2856707dd38be2d58e2e9d2b02240408020874f0e9c3b4c3d50ed23a4e3f587709d231fdc3b347a18fee1e8429b4e8f8ab638c2746c7fd0f271f5c3c94e8b82da06e2734c5a3083239a2744c4151a893a1e1ac8d569d0b16ac2108d4c9d0706142924e818b42106c7154e7f821a35aa73ec5110af539ee34f8e309cf305ac0f84e1780ea06da704c1d50d3e104c0f88e091c2d39de70487f49cd31a7c7348d449c0b14347024e758b0238b26f4c50d1bd11efe71681970f7e07fc39bc77b0e6d39ce2c885b29ce30e9c737c7e10ed539b62c0854d1c5a06e4735c7b70e331f8438c4e699ab238c2733c6510dad38ee71d872c9ccb15342ce81dd1aba07fa731c6b10d5e176a730c0410312006407a4e5f8a1a149a72ec5a90d6610843704e5b821a136a72cc50d0b2a149272bc50d0a49395622285209ca7126c2614e518a1a14823ddc7bd0f75393e0ad83789c9b076c0f84e4b83e2392670887169c8f07540cb8e0d03fd35766ae81b89c8b06ac052c4730a85028e05180070149390e2d180fb040539060b68e158a12385271fc6a10d7938f61b383ee9c73168471c4e3b8fee1eca70bc5a11c2d38e62d787b30fee385e39687f51c2d38de0f281050431386e2a485091c351db63bd876c9c6b1ecc719c7f70fe938c62d0869908321b4a717c41d035a3532716c54d0b5d38ae32886d49c53077435085a303360d6420583d50ee21fac39781fe9c4f11bc24847e98fd61fa2712c7ed0f36146a711c7b51a8d38863ce87bd0fe21af23cdc7e10f3535ce28485450a3635cc6a34e1f8fd238763f587f89c37146c0dc8e198f321fac38b4e1783fe14d43694e158a361e6c3f0872503e130b661687e88e6b1ef439a4e139ada07c2708c7eb0e45383e34f86bc9c1b07c4705c72d1c131fdc3904e0783423532324c5a50c9138162cb85249c07079410d4e018b2a11142914dff8946358a6fec0b51b25373630d865c8c0b09043028dcc9bcf09042a186051bcd37ee6e582709bf3174c2eb815f06fd0fb612183ed1b1e0aea6fbc04101e91c763de871c9beb1c7c39c4df3826e03b207bc6030cb903ce079800901ed132e301861b099609da6f8c615057137be0898ded80ba150a6f5c20f084937a62c785249bcf01941394de581760aea6f1c57b1a8612d407a47858f621e126f0c0f51bbf12dc25f857a9bbb11c42484ddb82b6376602081889baf12d42bd4dd58bf6182a25dc4bb0af518be306862e9ba711cc0104dd1823a0d4a06dc0ab01b5373e21785170881373603282749b9718142a14dc98c1e19026e3c1eb03d20082383c7e50e0d37162e9865c8ddb1bb40024dc380be0aec2e582769b8307a41f746ef8dde00126dfc5f30c8136f630e857a88bf10d425e845e9b7710bc2f5851708851c3e38787df0e111d7e25c84b30af51c7e3f1875e8dff1bfc38f4db98dbe109a6dbc575098d1bde37b87dc9b6b10d422f4db380ca150a6d8c7830fb71f443ed4daf847e010c17d825c9b5b017c1394dab84de09c400885cb057d36a626b85428e871f8c3a147c7847e012c2fa82628df716fc37d87c69b4f10dc03084d70c0211ea6d2c63f1b471844309857a9b43183c32e4d9f80320ac41bf4d99852608fc6cf82610b82170c6cc4d9f800e002413985cb05751d8e30a82ba86bf05541af46f38de61d8a6cec435009617d422d4713886a012c2fa845c8def1bdc389474d8fc61d326cdc6150c85366613984cb80220aea262c4cb0ac61312385c7b10e151e0638487df0f01365e11f804b0bea098239dc7df0e7536562f4803304a1364e30d82ba8f9f1d343f187ce8c93163c2d946458c8a170c32441198fee1cb208bc117002204626c8cc8b07122f7a6c7c0c10af5363605e857a9b1702ec30a82be8ccb183c3324d898b4a16ca6c3c5a51b0b14342a14acd850609ec5664d698b4a35a26b2c5a71ac9360e05a82df01d9271e30d865e938b27144e385429b03187415d4d7f9aea196a6bec3f31af71adc35a85da9af3354c1108d7783ca00826bac6190c2e15ea6b9c7b51ae31fac3cc4d6f83ca030a6b6c723185b1fac3da4bff97fe0a7c6164795962e0a7c58d46fd8dfa1e52297c5350a5e1b4a6b5c5a708de35a624d84da9acf16946b2c46f09bd358e23785a509b5358635686cc9abf1acc33f837e8cc7186c15f46618cc6172c3304d5d8e5a1fdc38a4d5b8da6356639a87bd0ffd355e0ed83d49aab187c2bd43ed87c602fc15e43eb87da15e41f54d53834e078c1104d518c6218dc2ed4d4f8c6618e42ed4d4d83ce086a6a5c359074d352633686691a59351e2ce85450afa16ba6a2c19b03fd350e05980b70af535062eb85c3008e0992126c2370499) (ReplayFast.packedGroup 6 0x37f61218dfc9b17090c6c54f118c06271a6c0c2431b01357e1228d5e8cc7090c3314265847e0992131c23f04c5115e21a845688bb10d422e46818a221a020b0c51302c1097e11f825e84c308fc130425d847e097213ac24104e909de1208276856f090c15b4273848209ca138c24104e109be120826e8a47143429144a58872129222cc43508b1116e21a845a89b7169c26d447b886e11ea15fc243057d0ae612182b8857b090c15e42bb84860aea26ec5a709b913662d384d889bf169c26f44e18b4e1382370c5a90dc10dfe122837e86fb09141be4379848a0de21bdc24506f5087e2d5821e843316ac10c4d4d8b56353210dc5ab043508762d5821c9d4710747514d9985b636626a9c5ab1aa53c3e22484c29e1b00fc0504f07807e026a110c5ab04413b0676081b89dbf11c42a14ecd89de3b7c7664ee58026063a75cc49b098d39960cb8e649c0316bc01045278072026a290c50d0a41149628c85270b1e13c447f83c7080a14944918ed31caa39ca292c58f0a1a149430481cb18891d9e2d3846f0a85149e28c850d09e20f1c202891d0ece07140e08ba91896149c1c48d9717f51d9e278892d0782247c772892b0a3214343b388e703aa39a449785a90a8611bc75c476789e20f1c2028ee50a3214343b381cb044638047394ee59256248c28c8ee50396396427a89249dcb13c41e3840511fe18246224e379d261cba3b3ca0f07820f1c40f88ff034231142a1860518160a1413f8abd17f600f412e45af8b5638da28cc4f1125a23fc49485af0a32229c2a486e7125e1a7c56e891d0ece0eec48f4e8b80d210ec24647678a92066434c8e8b0e2a1fdc3b38e829d6f125406284c68a3313c42d7892d0a32089447381d50dce24bc7348ee49c4b145c5364add8d16389228cc5190b5e1e6456e8e7389e23c1c47f47998b4a39ca2d7c92909e224b449585af0f32229a716c59d1d6d1e660b685450b3a14242c68e2d0f6a1fac3cc851b0d1624742ce83bb1cda3b060cc891e8b5f13c44948f1112561514496858d0b3a16bc3da87eb0f32142428d868b1e1d1c8e0ea81f08b67163472645199252248c2a3850909e224b42c688ff1e1a3c54453816d00f216cc78c87eb0e461e643d58519087610f449285910dce24bc2d0869f1e3607547604f1b8aba07bc24a80c509853c6638b81b7032e3b0647385051d8116ce47f89230c1216944968f190b653c564948f0d1246151c278892d1e2a089447381d5078e247470ac68b1c293c564918f151e193c6625386270c8a314a78bc1d51cd11e3e3f887bd0f1d3c562d284f70b6716cc2c889249c4b14242c68e249e271e743f84f1182e63c3e1e3891c9e1b248c280892a9e171a7c2c686bc9c4b1af40b98e249ceb167473a4f0790f20d541a48f069e130414084802095bb0d3c56e4f0790f224b4492864501e6189c0678b528e5b1fdc3968e889c2b163470a4f0583423a12781c59d0b5d3c060ea8e889dff392c0da4efd89363bee2c884c09df316941128e069def0e5c1e54ef58b46065c0ff4ef38e3206f2778c1631cad3bbe2c98d888d571aac35485da9dd3159c2bc86cc9d9f39ac0da4ea18a9e06f2395c77b0e5524860d08223012a07423b0c7df0ec113c677484f112423a8476788a71ddb167473a8eeb8f661fd63fb87f51c571a947154ea18dc63a844974ee98dd224aa750c4f11d422482715c4110b4238aa771c6a50b42103434c86d29d430f041e3891f123a387634c8ee31d421dc670e87709dcf160435281db082638e671c852d0a56356a772c3c1123d3b8e352840d1d0d3b8628985429cb716ac2378e5a9dbf04344934ea18d4a16847504edd81ce008276dc5090a313b6606781f289e31ba42784ed79dae30ba3b5c7310fc21dac75a4ed780ee073c5734ed384523622733c1631c0938560b98e1489e313c449585a31da61fdc39686e3125e1fd420d8e669dab05cc0f84e6789e20754371892f0b46399a769c5810f6616bc6a3854b1252248c2cb8e5509f62492768cd451d9f1b8c4974ecd89f614042778925124635ac4934e6783fe14d47334ecb870e07c237ac0050f621bd2764c58103aa1efe2d187be9b27090c6c94ec7832e06e2762c1eb093e15ea761c16303e135162d184191a893a262d18e8895bb02540a8814f016203d40228041091a15040e844f18dd213c23cec7bd0f392b3e57e8acf04fe2b723c8c7f70f2138f635683f91c791d8e01c80ec837f090c3b141b5837e14b40da4ec1844e21e2741c4171d6913c64738e8309e13afe2ad855103e139562868e549d7b14347004e838dc63a0a75dc44709893a0e4958e83083a3a8c71783c1046a043475cc4ef124d1f563eb87d49d0724ac1fc891d123e16740f38e83114e05ac75bc1991cd93a0e4978eb71bf7141c43c44f18dc613c2290c44b0a4113c6278892e9b87152474549bd8a1a165c74144f191ce24ac0f386ad09e20fbc4de8ea31c5e0d9c48e80f9125616841e088a7046a05ac08689270caa39d473687b30a6614d43fb87910fea133c2ab86d0937b23fc495891f137a229c34c841704ce37ea4dec91f0d5a079c1f885ab103e06847038221044602ec6e1841710f223fc1a6826713570cfc65244f191fe079c2d5881f0d5a101c20e891f0d32099c6fd88a7034226f42cc8eb710f20d3419f8eb9041e26ac27889269357)) (q (ReplayFast.packedGroup 6 0x1bee37d806b00093ebe34f8adc8f5719343d54fad82da38b27d5c72d0f6536fe30a8dbe9f5305b43eb4e139c2639d27d3c5b31f4b35b473a4fa383aa3a2408c87b31ce93e8605a82ba9f3f248c3d94f9d9d221c52293c0590a4d3e6e01f8db49f3310e42bd4f978876130a721c41b1c8538ee71d8d469f2b356436b4f93882a390a7c8c61f01820aea71ec1e71c793e3e0ee84130d4a38e27c6c04304c93e2e3d58785087d3e266cf8d591ed13e1e35983ee9f0b38cc6cf47818f0210fa723c69f1c8d3e0e0ee840f1de93da60ee8f688caf196432b85da9f0317c422d4d4583aa35127bfc1d503fd3c8e23d8542918b066c79145258c4210ec26441fd918a07f41e485248eef1ddc3f94f7d8e4635b47814f7b816203b27bcc6b30dc13dde23784d89e5738443f48f2a9eeb125c3d24f738aee131a7b8c10b00413cd679a851a9edf017c13b4f6d8d5a0fe4366492b86e61a02492c6991e6121e62fa8db489e3102c0ee8f1c83fb24ac27881fd10f213fc3cc89249ed738440f74dfb8846086a495c92b03fa37ea7b4c4131de93d9e022845a8df316840cc86990df21ffc3684f658cc231627b1c58502de1a2c28d4f61807e02727afc4230dc13d467a88dc29e4707747914f5d80aa02727adc09d1eb3004c0c44f3d8d3e3cf2052c05d01493d5e34f86d09e9700fc01c84c489e33d2c37484f09eab0104076436986d21a02747c44d0919248e08c8e331d1e351248ec3671d460fbc1f586b71bc913c67a581fd10f224742788505124524be0f38220925b00ec04e4929882e1b4a48ec87909fe2492278c8c5125a1b9c49784f11caa24a2453c019031113c634f84f1114e152448e4f5388c21e8279ece311e7a3d4637f88009e9f11342494f4d8176364a48fc419123e38c27a5c1fd04693d2632a86d69e8f35d426a84a49e8b11bc26d4f3d833206f279dc49f09853cde01f84589c1312742bd4927816203d20fec1fd124a13c427b84e51e751fae0d787ea83fb3cf40fe8798923f1ffc473c735040507f645381fd1246153c79e822711ce23144538f37123d07f60fe89271e7213c20fecf3d09d6248c11388e7118a07544538197020607f43978d711e7a13c404b88a71c123cdc24986e9125210ec49685490b0a3b6a7a1c41b1d913d060cb81d503f93cfe2c08f0303aa1ecc08c81fc9e7b24ac278850109de3cee49189271e73025c7134f3782da35e44944f359ae21ed47814f33834e0082798c69f0da53cbe10f8f2d8432079c2134f2b9d7e1af2794c7ed0d793c9e3258f258936136248ec3c515ba2472791c6a50816356a790c1a702c13c7e30182769e1b35d432f4ed18ca21b5a766c3cd08053b0609c808b0f893a0e05a80f48e1b1bb43864e79809617d41324e739c221ef248fc8a7032e075427883bf078a39cc48f891d0e2a3ab408c8ed1125939ce27888a7077e3b02736c04908b5391e32886d08fc71f8c06c4e458936136a720c651082e1b5a704c445092537c60db8e191db536ae0cc8dc29b3f1a7c74047e38de21c22377c07b0dde1c0228cc46f091513c62788879118a146473985051caa248a278c4f1118a1464324892b0fc614044914d9580aa016c26d4d7982c6396257dc82115f535ce2ca8e5089e323fc45387e3124601e4462851909e204e409f84eb09ee14044938925125635a42ca849b00b63c342614afb814200ec01f8e5e959b00ec01f8522904306bc3fbc05b0a8513c647f89230c12146427884eb09ee249c49287f70b2a2b9c338867715fa2bec3078641103f113c72847f78b2a126c0a1813d098e130c26e844f1b911f8e3f188c50a32192449584fb1caa24923f2c6210d7d1f8e46285190a1a13c4496881f10421f9409c8085011a395449287e30dce089c49788e703aa39a448f84e5124e37fc3b387eb835200823f2c8c50a32124c7138445124e139449247e392563b3411747e18c1e190a3efc58d1c111f5e2ce8e6c8fa3168c72347cd8b0e39023e2c5ab1af11f0e34c8e828f8315f46b947bd8b1a39e23d8c5ab1c891ebe1218daa8f5b090c6f844cb8486132a140c28115990d7e00d8d9e847b08f41af4237846e36523bdc225117d08062d1820086c708f41b14361847a0d821b2c23d06c90abe11d82ae887f10bc21f4441885e1102221c42f0885094611b82508a37142428d451d8a121472369c5a10da508162d1820483fb168c0fe42038b46080a36ac5a10da91b462d086d08db3168436c44cf8b3e133a127c237049d092e11b824a8eef1dec3bb47a78f7a1e9a37cc7bd0df11ca63de87288f171ef43c546f18fbe1bc23d4c7e50f511bbe3f286ee8eff1f943bf478d8fae1e323aac7d70ea91d263eb87488f131f843c447478fc21d1a3d1c7eb0f451d4e3f587528f4b1fdc3d2476f8fee1dba3abc7f70ead1de63bc87cc8f0f1de43c347038f621c0a388c7d10e2116fe3f185be8ddb1f8c37645bf8f8216fa3d5c7c50b7d1ea63e185be8abb1ebc2ae47a78f5a15723d2c7a90ab91e8e3d5855c8a6f1e9c29b47898f4614da37cc7a50a6d11b63c4846c800b1be400246f18de20012754c6a503ba3aa2136c5fb047308e41364f1d833607fe2d181fe9e3700641bf4e558b2a395278cc1a104351b5e2d086d69e2b165c2904e038b56380a727c2451c9d381e2d58e069b7700d46dd4de5848637926d6c2411b59) (ReplayFast.packedGroup 6 0x16247ec4ed98b163b627dec1991f79247e0cd891ea177185485d505989de4162720c6991c813f261618fc888db16043914431886211b2293c29b0a4d41462519050a08702d48215025807a4092863c0bb056d37ee0d68dfa9c7b107471e4f638a923d8a7fec5d30b9a197c33f86e09df705cc77d44df89be137423b8ffc9e8f15ec05e8f46a18b38542ad8adca187079c2d586ad0b3215ea7bec1e704313bee2be85451ef9388628784370a8532663458e2098cf163c7284c658872175421b85cf18c92b3e21a84391df52b0e5618acf050a0a2c6334c658cba1362573c65d09c12b66150826095872bf4660827d19310a065618ae7050231941438ad88da7104c36990c18a6a07fa1f3c3e70af542fe21a8437012a1232573cac315ce31ec13e8ca6a17b03540f650bb85c2190a85cc1b10a852e9e1ac8c36973f2e9c1c28b9e8f9b041c25184da87a7163c29143d187a6156c1e846c18a921f3235dc6bb0aa21b0271ace751c6a3b8a71cc1d51c713d2639b88011e9142de2a8855b0f7d42ce39b88010da9419e53190b314a1117e02285f108bd283e2d285ab20ce283a85ac24504860fca738c0b51ce10d360a0834c9beb37d41b245278282149a859c2c3145942c600680f4a15f2a1453182d1145940ce0219032a15b010c13050ab8d921baa854c13d022d429e33e8364a14b18541ee82b8a147270c51682cf14c5428638380d8a13f00f4130509d86ce10b284dc093045d426603d87030e7d425e2e58642926312bc49840d7805e02a406b8250a0ff41fc47d509588262542849c67d02aa0d8a848c6551311423e3018270a11b017c137508b91da106c4b6508980b209ba843c2e707e5231634c88c4845b047411650859e220a9a06bc70901ad420e2d285ab046138e634f8e389f1f15f47c7508188321034476507f881625b283ec5a90b4a1baa83dc40f082223ea83cc29b00b241de3018272a0eb014c11c507380aa046a838c11d01dd41be1178a0ea0db105c20a88faa0d718d42ed50698176198a833c3c7045d41962d385a90cc1418e3018dac874b00bc12543a3874a14d41d1506180ca017c26d505f8c2a0b846f24787805e0932382c07b0f0e1c1282ec2290f31416e32a86d4933313ec4cc505989ca13ac4ce499989de14044cc50578c1e18fa82ac5971ca1414e22784c0a0a3043c6b7504f82b202e4010504d915e3954458504b80be4032824c08903060742823cb4d18ee0b5467a504585720afc05a830c98ab18542f982e70c8530ce62c8c330cea3152821c2e5008603d262ec13f09852b4615f8302958b165c2cc8db495872b141448283051a2b0a562cac5051609fc5684ac598ba2b12820ccd719160b0c6794caf99162d841678cf295db2afc607827d18012b4e576828b04fe2b4a576ccaf04fa2bb281fc03b014140c681f9031167e0b2c5965031859a40c281fcb63191a0b2466c503d826e136a81dc0090032062a81cc27f050631da81bcd2519aa0b345ae5035807a40ce2f98260a0630b54636502f80860972816cd431ea940ae38b8e1103d931ce6398c9b058e31fa814c61b057131761428c5ca04f3e9474f502585420972811c5810e5b0754391872d0e4131ae635902319d60b0c6435023858e0b2c63a502180320642635ccd3198e0b44635501f9a863fe4076501d9ca2064280dc10d0cbd40662f9825ea02f01040c84f6f8b1603540fa41f78c063dba0f6c1ed0aa607da80ac111021e0082809c0b501dd4046023804b0a45403e2e1865ea01b09dc30186e0a0173e7c7814f6b9ed61cba804c58f200b39448028e56a00f395c728815b200b01240c44f9588323e546a250039b9609da800cd531ffe08843e2857708ee136a7ffc5410356136c7fec4a300413fee2bb82209ff3010402285229e133f8c7848d779fc6087c10e81ab1aed3fde045808300413f060218fc09feb02c408a4ff38a2e316a7f8c54d1e053fbe2e2837a9f5707547d58d469fdb15d42604feb83ce087271dce3b1e393fa623b810b09b53f9e61b8ba907062fea7f2ce3707a93f8e0f181a704351f0634587c09e6b15f479a4f2183c63c823d5c1970f55001606580049fc31ed473a4fdf83c615ea7eec03901dd386e0b78e1a9e6706ac79949a38ca6268a7edc1d51de93f6631386a10d7d24a634f89289d1711847454fbb82de3eea7ebc4a50af53f561ac840b1a1d1e9e3d387f09c37161470d4e219c42146a7e9c6b10dc13f4615b8fc68e131cec38447ed8a9216143458f630f361fb471f4fcf8c5a1afa7e6c3031b160c327e3cfc71f9e3f346644fcf85860b3c59f4fcd85922d327e3cc771f8e31b27e5c2c305a233627e4c2cb19e93f1e1628b2c9f8b055c0d84ee5800e3b92732c4131cc935760cb8d5d1de93f0e2a88f0295172a2c6254fc18be60bfc13241b9833206e221ec43d1db53c4e7898e0e9f7f002415d4fbb8b0a3eea545cc37070a2fea539ca8b145a0e145394e7185da06fa159c2b30bb51db63b6880096f339c43fd4b0383b616340f94aa996062aa40958b789f373e6c2454fbd82d606e27c9c19b1f25388e03981b483273844711418d8326002c0c64fbb83321a2c70d4fb98fd21cba7dbc00901391f5e6a287350ffe106434c8ed08f5705ac3eb40c78dea1eaa002c0cf018e10fc3c380049f6b010c0764fb3817600827d8c0870041))) (q (q (ReplayFast.packedGroup 6 0x38242ed4f8b9e8e1b826fac3b7117936c632890c081d7038c0758020917b1b8483183b4912310bc7c545b58b6a16e46fa825090ef1b7c33046938bd61a4a433c86710ee01e4039889090cf219c45e4c058582190a349c5171b9e36c4349476187060e1c602473b98820f3c60c45b78e9e1cec3b085b6a3b30ecc6f34f2d85de0e5412f4237871208da648cf2d0859320607680b30431027e0088009013d2f565ea8bb519220e1c6404bd5a3b22f541c28be4a3b30e241c18d14a3af0044004809aa3ab00d4221417782aa05da1b1c67d06c5474e02a8ff4a3a3078c10c4f3b8346088c08482188f0702542ca84451d7a0134246817f1ba6038479d462f859618ba37bc1550a2e19f40bb86f70d21110e0bb87830885473e0098019022947361bc8e4f02ba07428e5c1d51c750f5687583d4a3934374184825ca38f0d0465251c59ada16ca8e1c5130a1a06428e0c0e702a146fe0288025023e01ea8dec2a5039e026a823c0bb057d2cb68238b2ca377079c3598e5d1e9a0fc2825d00d209606ac110461d8c3a0af28dcc721236f16cc8dac1631bd146ce1338336a363136426e84770225411e8d89047059e2d8a8d8c2d505a22d32596cc8d165a411a8d7c61d05711c360b587d082eb1c340ba51ad82b206228d5c0eb03f9469e11281a11e5a469a8d4c0991c4d3a3608690e7044e158c2b384db0a820862101c203040214cc29a85590ab6133c74686d8a34f0684112821ea34b002c00483df05c60af42e9837e8bbb00942ee84af2347120c21f51a185ce43528cfc37906f6004c2e68276a33b04748b9850512e9466e0b98b10a33318546f251978b023c0a8cac16d0fa1464e1e0882ca3231ed43f49168a31f01747e251698afe45a2873c2271b1118fe259863e887b151c21e461f8c3e439a80fc50d203d3ffe0d38ffea31b06647565123a246130a297c41b0a5d1b4e0ee8e3302321a943695189883619448c4517b8c06373268bc19b22f514be08c852f01f6345a8c5c471091546263d990c1823238cc36a86d70ab64302721c501115d14be7198119083614bc7214b2d85a62cb235dc68b0d7521de43b80751231461e02382649cd739ac0db5185a1de1b32889c69f0d7d416e289851106f91a36889868c91cf416c3ff810311cd460e23a84daa3031c540de517f9ad624f28bec103121d4576280915ca16f01cc0de500b8836194485b86d50ffe1eec39a8ff10aa63bd26adc54d032e106434c900b216e154c6ad517b8d32356a754c54d1d5145e620d905aa2ef005c00e84370226136a8bac49f01853e662878f98a2e714042838880a2e3180432f516f893613728b6c63d0d9945ae3508c2d8afe441461686be8f071c443c151698d42459e31486be9d37169c74d516588a2148a8b1c77f0f91458624e82baa2bf126c7bb4e7d8bb635ec73e515d89de25c28adc4750a8545667208934a2af390446451558c9e23428a9c63d03f945460b6851aa29f103c4a8514d82c611b28a5c967081625626aec41b1ab945266a180f4a28f025c1a59106a28b140427d896ea28717c46da514191460924454513f808e06420a3c0e5028d44f616a8c30a2771664074863d1d7105f6023825c82c305f40b0404d8306013289ccec31cad44de12282410769375e2cb850d0d5a0f846eb8e50a26b0edc0fb513383aa05ac6ae5131848a090c1f5512f9fd2371a896c41b040144ae20f8f79076a3c441fa4eb58336105475a51298be239423b5c19b082a1dac74451278082062a892ce491d8d448e2f88640a243163431691111d321afa88fcd9f11b1447674489548f7f102c3df4fa59f4a2c0a2e5c5cb0c811dde3bb86bea237175c32051198ca60cd288bc451098532662c28c989bdb01846f647bf8afe1efa754c57f1d5138de71b83d6a22b0154010416183d20582889c5bf0fb144462c580d503e51c3e38780d8a21f178c12845b786ca16dc12846bb8c521aea886c05f0225442e1db8272809b11345668ff920220132884c0e90989441e0748150a20b15fc7815103832e386a880cda70a85425620c9094a1cb068c87250ff883e3de222bc5f108ad43f62c48fce8f1f187c25244b18f1e12c287ad0f5096143ee1d78542a1f311bc2464dd3886e374a7cdc46f1f36389a87bc7eb0ecd43d621d8c66993305bc64c50f38d3e1a844b6509d87e642741f84ae78c721b32270c27708ea180c27045cf8b9e10dc2ea843915cd229605880550225219e452807710cd21e60258878a1e30e640238262a1df011c86a50ed8b92175c32150eb84de09c40318dcaa1d338cc72050e781820afa872c4731b09438e11f8243060543860ad838f06f9437e0ad83ee8c7f17c4309863ea1bb17cc13150db8c2a18fa86cc0550135435e2e285d30c7d43562f982649ee3041c7b850d385620fc2868c5a708de36123e6c46f0f99433e3e687eaa19b02142494fb185560f5a754cec71a6f39ac7f84d178ab60802681c1971d51332e237848b092200fc7d84a9994d62a4c3378a9881cb037c072802097cf345c5f383871a6d05861b5816098e731cc66582d10586339a665cd0d0596334244cc89905a60b1466f48999a060b346654161833e05821eac1a300cd01fe27f84fb09ca226203ec7f91d260f52000c07d000201fa865c21d0b07159c6c4443d8b0610f2864c5812015386e3458e1a9fb3) (ReplayFast.packedGroup 6 0x35da619c25f04ba170c00482bc984719dc3348bd08cd730cc611866b0cde314a611cc310cce30ba609ce5f0b35301e3e38e5086370c6c6098315180d0c6e18d830f1845313e6268669189d2b7611390ca820302a408087e291cf151456e48618d3e44822eac41b11cd171e2ea85c710c13cd60b68f3498bb165c7cc4acfa44a3faa430cacf24b24972424c86110921644933484990c2212462e84f31009317621a8439086e13942758d89108a20f462e848c84030754100526b8d3e49a60cb9202a4cf21242728844a4cb07543de52638c9e1a64368512d820644b2930c3c1045d497e2ca8522a4bb10d421c8591098539ce73987b4a4b71604757525981d219023d3ce1f0d7d125e350859f092e1e9a92bc2270c91495639b88011f9f104c7e74861909213bc42c4829905238744305253844a1e62928c2270f3126d662585b281df04742cf84a7092e162c76c80cf01de1c844da87a4a49f10d4633524d83aa392e7258ec69f331ab47cc524b8a923262924d1dd1a8d3e662d581e71f311c362c3841b0e19491e2a38e149c73106c71c52458ae215ac2a152438ca6262a920c0791dfd0e6e023839b04b9177e2ef84830f9d2a7e16d8ad88243048454f4fef9fde098a91ecffd06f948ee10c857321d548c62cc8e9a9a97103434c8d4b1dc546c610c85771cb5468e24884930892374a8cac821159a026a85bc00904c9352e3b68d4aa127113472f4d4b8332352a847c1851cb11e9e3d38fd8a0230684213821a9fbf19446244e178a9e385a7adc5871d5d07fe0ea846d1c1607fa756c5131fbd35566aa83f49d43169c2a14de39c9206da6e7c1990f8532b601d8f5a989739246e14c1f8056468a60ec0791d412ffe20a8b189293099c4a44b778a9a3ef2591c54d1643066485b4b198b1a1c323b4c769074507060e08542956f1cd4278494986b21024656494780e63bfa482c5872329240e0ea81971d591e561ed838b06f5085610a80b92362045a37bc0451bc508e613c834e81e303c411c82cd058e48ec16086f717f6310c614829f1b2d1bde37b890316421e546cb4903872a3e346d785f517fd1bde5fb8b1706a204dc5b9832517e61a4e14c834e81e308e416682c7247603c43398c01185e0e5414f8daf1645179e11d80ad00a21bb2221c5170bce055437b862d088518be160834e8bbb0e546d742758762423a078c5e704720b1c91d862105822fec9188c29008609d413c82a105262af46228c0b0056120c2fd832516f602c409b80f1094e458c8d142758c4248ec5fd9231008608e41638c290582097462285dd1752312c1c082c104ea00d431486928bbb0b0402182978732097213ac47d090648f455e42399832177460e829724762fd41608239053e18ba11ccc25072a179c23e825d1b5e097c003800b008e00f458c85c10b8a2e8c55b84af183e145c3e7877d0e861c7c11c8c2512060a146038275073e0eb48498c169207240c72a89048f9f00d46e745dda4762fd402582c10bea1f3c1324297a4762fd4317829f183e48ec5fa82c1052e011c12e839b18310a5e14b8ab724762fd41608d97183a120c3108ba316ee48c458c84af0bba1df43a1924300160e5412f8c250b8a145c4a38239870e305c1be839f075a301c02985fb050a08e24a3c949128e16548084b77808609743e7c395183118be60a8675183d0a5e91d8bf50c420b0401e92410f9e30543178c19248a0a5c603831916ee04cc7bd5245858200f4921c39504b9490691d8bf5058200f43109025054248f41ca9230a47b050491e523f802203b291ec09f01d948ee31086732475429e0aa90a69be702c46f95231a4622c7a91dcc1f0596314a56cc03d15b148e601f8f80a46f009425591a2a46b30641648bfaa4670b041a85231988e0b3460c522f858a3062916c2c10c8948ae16080f28f9f1f3c16982cd18291f3e61082c5186118be58d8b25058e2c622f4c2af0bd21f3c3175229844e38ba913c1851bd11bee9098d591d0101c603886faa44b08d411881a1125d43d679985429f9f195435286d4952b19ac33a8a949f6316347e74f8b82da3b6a3c6c4111f61087621086b31f160872393c7270e561e343f986bf0aae43d287ed1110ab643f2911c1e70af545462c391509e531e6c2ad8f28a44300e404e801101dd07be2c3816d03dd487e2bc8218a43b3a9472b521b8b2e15ea90cc1e70342088c10d52178342088c7be52158b5a1baa909c0fb2259484620887f91d263ec230cc6190949483e0688b24a41b15dc2b3844901ce130a905ce111c9948261c98e4ea34717848d1520783ce1acc21083f0a40b423c370520388363a046ac8f7e867f0cfc8d952018682194c19b51ff9f8e0c0c0fe4ecf9d9e3c0a8fec51106fd47ee1a2834710e947e605e8114a3ef2c6c08f8ab898d30b3463445cb8b82172a8b8c5431aea45c28facd491a5e19cc6994fcb828604dc10c4fc9a3ea3f2c7e48cc8a3eb31dc64682c718d947ce0f28218a1a700846e390d29dab161c76a51f184463c128f7ce5b0ade1d9a854c20f2151458e8b1860aa3db07142a14f2d853e3cb28f5c2ef204947668ec90eaa3d30f7c1bf51e7834208947be51e58b1a459a8f1c03b0321478670f8fd89f4f05ac7d34e1382d6384a03ec6a5081a0d6403e8ee29f63076c7d851df8d42355a8eed0e90f65476e29884ce9c13)) (q (ReplayFast.packedGroup 6 0x16de0aa818f005e009c16283810b6e16e41d283130e7e1c0c38582c5015608ec28683b104ea0abc14e8f1f134a001c027812b0dea01ec06c842f08fa129c22c89da8b7309e413a45b7879a0ec450b8deb062627722dac20f045d149e4ec81f7151910fe52189d11bd6280a0c7c18f087e0c541898395052a2a1c83189d6887f063c01383cf145e0ec418a8313146e07dc4e74365850628c2013c365004e063e0c78395061e29020c7c30f1439009e16280ab0702091c017818f02aa009a1b2c365058a02ac1c08027005a05540c78313139e0abc18a8a36855f180c89a8dac831f16d42db82ae804f0b14055838113ca00bc4fd85ed04a21ce40c7802686cb0d941ca89f286cb0b14055823b005a05541b287650de61d4415785bb06221bd4027843f072a0ec453e443f852a09ba1b2c155005a0b14055823b07020d9411e85bd0b720abc3a786f1052a0e7c027826e86c30e544d6426d8dbe10b2127c3131399063e3a6871f055e0c4c2dc830f06c20d941cf8155139a07dc4f44027862a27e2001c003143e063c01e8a4f004e292c2b785110a1a144c2b08a55049e294c13689bb14b610fc1ca82a313d6437428b8a57099212bc48d894b05060e1c51e8a4d075a0df2136c003143e293c1ca8003143e063c52782a31b5d093e0018a1f149e17d412782fb072a3e32127c50d0006287c43c8a4f0ade158426382fd072a39e211cc3c90f8d063e0018a1f149e009c5258a55031e295411c8003143e293c1ca89a90a7239e4529848f090609b48778a5b049e27aa136ca531376009c525856f0ac2295c26482d31261093e4d48003143e293c1ca8e7914a6120c286851712e508e60138a4b0006287c52783951f8249f20c7c2fd24f905ee09c90d8813f1434289913e804f000c50f809f004d05e623e8712804f000c50f8a5b004e0a7c0018297143d009e52a89eb0006287c14f8d9714a6145c0bc89a9004e143429c8483091e24cc0bd81b3031e26ec021903304ba295c1c0838d088629320c7c50d126615bc2b080c5031e130c4cd418f81aa237a0bdc53902f2123c4d48a53090615bc286856110ce28140a189bb098612ac4cd41798006287c0bc9025072a293a0bcc003143e027e1778a4e806f00f42868513073207340c74003800608e44f540038006296a019c03f2285000e29380030cfa093a001c24f0006294c0198a3d0a4e0a9401b89d306320d4c5254037849e00fc3a04033849e00fc14e80590d22026a001c037058200cc52a85e30712094439f87850e7a1c4439c8743049e091c288850d0a26145c6dd87cf110e11f404f8279054a0a745258a3d0632274c0bd8f5d007226ec0678179000605541368a4d073e0df41c5830282f7093c14e82a5048e49dc502409f894e143444380a3013e06cc0bd80cf1fba26ea11cc239049d1d0634890d88cfb0514502434d88fa028a127c9a914aa12141a68a4b14aa19f408e89a900520a2c12787410ef2178c1a982991baa28f233ec9a900520a2c127873f0e060d3433e8a4a8d270a641a9467d890a01ec028805313a628f414c90631299149e525834d8cf22952127c037058209342f68a5a847310fc52740378cfa149c14c8a3d14aa00dc4d48a5b0bda00a411c9283049e1cfc381805306a20474242807a806f08e401b867d054a23fc349834d13751a4e16a8a570d92293a293c34f0cf9090628785130482016401085730ade149c04d813b018510fe2868513072e478a01bca55006e19cc52b40378cfa29543498a5b0bda00dc3228239094e2964529847f22c610fa52cc5f10c82183c4a6c66d14b11a4e2fd869314791f6e1cb927a847308e433e4691839e281233eca5b149607f416782d11376295c33e828914a919f633e8381071249ec4f5467d806e17b4527824f0e721cf438f87db0cfa1ae4202838b072e293476689ea8cfb143422f8a53129a0e2c1cb8a4d13d619f428b8690929b143422f8a5324f627ac28b86c912994a0e2868381070a0e2452689eb20b60ef40c65281876e09da766cecd214d00de2868037005e294c22f89baa4ff183c32f527d8cea295a93dc0412385445601c850f0a2602c488a4c7199ea2d341668cc896532ca416782d3058a31c2594cb29165e0b0c5a24b29858e0b4459450a98b6208c21f4c2cf05a628ca10ac20f042a04f4115842d077a0d4a10ac13d041e08c42d890a907d20852886c1d50d3e1bea10ac13d0dbe085485486dd09461b7c09e820f09b20fa62b783e89d4317042e1865c933b02c488644d389a613fc27d889289a7223c283899c8947169c29c84d30af50fa61f484a302250fa602e80611d410f9e1f483e6a4f3056c0c551bd878a0efc1bd4f8783ce3e1a220c483088146ee21091ba98670b8c6194f358a8a3cd27c5c5491f1546960a291bc9b7f0b9c6df50a7870e429a3cac3ab0f29229609988a4a2a315248a847cf8bd61f3a1c8c391234945de21c91768b9f173c4244c6598ca2122819c2ff20651e3e060878e903f165440f4005885e0012895c6b3225545de8bb88489d8f15347635277839e0a9a93ac0cf24e738448da81eca4e306848248f08a4df066c0ff526d80723dea495c6b512550a5e0238296a4cf00bc256812301b1497616882d3162d496622684490b3545962ca916498670e5461952258b5615ec29d821aa197090c004801d0176) (ReplayFast.packedGroup 6 0xc8c5d049a58cc23a847cd499b8b9a37124a6c6ad129716648b649478fe21ca40f649338e6e2004720493186da1a0248dc63d098923fe8f08ee2914f3a4c8ef486788b6397a3e7c5770ace039c08684c3007e05223dfc49b09811e162bf91668ef31acc1fa4775965231f466782c916a51da615d8f91057207ac2bd47658eca102420a88ec8ecb453c47547518b1a3caa3a7cc671cda37a23a6c4211f0d1d0605d81148e7f17cc1798ad909221c4a126c5e30516093239ec2c914551cee2e090968e731664263471f826e3fd21b7c36f0d011c460788b2518420b2460146f58dbe1baa379c5951d351abe2ca8eb88d2340140c6467d8aea1594829431f979a0c7c5f145ef8e7630da14ec359053916de0038f58855f05ac4a3429d8812099c3b4428381d2131a12dc5b70d5e1a9c3598401055e1b7412d839f06b20dec33e425b8dce0abc141829d04b60f0434e895b11ce256428084fb12a639544aa42af8dce0a0c35386b308020a7412d85b70bde1a441578934849f093c56a42af9282076c37988e909e2102c71d872f055e24fa379c94104461bc6283887a8d230f0414145ef8bde19be1e089348bdf15e436e8f191882102c47442838dce19bc348893511521a9c3598401053a17bc0c6893f02da0a0c5d445ef8d222504454829d04b616dc0ed85ee8d230a7412d85b703b61b9c34888b70d6222d428084fb20991ac62a28e148d230a742db825b0cde1b9c348895b0506076c3de8721023215e46fd8f8311ed1a4612d829d1f4e16da337c5b70cde0d6435986af073e0dec35384010dba19f62048d0e8cdf0a7412d85b703b622a437389410bda24fc2f7c2af1fc117b60c9925a8b7b05cc0b588b48b77002445345b99e7638022dbc6b30aea1b6c37389690a0225842778f7712c9149e373896885070efc141429d8a4e226c463825b0d66232c35384010af2159436e829d078223241ac8fd5117e3c6468a83150d16234a14ec6b30d5e0a72293c6af0d4e1acc46384011196149c464837b06b2344436d866d1a250a0e35386b308021ac42bc822f046a108c0d682830442357c09a9047027a002c8e491fe8a4f0efc29388c704b606cc34e85650dba1b9c46a822f0a9a0a0c64c900711a5149e463825b0d661a9c20086af0af2159437388d50a4e37ec45f81971c36234c7788ea88a4f232c464837b174d132e0b788d2895b07743df425b84b61a9c46b425b895a096c0d086a70af21b7410d8223044a222c283899284b71a9c12d88f887cb04643d9919684b71a9c34e83e50d6625ac12d895d078212b625683e50d4e132c373899289971a9c35985811fc2384474f896a895b1a9c45c425b8816096c74344578e423a7a21fc581204d0f963538942879f33cc1d0c66d19ed093e1278cb486cb3a540e843638c0211ea141c571035a16a414143618342089410d43158396395a157c58d0aca384489c429d87820dea141d1d9076909b6891864484b72adc3ba424f851631820bcc51323f9009e0bc802706722a640bc8a94804f093c01380030c2a0bac6f280270006093c12d817904da0c741908a8c84db277418f89d884b70bac8524251895e29fa127c179150e19bc540424b93ee2a6c28b8a90847b40d41b04237846e0a2414389ae846f269c1468a3082f3009c001823702f227342b78539063227a426d8f1082f308dc15789e9062e05e411b802700063d3483483f7049e27d211bc179062a009c0018381046e3d3483482c107ee0abc5208a2b06ca092c39c871f1e9a41a41fb8a41141a3d3483483f7070210fc83483cd07ca083c538823d073e09b2127c3e5073908de0bc831504a208dc1278319139d093e160838104f6092c39c871f0632275c1fb838b13aa277c0aa8363073e0e846dc89d8846f09441608179062a009c0018339018a093c17583f704b6287452489d1148e02a411b873f0e16499a12dc6030cc600449408272849f0b0430d8243070214442878a2b14820c3430185db1502093c2f8839d15121cfc53f83ad0f0a177c138829d135909460bc8315004e000c1418251079e2902128c38107160f3c5248a3f143a0b3c2f6825b04a10f3e3018d9309960044885428382f20c54013800305060d9613d836485070e0422b838b0632273c4ea89df059e092c12dc7390e3e429c1e6902882f3009c001838d072a096c1e78a71151227cc5408a410506115c01682431502143c286851301763d348348259079a0084853804f00aa1d941b087850e0604ac2ef807b02f229fa1e7c29504e9096e1ca838d004e000c2b9857107de41a41e7861b0486144428786030bb6096c81444578632275a21fc31714f90f3e4eb831914810e961fb81fc849f443c12885ed152d009e013838b049d0c56017802d13c9093e33c8a80804f009c4f88a71058a00b4055824f0e7e1c2c2868539062a04bc06c84a7095a29e48a18457007e1242183c30703f90c561628395144e00b41c08a770bde094439f878514f612ac6dd424f87020e545138a7b0bda09420c7c20f079d009e013831513f2063c18789e8831f0abc1274027862a063c013852707490f3e09c822a874b0f3c1e683130b6e0e941878a48874b0b141c083a50e721c7c0aa8363073e0c3c21f45b7851209ec522452782aa063c0178027079e0b141c085b7151e17b412887390e3e0d8c1cf83130a4d)))) (q (q (q (ReplayFast.packedGroup 6 0x143424d867f1fd207a455b91171b8d385679083658342088c2d783649c130ff46a78e9c9c03293c72b41478696051a433c3c706f6473472785c5012a39644334dfb8d3a3a026fac2290c9137ae04b8492987331445fe83851871309e6138c35070a2fda6f0cf711ac9375644384fd009d2bee2868afa896318b406a91211f6215642584dcb830645926e2c5951cb22b56802900702ae12920ffc46d03fe38442968ad49b8305ac2364dbb8a1a46526dcd1cf1aa536c603084d70e8136be286881f0b2a35fe6bd8e089adf10ec72f4d5f9d36456c6bd4d158cc210047ef4d138446109c93844a58a1a344a060cc5d07f203021f6c50d0d5a165c2bd90070db20fd46aa83fb07d903060f3850d0b561ab4060859720aa1d7c6b0426b8342088c2d785ab03ce1ab463e8f3b0af609ac25240c18d5a079c1fc90b50181344e1da83bf23b103062d5859703ce1434356857b1c0a415402483f91eda06047c087b1004203041c78a529a1f159c8024cf989b62122225c44b1cbd2b4631a8ad099db368c3204cdd8b2a4012668c0e9020a127c1588d6e952f043454b88fc993310ec64c459f8b3e3dd264cc495098132062b9822098fb043490b4c718d323e52634c6011afd312e2cc8e528d83161c3604947819a251c8f246c18d823ca48a84c1982e63062624c0690921146e789851a986f07542c3816d0a92392a60cc68b0ea12ec631d906a929f108c4a74ba78b223ae24a7c1ad129e3a8a5d0c5871b8638647c54b779aa60df25a4c10d1ff6396a59fc423035a087a595c3f7240d2ca621081e707e927e6331906913f12c96009819f1e452c866fe8b2c934717344d14b0fa1d6302256ccdcb1b592a5621d8492940305cc3e049cf878a0d4a4d1c5d30cbd23f60868e44914f18042a1459b8b363d1a033c10900cd21862108ace8fbb39044c847d98c423ada3e1c6990d7e1f9c7198e468f4f404c182478d914e1fe23aec6a50b161c2a3acc6bf0e1f3e143f3470b9b3e189c3d346fd83aa2182376c65113451b662ba857707dd1af63f48e1121f91a6e5908f9d1b9d1a3e0ed91108bf31dbc3c645d78d3e480a2dfc6a5242238aa235ce9923c905de04a9106809f013c4be850702ee221a19bc6df189105de28084ef12e639fc4c2404f809e0f0419b804f03662564235817711ea263c27886a11f7247920bbc9590b7e0e040ed8581079a23d44c7914b09e2066c350872f03fe273c7088e9303e6477c01680ab02ee141c38745bf91ea24fc714898e88d71b8c23545338aca15d4261446b91ea0ab6773899084d7175c010404f866e013c45a843f077624fa027c33712b222d473a87b50fd238443d9876f0f6e38d40cc854d0a660e040ed85810b5a1674204884b109e2644371898f0d4216cc58186bd22d21afc8ef83d702d205942f2862306ba0ab434787d90fba16fc376870b0bf209ac34d804f08d6036413b8789023a08d45004533916a10fc49f433791a6259c47e897d152a0f0419b88f5242a47c456c433792b223d43718991129a07f456c8699082e0f2490b891101f20434133833b130a195419b875d0eb21d6c37e8e6f0ffa1f0c36c85330aae133a4a6c3fb12992b662838886952b23f41e08a95082a256254ac1d512b23c7439881191cde1ecc8cb85010a56141c27789731d6a221c4c28f39122123f646988fd12cd253e1b386b31be923f654a85ad129e2a541dd8a95116a23f473a87b51c22263c49f926511e923f62d688fd129f38bc7518235021a13bc4c248fd87761b8c2a6858115b223f44a7819703aa3aaa56ccf4311e92b563da9196863f0c7c5ed4a998b0238e254aca95116a256454c88d2956f038476e4a99878a39d43db87190332153448881bd00d201e44b984ef1c4e261254bc541125d2a5646988b512b239d43db871916ee24fa546c41b1b612a1e04a8e268f1f34b464582d516c10c0e18683032252436a1f3c78f07cd29ee34f87a71c6129de894874e83a308940d081d08cff164474d44a380c214e42bd84a323f116f62d5837d06f2416c33f9222899716f4265889a94c72c445f082cd178d29567f4849b14a9296e2a68ece94b3287480b4a3b99f20b0c66e4a39839a395a514c50d1ff24522513c38919d927964f28a27070e28e24f3ca2913ce0e1c51d4a5796e20e1c5ad4a55800e004407a4a538d5a0fca527c5630ace030a526c2c519ad292e5fd8c19058630a226cc437087213644244a4986d63702522c6ad235d0af605a82bc94873efc1304a3f8032165c8024a3d9cc2395a0f7c1d5032e312c0f74a37803642c2518ca6314a20b144e14a1f98e2287c51882c516c528c666c8a1f85a60b1c59f4a1d8032002c07a49dd93ba2eca2ecc50d24350dd62ec802106ea1a0250bc0f118412816502925d18060b3c5924a0597ee44f458d4a03807249b4640477596521dd24fcc0bf043127c673c905493d7165c29149d199a22d241698ce685730ae416282cd179d0ae658782c716290ade15c82b70b8642da1c8c9d1072209924f4c41312091dd63ba89e905aa31a24f4cb2b05962cea4efc00b02be37824eec9af058e2ee24edc6a503ba104c7f28f6893b3006400580ec93ab002481049d3839200ec0c449d18b86171478d82bc939f077471b84f0939b00f412e49bb85962f3a4d7cbc9178a0b445d849a98b7646b47eb49a79746) (ReplayFast.packedGroup 6 0x66434c918d1f7a155438a8e330f423d5c93184610c963c9447940c78366047411584ff0f3223c2002c0c7000a21ec74682270f323e52002c005019f13fc49d4005823a06cc0028935035a033c0c6893f02da032c1df8901069213cc49e84e70ecd033e72a80cb8a0a24e2002c94512861a7c2c688230b4a06cc065818d127e05b43608687019e11f43cc8005127a11bc6b5820f041a105c4fa8542800b05b42a485090c9e498c37c87f908d238446b881ed03e2001409240cf83320abc49c40cb9caa066449c8de902c60aba063c0cb018e25c406580c7019e148627f8980819f032c0638fc1131e14242a480cf12ba06b442d885d0b22075c24d87f50ece35ac289810f022200848d58f0e83af13cc4c440cf8b4205ac0cc86991f7a1c5438b8e330f4238442308ebf03da1b44067864b13023c9484840c7836606347e0816b0d3e492c06381d7110e3a3491484010cc21bb45f141d7823a3f0406381ad0d3e492c0d9818d02d6075c0ec876706860efc273c35313d90766279898483af1a7c925850512e5031e34f924b018e221c74682270f323e12063c69f249625640d9818d018e13fc4be40c78d3e492c70e896703ce2134428884f109605ac2d28591018e25cc3cc84f3130a457c6b58ea1041e08346af841713e9031e34c81990b4205ac2a78e17231a1c5438b86ff0aaa075c0ec8e331c221d4429b8f57018e07b2065cfc10196148427389719116210e74682270f323e1a273c1ad108626044b890d109cd25c64c084f912ed210e72a87f58a0a25da290c95d0a42495c44547c3930213dc4bb4521833205ac2908981019e07b439287191c2e06d44bb80691c4e139e27389888a43066472a8977055f385c87487148197163c7e080cb035a0abc251852121ce434444184e5110914867e085211d1a089c9148d148a43220c27b88808947395492b8803103e06b4927858f0a1a128c44287c30fea21fa251c4eb11010abe0d68d870b1a493c2c7850d0b4a047442184ff12e2148476f84a312c6076c15783bf1219128e42081e71d4635ec251497189fe14144b748439caa207c0d6924f0b1e1434282883b09e625c43e189610feb1fd48dc47c38b4a079c6af40cb9f821a7c2c6858f01961a14873887d1106189c3e146b59d1a13944b84685a4ae21f472a88810a9e1a7c2c6858f1f7a1c5438b8e330fd249cc93186bf018a3b3c44240cb9f821a7c0b5868509fe255441f88430d32032c4b784f312f611bc32886d10ff61c64344cc490369032e34c81990d3e16840b5854f01951a167e086851caa14144a98e1d12c11a1640f924f0b1e14342d281e71caa119433f86b50d0a36bc282883a8d0b1e6424d81e70b4a174423a8d5f041a136a232c50509e625c2065cfbd231a1c5438b855503ae076471987a10ea249cc36880c78bfa119434286890196031a7e0c9971f8226447eac54921893f062c78fc121ce22327e0c4ff13063efe72a833f8a0a25e20c1c33f0dd222dc0fe88f703063e6e1e0895a8b07160c4b44183834226544a08e1d12d2105c0c1898d0ca239043fc87fd1c221d6c7cd8f7d01f23ee67ce8fa7868246ca7cec3c912253e6e0b9822303da2224067894d12fd060e42c850d0b2e38140bf8183129a09ac4bf8f4789fe2222765c68b1e15387e4b589431c3a25726e2c8eb1c3a23ea276ce1f24c50cfe19f84ed078222da276c3c1115213b445688b91176076c2c684111c561fe47088e930fd2477c7658e0e89db0f0445485a5117222ec450869f24521074432865109fe22c427686d10a563ebc6e288b489db1fe460c84ed1169160e715920b0ff10cfe375833f1e8e160c47588ed11f638744744583884e0d8411285829e8f22b445488ab1c3a22ea19fc33f11d6228447c88fb11d21a642c684170d3e3cc43fc87e918321afc47a862711e2417472a88731df31414477433f9e8e089419f8e8d0f323e1c77c8f95927a139449d4f8793123e0e27289809df308943cc8e8d1df23e0c7c389571f1713944aa4f878f32101c49287f9183219247c2c97d09ca26127c1c2250f323a347bac98b1ebb13944c1433f844a0cfc43d84ff0f3224ea19fc225067e21f427f879912a90cfe77c82251eba101c19f888b124a1fe460c8649110d0cfe77c91e7044a3d7407c84071eda3dd43288e410ffa1d6c19f83c912293dd62c6869f124a1fe43f48c190d7e189c3cc897c9edb08943244f5d911a13fc3cc89829e8f22e445488ab1176163434f8699082e3cc43fc87e918321afc45a84ed10ca494431388b089db1a7c93980c50b1e16343f486bf0c4249d4458904d1d7213b44594bdb82da2f6a795c7eb21a13ca633183089c6f126c7f48e368b9f212408685ce888700d42214f2381e6165480f4f1b924205fc6e94f199f020c32710c5ab1c4109a634f91e4833b09a40ce83a89e27161c2c5897c9de30d4c55c4edd97621312767c6211d7100160eb80049c131aac7044ecd85660fc2656ccad1bd13ade111927089bf136426f491b81d2246a755c1351ef511062f0844096531acc594424d80520932498c6b512612aa6099926c824b161c7c54121955247dc09281209d5318b43934e7d83d6127c73e4e819cf2319a736cee31ca738cc8dc421d83ce0872723c3971bd138e60c391649c6f2adc0a547278b1a035439391109c63476c3684e198b1e)) (q (ReplayFast.packedGroup 6 0x256c07c86511c821ff43ad8fb894b325044c681730446222406681ed0e4238cc7208f9a8e1b031c45b81a109da250442c88550aaa372c53b870d0b5e38141e0817f12b6008470e8f3b03ce25a2386ca77018e22dc6e58005058213b44f881a114b2222406682c1068e214416083510e1929de06388b709da072c7024a598b563c8c7bd921e89db1bac063c555000a13b437480c6943b2cbc1c28b5a88af1b241bacb17164e1c441c283df1639031e160840506ea191431580c7143a296422b894294b30b0420283c114ee263c4c0817301aa2f8452c8b6294ef3c4c0ea869f0d7e29ec3f8872912b225540b98f6e943b22a40c684cb17c1031e1608405124e37d416084050c8a18ac7408c8d018e0efc8a04927858229da1bac37520ba22e4344c69f23ca147654687e686eb0dd428e452f82b6405a1bac375111616343148a7b078221f21bac3c106e91476297886489db155400286890dd22874160840509da23a447c88f50b1a1a7c7d7868b1d9605cc29585470fce1fc44778e330f3a1b4428e864b0876193c47990f92352359c8af808f012a27341aa8927109f191459644ed858210145b283c120ba319474686450c5613b406a884f16c513b64c0893b12fa25ec4aa869f09da3b2a5b2c2c1080a494c53bc0f3109619145b1862b8c5218ac4c04a1d8dd23db447c869f0c9208a44398a1d09fe23c250ec8f9128e058c75e8ef893eb0d3c59646bb86a22cb2344c2c1114222a434488b5031a132c35d86e9117210143cc862912e319145f046bb91521aec39587f31d961ba445c46898dd21a243244923916213944594689844e219445c869f0d12246e27f88b08d1322e44a381631d7a1a22428c3511699213e51b8a1d14b20d92425c0cd01aa220a3facc8f16ca0b2466d4751965a3f1c8948d9a8e1b0b041ff86c91c0e0f743ba46bb844e07b406688648c87368c32146898a0a22ba2aac0050aaa265445d86e90e1a25140ea89970b1a1a244c8817303ea1cac3f986ba8d131a24324470d819a0354446905d13051a260e58de88aab00144ca88fb1176089416086e9132e1014314833d0f320f24322834f19e90f9e7068f40800b00141f385550e1a1a244a0470d8d1249ac37489428ddb1ba4386898e8d1305ac2cf4551832e15422cfc1970836154690185510fa115562aa83e7000a26542cf894503663f544c8858f1632101c2d29005200e06a42524555800a0f9c34486ed1282256c0b585548ddb1bb4385816302d605b44a18e05127d1c2e2aa86e912b91bb60ea8e69126a106c58c468987ce00144ca894512be2ffc2cfc6e9132d0f9e1f38005116e167c4ca898d1282075476a866f951a1c822cfc59f0dd518f634c8e410eda3ad22cfce0502c626547cd855583aa155449187211d7d0f9e37483e68aab106468b43e7800a0f9c4548943128a115e78b866e87cf07f41f383c108ae22e42aa88b50d161c3c78545559172155421e88ac8aab22e429788650d3e16342aa870b11611556404880d01d214dc45984eb1caa22ba29bc81f0b1e14342d28e19093615e46bd84c31abe11d422890ce8a5f07e408e84ff04561e6445844e78da6259a23dc52f0fcd115e1e088ba887b1b4c8dc43e787ce031c1ba843d111641744c084f712ee2a1c2728988887b07542c6869f1e2e21f482e89550c4e1afc3f8872903e23b540b18de912b10f9e45d899703aa0f241f3888d20ba260c1148917087a2a1c272898a887b260c3138979248e18244c88c530b1e29da1f3c91709fe0d244c18dd107ce25e43cc8e55039626440b9868b17a50f9e1a486091dad0dd688687d712b9060e2c882f705ea3ae2063c8b91e2e22aa002c005018e03be3748940818f07f40028183036605ac37488f7132a03bc27381ad07ce06344c6837512fe031c4b48457130e10f48f78974887b161c0b5843d0f3e1cac74f44578d4a076c2c385090b3e115a063c3fb083a38bc751813d021a031a1bac3bf122606b42d5885910aa18f42cc80e9129a25a40ed847b12ea131c48d8ebb0ade15d424e849f08923b7c3d883750bb511ee4c6858724810f9e0d9816b09ce06b42d589950a1a0efc1f389130a8625a40ed91d908f625fc2c584e5130e4344920897488f70efc82a87c71c0a16dc4898e5522762bec4c3847b0caa180456144e7932a256c1e58e1d12d20fec1f3818d131a1944720894d17c61fe44bf86611ae23ce421e897487cf0fec0f386ad0b5614342cb8e0520aa0fb48029007009225346b081a707e63e0486883e681df060c00286e9132a05ac0fe81b3046a03bc0c6898d1752161c1fd858281df060c00286e9036608d4444899511ee07f427381ad1c5e25a40ed86a50a6e25d470290551caa43442dd804912fe03bc4c3453783fa139c0d982350b2e22242d58075077e36ec4898609157d139e2cb81b3046a256c70e89690d5a079c1fd8d61200e421c545446988d221d403c888088d301d4039890a863f35ec76640c78cc20c7a002c1830dd607f400288e911f223ec0b5858d0d3e031c478862709ca1afc47987f10e3a13dc477846f0d110abe0ab9004818f23a434f924b11ea031c72a88ee818f1a7c92588f5018e21cc40f80e90b1e14342c68817103216942a782af11d613ac479849b1d72130c31084510d7e1fc43948e9f0f7a23b40e98d5f0a82433a157c5a10d3e) (ReplayFast.packedGroup 6 0xb7c7d042e585ca37f237fc1cd207d12ae0e7823481bb141c37f4031806204bc255878101b91bfe27d8501111d1bf62f88f668ddf256c13389128ddb0d0448946d191120d2448946bba2aa2362342c2c106a9103646588d9081a232233ec8cb08122322326d059133e13dc4d0464389ee225a31ec865115e01dc451420586560812316cdf90af517f6465841111b1174e25489928b171624889458391e2189c47c45258a4a260a2aec41312d5149620989628963187c6de44a98c4e25fa24cc5c50ba6190224ac58b0b1a2602235ce8d0ca23d92233c98f12fa1bf447a446393ba26bc16189ba83eb15240b6850903b6168477186f90ff2118c2338e111ae21e8c0fa8125093200c444844579d1a3e12218c4e512c909264be88ff12b106d64ec912682a714240928c990ab9034e0b6850903b616347ec87e70fe21e94394879d03ea12a409240c78a12163439087250e561e943cd87f3092a049429286be80d71a640cc85a10f2e1e7c71987a10dfe498c36885fd036e385c32687a900d610c2020cee3081a1e32002c00501de032a002c005018e0324065815301a609240d9818d0b2e0b0402081b5147a12f482a41b581a600141608153018e03240658249008243bc0d985bb03690f4e0c491ad21bd010606580c7036606342cb85bb0192001416084b11cc201048d683d3230a19f48c343ed81e2311a1e9c2c1215e3f248b0846b0bb109260d9818d0b2e14342dd82c120aa39e40249007235a29cc12483d30d8617c422b43d385823584366861d206109260a18a8a81a7001406380c902d60f4c00280c70192032c0b581530dd238141608995131a034c5f283ed176a09241c28913077e256c0cc86991c82105c5bc43ed853e4062069c11d02d6034c0a18ba881a70b048cd83ed14c6034c06a8e79204a36645ee8bdf15622ef42418c1f00a60a143824153818e05ac06580c90366001437481528aa30b3c5fd44b18582287c596918508d71ab430e44578ebe190a1e9c33d1799032e06380050192032c37541b5837e3f1a0a9c2c1111208d40668ba902a62c7a065c1b5036625144a1858d0d3e032c1e9818d127e05b42c191e51d32115a1e9c0cb036a25144a1869f0b1a06cc160862923ca1fc439483d308ae24ec32285831cc203545b14457a4a21c8c47443d392861a7c2c6816307a610ec22b84b11275115e34f925124d223a2065c1b5128a250c34f887b019624fc0b68946819706d443d894512861a7c493894702c63af406541b58366115c0c681b502d616942c1859108d649443cc862d0aa203140f6872b0fe609a437688f88aa3160c4f982c10aa239e434285f30989154658882c1176a0fb412482cf05922f345e381450c2a2ac432085f117be124c1df8485121511ae0d98457031a05ac235822b175111ae0b58457036606347e081b5035a27cc23580cd03da1cac3f9826903ae14143b3897688af0b040b581b308ae154431586450b0639845b180d51306167c4784551836a115c2a881b30c7a37a2342c4c5098615dc676463d8b761e6440f82c11d02163c28685a518ce40140ac8ced077e18f40a186f71b023f2231ec2c113e915460d98927094708ac3cc4457836a3f0492b81b31bd216ec16089271eaa115c4458347019a214222bc69f094605ac4a341b5836606d40c6816b0b06154422b862d93223f544cb45519f8249442a84583858218ac4b8455182d611ac06681ed0e4a1cac38c87f304d225746d5898e88d7222c7ea888687db2ed45f082d5162106d62c7816b036a11ac1f68e1f0d3e251c34290e7124d11ae0da845788ae23e419d88ea88af05ac0ea870b0f7a1a7c23543ed82d606cc92b81e705823a042c7850d0b4a249c40f8ced07da16ec7aa86ba87db2ed45f0916505a20b541658bcd1622360c5e341b5932e3f0447d890303aa153c31489790e4e39544c140c9819203bc00282c10809067634f924a82a716ec7aa40c9818e06cc00280c90b0605ac16083ff080a26540a9859f11ed054e2d58e2f1d4610740f38235027a04341f6818d132a261c32a8661067a2f42064c005018e160c4ca895b02d6154447b8457058210140d986cb079609e4064898d0a9214242a888f703321a642d08dc30e2a1c5c71987a11c22118475f81ed24c603544c388fd12fd032608e869910a6215c0d9900502a6105c72087f90ff6384438c8e6f033a05ac7de81ed036a153c06980c90ddd115e2d5819905820ffc20286ad02d606cc4448235019a07b439287191b8626344f88f2308ad160e16086e90809154620c85508aab1a7c314875886a30b043a8433b8d3209a43f38e3312510b6673c8e50818f031c2aa8005116e25041a8897f0c7a0cec47b82d9131a05cc0ea858285b325fc16c899312fe075470281630b0719bc7b7433b92820f2448983c112b61a6470e8969243231f42c1921685b3035434f862d1f621fbc3aa83c91226092419d82d88c7b031c444835109fe25fa1a8c0c70aaa22dc1a888f70782256c31e8f9c8e1b126c8978e9a89db106c7a4912c86a313b40638941116e155400281a10e1a29641a883c10792256c48986991c3a25a47038f7d18fa160e20380f9130e0cec13386551d661b5a1a8c941131a296444480cd02e6161c2cc82c1068e29dc2c185ab0d5a0d445308b4d205a2f3253bc1a107fe381c7178f7d080e))) (q (q (ReplayFast.packedGroup 6 0x39540b1897903e2153c8924497832e168c0a9816d1b86392475f41d189363fa4928858d0b221ae420180e903063ae40a58621020e125c40b921d03a1149647988f50c9e370c29a8f568a3b1a7c2d085910d72100c71381d102a6259c4c292551ed1074634f85a111da031c47a406b815e03cc03581d10f31123684088ea83a31b9c1dd81d1078e08aa0e8c59103a222ec45583b9115a11ae5ee83a70a1222d21dcc3f7067607f21d3c69f0b4216340ed8ee30ff238443f487a316061f64889406b8dce02bc079806b03fa0eec1d3888d067621f21d3c3bb03fa0334282835b12be25e40cc8e55040a26421adc3bb0d3e09a44a387e702c605b47198de91c822562035c6e7015e03cc2c883f721e60eec035888d10fe21f42d08ee3018e38cc5bd406b87ee1b9c035896d12be06640ec8fbf132107660b689b480d71b9c1fb90f30b22168403581d90a0a25840f7c9531cda25ca0ecc3f7018e14144b0406b87ee16342c88e5500d6259c4ac81db1dc61fe470887e903e6444c06286211d720762035c5a10a1215240b686c1018e1a0c3438833106e25440358699033204946e1843b0e2a3d4c24640c783b616340b685b303de0c0406340af81e61b9c46c80af20ba494444d88bf03be0fdc0fe862906b623342a7851d2226154c2c288d31cb2058c6ae435b87ee07f43148e5511a607862c281e083bf23647c488ca815f1b9c46c869f10d202bc44d81d1211e22fc469858503be0fdc2aa81fc83c31c3c88941df9196077437386fb11b102be43486e711b2168405781fd0c520eec28288c9119a1a640cc8e5511a614242c2854922261f9c3d08461092102be37380af11a60e5c72c40af87ee0eec038c1df0a92161428488cb11b21a7c2d0880f10262324206869903323b8c1d387f90ff60d741ad8e930fd21e8c38c8e6f0f120f5c88981bd075217fc30680af0c4a01c20efc8cb03c2077c2a485850a1223642d0880f10262324206869903323b8c3fc87fb0fd21c647378789222638fc0de83a90bfe1894311868300e108160b6902b1b8507be5e38eae81e703cc37381ef040a0f1c458420583de11ac10283c7117508160ea869f0b161f9c08c876f1c66081489081fc840b39ec1fb8205115a0ee44a842058d3e07542098f310daa0f5c29a820488d711ac46741ef832e07bc46785d71305139e4c1852512c6241421e897c83df1624313846b03aa125c1fb81fd01aa448475481ef0d3e264224bc1d5032e43cc35f87e70fe21ca438e81f11b86058c6f484e7132111ae46c84578e1e162a079c0f308ae11ac1e388a088d70744746892288af115c47884ff10e5115e0e888b109fe2192079c6e701e623fc22b88fb11e2162c3f38e330776390447540d391e2162c3f887290d3e168406991b711e9115e35c8e8d08ae0fdc0fe86291eea0fdc322822708d5115e1dd82271d1a16348798497130620fc4b1895512f601041ae8ee30c9e1fe43f491130c4a07d43248456892f391c218d0f31d1a10c4746858d03b62d4c4c589910a12125a5a9c5a101a6115a47fc8bf119e3a341aac4e511a103ce3738bff01e60fdc1dd824881e71ae40fe864501e618a442583c523f60d545a9424991fe13fc4c1896312aa066477187fb1c661c648dc8dc3049123fe446888310fe23fc43e4bff8dce233c46c858b0fce38cc1dd915697cb112424647e58c8a03cc907426d8b4a126c75c826d0c1e1f946d1458b8c4e162a5f1c6270ff21fa42c547e58a723c9233fc67f0235054e0b6858d03aa07c4392872b0f361fcc3f2815297bf3a9c6f44bdd915a39b44554bc78e4a1cac3cd8152977b058c7254a9d825204bc54e4b05825a2c125dac8f91a0625aa0e8c39703a12e06093812d16152dee8dc8886849b121484c824c96f313ec4414b6585ce365a597c1970a9a3cfa07bc60f01ed2c461d98542960f185417385f314852a2e0c08e0488832a2c551402b80561102570c13323a51d661218d7719221d6421349998d561a046a7464d93321932545cae105922b2253dca7b025e2a2a578c03d04c52ac60d391d0887310dc21c8cf894f729ec5834a8b82462e2a51ec615147a1eb253dc129169929de0088fb694c7002c1bc46ff80763d6437f4a599456298416789c0947b1ab43b4473d80061cf44e049f599162d841648cd693bb48d458f47238e4631dc572828b19e5047e08f8abc93b3001c91f49bb85820aea4d7c13f1fb901d603a8abc933f04f462349718286311a08fcb1f023e2dea3fbc0570fed03b616080ec9253016c3a84053a1421c02012c0530049249e55e812d163d214e7c886611b9a3d3442948918aca36da447c5671ee5215e0d08220897712d425d46178c2e1972429c60109b521463a88dee8fdf0c9466c44d38a0a134a3d4c49b20c1017e02f871e8f3b1ea4694848515e11e363ce878c8f5311fc2408af28f2f1e5c696479f8282028a3cec79d17020c8c5c2479d865a0ca464f478d972232cc1928cd4849f1e34127479799160b2c66b478d8f1a09fc1428ac88f1b322c579827d19691e1e0e185428f03004400480a08eb30ac479947559326256c4a08fbb13191d462d590f480f73ccc1104025804a01ea393ca8914fe145c4f947238e462b241468c8a8e470a241438af28e1711f422d4709823a044a06dc61b0e0900be01787090f0d00be01780da8e0b) (ReplayFast.packedGroup 6 0x2332020c5ad0aaa02bc02083f701a61b9c1dd81fd0c521ae40a982271d1a494432281f482a723ac19d88fa81a70eec02081530dce0fdc0fe80d3109605c40f6872b0fe609a40e8c7df111905c60b1816d1bd225f427f888681a70fdc0fe806b00d2034c446895f033205c44a3855b0a0a07444bc8e55132105c60b1816d1bd22642069c3f703fa1ae41ad87d8808305c435c840302a602bc1dd8040818f38ac73b8f5a80831b9c2c686b9018e034c92b8040818f43cc03580690b224944476818311d623ec0638e53124905c61dd81530dce0924035847b078a028c35c817121e6100c03485911caa031c43f89511212259c2a4869a818f1684063895903323b8c1d387fb0a523bca0b8c06b00d222344b6895f03b606640e88171132106de2a4816d036d05c66f4816303dd054e23d86e71176054c1dd83b882a711ec05788a102a63a34928892282a7219437388bb077613fc4588591115a11ac45540af8dd211ec0358153015e19bc20285d5118e226c37388d9033a234c0b884570d3e226c03480e91caa23342a781df1e7a23220efc8151022226c0cb848c82e311ec44d86e711b2067446981f904561922057c15308f601ac1fb80af0e6a1b9c46c845703fa18a40b888d90d3e16443cc813f03be074c2a9855904da444c35d88d10fce43043c88e3303f638c20efc5910b4a39a446481e111a6143472a8acd10420efc050417183fa07e4434822b0f321f9446740af82a61b9c0ea83f703fa11ec0358069015e05c44c08431132d05c60ea81711176260c0cb8ea903a226420b8c62b03aa07e434f835d224222c2057c1d500d601a40b888b9132e065c057898f03a315240e840af815e22e20e8cf5b02da378a0b8c59107ee07e40b885351175059e08e84a282a711ec0a9889b0e6a1b9c0ef415388f6081437381f908f601ac0348153132e22ec4b6858d032e0c547ec86c109ce264472a8de912f2058c2a7868882a711ec28d815302ce22e4458875d1159059e24a81f903a207e427383150b15054e201840103f211ec035806901d2054c45c896b032e2ed44f486d30a56263c38a8bde82a7164463285a303f211ec03585a50b1a059c8798f17062a054c35f8621098e15bc24f8537087a37a441a895110423a9229bc3bb12b1146e43f888b111a1c94432420583f2047411582050e6a1b9c2ff420583f2047411586e7040a265c38788ba840b07e436782050e1e1e6428d447b878e16b423d86b90dca032439a447b88f608a482e83c70802175446b86e711b20f0429b447b8dd20f1c20085ad0cde11ec37380c911b2233c2c587e71c66447c3bd88bf1c5e14da23dc3c70cde494c23d466f8b5a167c46b447b878e01ac2ea88c710d222fc37388d90f32072423d8ebd0a0a233223dc47b11a517562d6859f8dce001229bc8c9119e2f8c2cf451b915a22ec45c88071141123629b85d511a1119e55b84c4886319bc888435d892a444c3f8872903e2058c0b68de908cd0c560ea87e70fe204643948fdb03e2058c0b68de9062a26420fac6610c463162020d0f31d1a10c44c18963107e25544bd897d0082193c2a4816d06ba146c34381f483a325ac24689e903a21f42069c8fb11f2034c4764167915a059c403c6d311621f9c2c547d9911607f413483bb0fce43a443e43b9877222aa19fcf97024907be0ed87d91caa0cfc28a850503de25da3ecc49503e21c8471987d90fbf13fc4c147d99dc61e8e27f89548f1322ec2df88ac8e6b1ba446b45ff91b2232c36987e70bfd08160ea899712d61b4c390879904091c9621e89e9110d1c3e27f879909cd1b062a4816d0d13378c2d9468383aa23b20dac347019a2e940da8b1a8c4b1d8461f838917f1188e32892428b132ae4617828b17ed1576439888710ca21ec881888a8307060c83f895e891b265c2ae88f8862b23d4209896683074254246406b8dce162418a889b00d6231c46c86230dd2101420088d70d3e492c4698625044e22fc34f818308af115c467418390222054074868311a214dc0c188c9029603e448f4683832e1752312c8690a0a233472a88cf09ca389c46846238b12236418a889b00d6231c37488d70d3e492c32488d2862b01ac2c488c70dce1ba446c840111ae188c2d882290ef621a423d831511a511ee2c2868b08f6383a311c3c11192167c3fc87e90bff162c3cc88ce8b3f1a647988e7b080e381c45f458980d616b42aac6e7019114963e68f2a840b3b644c040f38e4a16ca035c06b0dce1ba446b8997040a0f1c079851d908623e2079c8b9186e03ca102c06b0dd21b9c4cb88d711160f1c45c820507ee25ac24b81db0b0e05b40f88eff0e4201cc71989151dc60efc4ae42059116235c0fe80cd077625740cc8205092f391c4c741d1a36a263a079c98f015f37a40b1859e80d702bc07986e700d6417492881d11176228424b8167a0ba04742c68591094e1ae420188ad01d21b4c21e87e7116a444c0b386211d7222ca24bc3f702e31a240fe41679016201c35c8403115a0b043ef84130da63f3c0b881670e421ffc5818735020208020e8d25118ca16342c88535077614740e881d51e2e125c4a989590a9e2ef472c41d1a4a2164429a851d11d623bc27588f30772074228ec5911caa389c28e83f703fa09a43f387f11c661c742928f17092e256229ac58d11f6075424b89911cb2)) (q (ReplayFast.packedGroup 6 0x2cb229bc205049106760ce8950862b07f403988b91146141c314834510ca33d418a864486630cc48638cc8866333bc1988b8a88670d0c2194443870e110a29ac4391ffd14a621c900089a7047426940c980e60322290ca5513b114764de89f08a3701cc74e450b80e647a21cec07307391016039840487ff01cc1ff440180e61002278c4bd0df9139e3548680895b01cc8f544a380e6283a24bc5a71abd09ae8e189a882033e6413540fd81fa040224ac01b1cf912360418ec0890f00644ef447b80e64272235c5131649118635b8d54847b08f480c421d8b560872120c29b0481115e849807a88972ec418643fd9d623e9a0f7d08d04de06ac497407380e601040f788d487f3126c7f48e9b03ca078c3e7802080e701cc371804100e607bc1fc896907fa07f42df8994887b15142a6889e886703fc88c43a5828a32920f7c1ef074a029a1f3c6e311b10e961f381ef11b207bc1d288d31caa10c628088cc874b01cc0f783f9074a232a205c0f11899100e77386e3117507d673a8d6d03e907be1e381ee87730ee410f41f583b6160434781f11cce07d21d4ce051caa058c85e896283df01cc1fc83a903de0fde371896c83df0ea403986e303b6160445d8e750f6a38440f781f11cce26421d4c07307fa07f41fc83a9115a39d43d98e3307760fda1dcc4ef09f6259473f896287530ee435283a887ef16fc720895087cf1b8c03943b98b7e226a1d4ce750bf21eca1d3c8b9077639d48ee895c874b3bac6a34397a38a4412039c073072b010437542918c1201e414841e1911e0882039c3c700e5076659d8b4f06462cca0ddc24504862ca441a415384863ecc3e2407387760f140208153132601cc02088f7116e244c2d488d5045e30dc4c6850d037625a41fb81fd068a1bbc1a78b0e8377163402088f712b6102c27887d10e5e058c3f48e591fb225fa039c3c50082054c48988b7132601cc4b483f70d6610840f38e5d03fa23543258629068a06ec4ba80410dde0d3c82583951952058c0b6860f0c82112c4c641bb922601e4304867b0fa61d1c377829080e701040a9895b116e0f144898199132623542c681db0376076444482350da201cc3608eff131a058c28690930f62026c77841d9808206ec46a895b116e06640f081d8872b0e5c5dd41e18082216442a850d1caa1ec44bf81e106bb13944c341e19cb61f342b1921c83b307644c641bb91aa22dc4ba89130c1201e42a7895b03321bbc376840905221d143a58e910e3a1e2c1d481bb0a62058c0b684871ade26320a9c15303c222ac44d88a10336140445784fb1162413402785451e7e03e46b5826989de22ca0f0c15304d2257446b88f91cea3b243da840b1c2225ac0f083a484d3054c2a691050f6a1fa43d981190afe09a446488bf095a0d741fb81fd0c521afc2ad8e8884d3054c2a691050f6a1fa470887b302320e541ae826907ee07f435e91e50ab63afc0b18e59223a23c21cac54d220a1ed43f48e110afe1a842d982050d7e058c72c858309f612b44aa415382a60cea1c5c4fb11620c5628084ef062a22ba0a9c15312ba235c716816302da263c16bce5902d313ec4c041538a9a054c1e2835d05ae232446091050f6e1c6459188690a0213ec27788cd02d2233a16bce5d0c960fdc0fe854d078a39d413487b50f6e1ee43a986bd0e321f5477b838b1cb22ca4315890d12aa0aa41a2819905ae19ec14581bc86bb232c1adc249043e395427d896282a7054c19dc4fb1162390c283886509de0c5673f88b284db13ec4584153879a100c1e281530a9a0f34201885d10b624544ae88d71c5a06642c081db1cea058c0b687b50f6e263c70887190a1a395c0f98b23037a0314445806900f20e541c589771e42424c3d88021020a293c3d782dd0501054e1608153040a13ec4678501119a141c43484ef02d339fc46841539dee0e2c72c8f2100da029e27d88ce80db15fc2ce8e751f4a1ecc3da87b702a6384438c85b302d2059427d8e5f086a14342a68841121a255441f8b23033206f4036807912de1ec48498021014e1f8a134ce750f6a38443f4824907ee07f435e804f02da3afc8f2424992a23eb44b3421f8a022582102ce750f6a384427d81f483f71f140108105046a380a0fac04f03df076c92d41e183aa11b492d911102c6263c72c898082a710cc285815283bf370c724925a83bb043447e8541043d06768c88e7482e307541f341538d42076c3d240d39c163512066cea316ed031e0b18e05099502be0ee88ca80e31394479406b80b635a2020c0410e6a16b42aa86e9008201ac057851c80d70104057847b00d601a437380710dd222e442e885b1116031c4b583f7077607f44ae80cd0332034c4c781530a41034e2a4816d1bc607b2063c6e9132e125c0ed80c7117101c637488f8808302bc23d806b0082204440a889b117e1b9c46c80d300e2231c0ce88d302a6233c656858b09ca1f9c4688e3322ae06b486841538b1e2b342868e5514ee24a404e40d3917e494447f407180821b9c46c80af117e11ec44d8815102201ac5ff859100e20fdc1dd81fd119218a406988d30a1a2b346f48e55125a29dc49440d38d32066434f85a10a1216142a491130fce38cc3d092631eae118479388d080e30eec02088cb17fe21a437388d908f6226c46481991dc61fec38c807111a637a472a81631c2e) (ReplayFast.packedGroup 6 0x64e2838b78818303040f791730a0e21ec0c98dd51caa2de2102c7a7061907be1e3806c81830304371806d03de217c8c98e1d04d107be03681a1044616bc1e685ab07920f1c1e0824906620cec2b385730aee078c2de8e9506ca08140f78e1d06b2245c2a1860515a6321462f8285158d07be03683c7079a0f0419d81e30492068411185af1d2a14040f789528677088c80841ef9c4e07ba198c501127213bc49e829d821a46c2124c829106103060368223079a068420083c107920864124895d122a0f1c133894306b232ac727837912420302124c06d0792076c35082491036464c14e8269878e2092124c6a100da068411185ad0dd60f041e482191c420f342008581078e09244738269080e1b7c1988e870ede1f9c35f862123e90cc60368223034216bc2d589592092361478d850112a509a611183cd1fc63adc1bc895912922442124c935120210241338a41196632d436f8609197224e43298767127908662d5908d247508163e38047203903060d085ab03c63c8410c837b021a1734235406d849201b4102854d018239d43db87191f7a141c43e42498b5a030411a8e2f00da08140b58e75087e1edc43f87191c460efc484420581820cc2036c06d01821bc20fdc50d0de507b66dc923c832705cc2c081931c9903060f6820500da030412d8581067615340b58e75087e1ed43db8e110fd21c647de895103ce1b8c4ae8fd51d7e256435f850d0c4e25542ca8e551d36254c274895683db07b4751810d109238bc09c81090b5a079c03680c104b63d7c21181ad226e08142d586e322560dc40fd8269049236147a78da6849313bc4c48fd5130907b6060842300da096c0d682050b021b8c200834f02d639d421f87b512d638443f48ebf0f7a07b43c286bf03a603140fe862104910d3e06086e3084606b4102806d0b5622e445686a111ce22d4134810d044212942b39006840b01b4102833389f624ea102c06d066624d4060820508420d3c54b893c869f0d3c49f84e91caa24e21a7cfad11510cce102806d1d460434277893c840b01b445480c10dc624dc73a87b50fd238444a185b31fb208140b18e591275030619d854d00da39d43db871901820ccc4a28fbd12bd0cce060833b1cea1edc38c87b31c66153403691591f7a13bc4ab810d033906d62cc88fd0a723a6a0cec50109f6254c6b58954818301b419d921501823a8c717813d021a13bc3118661127a05ac27d915d12f639540c68c2317a22fbc19e915281830cec036819d00da0cec73a87b31c66030421f83b8833b251421f896c818338ac49b406d836a1b8c036819d036a0cec73a87b31c6603044a683331c820d3a199ce3d037713ec4aa41b5833a01b40399215240e0ac43a6836d0d66079c21083cd03760cec2d585ad036a08d44308e5d1d0a01743a084d5032a14ec9128fa906b616541998e5f1d4a0d5e27d8844866710d479984550cad06d6036819d00e648543a6836d129e0f340dd833b06ae0e2c1e281e7079a06ec2108073240e0aa41588e5d0c960ccc40e81b509f62432199c1991cea1edc38c87b30eae15347168163037a396472f8079086a099c1a084fb066625bc07c845687170674036833b242a0f340dd894f00e61d341b683571f5a13ec027435b8b5a166c253804e86af39d43da8d71106213ec4aa80e9036a256409285010876254c8c58edc869f06647d489908663141c43241b58a1a079c2d58cd11cb238e40da8ea508f21d420fac139046901b603683bb067607d44a88e750f6638cc72083f6862b367478c41f583ea381437181631dda38b44af41f59dda1b8c0fa8fad12bd0b5e27a896283eb256471a899080db07d41dd806d06b50aee329896480db07d41dd806d057639d43da8e1103b616040f8816305ad0aee4ae81991f52263a036c1db1cea1ed43f487b30ede067416080730b021a847d286bf018a1884036835707b20aa41c6830a80db08142a6839702c6396479083c500d9092610d82210dc2041409e8f28843f03a422541f580e616b41c5823510ca0d0c4e78c2883bf173c40241b58a1a165440f89311afd06761e2833b1cea1edc38c87b31c66077c0ce86e3018206d40cc8dc30fb906d619d8e750f6a35c43d98e3303be067437180c1069e1ab471e86b900e60e042d6882b105e257c4ac86511e6a05b409285010bd6254c0da81f5080e3b4436a86950d2e1a8c34641f583ce0fc40f78f911cb506d60fe8235036a21f20f7c4ef12ad077e1dd819d03be07f473a87b51c2207d412483a9043d077e0fe86e30f1106760f781fd069e0c540ce82bb12ba077c4b58421074e265a15dc423083a265c2df896a833b0d3c18a81ef0b5a1bac21084230339077e0cc81db03be38b473a898f02c61ed472c8e110d1e26020cec0731cea1edc38c81fd0f6a1af42a6819d0a6e066471681bd02c601a472c8e5f121a365c39141ef83fa01cc1a78553122a0cf4198855512ba07bc28382671116329420b89970d661d3490382bb0dc20e343228b208aab079c039891c8aa70d3c18a81fd00e616ac2d686eb0776154c72e91bb0e9a481c6fe8861071a0aec427455380e607f42a691050f6a1af40ce85371c5a14340b190eb1cb218ac486864504ce32da198c1fd12d60aac6648331205233da15dce5d2376481c30d892f1bfa0aec2a0800911fa271c2e085cb04c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0420243ff85820ffa1a5c34b03f9037e06f81fc85630ac40fe4351929607f2181c351060607f219fcd71067d03a607481fc8f9f1b7c5c847c5a3e60082161c00314c20b0c51546438b261b32287cc4717f60b4461442b38c86143a007c00f05650fbe00783ee869f003c1a740eb801e03aa3dcc00f20290cc6007833083df003c0f74153801e054a10fc00f043d149600785248f6f003c4cc47a7801e21423acc00f0eb11c36007870c8ea3003c3a8407b801e01ea18fc00f063d1e960078e368f43003c6bf4495801e12523c8c00f1c110d960078364828f003c0a3478b801e38623c4c00f17611e16007921c892f003c24b477b801e2ada246c00f09191db60078ff68ebb003c7b84757801e3cca3a9c00f21ed1d2e0078cca81cb003c0724749801e1faa3a2c00f209d1d060078dc68e6b003c784472b801e35da32bc00f0cad1aae00786aa8e53003c7524725801e398a391c00f1af51c7600787c48e37003c6be4715801e3542387c00f1a9d176e00785da8043003c01046fd8cda2bca2e4c5c92235119e00784668de71b7c75046d98d664812369c189031a012482a46bd884a1af2360c04121551af63b28c388d77165486b46b787020012351cd93061514fe007853f0a7601746e38d8d00411a668ae89750d2f13ac4c34695a2e64674444468f809e1a3677d88e48d133f8c717837d16511a1e5338e2513d919ee7f5922504223532316c1790c590e4603983908cdf33ac5ad82c519a519165108a35058e28921f4ca2307d226da321c2cf05aa34341c28cea8a1f143c50e838505a22d2a287cb7105a22d5a03fc07f0a1e13bc27988968a1f01fc44a850713410ee664e82d31661034e28783b910121534069885b104a20440268903102d0ee61e4881b2326143c408804d0772205a069c645105a143c069884d0c861b8c42f46439022151402690c9102d034e408850f009a205c322882d0dc6190c069885e8c8b209428783c11012153440880c7009a160492688168c874534702462b83a601f2287c50f10a9171e1df83528a1f1b9c40888550dd2032a257c243047e438c7e381fc860b0c147e481fc88d725340fe44398b82403a21bc5651fd910d600782431f650d5e257897c813b118c635838718e5003e007809d06ae1ba42e34357801e212404e843901f210dc47e8859086a42fc280883c813b02741ab8858886b216440c880d165e205204ec6e718c9005e34f90b2801f2014287800f002e10d4235809c886b212421a90f90a0a20f2287c8490b4e143c21b91770342150a2ffca1f06130c240fe45f998ea31fc1c38bb285db0bb4741430b861640c40fe45d59e96468a101d1791ab2080a2c4c6790b110926124835d86ba25fa2e7c969081e23da2dec44f0bed16e62cb8ae68b5f215402688108567090c15945a39c5e0dfa2d0c0e1093e1ce22cec2e91f41162e2c58d050cd2341a2c5c6730cda342a2c4c6710cee34fa2c2c04d0009156646c841b117d15562a6854b1139154e0f582b114a514de0ea8f6b1fb514562228dea89b32b4418644d389b2378206ec4d301ba190c44944fd92663e4a274c0f9053912c625882be89ab1b640bf83ea88d710dc21a848a87df35ec6e3802107de0ddc18f4457861e2dd222acd6b20d2457a14ec417053905be0b78a5a8897298c7f7441d8e921c6a146c5770ace130c17f84c0850f16241438ab5051a30021fec4db09ba11d46e643f98732395a1fbc23713d909c62e2837c84df09c413785cd00260df21f2cd371d8d0f666e784170eda24921dcc1d507531dac780852b07c90e9e20d9132872f43ac606438b80760f4a198c08d010a1fac01083710769007600e8011001200640f742878b120a241438abe85af13bc283886c8577105413391c684d319cc33b8cf283df44c486941df8a9a065c7358ff082ff130473884c2818335e41cb408f9ce639d2036c07314910136283804d018201b404781df03ce07bc82a8e0518ba1b8c024817f10be0d3c44641ef8b5a01b4060804d011e077c0d085ab242a47c44308e5d1b0a135c1ad41df8a1a068441a883910fe25b411185af20923adc1e083c90432219c3a889510dc6242470a840104ce05fc01086df08ee0aec65c408f80da0134060808f0dc60cc4277898a811f01b4060808f242a47c4443888b140204061e3887a811f06844b5896710fe100411183c1078e0f2410c8951126e2424345826719750136283808f00da09a40ef81ef0b2e013416b84a70b2e1434702817f0202064a16bc597009a14347028e5502fe0404441408f8a0e09a4367806d011e003400f880312420f1c0c8426984d216b48ce426983be01b41c5915c83df1b3c90a41df8182077c0f7896704d2258472a84fd12c509a628181de83df01b40608d470f6638cc72083c112a1077e06088350d9e01b4047851504d1023e90a806d03de079c35682d718fa077c1d3819308de16646b58e9b0222043c2898021011e2f921d3c06d071731f4280888085af0b5c1adc4ef11090b5e0f7806d07920f0490b921901f2101c2778957121e0a7632883fd1c8107be03681ef0182068441c887f04460f0419d85670ae615e40f1836503220d6c14e83f905ae25821adc96509d2258490684e312c50d3e0d082230b710cc64b68c7d111909a60ef887f12ce0f04689424989f613bc423878312f5) (ReplayFast.packedGroup 6 0x5dc16d82f305de0a0c12c86df047e0c243ab834f03c10c260828902850705dc1a582f301d21f1c262417784c61b7c0bb8255000e013411f828311a20434294428389de001a0bbc83901d2098c0bb883f0506131417e82e7240d0a0e21086b303ce08fc02587c700f601b441b8109086905de0748007009a10040bb830920d214044668d6b086d05de003804d0506088c0bb843086c7182465342838c42001c141804d11950a0e026828322d6235a141c2830aa9001e131823f0b56001c02080731072101420080e905c60bf40f3842123e220fc3bc8853021204344d18689041a131402587c70042144c1b8854306c614543aac755116d21b667d8ca90646333a429cea3125e354c2a0837d11fa268a41cc6e304c51276204896888cf1b2413186df112a268c2cc807304b616ac1ff881103ce119c6a98ea3125e0df429d8b2908c311843b444678fe21a2409a84c4800f098c37182630dbe001c08284670fd610f41a7c34f026a04f42ff434f821208fc39a8fe3069d119e00382630dbe1b6c24e89a3047e119c41c800b008e012c01e825904aa0dfc436885305e64702436c2270446083445e925f11b920e6082866301d2042436f85ab0e6a00843ab813d0a2617fc453878888cf04140848263047e16ac9038dbf138e180423380210eae3b82233c109047e002c1a7c04b08cd001e13186df093a268c11f8add1aa6001c2bb849f044201ec0d581a1035a011c02191651072096446e837d0e99001e13186df047e16ac1a78007002206ac03d892f0ae6198c6d9878c869f098c36f8d53093a268c11f877b069e008441c825904aa41dc436874d1d460df2436c6630f1920e63f5878d0c0641dc32f82930c1e17fa1a7c23f04c61b7c6a9877b15ba1b6c24e89a30b5600240f291750e3a0d3c30d89c70a7606b42e0857b0b2a40ec46e874d10da0df41e2883891bb256c46a8969131a22dc2048bda893b098c086849b11fa3fa42a086db0dbe08842b3849c912b126c7f482630b321a9c0da849d83ca225221ec5f310b90a0e72a843c84cb131426185f3093a1902131c2650dd2098c14182650096010c62586988b43162c47184eb11c1162e28084ef11b90a0e131804b007a124a131c26504c60a0c2d0858b0b4224a41e285f304c116864088deb04b90a0e2cc823f0b56454c074882505061684448856f093a1d5c76f83510cb60bbc2c44265a4a21baa131c263123e09948a98825125216143dfc8d5086f13bc468426584c6166411f89250f7e24a413285c10b86196c21b849f01c2132221bc4370eae24b4262493193a234341668b568cdf331c33782cd169524b61ff81e71f96162221bc599086d24a62cc8073086f10dc36649258be620141e282609247234c026898c923f16648734263847e1c4c92b86eb1cb2098c00c81e5069e0e6436942638e26247c131492188f2361248fce590b2a17d448f90f10026094c1e49004923f20442c5c3c50fb1098e11f87570e26495c37585950bea16ac3c2881104c6454c1a588251b0a0d8c2c4c5890b15247646488d91136231c6a588ca92130c4c66c490381c223fe0f2917491cf181c2ed489f809a264a44ec8110981225e6778b5d058a335244ac5ab1d5a08fc010877b0096130a449c399071a3c82323d1290c8d22160a6909b029521b621081ee8583018401042bd85820af2351c2c10d45219e1608a4487230b041c8485d858237222e4c2c10b91154e160902e83fb154c0fe45b98b7207f2141c28303f921661608fd0801f003c0fe417782ee07f226cc4d903f90b6616082d887df0fbc0fe4853a21207f2146c28d03f921467e681fc81d703ac0fe4205840a07f200ec01d03f907be0f781fc862b0c540fe421f843e07f22e5c2c10b951d8e1608762909f0b0442947b78f6e07f2426c2c11479212e160909e90930b0485647598eb207f224cc2c1093105f6160817c8a3b0b0428e4845858228a2421c2c11e450c7e18f81fc8f231e440fe4147828e07f241fccd103f91e263c481fc907b0b0467641bf858206fa41cc2c1148520de59581fc906b0b048a4483385822732418c2c1146d148616085208e770b0439d482f858240b2415c2c11f690ade16082b68ed30b043b4482985822aa2412d13b03f9208616089f0890f0b04243481d8582280a11ec2c1047920661608eaa852f0b0414b439b85820e6a40ac2c12331204e1608df28def0b0437b4811858239e2407c2c11f191876160861c901b0b047c8480ba28e07f2403d10703f9201616090d48f5b0b043d64803858243b2072c0e503f91fce16090288fe30b047a647eb8582364a3f2c2c120311f8e16090c68fc30b046f247df858237da3eec2c11bf91f661608d9686bf0d7c0fe47d585821f82387c70f03f918d631a81fc8c6718cc0fe47d38582350217ec2fd03f90bfe17f81fc85e70bcc0fe425584aa07f212cc25903f90996160826485ef0bdc0fe42ef85de07f2180c30103f90bee17d81fc87f70fec0fe42e985d207f2178c2f103f90bd617a81fc85f30be40fe42eb85d607f2173c2e703f90b8e17181fc85b70b6c0fe42e185c207f216fc2df03f90b7616e81fc856b0ad40fe40e381c607f2129c25303f9097e160825e84c30b04130425d85820972323c2c10c8d03d616080f4861b0c340fe463b8c7607f231cc63903f919061608640880b)) (q (ReplayFast.packedGroup 6 0x16f2321c0410c850e461c882e283fb0fec0fe47758eea0c1a3b6c1cd0dfd0dd61ba80fc8cab18e43db431fa2620c7a243c513090d080e081865504050c36596830c8d83032c46c45d58012175235dc18b07391756006800b0ba909fe13f8ad68c7b0e04065446988d218f22f0c0cb119909be02a843484af095c2f0826f1555095e09382568d1f2bd457282d1159115466148551163d18968a984c48bf3013446045ed8e820fca2f0c13115390ee616383b9062e2d022d1cd4711b23e7c464459d83ce0ffa2aec2a3106513864ad804d119111864448409809a21a21fbc6e30b090fd640684c687c70f8c2304373902a052a035c05500d50d3e0ea85811c2603f2184c145027e0c1a050c47d01410c0639286e085fb369c3a842f7982e0e14612403188fe178401842eb8812105c4b6426f8252048c550425782622c1211bd07b2115071e2fc81c717960e145e941c78706289a0e2c5ed0b3904860398041024216ac0e381c50d921b042008f0523e20f0472e83db10c2416c0f684d723d9071e09082eb0d92100459486c0838b1b2420081210d82108472e80730082071c0e28235019a04e4086927f0c02124434c41c782421b2420081e70d821084039825b0b560bac17e830105ee034c02085cd0a22435c7fe837306ee1d7c828851904ee0f2c153876d0d29071603987951fc6168c1be41a9875a09ba090c12105fa03f412b81c703520d3c0e2814e8353071c12b83c90352048417e82f701fa14344f284e106120fdc11b838314b90c2607e81cf06110d3e03986c104b6071c3408257079216a409082fd05ee034c8ec83f506e23b7c3c4834f050211b428a434f869e03f2270c0fd0d7623040b9891087eb1b042d4854300e6095c1e491d904b6071c340812105fa0bdc06980fd0ece11d43c4831b05020d3e0e7814e8637145448684f51215071e12b83c9035201cc360825b0b521b24200812105fa0c0417b83db07c2416c13786e10c1e071c2a186010cbe1d9c26b84d10af60c6c85481cf069d0c6e0a6828780821a520e3c3c901fa01cc0ae81c706fa0a0486b85151182129c72c868e84af06a403986c10d92100409082fd01fa0104117814f07b6095c2a0815d06fa06c486b8ffd00ba39120a7c625029d095e03981a907960104360825b0b521b24200812105fa0c0417b83db20b61b842a1860f0c02197c3b384d709a211dc44284e1054e3d8472f919d0ab906a603986c104b616a4364840102420bac17e80fd00820f041df841f045e06a414383e104ae1b2420086c121fe183c495807304b616a409080d30082150c45387890cbe176c26885f1182615ea143c0fd076a0c248ec41a9808208bc07e8073075e06a41fa8567200a132c0a7cb9f175d048617582fd06020bdc0398041050e0c6c0c685b7101e08bc36486c1080216a412d90ff083e183c09083af02ae343c1fa4121877e14348ec8d85114e197c86884d7207e053c090828110e9203e14380730636063428680410b5606b436486c1080239747178ea30c1e229c80d823486370f04143c16305fa0bdc18d81cd03961b2436084011e0a0f2414386bb8a2a23044729023120d0c6e3648073031a14341e585b705d60bf417b80d301fa010420086bb0d8216a4594822f1f8a309c80182a700761d043bc86df06351aee0c690e10d76401a3f9c4f712e909de3d48276809f013c4c647a58a721444303878882bf01cc1f0815f06f11bc60208621839608ba2f6c5ed192a0e1c64145ed87120e0c68d459d97ae2edc1c28bea832715540c986948aab13ec7a341938aaa0d6c8af81928aab25fc8af835a8a2b0104489435b86b6261c279888886b7141c1ad448d81fa3bec027446d89f613bc4bd446791ee13bc479437180821a621a7c2f70602052a199c041130d0c264fe89e10706282212bc9fd13c20e2450c41f380e6078640785c30b3905de020822e82cb1b8c20240fd80e601044a080730de20784026817703aa01cc07e893f069e0784026817700e603f47d5893e81fb0c240f0804d02ee01cc07e89352046058c03982570666143435980d31caa16548b2870d22b903f628682570d660784026817703aa16040398823104e034c37183c1080a22a45978e750f6a384423681f302c600b40b284fb127603f42ca91650e1a24f2184c1e1009a05dc0ea858100e6034c020894506120dc4702905502c601240f881ff1c2210643da89351cea140445489391caa1494124437180e624fc4a281e10a8a01340bb81d500e643241a7c5ed126a0f04454430980e625140f0804d02ee2a644a142599022132212bc07304b2095c18489451dce231a184c6e3080109660bb804d03c1095e039893683c301cc463417780e623a2033c5f30c81001e1318007009a05dc36f806703c2095c9038259107210f414f83bf0cfa0a0a12bc17708ce10120f0c7f10fe6203449788530a761d34861840480cf098c0bb807300ce1fcc1c6874c80cf01cc13186df02ee08fc18481e104b2095c1a7860f087a225432f86010c06224c033434f847e098c36f807304b2095c39a920702ee001c02683b70cfa40dc0a182839a4a33541638cee84b305dc13186df0612078411f862f04b20d3c2ff8d5310921e9421c425984c61b8c21e41e1847e00f43ab8735091a051409f82610be617fa033c75700ce00820bbc26301d2) (ReplayFast.packedGroup 6 0x35416586c9142e0b141ff86c50d96091c07e814f0fb609141baca1b070a282a16ac3df142d0b161ff80d505aa091c364837484e30f841ff425f84be09c468f838317e109c61c4838517b1097e64d8bb9070e321a06ac0d50d921b1436580fd00e6316c50a8a1318060e241c28bad187a097c3888d430a5e1f7c6eb83fe84bf0f7c1ff40d58d92035414f833d186109762dd851d13a903561ff80730d9203541ef827107b60eb420540d58d9203f4039839b0aa6035412f85c304ba00244dd82c50c5e0ee2341cd3d17da0e1c68e461b96022acc1c38aee836b23bc44088db0b42079c0da460b9136013445b44ad82de1bbc02684ac815f02bc0ed8682815f02bc45f45fb98f2325c1638c6e87a31dc41e845f984fa03f22f3c6f720a9177e08689c713460c1c09a86888bbb23dc2bec4fb11e1142e07e814b04ae09f2156c2ad117e23647c788d2855b03f40ed82ad11ea351c6b68ed4855b03f477d82ac899f451446a44c781922352256c2671191110e020816e885f1b9c33042c19e4201ec1608750883302443a844098d661baa15cc2b917890f8e1dc829508120f8c66283171a7510265f4831717810f8e1c38cb1062e34621dccd0d179e0e1c675435581fa0b141aa82b9058e295c1ed831116cd0e661d6829504e10d56162807301fa2d144e88b0d070e2cf41ed835504e20eb41dc4355852a0ee2162c0fd058a0b4c1aa438187b63de2012c48300490d56673838117920d541cd43818702204466f838719a61574571835504e233841cf83ad0bbe32843be85fb050a1d0c83a4355853e0cf466740b1817602c43ba40bf817e363a122c3dd07be0f8a007c8a7001d007e1e3800d848a003400f86ba85e332ac1c28cba83270d1c0c9423b847e090c1824175847605d215ec355119d0a5e43e84f312ad09f643e827d111621a4128887303aa09fc44486b1110e0a5c0b1888909f6220c2808ebd11010a5e444825110e6408c434427f8dce064a13ec6e3032709f4128887304fe21a4446887d18e2192c0c9427d878209f213fc5ad0dd221a4445863d10f6223412888731e2e09fa13ec88d04fa222c34f886510d20944934887284fb219444686e91112094413e42038836080a128c46105e20e6443e86cf04a2222c23082bd0f320a5a1ccc6cf10d20e5602683bb00090af623082bd05e31b9c44642bd88c20894367846110ca1ba444586b9111a21a4026863d10f60f641e28874852f22344418be31c8109fe1dd887c84fb402c43942518dd21182125c07300821d5211ec6ad0c3908ee11d8cbd04fa2be211dc28b04fd05d60ba8c9282fb0a145f9417598c60a14565416f8bf2244a0aac57d02dd035652b8b14805700ac44640d1823a48ca012c5fb0c16120c3e487cb0efe1c0c60f80d1004901be01b880e80b31e4c26740378c36183c182403594e228ac1c189f2805700ac01a803700b2010411a8e2f10e621941a7886880b30164204802a80b321cc01b802b10ca356c43e4037805603f4434804d006e0f04439887d11163bec20c88871cce49ba01bc6cf0d720e5201ac87f0056010443484611dce21ca015c0410d9e0324437402380460a7c2ee82f1008640cc4098a8300460bc414f804304c2170c2ee8553071a00dc15e8003052e143401387130e4e2a2453889f31502275c0aa8a7f088600ac0d9879f135900ae21780350056179c3be40378ae615c438283f280470a7c0118059006e03f417784ad02fa01bc0ba80d502f703f428885130a7214ec494850b07b60df41d68003138a0c8c4dc41758a1a009c38985110a262a4449289b104962a4c1be83ad0906291c142891881ab00dc14f802305de09740048f2d0b860b344dd800280df05f407e85110a260dfc619892512520b34001403780461434289913f053e008c01b80598fca0bca011c29f0a1a009c389838100e60e641c6803705e62c1c0018023151229fc39389c114e227cc11e85eb122203540aa897300f24752011c5f304c2008c28680270e2608ec53f8727138229c44f9823d085e237c46180ab02aa01bc03c8174806f158428680270e2615bc2648250804f240c29c80270fb20a8c24840279206143449684c705461f1c01b83c700b229a401386771392117c54940598a1a240c43c82a3009624cc0bd8d6b098e08fc2b985130a761cfc22f82e722ea008402c80850f4a08ac43b82208e7f19e43398a6a898f143443c856f0a72158439f82f1098d24ce2868539142219e43398a070e7e284a496c53909210946541850d04a21c9c4be425184a22702494c9b313960e1c4df492593ee2a6c1c38a78923f000c4e082c514c1240e29c848a91c71084131486b89f6141c43548dd964e2c5c1c28b1c913b201444e43a18cf20e8241ec8dd1b4620f460286c31bbd237636384bf2459225624d8894917b35ac4068d6489bb136c26e84750cb9225626d916f0c023682429cb890cda2e1a41bcfe30f721caa406cea10fa90b5e42982d709e6238a205c40b18220c8c50b4259901a20dc12c48859a9a432c3ab485385ae21ba424c7f7013503b691580ed097e02cc6a1883f8d8620f241cc11d01d909c612e825f001609c241bc1bf00124682413c7491dc20082411cdd30ea107d675181f51c5d205604a8492805f0b24017468988421a22407d04506091ede03983ca8f13066460e45bd8c6e))) (q (q (ReplayFast.packedGroup 6 0x82c2bd83b100a60efc221405380060fec00082e300e605e428980fd0502274c1a081c68047014c00186cb0d8a0fec00080a700e603f4371802b0bfa0b8c2d586c9035a02ac2bb81e5057e18b40e28023094a0632055c5ab01fa01cc11080b10bfa187c15f857b0c5a29d45478385145d029e053802b077e2302053c053035a16ac015800300020ba417186c900820a0425581391aa608842b9888f0fee054c04684ce80a706b437185ab0056000c00082e307f61b1436590cb043615dc07e80730bfa0afc3168c38805701cc1fb802580060fec07e8073004a1b8c0028053014e00aa000c001019200961e0800307f603f437180ab02c605cc70280248193010409580c908c201040aac50711a90326064812b800600041fd83c1117e232c46488c507cd035646c807d1191032600183fb1196000407e80410dc6236406484e10c560cea064c3c100031b8c02084c700060fec07e804100560004305889b014f22b477388a08003000c00083fb00a6032407480a68193000c00082fb01fa0fec015805301920104066c50708c1032600183fb119603f4020822f117e02743b089da80a703f40398585087e014a015c8bb12da10fc46c402383960ec41d681c48003000401186e30056000c1fd83c1015701cc002858501fa060c0ff8dc511d900ae00183fb01fa010446a88cb0dc623641e088c900fa074c057833b0a0e00aa011c0010d92000c18380230dc6000c1fd8073123a027404f8041124601cc1fd891d035a226c46a80fd077e0554460804100f2233401387670f7d027e82a83bf0f8d0276001889b07f6232c02088d5117e1b8c73288d88047000c1fd8041004625a4456804d00a70d3c476402381fa008c21f86e30191008e020860b1142100c45b400181fa031c0b18e0500060fec37183c10002234c07e8959132238744b34001879203f40b986e300060fec206807300021b24183844b084e058c5f3867519fe0e1c674400182c61b24001830707f601cc07e80010046381437183c107921f1c22580251fe61a0a012c07311a6161400282ad12cd008e06380fc800303f400080c702c61b2407e8a570772073c30d812b00461b8c01540238d9203f400183fb0446008c1e086e3030634641c38d3a8047088c00183fb0dc60f0421440018d92000c18383fb00e60004011805307560092029c6c900060fec0398025075a21b2012c3c90895008e0b186cb004a027429140018d92000c18383fb00e600041e483c1089500060b186c900060c1c011802d000227ac012c4cb01f9000600186c9013a01cc3e38295054609e40d98e050e2621e423e80010cf23382000c4a7015600041878ada800304ac0298000804701cc00183fb0d922d14012844b052a008a04ec041045e08d43718e0504c621e2012c6c9075a008e1878b368007078406a80230d921b1436580fd00e6000c0128775013e027437881cb0b5616742f3818c813f1b2c36286c901aa07840118003004a31cc3ba80fd00e609c40668463071205ec702809f039e03f41c480410bf6145c0b288f50926234c4c6897309ea12320b2c07302ca1614469417b81fa078406a86c9004a01cc01187750d961b1400180cd08c609c4020822f0b561bdc4f584ca819b072c6ed409f8c8a1bda012c023004a072c039881120aa0632012c0730d961b2401180d503c2000c36280250aa6010c40c809f00860ffc03980d30b5616746a188351056238c03d409f804601040da402580e620441ff82b906aa0f6c498855d073221b40ec85e5059a226464e8ccd15be0a14012400387fe01cc00181f3048e027c066835502f629aa066c073013e14441ff80fd0082154c0218819048a0b1c0668924848b010c40c80730aa6027c28883ff01fa01044f68a6d070e2974066c79520b603341de822e83e7000c07e877518e61f6c231838914660b1c51141e181aa1b2407e807303c20ffc1ef81f30fb6027c15983e883e7008c0f086c50d960ffc12285ab0de1078603981f3056e07cc165824701aa1b2436580fd03c209740bd892484bb01cc0f980fd0d92035416581e107ba20444f586c50d96010412e83b9068a0f8c489816f12221a34460425d81fa097412f8a6f0489097e07e825f070e297c122425f93de091212ec2d30cea2d64589838716d9078603981e103e7035436486c50d9603f41ff83df038e097c16889e513ce0912078c4fb0fe50356011804101aa03c40dac3c9045d03c601180f1044648ca078c3ff03f2035415280230d8a01cc0208235023a04f475186e30b0a03c482a81f309f614040da8e27088a11b20f9c04111a903c649184e111aa492446c40d580461a140a1813d07fe03541118ea30f6d035601180410c42381436486cb01fa035437180f10d6e13ec24688f11d72119a078c041117e234c2d188d481ab0104930402387fe07cc16280d50d921b2c078817b004627f20bdc56f0a1a01cc1f488110992027c0bd82d30d0e0d5c53340f183e60354364807305aa03c41c88a050fa6097215cc0fd06aa24c4337838705710b5616a82c50d8a1b2c03983910c5e0f24122818d104227fa1c8c2d507be1b1436580fd072209120f9c3ff0d961b1406a82c501e207cc4fe89ff048907ce06a81f301e10e4650589e3070e286a12ec25d13750b5607880d485970f7c1c842c581aa0b2c36483ff05aa) (ReplayFast.packedGroup 6 0x14c00382a7114a02c417b831308ad02c65f9831916e502ae286812101fa01cc05883df07ba02ac2db807d18723f1480180c7062e2fca063c0c7070a315c33a8c5a818f30ec33a8c3c816301cc07e8e4f0d7901f61ba89fe80470afc3318fd28003000407e840100460f7c0a74023804603f40a7807d005603f45d28389186901f603e800108020f6c0588311175502c607e83890622314203ec07d01f9008e0158bf70162008c1ed83df17fa0c445fa40b1829e03f2029c001080a01cc00187b70056001c00080fd0082048437585a900a61004117841f01620ecc0d491d901aa053c2b982e30ef102c6020822f1812303c33a8c1080a7010400086eb00061edc015800700821004117841f00a630ac0558323182902ae07e82e307be309a029c041045e03f4187831718360b8c1ef8c388057014c349802b014e014c2b0855f06964762029c0ab0006001c0bb80a705ba04846108c11064e31640298323189902ae05580b1000e0104001822f00021004015855f014e0bbc16e82f501fa01cc1a5813b0dd6293c06486ff029e1edc1ed8afb018d032603980d30f6e107c19840b1854a000c2e387b6815700ac0558003000e05dc03985bb0b6e06342ca851f0162029c17781210bee0004200804105ea034c37587b7125643fc32b835302360522058c0a706960332055c0010802000c05382ef000e02ac020823301fa053c01582dd00020f6c06480dd0b2a02c206ec5f90082141c2e940cd80820a1c713807e8193171c055c02b0ac2157c05382ef05ea001c001800101fa01041a586eb01561654200822f0ba61edc0a790ff075e150c0a484d708d902ae053834b05de0b74003800301fa0104117814f01921eda015c0070006010411780410002029c01586eb00060d2c3db82ef05ba02ac06640d58b520ed425291d91dca15c483b86e0819b03f4039814f1cae06a4064c3ab018f03f4058c4cb134e2eaa055c4010b5201cc20f8ad5031901f66128389174500ae001807300fa02ac0018007014e010411982ef05ea03f41a982a5077e00ac2fc40ab82b61a4203ec353000601040038233000203f405382ef029e1bac17a812100e60a941df905b02be100412d83db070201f41be8ffd1d72389c06e407d8b5200640ae807d1d3645c2053c001080901f635985a90a2605742bd861909a2150a029c00100821bd2015c8dd025a2aec55a83851581009629c851111cd008e0008400800f008c003804100021bac001807301a6100420284211d4604844978d531fd606ac072802b029600941e582a30eae0ac4184402b86961eda012c08b0f6d008e003804100021bac02088610801001e0038023008200043758003042e0844106853b032a01cc06980410802101412d8e5d024200ac029810d134600942d0405390de0b5c27f8505106e25fc2ea88e08057101409085ab00e6034c07e80410a0e00ac2cd805310c6221c70d887080a7043439a85d50b1500ae020802b021a01f2015c2d703f621aa003c02300820004375800301fa01cc2008405024239747428235021a04f42d5860b11ae2354468854d0afe138c78188cf0f6a001c6b885df1ec618046c288d28047010400086eb0b56000c07e889f009a100430584211cba008c4ba854f0056369c0298d851faa2632029c00100060104375804d004625d40d6824b00a6027627b897e80a7000c0d3807319b900ae07e80410c1605ac44f858d080201340398ea31aa613840dc918d04961c5c2ad87e90d7e33742544023808210142008421009a01cc06980231d4624bc5678d530a8206ac072848b049611343ab818905623802011c041009a182c44f80fd004604344c38fd5131a3954272897e804b0414200807301a6010429d8541041a1d5c344808d05ba123c40392590439008e200804d008208d42308e2f09fe092c72a897e8007000403980fd0082000c20080230b56068444f8585009a3a148f88421111221847bc84ff12fe00944c68173218a1a2c2a3897506b61d9c71381c913f500962868e552201008e1e0800100821bac0118041046216a41e4802500821b443778353140e476460440258046141c2fc4023800200ac00180fd004a01044c98efb131e1404011807c8057000c0128001080a100402086eb079200ac02984ef01fa3bec4c2807d80821a6472a846c80a703f477d8405150e01f4090891100a60c6a03ec1d50a020ea44a9405381d21aba015c3c90b1a075407e804112b614540158333150e25d437686ef0c121054780872f0e6238443a38e6f03e20a3c1c183a280570f2428a81d500821334029802b06e1014e4ad84071e3a1bbc39981030eb64802015c09507921454020895b00e6096c01582ef240a10540ba402b87921454020895b0db20aea012c04111ee13bc4798a870a0223ba011ca8712ed000e02088d5000610dc02088d5150e10c2001c04111aa141c43440018006000401186e300e6161402088d5004a0d4c27d88cf104a10da012c8d506960332011c00307f603f405786e300560f0401280d5119500063718023000200ae01580fd018e0272011c0010056000c1fd80fd11962364057807d07822322000c00307f60004154802b0dc6008c20680fd0082232c27088d906b20f447714023800206b400183fb004627e4364866a8047000c1fd80010046187c2d586c50d96)) (q (ReplayFast.packedGroup 6 0x3bc330862f0312419424d8fe911fa0efc0f490b881df0f2431740d98002017c3fa86e3133502be000805f061603ac05786e31336000406985990e2a180406c8a7317aa150c0e081570d21036600080d306fe0dec00c800b02ba0f043a8906f0a8502a600080a900cb017c03287968153000400380af01a6017c31b86c3097a02a483382c3107a03643bd8521219a1a62054c4b70d8618dc00380af01a6017c0a080a90b4e3fa481e877b0a72036441e40a98d3212f42494007815e1b8c02f859901de1b0c05480fd0326000463b8007147503f600081d923fd03be00080a9060903ae000873c815f02bc37480fc815f0004374805f015e47fc4a0850109de071449c893d026a35aa057c0eb026e02ba075c00100be277409e80ae81b30004243815917a902be077850109de45fc49c40ad80022772054d23300bf1b8c02f400d801a034a02fc001015a00041a886a90d3a454c77480d908d6017c18580e9015e02a41158237188102a60009153061603a402f846b01b246ac07183c50002454c77483510d3a1aa405780d30eae02a410d40af878603ac43d8945015e0d8403e40af815e1bec47440eb80022f541de837a81b3000406c9153060a0c2c07489ce81b30004235805f22a60c2c06c80e90dd208c407580fd90f6141c4a040d9800211ac02f9153061603a4374807d01fa08d400080d3078203645ea40fd8dd201f4075c00101a63f9c1d580d982560dea054c6e904690196339802880bf00048a9830b00be019400080d301d646ac089835080cb1ba41e3800122a60d4435480a900be0c2c8d580e9046a062c07e844f088a03647b083c500c903662d58015035624843c840a98002017c8a9830b235603a4374823101b203ac1a8846b025615ac2ba86a702260f1c0c580fd089e1e4423c8d85035e463c26d80a8822715ac0c88dd90b7a068c49086aa815b454c056830a81fb46ac6b9818a81b3454c3748001002a0c2c07480e302262154280835b0a0e35ac44040ad81d20d4c182405f8dd2017a054c42903061984627405f8dc6017a03ec8c7009a2502032c00108d22af202fc00102b21ae42539153061603a4071801302b6294c02f817b0002056c0ac8a5322a60c2c07483051fc6171c213405f800208c4089842b0bde422c60d8bfd189a2df430680ad0bd1014633e804d093a1382023c001207233cc13d8c8a805b108403d4029808e00b4014827e808f0004623802d00520944118402d800200b41a18cf4805b00040238001005a04b45b1404795ea00a41528352805b000410b802d1a66036c66c8047196e0c8c6928215064a2e52023c001005a34cc83c8af500522a0c542812d024e2d8c5ca805f133a07dc0d68e27220100b60008d48805300048fa800103e62bd410880651a5a00b4646807d172a014408e80290c5e011c14c8cb6808f00040328d2d005a323403e8b9503e62bd4028811d005209141858047109d01960008d2d005a3234108828b048d011e36f832d1a4900b6000802d17c208446968047000201f45ca81f315ea08cc1228b630bea34ac24191bf0e021dfc91b4047808e32dc14990f0808f08441258001005a2f84023821100c70a7c130402d8002084407e802d20f247d2016c001042203f41498d991a5a33641228b63005a08cc03e8b95015204745428af50c5e0cac2428d33237e41dc380806300ca1c1c3bf80d9246e129c10e8d2a81fb000465b821101fa092e1a5824a81fb03f410841f3800207cc108424b8002084403e8b950c5e0b6c3f7423380020844119824783e62bd2119c0011a5a000413c807d172a08441428cb71b3208cc66c4245800225c4108423380020cac19283291a6632dc13a8d248423000403e8b9519ea08440008245046632dc67a807d172a091c2ff917b0dbe0c746924247800201f45ca82e5121109160008cf5191a0c1418687dd1a5a0a24623800100fa2e5408e813f15ea01440144233800201f45ca831919e901f6000823300fa34b2119c001133d08766c28878842f00046234211864234ca0f9c145188d07c600082ab067a33243d68cf483c314f42d384910c9907660009067058620ba0e5c0010b2e176425182d920cd07260008c44838f00041f641c58002292a0dcc3c50d0906a6000850e834f000438d83eb03ce10b20c4c80d246219820bdc1cb046905e68eb876282ef1d7c8a141658eae3df20afc2a315e1054e11782630469053e32b8f10825717342e286ab06a100a6014824c82430bcc07ec29f0c5d03b630a8640808303b402091ff0b1e44a432480fd027a48b442e916f0dce010408b40fd8c92163c89480410b4a1b946f48c67009203f48ff813d022e22f422d84b30c62137208bc6610c461fd207ec4bd108903b602085a5108648cc8ff40dd8ece15bc7a240d586d60082066c2a3109503265b08a4d19e5010e02185f301d9031e0008c2881632c7c9178c288157311c61482d3163d029e3cc887880fb19cc33c8cf480a700042a8400787122f32001c6b30c3900060208003000e08bc000402b807a2012000c00100a60a8c015800700fa029c17d81510a16045c713828680fb0efc02940738e4618049224001800601cc000818d00a60efc00080a7024200ac003800301fa01cc28680ab060e37646ed85b702ae01f480180fd005600040538121060e000c0398ddb184e) (ReplayFast.packedGroup 6 0x1eb424c815b04960a6415291bd05e20c341cd832f0dbe0dea19cc699021a1a52148c2910671044e08988d086731b9c371839885230a4412882fd8a0a04aa148c3a907661b9c0958291021a1a5a148c6e708421acc37091f10c160ba40958ea3125e13842a083b505fa0ce41a5816f095a1e2420e829085fb1acc0f3842120961b8409582fd02de1bb42568362876b1ae4314802901da48b447e84388767149c1d4c50102550bf617a83c520b60ba421081e70d660ac482583a908420b5c0f382fd00590ebe36f82168753022c12a82a683570d640d5439f868205ba0d9c3c502dd061e3138028802f3da42098016825704ac1d483af0d7223340958187115e16b431e83c71271061e1cf896f0256061c44081b30d6a23ba1d8c58d0fa10e7e1cf88ef0367065c466812b036625dc2eb86e712f10e7e0c3888124a204aa0c3c3af025616b40c386e90bc1061e1d983b1030e25cc1cf88ef025616446c48225115e15241d789790d360f1448543b389fe25ba1d8c3bb12a5061e23281b3119a04ac2d683af0c7a24e42c7850d073e23bc2d2883b0c9237a40c381810f7214a426f820b13361bcc6ba874f01de176a1d7c6e702550ea63748976873f23340ea812b0dce25e49098737100206cc6cf897683671ba4095c12b11de23341cf8953082a06ca1cfc39f12f204ac4778975119a1bac77389610d5a25d409588ef119a3b9c4b0883b1e862a3445787b31a8e1a6434a914512e6126c0fd8dcb1fd21d021cfc39f07520ebc45741b392ea20ec0d98ec9115d0ebe37188cd025623bc0ea897512ee023c1dd893887530f044a941b38366046409588cd1e0223ba0d9c7b30e4225d409588cd11de16046a3850703aa25cc4408699228a14341e385951b9606cc4bb8ec31c0906ce49c88cd1e2e38a44bc896104b61c320b7c3a9114605bc1e0890682df0ea445188c1036605bc47281d51226160440d8e89082a38ec08c89110f663c0c2a5890b09f6141c486878310e90ea61d4890d036613ec48943a9875223040d9891302de239459780f91ad6140448543a9918206cc0b788e5122645f459741b3875221d40d984f3121d0e8e3fc87fb1ae21c640cc85090a9204940db8e8b0df106ce37483a30d9e0ec446085ad0c7a24041d781b3075221d41d987991ad608ac107820d07760d4c1a18907082e29943b343b3875221d427f890c87630ea4485850510e90ebe46083a311461b3c2d686e90c7a0f1c48043a98dd20e8c46089150d3e0ea42c8905d1b12228c113926911c90ea648688c107462454272890f1d1a23940ea86cf0b5a18f448083bb1cd2241a1d1c6e7122d0e860c5848105090e6e2788383025501e60b780790c16088c0d0816f07821824256821905590e6644f88d68577086c2d590eb095a06e2144c04703720a2415d4391919e01344bf438b86f619b41b04389845e02c21c3c9c704890e163308588800300041e7438380021e72134c00104d1045e00081168163000405840ab800202aa178c00105e10e06000891e86f700043fa40c98002032211dc00104750dd600083a0806b000401a406f800201ba1b8c001146100de000803686c300044fa4357800211021aac0010d1d0d4600085ec85870004161434f80021f3a1a2c001112d0a0e000828286770004351433780021bf2199c001066d01d60008074866300042574329800216e2191c00110b10c7e00084d8863b00041f7431b8002135218bc00110a10c56000838a840b0004102401d800200720f7c00103dd0c4e0008314843f000410f4311800229ea187c00114b10c36000878c86170004493411f8002047a184c00107a50c1e0008ee8860b000418f430380021e3a17dc00106050bde00085fe85eb00043a642ef800217ba174c001240d0b960008bd485c700048fa42dd8002358216cc00106190b5e000913085ab000485142d38002419a168c001195d0b360009040859700048ff42c780023a5a162c0011b210aee0008c608573000451642b78002270a159c00116c10ab60008cb4852b00046914293800232ca147c00116bd0a1e0008d20850b0004678427b8002310a13ac0010d9909c60008cf684c3000457b425f800234ba12ec001172d093e0008d26849b000465c424b800231b2123c00119110916000830a846f0004182423380022ea2118c0011a2108760008a50843700045304217800233ba108c001141907de0008a7c83e700041f841d980022bca0e2c00119e507060008d308373000465141af80022a8a0d5c0011955067e0008c0a8327000455e419180022d320c5c00115c906260008b9282f700041f9417980020faa0adc001170903f60008b8a81b30b4c01440658002019c6df86110c2628c448f857a80bf18a4014401f80022d72003c00700ca18dc02f86c3003e03f406c401f8002017c00f91ff000e0f1431740d98002001c1e280d900bd007e0038065097a415400f80650dd2001c02f815b078e05e40dc8235038905e63bd85210d31056e25e83c70926122c1e2803902f203846e940fd8946144c07e883c825725d402688cc815b08bc0564113809a261a07ec4a302b2121c1ce406580020192077c49b2305036631791fe815f000412740078dd2001a054c19f0041001e00080a900be27d4336800100be1fd4371830b01a61b0c07591ff000e02bc06c87150c02)))) (q (q (q (ReplayFast.packedGroup 6 0x1642d6815911ae216c0e58dff1ac6158c2b784a10cba1d9c6ee8057134a1e1400241cb82b2078402c8981134a389c3248185827202de27f810080b307842d2815910b616443cc805911f206148af8d6b0412083405b85130f72112428c41858396075c080405982b2265c46b81d5030a26243278058830b07e40f081590f32072c115899711ae457c3258c710309072e0f08799039626246b581391c4d07860ac899711ae216c0f0898904063a3447c821112d61f0c2c8849b20ba22e420d8fdb018a1cdc4c788011bf61e2a062c16d0b0e3f6c29b872f018a0cfa108c12b042213dc4c0421183c226241018e8d11f205644cb86a511ae417493488b884070bf408041e189d604aa0efc5050201072e0ac89970c9e494418c41598dce264c0ac83a882d343444c4415991ae05644a186e7073223e44c9858102d222e40b58b2f03be040c0348e27131105a646b885b0dce264c1cc88f902b2250c0b48185878225720b4c1d50f56105428388b91c7604044c7878302d105660e5815911ae1b9c1cc88f903aa264c20a8ec91c7622e44c781851d7a05a20e5c3bb12b9056637383a91325050e3278202822f08a408040db879205ba05bc5430ece31a205ac5491be102ce1519032815b0e340bd40a58bb61c8c145406385ae0c72022c23705b202d402280e9135e018c618867918a5018e3398677185d011616c823700c60d5405a80450ec5018e0348028808b04fc0d4402980520a0a020c211109900a601481ca800702d40014029808a00a40a1804105c6036c0e340298082087401486730605010608b80b3008201247024041839617c40318c050166143408b86c7014a078410e80b71b461f54401873b1f02395c0ac84d3008202b412486d2815b14344de80ad03ca208a020c5f10d56010210ec045053e1f62031c11703c202cc2f8804508a2018c003411783c202cc05285f1245a2174222812b04c208740228261053e045a134c6e70c45098619b8260843b04ac3ec811683c302cc2f880452176111425980ed0d8e417c286884d0b4a16a41fe8698816702942f880b30e26117400481bf02560d5c08bc48506c102de15b821d05920ae2059c045016607843178269014a01142f884b901d60bc414481491ad612cc18580b70b52045a185c0eb0c2a03b44dd87ad125a3b1486185a5036909a625c85f101d60294080830b210624b43af41e183c215b42b985f1016612e407582690c621da40034269814a17c40f080ed04d10a2682f800704d321741c541e18be202cc22480630089072e919804481d715c42b58344816f0bc4075875e816717c43ea922d180a184c7bb86e9047902962f884bd08be48b439d88030d8e1aac42285a503c10116052811b0506011425e85f108be20c407a82ed016602dc916873b0d56072a131c07d06fe0b9211ec46d06b904c62b484a31139046e13480288193182c4504003800608f437540a5814a0bdc014813102961fc414440bd9bda046a03ac07504c50296098814b06e60b2c2f9838106e20cc4141804b102203246ce88791bba02941db83cf1c0a1d1439480bd03950f3e064922c876f159430886ab0c8d03261418373059617cc1c08371097203241a2c579107d0326141837305960bc4064813102a2052c10482cb050620443ec83b70eca10941a240c985060dcc16584b91022012c064813107020cc4386867900020e3443b817886e70dcc09843b98d8e0b52098c13102010ed62cc823d04e906be36d86ea832308d40554131835e04c40968190835f062c09781ae87671b8437542ad85b2362c16542898cee19a41384047808e0a24156427b85a60b0c3618d42839309ec23f81c8875f071423f828487372ac43e2418983121b9c46a843706a635ac1bdc13b1c4d062609586e703110d9632480a6861f15c425842d585960b54187884c86c712440954087810e04aa1acc2f309890ad6289875084ff0ce41ad87b9064109f6237812a84a31f8c01182b5208d040613f886911120404432825110e60d640b5887b077609f21acc86904a221cc444858102020f94432427d9f4621f2080c3c104fa04021a7cd6b02550ce62aa897f0a0e220a197c279023a0d4c4d5432186b635ac34a4319840623e2153c23702820912140c281054e05ba145c36d06a105f6576828b02f908ee11d84bd06610bc640882ab09461d7a155c50d004e1c4a14cc8d9009a2652148c09502550a0e1c1825d892604aa0c1c18308520a0a125c099025508c636b86d50a563f0a101c2030ab601660818203225a13b42ab87330a6201620eec46f0a4a07660468e8e82b71acc3c541218936047e7bb812a81e31b9c03a4079869e097203ac075023e0f140904075867204ac03a816f06a6182403c8145167e12b484482ac80eb1b8c1cc812b078a0a9407883c90c52182c1a58251046a01d2090c0f100fa0ce414883cd023e0efc270805106b204843338675075e09c2078c07d0dc60e64148812b01e2047c1e683bf09c201441ac815b0313140446a415b8d4216343bb8d56824307140c4829504620c6419086df233e330208fc12b02de18241a081c481e300a403e83390256048417c811f06a601e40a28ab101a61db41b283cb01e21a6421181dd072101e60b7860900f2076208fc34b054a0f241288235023d048609083390dc60a441e682ab0c5e) (ReplayFast.packedGroup 6 0x1fe374802b8056138403f8e8d12ae089c3cc8f8a80ff0a5c08087a300561384373895f00fe10444a881e7080e040402c804d0c7a24d41e388ab0d3e20b42c887990936080c72a8d6b22be25641068ea1133605b424b894700e6144c18281f30f72377401f817e80ff040402c802b09c21b9c026863d126a0f1c455895f0ca21a7c1a186d50ff21ff4708875b09fe25543cc84f312ae0bf472a846f1ad6256407c8209041a083c0b68335248a16cc15481f312a100ae02c88eb00fe024c01588eb00b2027c45580990452256c277895701461ecc08c82011efe03e40ca80dc814720b46a384fb12b21e0c4aa409f83aa3bd439b88011b3e257c3738ec912b50266049809912b613bc543895681331e644aa8a8709ca255a049c0930752256a049c12b012613ac4ab40938256024c04c84f712a9026601588eb03aa0164416859120ba126c45580c51dea256408c87371002367c8dc895f02b62542049c8eb00b201fe080910d0a0e257c373895a805723ac20d895f0dce23ac4ad84ef12ae00ac4558b2f01f20672022cd6b075100ae283810109de255c2808a870255001e003823f009617d443c8d9d158a0fe4702809f005648242738ddd00061aac03f402b809617d4562887905ba38140158d9d000e011203fc70f04e90116001823f1bba19541c990068087095c019c14b020100ae43c89bd009617d456283c9180d001e01f8007005617d443c8d9d158a26f404c8c068057001c0158043006500ae003803f0006011404a8205012a00aa022c0071e6e010e2cb8a38805702641a94007807e000c003802b008a010c6da84590b82170c2e28093014601fc8eb40a3831a0a9c3e6835f05ca3e52049c09301563bbc05140ab935e051416c40a381a6025c05182d902660f2c2c487490dc6037432d40a3854e04ec15f82dd0ac6072a049cfdd048a0ce418385a50b26190c16e830e8087001c0158043054e165c022827505ba15ac05140438086011478385b71c09010e001802b007e001c04980428147165c28683071cae16ec2584093807e000c04b834b062604fc324809c808b00ac003803f0006128c049845b1e6e0ca4183850d0b2e1ab405180ab06960112055d22114ee12c412240a3807e116c2e1878101460afc15340938056001c01f80030912024c2b0807f0946000c1dd86e31092011425185430fee21248d282a702761d647e280ab0361024e24484a30056001c01f8003012636d42e1827505ba15c435383bb078a150c3fb8849054e011415f8145027600643ac81b0815705741ce40938056146c35686a70aea2a2c78a850d0912128c003803f000601fc04982a7048609bc35584db0cc20eec3d78606812700fc424407f812e010e15282048057001c01f80030c7200cc91c8ac50a1a122401584a300860f14424404387761ba4021884109f62152021c6e3010a38141c78a8b0946143400180e50e5236140fe86c31f8a02fc08282cb234a109c395402ba472122401f80030c722b1401980d31cae00ac021852500fe08f2021c0d3008600ae72b83cb012e00ac1578d8480ff000c31985a50d8609aa021c02b1b0a28fc3a4402b8b4a169c03f4007807e17d4562887907f2057a001c007038a02ac37480d9000e1b8c0e28029005609d416e800300860f040c181a109562072021c6e901b2001c13a8003005608d40e340078052001c2f980cc800f07141dc8e71005200e4015810101b2024c09b8007096e04c402180278a72009c88a84db08c902c62b782ab0981024e015922a8083012c3a08176805700ac0c280408107124c1d0812a80eb0a3c12382cf050901060e2807501b20b540204075808217cc03a81f9005101d637480410be60714198802b01b202c41b88381012600a401e884b010601d41c480b31b463012059c20703c101d60e286e900ea0e22049c12b008217cc28e80930e260e0a058c04118aa1ba4015804100ea08bc06c8b0707860962020c1c5008202ae0b482f680830614015c0410056071a029c09d0f9a08f2015c0410056014c0e290430351014e0298041005603841da4053838e0106015804101c206fc020802b005202cc0034041805600a401c80f505da02cc0e280d904f500ae0e280ab00a6071406c802b008202c20fcc0971095024e049884a8057128c015802880a7071402941e18412082c38e41d78a7632020e2c02903230a94317416981b2219c13a4137847e090c00340d98ac616642c9816901b208f404e837b1e89036636385970b3204dc43c819103ae04ac0e2847f051e036414241c5838a036415941d78b321b1c01481690ac6164c0c880ab0272072e7a2823c83231b1c2cc8137005205a4821813f038d05a636385970b3204dc2c9810102d204ac9158879039606442498099078e20ca0e5c6850542124a0b4c50309f225fa09bc6c70b26166419c81690b2616642b1813705b2061609f802882d305a436381a882d31b1c2c985990ac648cc09bc23d013a3ddc7a287cd026e0cea04ec12b228a02720acc42d06ce10aa02cc05913260ea446b805913260e6447c8159132e05a48c4919682d3235c02c8993073223e40ac89971e8622e40c2895d034a0754295854509da05a44c7418591ae01641cc88f902b21f5c4cb4059830a262402c8f82830b078402c89810396359c7bb85631b12061471341cb83c2)) (q (ReplayFast.packedGroup 6 0x6b4028807d0c7a03c4211825b0ece2d242b0856f0056024c33d402b805601340028073130e06b4080809d0686086c3b3402b809a25a400285af00e6261c0d6809f0056027423787670922144c048827e805701cc02689871e720d2c2df802a813f0014039804d130e06b41a9810d01ba027607886ea81270f0411a407389de024c02c800500e61b8c1ca4093809e1ae404989690dd6013c272897f00e600141e0860b01e239544c687ed012b0eec4a040938d72001403983c1009e13341dd81f500fa18f487f80f105d237744e34073800a0f0402788f70206075400288b71e8201cc3978059077638443de894080e7050c371899480e30e44478405187760012027c6e90dce16b400283bb019500ae0788298800b001409581df00e60f24039804f045236240158051009e1b9c836842d02de099c03982290b4a15841cb400580e600ac028804f0dce41b421680050b4a01c40808ed3102a08a404a83c90ac2029c0b790eb02e901c6015804f00a21b9c216807300e241b427f84fd130613cc4c591a91ad605bc8468267065d01c637388fb012604ac03888f120ba040427988f3235235ac274816e80e302dc54380708127077c82e809280e7013c373800500a200ac03988f5114223ec0518e4080e700ac028804f0dce41b400280731fb61cdc4008e41120a2642039c6e701510016028804f005601cc09580050dce027404f80a98fae22ea04fc6e720da1ba46f4805902c60ec204ec6e70b5a205c45088fb0dd2066472080590ff21fec06583d90d3e1fa438c8de902de47942758c6702c601240c0825311e6385c080875d0696137c049899b01de087a049c4f711e101e66f481572011001602785ad0dce489c00240739caa013c3738073009e16b4065804f0b1e014403985ad0c7a362403c8093026a04f41fc82fa8127013c03980510b1e00ac2d6863d085a41b46c480790a1a169404986611e7211bc0b790eb09220d0413383a48127013c028842d005641b46b38623049d01e6080822b244e033a039c6e9009d0146027805100a71ba402c405180a2040417e809d00f20144080805300e607440158e4109fe028c4be4073813a01e4028810100a61634027802b00e6109c17580931c821fe43f491130ce60a52049c58d132225b40b680a901e501ce35c85ad0c7a027c3cc859103ce024c42f84f3131635ac24d915f041a083c0888ea100e607cc036817f089210d2054c16d0a92066438c879b036e3b6c0348a94814706647a8409f928a24fc72086510d3e0e8a04ec07900a60144027802b0406395435c85ad0c7a040406781d101270f640d940798dce013a029c0510202013c01586e700f204ac0298799044a22ec40484f3116635ac08780f9041a0a740b787670a261d2a029c04f0dce014408085ad0056246c8d380f900a60a7406d40538d72014a03cc05103bd014e1e386c080a3013c373804f00a2439c2c982270c92494474685ad005618f403c898b127a39041e387fb116639bc6e7805302dd01e631e8f5d1c821fe43fd8d711cde139449d897d078e22c46e7812502de10ec6f54051809e494474680510255014e02785ad0c7a0f1449e405189d613dc4bd404f809e01340158051053239043fd8e6f00a6244c6e7829d0c1603e40d08f2f04460c8419c4053809e01441e2858480a3013c02680f100a60404049809d00a213fc1c880790dbe1b6c04f81f70f62403203cc101068603c48af89870ca603fc03c8271049e0854199409f809e03c402981010126027402886e300b2027c2d786df061a07dc1ad846f021e1064713409f809a25a435081db05520f5c3b9876f0eb61f9c2198fd9022611541c8409d81e216bc2d5886108420bd41748e5d017636c41e281ed20b6389c04887a68127014c0808343009e0d4c15d4053809e03c4026802b00a6088c0d08f05012a0f241e3821912d2473425681ab00f9014e027805301e2024c72a823c8127013c02688b7131a05b42c3802b0332014c4c3865301e2024c04f809d0922122c034843b01690276256804d116e26340b680f10c0a11c404e927905ea014414988770499027e015804f009a22dc4c6819901e2025c249843b174102765df8bc30ce649fc5e0409380a603c42d78009001602348d1823c80ff49fc1c3405381e216bc08680dd0a6a0234713404f805601fc2d48093082a013c04e85070a0213bc76491cb020204ac27d88b112f625f4420805308de14340ec854321ca02a204ec02b0126027c027897f09ca261c27f8101013a244c0cd81d5150e22dc78087310ed61c6429581bd00d2389a04ec04f0139027e0158093009e25fc272898709fe04041e488b71e021cc479c87190256153c7de83c51281013e015807f01261054253809f009e472c37180591e021cbc60c8941078e472c48288b6813f39640b186e300b2163439640938bba00ac049809f02de0d0413380a3211a067c09e81b8814723dc280834f08cd027e0da80930bba027c47b880b0751027e19e80c7054a00a2049c09311ed0266371805880ff00ac03f88f711f615f447b8e410ffe1eec73a88a10a0e0404280812b102e129c3c18d47009d01fe015807f0fae129c20a81d5132a217c71d85070a023b24027810102561e0c45d407f8fae265427d8982805701fc4ad81bb12b613bc4ab802b00062094049c5070201) (ReplayFast.packedGroup 6 0x16c04082f30126040c6c3822e80830104251804b047e01a43a0805700b63612034c4a3047e0aac02580490082165408b875f00d20e1208bce9b093636543a0404181d20124251804b0bea0aac11f8093009e1d040208069070a2e9c91886ea80d303a411f80f9019a0b6c23d917502c90126251804b0bea0aac11f85790d661c8c0bb808f0092048c0748891029a05fc3cc811701e6150c1b1813f032a01a406791751ad200841b58179080e188c0b1815b02ae05742a490c12301048e2fa823f0e4605dc02482530946012c155817f0f3204fc2a18127024505fe356840882fb141c279898682ef17d4025809304a605d68788e5882d737b438440d7884e05ac06b8343084e05ac3308505042e3744150810e81af0d0c06b866d0529035e67e8d3501a20bcc3398d38800b001406b4173800a06220b8c005057900c6002803082db001448e416b800a17f20b4c00511a1058e00288d282bb001444d415b800a23620abc005117d02762f8809c80bb0174384414b8686020a03cc543102209542e083c9029601e40494155856a008202fc05f00b1052e1518362825f1ba404a8115013e00140aa412d8212052a094c2c50381049e2a081c306c5048e04d8362822b158c2ba827481fb068c08a402f825200bc07e80d105be04bc0938123025a19a4336832b19c104b657f867315f903f61a1802f01fa049c0918aeb0cd22ba4738832b15bd03f61a180fc825300bc09486710cd219b45c6812f173104a60178b9b0cf219cc5c7812f1739048e0178129024609c46e880d1053604bc16f812d0ce633041928ce2825b330c1928ce4824704a401786690cda048c096812f81a20be2096ce7106563332091c1231ba21622091c58901a20a6c16f8cbf064a3382017c12d02ae00bc0948123025e19a43368b6902b637445a8415b96a2034414d82e1166a0c945a1412f824604a45aa8dd101a20a6c59c8b6b0ce60c945b782e1168d00be002812d02ae13fc0ad8b0b025e2e3c6e880d1054209e45bf8b9b0ce6178c5ce802f05c2214a0adc6690cda2e643368671025a055c0ad8dd101f9056e5c680d105360b844298327170504b60968127170219b4584415782ae19b40ad81231549056e3368aac82af2a9c0918aae81a70f14069415180920d8a0a7c3cd062d05362f980ab05cd052e1a180c682931504048414780e604020a2c00511a9050e3cc86ea828308dc25e82ca827f01343fb8362827b0014467413b800a231a09cc16f026f0d0406341358fee0282099c0050ab104c61778179024904ae2d48826822f045c3cc409f800603a404f4125800a232a08ec0e1073504660708020822b01342a1411384fa0242088c0490121043e13e83628137047404d410d823a0452085c11d0699042608e8234820f0474115410182a20402082c1490201040e0a68100811b0234080407380e60402027c04f020103fe148810081d303a408040e781ce040207dc13d020103e60a2810081eb0504080408b81160402079c227020103c61a5810081db042408040eb82160402072c10d02010386082810081bf037c08040dd827e0402040c0810201036e11181008113022408040d9820e0402067c1390201033609d810080cb000c03240cb8a7a31a2054c0a904c90326034817c805b079c01640c58abe04c2060c56501d502de121814e816b090c44240b18ac202c2055c00301d902a60018624814f000c21e40678006019a051c00310b9027e04a8738813b000c32040998006172204bc0030b9502560019152812711f422e4091891604aa047c44502550236046812a810b12240954073812e04aa038c09102550146223812a809f0214095404d88e604aa024c471025501168328f0c80570c8c18f400b858e0c6a002c0730056013c00588f311ee014447480450092016400288ed013a03242a6808f03a6156c61686eb0d6607ec2c14005808a002c015805111d2013c47b843f114200140d2804900b2143403988f30ece04ac2a584fb018201c2024c00b00560144474804f11ee001402488ed087e0f044504049808a002c0158051102e01cc47980050782000c35683290a1a415470285bb009211ac3a9845a808b002c01588f5009a000c022404d801600ac02888e911ea05cc02788f70f820162022c045001600ac02888e902e6013c47b85811a8e1ed4708846b1c9a23b2022c00b0056013c2ee400b813a013c0058045132a106c45b81971efe1cdc40080051da214ac1d38094808b002c02880451cea3d0c3da89451c223702022c00b012622ec54c80590006141c27d8101104a22c2005c005008a1b8c02c83bb0b1a013c45b8855005608bc4a0825b02d62c641198171080e173c18485b7062a03e407d832d0dc2002c0148101033e051c83b4045813200140ea8045009a3b24047840f077624da026c04501260014456840f03fe0eec40480051152132c2838501009a0402022c0050126075420f90ff07760b5c02288a90d6222d44958657103e09b2022c09303aa2cbc04780f909f6011449d409383aa013c0398005130e024c02c809d1166023c1dd893c813b0f04002409380e6013c4c385810dc6262c20d80931efe14b48c48f028127046439b87b31002188c118407d8c461984127404d83ba04aa015c051005601342cf402b80561b8c1ca800480570014039804d130e))) (q (q (ReplayFast.packedGroup 6 0x24a040c075059617cc05380c10dc101d630a814d013a01d203cc4eb02d101ce0e7822e809f1b7c000400380060254061404785ee0fd406140258066083c080400d804a00340004025804a10bc0128799069e09f40678362804b017c0068025069e09f4072804701fe0d8a023c041045e051c0b74025801a0204012807304ba001c8428140804b017c040816f004a001c262811124fd009602f800d05963c44023400d810203c406b80cd069e00340b98660801b035c07c8799019a0d3c04680ff009e017c04080f1001a131429981110c6a18ec17080250dc201e42ed80850d020eac1e540858bb602941b4836f084a23fc010407990aa13bc423402581ae03e43cc809e801b035c07c8799011a03fc027805f010203c4028808f010a027c07382e30c6a0b8400685a9048201e2006c5a90136003487f812b0776009400c903b0159026e30385a907960034012809b0e4a02942a1875f0426109206bc0d70242037413480d700be020407380f101bd039e003835881bf05bc1b181511586013413940dd84ba020400380f102de027c2d483630a8214e46f380ae813f1bac04f80950229035e040805f021e0974003807f82a201fa040c08101ba18ba040c00100be020404b927f014e183c1a782cb01b226ea040c05f098a0b6417b85890fb21fc4040405f81d2017c07a802880bf03a400180d7097a017a06bc0e9067a0ebc07480d701bb01cc01440d781d2039c317839f02de035c04c84bf097a020c0a480dd1052013c07f839b1b12010206bc0e90c5e046a06ac5610ade130a061c0c3098901d603a847f05a1032e3fb8ded006503261588124818f11dc07584da8187001c16c40bd92fe04844c340b382760de417240ad82760b9487d83788137181c180408180e600ca02ec75700b9004e05c801303c61c2203ec3c7027501e658890ea80d3075c2a182070af5015e1e48dd0808703240c9401780aa0432003c5f5009602042d28057002e001c3e382ab06ca16c4021810700f2402400c81e300fa023c8388da502be0544087829f00d101f6282804280f3012c00b8057008617d4049808106ca041c2d885a50dce1f1c02582ab047e0a7c1518363021e04fc05980cb0003000433c867104bd010e2fa801702be02041b285b10dce005c3e385f50096169402b82ab047e010c087870b012603a45d382e700fa11d403c407d877e401c0d3816c808702041b285b10dce03cc00b87c701e217d42d28057000e0aac11f80ad0b76037c02480430c7e02e42bd813301360544391842b00f902b6040836501e6005c3e380f1055602f40568042817b169405e4081802e001c02b87c700960aac11f8081053e030c0968101008608bc07280e10b6a1d44375825b0dc2180493f80688187005c3e3829f015b0bfc08d409b809617d43858e590125020600b85f502bd01a62c489c705ed015e00b8238800f04bc0034017802e015c0a284fb0279016e17a812480af005c43c858f07f101061178136802f015c2fa804b04a605d404983c700821ba437383bb01ae049402d805902ba055c0ad8069002e09f4793406982ba055c311801702b5016e079836480af17d4025825300d20f1c02d822f00ae03a4129804b0bea0aac11f90f1071a020405682f305b6223c8ba8757013502b611f82ab00960f1c02b805b0bea094c878838d010208bc44980e90066013c0598021093e030c5b2811a810308bc2da820901c20b0202dc04101020b6c02d838d02620eec212405b81020b6c02b80e9009608fc02d875703ca03848ba405b84a6015c11f804b00b6026e251804b0bea0aac11f90f111263964010854301260132040c253027101b617b89f90b11016e008811c80af094c02d8139078e0422024c2f70176010a020c25300923744020404980ae08fc02581610556128c02480810042094c020806d047e012c01084a305561fda036c06d01f902060f580e305621d7c17b406982ea024a02bc06900ae0104024825309460aac0b780770b221e64762810703ce3a6c2bd84b5008637b40864077821204da036c16f069201dc0c540698082016e1298dd080af01041298dd104a60104085804b013601541a78011047e015c0168661005d015e0b3822d02de0d24063404180ae03a402d80410065016e074804904a6128c02585f5047e0bcc16d8041111e07cc0bd805b020a0d9c03485910b2a024c026806d045e10840a9406d85560f52034c88f02f60d9c1b6823f0096016c25185f505561e8423c83d5111e0414034815301e611ea034c2e90dce08ba02bc4a300960aac11f805700d237b43a040698092010403480fb02c2012c07484a305561d7c17b8ded086901a6074810105e60b6c44780ac80af0124251804b055608fc02b856703d21d0429f806880af010402484a300960aac11f875f00ae020403681f306a20dac08c815880db03a416d82b1086a04040368153041e19fa040c0ed01d611ec16d838480af128c1558ded00ad01a6030854280af0aac0248041009608fc02b838d06a1015e07482db056210d4080836b00da0bd433f85b48083094c0b78041019a033c09b404189460aac024804101d201a43af804b0bea08fc02b805b153e0ac42c480210dbe01b202dc35122ea035202bc4a3009617d4027805700b63614049406981d2012c2fa823f03ce1d04447804f00ae) (ReplayFast.packedGroup 6 0x974047805102a216442d28003096615ec002820f005d002e0038003041200ba002c017000615e40058221021a006481d800480170034005400f854a001c0004009800e004c01280e70001001e0018015000e0a946e84007803e000c007801102de01dc0128013018618d400a9065000e180413e865e800f00940488021000e0022008c01306620094061812f001e1bac0d7801520ca000c0be8505069e09f404380710122004400e40158006141400d80130029006e00980250006001c073814a802b043c03f400f885e003c0098ba70dce2252007c00f0b22004c24d84c3004a008c01f8d8900d6001c8d2814e8023009431d801b0172195c288875e801f16440098ba7004601ac24d84c3007e009400784d71b12001c83280110dbe063c10a80f7002900462c880130936130c012803f1b1201ac001800d003a032400890510ae21e1c00b401d82aa1c22007c0250c6a18ec83280ef112a003c36f801c8047043c00fc5050005004e01280030026008c01383430056020c00384bd0282007c14080731e2245ec30182770f5241dc02d83bd002d00ae0018505004e164401180250056001c17f80b1051a044477e80448057008c009802501c646ac001802d15c2135c048823b005500b60098023006e009c3cc85910b4a0d3c43b86610cbe1b6c30186010222005425a8069002d00ae2d3805d222a36a2013c12f20fa009407191ab00061414283817d04fa0d3c0878855222a009a014c0030a0a04840be40238026000200ac1cf0501004e00980570005004e0018013002a14141a74015804a0be400a82e2802f16440118002802b10bc0144013804a038c0018013002e1c7c030850506c5004e0148591004a038c8d580030026174423a802b1b12144c3a88106802700a40018dd10026144c069802a8027009417c80291dfa16940718003002600ac00a87090f32082425d802d05c500ae2c880252356000c3dc8022802700a4001802505f23bf42d28013097600ac016c6db0c2d00ae01282f905c500a600185050006374425384f30a0e05f442a80bd04fa00a4084834f004a46ac09781430dbe043c41b88a48053092c1b140258006034401240278ea205aa012c11b004a39c40128003068e12f40418039097e025c01383af05a60b0c1668375012209f433286db0051009e0128003068e12f40418039096e12fc04c8067018a009c30880299a8620e2012c11b0006000405382cb0fe20c42011c1071b1100863c38136800b0f34002401f879a01ba00ec0630249004600e8124801f1254092400d85ae0492005c723024900262888513039a0f1c03e83c106fa00d2002c3c5077e02ca001c00d00f2001414180050006003407c81c8800b126c0638003001a001401f8009001603c40b780a10c120734094807c801706440014009800e0a843ec4005800a00242f8800f0006126c063800b014603c40b790770085002e02f81050b4e000c79285410a72002c01480f0801705bc56c80428013017c002810501b2003435780090126012c171805f0936031c00880028013017c08280030b82170c2fa82450fc203c40b78dad0085001600180fb001217d4014916f0936031c00280028013017c00586af000603ec8b7849b018e003404980090096004619d80048017000c07d916f0936031c2f880a3000e0016078816f20ee02ba001c05f0006002c00285911b12011c2f880010cc2028c07b8895000e033c140400f8052001a005c003013e017c00685910986126c03c4005813e000e02f801f001e0cc400280030206040407680e1007e00843ab81e31d0a01b415684b900ca001a001c05f0006007c007800500b2003406d800b0842009410580110c5200f2008c03f0b521b74011400b80be007c00780050b520034005802d010a030c31d80070972024c1658317005614340198011017e02841e2825a805b16a43598f7903ce0ba401180750fd602040244023818618ec3af850d0125002e02f801f001e0014004803f0096114c01582d9059602ac005400f81e61e62002c05f098a003401882cb00ea013c00780090046001400580cf011604e2002c2cb00ea00cc045803b073e05bc30481291a0231ec5a88b8d1a1217ac002400f80be00c4165804f003e00b4128802b03ca215c007402d809e017c00684c500620b2c03a8533003e0cc405a801d005a033c005400f80be14cc19884c500620b2c00680750c76013c37080d5003e16a4065804105ea00740f783770eae003a020c05f0a660cc401882cb001a013c6b986e101aa007c2d48251005600cc2948d53207604d44d183c504c500c60278030807b07c4092403180be01ec262814d003e0cc4018803d0082015203dc56701520a3202ad17500f5010602a80cf01c23f8c0104031803e017c06a8533098a16a400180330202039410680f30766229c93f401f80be013c046801f006600c4005c0c30d663de4020800b01120a3417381f281130b2c039c2811e221ea41d68f1e8083030c31d8f79000e0b2c1408f110f5202dc4958f1e80630c5c0038282803f017c046804f001a01041658007051a14cc0f9812502ae103c1d7801f052a00c4143404180be013c04680c30c761b9c039810304a2015405d8f7920e619640318089011601040b7408d809e017c00680858052020604084c505b2011c7a585f50b2a)) (q (ReplayFast.packedGroup 2 0x1e0048006801713ec0a2400989ee000a003c001023e09f431f8090800300040b840058002415a001c13d0003000c00380051ba20002002c3c9001e001c0098003001200a42d28591003e04841b18539009a00141228891017e04340174005801e001c01480170f32002400f812100160d8c02685390a82) (ReplayFast.packedGroup 0 0xc00580530d72000402c8187000500060018007000a17c427b81130001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28625 : (runProg 6 (evenMask 217) (s28625,get4 s28625 0) p28625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [15, 18] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h40 h56 h64 h78 h87 h92 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s28625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),(R Z6237 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z7302 u16 16) u116 116),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,(R u113 Z2613 113)⟩,⟨⟨Z172,(R (R Z4859 u32 32) u96 96),Z172,Z172⟩,⟨Z995,(R (R Z6582 u30 30) u116 116),Z995,Z995⟩,⟨(R u40 Z1850 40),(R Z7435 u30 30),(R u40 Z1850 40),(R u40 Z1850 40)⟩,(R (R Z2942 u122 122) u123 123)⟩,⟨⟨Z318,(R (R Z5342 u32 32) u96 96),Z318,Z318⟩,⟨Z1141,(R Z6879 u122 122),Z1141,Z1141⟩,⟨(R u56 (R u40 Z2066 40) 56),(R Z7668 u116 116),(R u56 (R u40 Z2066 40) 56),(R u56 (R u40 Z2066 40) 56)⟩,Z3352⟩,⟨⟨Z495,(R (R Z5766 u32 32) u96 96),Z495,Z495⟩,⟨Z1307,(R Z7086 u30 30),Z1307,Z1307⟩,(R u45 Z2333 45),Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4332 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,Z6300,Z776,Z776⟩,⟨Z1614,(R Z7328 u16 16),Z1614,Z1614⟩,Z2734⟩,⟨⟨Z191,(R (R Z4927 u32 32) u96 96),Z191,Z191⟩,⟨Z1027,Z6719,Z1027,Z1027⟩,⟨(R u109 Z1930 109),Z7497,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z356,(R (R Z5454 u32 32) u96 96),Z356,Z356⟩,⟨(R u23 Z1158 23),(R Z6925 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z7769 u30 30),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,Z3451⟩,⟨⟨(R u107 Z545 107),Z5818,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1371,(R Z7174 u16 16),Z1371,Z1371⟩,(R u45 (R u43 Z2394 43) 45),Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4558 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6366 u30 30),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R (R Z7362 u16 16) u30 30),Z1755,Z1755⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5078 u32 32) u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,(R (R Z6777 u16 16) u122 122),Z1095,Z1095⟩,⟨(R Z1990 u104 104),(R Z7558 u116 116),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z391,(R (R Z5612 u32 32) u96 96),Z391,Z391⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6963,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,(R u107 Z2239 107),Z3496⟩,⟨⟨(R u92 Z594 92),(R Z6066 u30 30),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z7211,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u113 Z2506 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4588 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z932,(R Z6458 u30 30),Z932,Z932⟩,⟨Z1784,(R Z7402 u30 30),Z1784,Z1784⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z277,(R Z5160 u78 78),Z277,Z277⟩,⟨Z1125,(R Z6809 u30 30),Z1125,Z1125⟩,⟨Z2048,(R Z7623 u116 116),Z2048,Z2048⟩,(R Z3263 u123 123)⟩,⟨⟨Z455,(R (R Z5708 u32 32) u96 96),Z455,Z455⟩,⟨Z1276,(R (R Z7004 u30 30) u116 116),Z1276,Z1276⟩,(R u109 Z2314 109),Z3557⟩,⟨⟨(R u45 Z638 45),(R Z6170 u16 16),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1498,(R Z7261 u30 30),Z1498,Z1498⟩,(R u49 Z2525 49),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4082 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z752,(R Z6250 u16 16),Z752,Z752⟩,⟨(R u23 Z1583 23),(R Z7308 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u56 Z2647 56)⟩,⟨⟨Z178,(R (R Z4863 u32 32) u96 96),Z178,Z178⟩,⟨Z1002,(R (R Z6594 u30 30) u122 122),Z1002,Z1002⟩,⟨Z1867,(R Z7454 u30 30),Z1867,Z1867⟩,Z2964⟩,⟨⟨Z331,(R (R Z5363 u32 32) u96 96),Z331,Z331⟩,⟨Z1145,(R Z6896 u116 116),Z1145,Z1145⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7680 u116 116) u122 122),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3375⟩,⟨⟨(R Z506 u78 78),(R (R Z5772 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1327,Z7104,Z1327,Z1327⟩,(R u45 Z2337 45),Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4432 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z821,Z6308,Z821,Z821⟩,⟨(R Z1621 u96 96),(R (R Z7334 u16 16) u30 30),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u56 Z2749 56)⟩,⟨⟨(R u1 Z195 1),(R (R Z4981 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,(R Z6732 u16 16),Z1042,Z1042⟩,⟨Z1950,Z7508,Z1950,Z1950⟩,(R u109 Z3137 109)⟩,⟨⟨(R u40 Z363 40),(R (R Z5467 u32 32) u96 96),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u23 Z1162 23),Z6933,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2210 43),(R (R Z7777 u30 30) u116 116),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3456⟩,⟨⟨(R u107 Z554 107),Z5978,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1385 u28 28),(R (R Z7179 u16 16) u30 30),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 (R u107 Z2420 107) 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4564 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,(R Z6394 u122 122),Z894,Z894⟩,⟨Z1770,(R (R Z7367 u16 16) u30 30),Z1770,Z1770⟩,(R Z2786 u120 120)⟩,⟨⟨Z255,(R (R (R Z5128 u32 32) u78 78) u96 96),Z255,Z255⟩,⟨Z1101,(R Z6784 u30 30),Z1101,Z1101⟩,⟨Z1994,(R Z7569 u30 30),Z1994,Z1994⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z401 u104 104),Z5619,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u56 Z1220 56),(R Z6969 u122 122),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u43 Z2246 43),Z3512⟩,⟨⟨Z602,(R Z6082 u116 116),Z602,Z602⟩,⟨(R u124 (R u92 Z1459 92) 124),Z7223,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u113 Z2510 113),Z3794⟩⟩,⟨⟨⟨Z141,(R (R (R Z4758 u32 32) u78 78) u96 96),Z141,Z141⟩,⟨(R u23 Z953 23),(R Z6474 u116 116),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u43 Z1802 43),Z7411,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u56 (R u40 Z2843 40) 56)⟩,⟨⟨Z289,(R (R Z5237 u32 32) u96 96),Z289,Z289⟩,⟨Z1129,Z6825,Z1129,Z1129⟩,⟨(R u40 Z2054 40),Z7635,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z470,(R (R Z5712 u32 32) u96 96),Z470,Z470⟩,⟨Z1284,(R Z7027 u116 116),Z1284,Z1284⟩,(R u109 Z2319 109),Z3574⟩,⟨⟨(R u109 Z663 109),Z6178,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1507,Z7268,Z1507,Z1507⟩,(R u49 Z2529 49),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z761,(R (R Z6274 u16 16) u116 116),Z761,Z761⟩,⟨(R u23 Z1587 23),(R Z7316 u16 16),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u113 Z2712 113)⟩,⟨⟨Z183,Z4870,Z183,Z183⟩,⟨(R Z1014 u28 28),Z6638,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R (R Z1888 u104 104) u108 108) u116 116),(R (R Z7459 u30 30) u122 122),(R (R (R Z1888 u104 104) u108 108) u116 116),(R (R (R Z1888 u104 104) u108 108) u116 116)⟩,Z2971⟩,⟨⟨Z344,(R (R Z5376 u32 32) u96 96),Z344,Z344⟩,⟨(R u23 Z1150 23),(R Z6908 u30 30),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7700 u30 30) u116 116),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3417⟩,⟨⟨(R Z510 u78 78),(R (R Z5778 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1338,(R Z7137 u30 30),Z1338,Z1338⟩,(R u109 Z2357 109),Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4476 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z6330 u116 116),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7339 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2768⟩,⟨⟨(R u65 Z221 65),(R (R Z5013 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R Z6755 u30 30),Z1076,Z1076⟩,⟨Z1968,Z7518,Z1968,Z1968⟩,(R u109 Z3145 109)⟩,⟨⟨(R u40 Z372 40),Z5473,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u23 Z1168 23),Z6946,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2222 43),(R (R (R Z7789 u30 30) u116 116) u122 122),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3463⟩,⟨⟨Z559,Z6014,Z559,Z559⟩,⟨(R u92 Z1391 92),Z7189,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u128 Z2477 128),Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4568 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,(R Z6416 u30 30),Z908,Z908⟩,⟨Z1775,(R (R Z7375 u16 16) u122 122),Z1775,Z1775⟩,(R u56 (R u23 Z2796 23) 56)⟩,⟨⟨Z263,(R (R (R Z5150 u32 32) u78 78) u96 96),Z263,Z263⟩,⟨Z1108,Z6794,Z1108,Z1108⟩,⟨Z2034,(R Z7576 u122 122),Z2034,Z2034⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z405 u104 104),(R (R Z5653 u32 32) u96 96),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z6977 u116 116),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,(R u45 Z2300 45),Z3522⟩,⟨⟨(R Z613 u108 108),Z6114,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1487 u30 30),Z7235,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2514 113),Z3823⟩⟩,⟨⟨⟨Z152,(R Z4766 u78 78),Z152,Z152⟩,⟨(R Z984 u87 87),(R Z6498 u30 30),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1818 107),Z7419,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u56 (R u40 Z2850 40) 56)⟩,⟨⟨Z296,(R (R Z5269 u32 32) u96 96),Z296,Z296⟩,⟨Z1133,(R Z6849 u30 30),Z1133,Z1133⟩,⟨(R u40 Z2058 40),(R Z7653 u30 30),(R u40 Z2058 40),(R u40 Z2058 40)⟩,Z3321⟩,⟨⟨Z477,(R (R Z5754 u32 32) u96 96),Z477,Z477⟩,⟨Z1292,(R Z7032 u122 122),Z1292,Z1292⟩,(R u109 Z2323 109),Z3591⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6190,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1516,(R Z7288 u122 122),Z1516,Z1516⟩,(R u113 Z2554 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4216 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z772,(R (R Z6286 u16 16) u122 122),Z772,Z772⟩,⟨Z1591,(R (R Z7323 u16 16) u30 30),Z1591,Z1591⟩,(R u113 Z2719 113)⟩,⟨⟨Z187,Z4884,Z187,Z187⟩,⟨(R u92 Z1020 92),Z6690,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u45 Z1904 45),(R Z7480 u116 116),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z351 u87 87),Z5384,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1154 23),(R Z6919 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2177,Z7708,Z2177,Z2177⟩,Z3434⟩,⟨⟨(R u43 Z522 43),Z5789,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1347 92),(R Z7163 u116 116),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u109 Z2363 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4516 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z6342 u122 122),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7345 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2778⟩,⟨⟨(R u65 Z231 65),(R (R Z5019 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1090 u87 87),(R Z6767 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,(R Z7536 u30 30),Z1986,Z1986⟩,Z3158⟩,⟨⟨Z384,(R (R Z5608 u32 32) u96 96),Z384,Z384⟩,⟨Z1201,Z6956,Z1201,Z1201⟩,⟨(R u107 Z2232 107),Z7812,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3488⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z6046,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1442 92),Z7198,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u49 Z2499 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4572 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z6438,Z926,Z926⟩,⟨Z1779,(R Z7392 u16 16),Z1779,Z1779⟩,Z2830⟩,⟨⟨Z270,(R (R (R Z5156 u32 32) u78 78) u96 96),Z270,Z270⟩,⟨(R Z1121 u30 30),(R Z6801 u116 116),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2043 u104 104),(R Z7601 u30 30),(R Z2043 u104 104),(R Z2043 u104 104)⟩,Z3237⟩,⟨⟨(R u65 Z437 65),(R (R Z5666 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1255,(R Z6987 u116 116),Z1255,Z1255⟩,(R u45 Z2310 45),Z3539⟩,⟨⟨(R u45 Z627 45),Z6138,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1491 u30 30),Z7244,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2519 113),Z3842⟩⟩,⟨⟨⟨Z161,(R (R Z4803 u32 32) u96 96),Z161,Z161⟩,⟨Z989,Z6518,Z989,Z989⟩,⟨(R u107 Z1830 107),Z7427,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u56 (R u40 Z2859 40) 56)⟩,⟨⟨Z300,(R (R Z5275 u32 32) u96 96),Z300,Z300⟩,⟨Z1137,(R Z6858 u116 116),Z1137,Z1137⟩,⟨(R u40 Z2062 40),(R (R Z7658 u30 30) u122 122),(R u40 Z2062 40),(R u40 Z2062 40)⟩,Z3327⟩,⟨⟨Z484,(R (R Z5760 u32 32) u96 96),Z484,Z484⟩,⟨Z1301,(R Z7056 u16 16),Z1301,Z1301⟩,(R u109 Z2327 109),Z3613⟩,⟨⟨Z724,Z6222,Z724,Z724⟩,⟨Z1552,(R Z7296 u16 16),Z1552,Z1552⟩,Z2575,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4010 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z749 u16 16),(R Z6238 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z7303 u16 16),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,(R u113 Z2614 113)⟩,⟨⟨Z173,(R (R Z4860 u32 32) u96 96),Z173,Z173⟩,⟨Z996,(R Z6586 u30 30),Z996,Z996⟩,⟨Z1853,Z7436,Z1853,Z1853⟩,Z2952⟩,⟨⟨(R u23 Z320 23),Z5344,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1142,(R Z6885 u16 16),Z1142,Z1142⟩,⟨(R u40 Z2067 40),Z7669,(R u40 Z2067 40),(R u40 Z2067 40)⟩,Z3357⟩,⟨⟨Z500,(R (R Z5767 u32 32) u96 96),Z500,Z500⟩,⟨Z1315,(R Z7090 u116 116),Z1315,Z1315⟩,(R u45 Z2334 45),Z3637⟩⟩,⟨⟨⟨Z35,(R (R Z4429 u32 32) u96 96),Z35,Z35⟩,⟨Z808,Z6302,Z808,Z808⟩,⟨Z1617,(R Z7329 u16 16),Z1617,Z1617⟩,(R u56 Z2736 56)⟩,⟨⟨Z192,(R (R Z4942 u32 32) u96 96),Z192,Z192⟩,⟨(R u92 Z1029 92),(R Z6722 u30 30),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u109 Z1931 109),(R Z7503 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u40 Z357 40),(R (R Z5464 u32 32) u96 96),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u23 Z1159 23),(R (R Z6927 u16 16) u116 116),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2203 u108 108),(R (R Z7771 u30 30) u116 116),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3452⟩,⟨⟨(R u107 Z547 107),Z5842,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1381 u28 28),(R Z7175 u16 16),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 (R u43 Z2395 43) 45),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4559 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6370,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R (R Z7363 u16 16) u30 30),Z1756,Z1756⟩,(R Z2783 u120 120)⟩,⟨⟨Z244,(R Z5082 u78 78),Z244,Z244⟩,⟨Z1096,Z6779,Z1096,Z1096⟩,⟨(R Z1991 u104 104),Z7561,(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u128 Z3186 128)⟩,⟨⟨Z393,(R (R Z5615 u32 32) u96 96),Z393,Z393⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z6966 u116 116),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,(R (R (R u107 Z2241 107) u108 108) u123 123),Z3498⟩,⟨⟨Z596,(R Z6068 u30 30),Z596,Z596⟩,⟨(R u92 Z1453 92),Z7212,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u113 Z2507 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4733 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z933,(R Z6460 u30 30),Z933,Z933⟩,⟨(R u43 Z1789 43),Z7403,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z283,(R Z5173 u78 78),Z283,Z283⟩,⟨Z1126,Z6814,Z1126,Z1126⟩,⟨(R u40 Z2051 40),(R Z7624 u116 116),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z459,(R (R Z5709 u32 32) u96 96),Z459,Z459⟩,⟨Z1278,(R Z7005 u30 30),Z1278,Z1278⟩,(R u109 Z2315 109),Z3559⟩,⟨⟨(R u109 Z657 109),(R Z6172 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1500,(R Z7262 u30 30),Z1500,Z1500⟩,(R u49 Z2526 49),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4083 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z753,(R Z6252 u16 16),Z753,Z753⟩,⟨Z1584,(R (R Z7311 u16 16) u30 30),Z1584,Z1584⟩,(R Z2652 u60 60)⟩,⟨⟨Z179,(R (R Z4866 u32 32) u96 96),Z179,Z179⟩,⟨Z1005,(R (R Z6596 u30 30) u122 122),Z1005,Z1005⟩,⟨(R (R (R Z1884 u104 104) u108 108) u116 116),(R (R Z7456 u30 30) u116 116),(R (R (R Z1884 u104 104) u108 108) u116 116),(R (R (R Z1884 u104 104) u108 108) u116 116)⟩,Z2965⟩,⟨⟨Z333,(R (R Z5373 u32 32) u96 96),Z333,Z333⟩,⟨Z1146,Z6898,Z1146,Z1146⟩,⟨(R u45 (R u43 Z2113 43) 45),Z7682,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z3378⟩,⟨⟨(R Z507 u78 78),(R (R Z5773 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1334 92),(R Z7109 u30 30),(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R u45 Z2338 45),Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4473 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z6314 u30 30),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z7335 u16 16),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u1 Z200 1),(R (R Z4992 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1044 23),Z6736,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u40 Z1956 40),(R Z7513 u30 30),(R u40 Z1956 40),(R u40 Z1956 40)⟩,(R u109 Z3139 109)⟩,⟨⟨Z365,(R (R Z5468 u32 32) u96 96),Z365,Z365⟩,⟨(R u23 Z1164 23),Z6934,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2213 43),(R Z7778 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3458⟩,⟨⟨(R u107 Z556 107),Z5982,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1387 92),(R Z7180 u16 16),(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u109 (R u107 Z2421 107) 109),Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4565 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,Z6402,Z904,Z904⟩,⟨Z1771,(R (R (R Z7368 u16 16) u30 30) u122 122),Z1771,Z1771⟩,Z2787⟩,⟨⟨Z258,(R (R (R Z5138 u32 32) u78 78) u96 96),Z258,Z258⟩,⟨Z1102,Z6785,Z1102,Z1102⟩,⟨(R Z1995 u104 104),Z7571,(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z402 u104 104),Z5626,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1239,Z6971,Z1239,Z1239⟩,(R u43 Z2247 43),Z3514⟩,⟨⟨(R u92 Z603 92),(R Z6094 u122 122),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R u92 Z1460 92) u96 96),Z7227,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,(R u113 Z2511 113),Z3799⟩⟩,⟨⟨⟨Z146,(R Z4760 u78 78),Z146,Z146⟩,⟨(R u23 Z954 23),Z6478,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u43 Z1804 43),Z7412,(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u56 Z2844 56)⟩,⟨⟨Z292,(R (R Z5248 u32 32) u96 96),Z292,Z292⟩,⟨Z1130,Z6826,Z1130,Z1130⟩,⟨(R u56 (R u40 Z2055 40) 56),Z7639,(R u56 (R u40 Z2055 40) 56),(R u56 (R u40 Z2055 40) 56)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩,⟨⟨Z471,(R (R Z5715 u32 32) u96 96),Z471,Z471⟩,⟨Z1286,(R Z7028 u116 116),Z1286,Z1286⟩,(R u109 Z2320 109),Z3575⟩,⟨⟨(R u109 Z664 109),Z6182,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1513,(R Z7270 u122 122),Z1513,Z1513⟩,(R u49 Z2530 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4151 u32 32) u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z762,(R Z6278 u16 16),Z762,Z762⟩,⟨Z1588,(R Z7317 u16 16),Z1588,Z1588⟩,(R u113 Z2713 113)⟩,⟨⟨Z184,Z4871,Z184,Z184⟩,⟨Z1016,(R Z6674 u116 116),Z1016,Z1016⟩,⟨(R (R (R Z1889 u104 104) u108 108) u116 116),(R Z7463 u116 116),(R (R (R Z1889 u104 104) u108 108) u116 116),(R (R (R Z1889 u104 104) u108 108) u116 116)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z347 u87 87),(R (R Z5377 u32 32) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1151 23),(R Z6912 u116 116),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7702 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3418⟩,⟨⟨(R Z511 u78 78),(R (R Z5781 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1341,(R (R Z7140 u30 30) u116 116),Z1341,Z1341⟩,(R u109 Z2358 109),Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4513 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z828 u96 96),Z6334,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7340 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2769⟩,⟨⟨(R u65 Z225 65),(R (R Z5014 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1077,Z6760,Z1077,Z1077⟩,⟨Z1975,(R Z7531 u30 30),Z1975,Z1975⟩,(R u109 Z3147 109)⟩,⟨⟨Z380,Z5475,Z380,Z380⟩,⟨(R u23 Z1171 23),Z6947,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u43 Z2223 43),(R Z7791 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3464⟩,⟨⟨Z565,Z6034,Z565,Z565⟩,⟨(R u92 Z1394 92),Z7190,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R (R Z2483 u104 104) u108 108),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4569 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,Z6422,Z920,Z920⟩,⟨Z1776,(R (R Z7388 u16 16) u116 116),Z1776,Z1776⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨Z264,(R (R (R Z5151 u32 32) u78 78) u96 96),Z264,Z264⟩,⟨Z1111,Z6795,Z1111,Z1111⟩,⟨Z2035,Z7584,Z2035,Z2035⟩,(R Z3234 u64 64)⟩,⟨⟨Z406,(R (R Z5663 u32 32) u96 96),Z406,Z406⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),Z6978,(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,(R u45 Z2301 45),Z3528⟩,⟨⟨Z618,Z6118,Z618,Z618⟩,⟨(R Z1488 u30 30),(R Z7236 u122 122),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2515 113),Z3828⟩⟩,⟨⟨⟨Z158,(R (R Z4774 u32 32) u96 96),Z158,Z158⟩,⟨(R Z985 u87 87),(R Z6500 u30 30),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1819 107),(R Z7421 u122 122),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u56 (R u40 Z2852 40) 56)⟩,⟨⟨(R Z297 u78 78),(R (R Z5270 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1134,(R (R Z6851 u30 30) u116 116),Z1134,Z1134⟩,⟨(R u56 (R u40 Z2059 40) 56),(R (R Z7655 u30 30) u116 116),(R u56 (R u40 Z2059 40) 56),(R u56 (R u40 Z2059 40) 56)⟩,Z3324⟩,⟨⟨Z478,(R (R Z5755 u32 32) u96 96),Z478,Z478⟩,⟨Z1293,(R Z7053 u16 16),Z1293,Z1293⟩,(R u109 Z2324 109),Z3594⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6198 u30 30),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1517,(R Z7293 u16 16),Z1517,Z1517⟩,(R u113 Z2555 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4274 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z773,(R (R Z6288 u16 16) u122 122),Z773,Z773⟩,⟨(R u23 Z1592 23),(R Z7324 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2720 113)⟩,⟨⟨Z188,(R (R (R Z4911 u32 32) u78 78) u96 96),Z188,Z188⟩,⟨Z1021,(R Z6694 u122 122),Z1021,Z1021⟩,⟨(R u109 Z1918 109),(R Z7484 u122 122),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u43 Z3019 43)⟩,⟨⟨(R Z352 u87 87),Z5391,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1155 23),(R Z6920 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2178,(R Z7710 u122 122),Z2178,Z2178⟩,Z3436⟩,⟨⟨(R u43 Z531 43),Z5790,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1350,(R Z7164 u116 116),Z1350,Z1350⟩,(R Z2381 u78 78),Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4554 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z6344 u122 122),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R (R Z7348 u16 16) u116 116),Z1731,Z1731⟩,Z2779⟩,⟨⟨(R u65 Z232 65),(R (R Z5020 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u87 87),(R Z6768 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,(R (R Z7537 u30 30) u122 122),Z1987,Z1987⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z385,(R (R Z5609 u32 32) u96 96),Z385,Z385⟩,⟨(R u23 Z1202 23),Z6959,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2234 107),(R Z7813 u122 122),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3491⟩,⟨⟨(R Z589 u28 28),Z6050,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z7203,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u49 Z2500 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4582 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,(R Z6442 u122 122),Z927,Z927⟩,⟨Z1780,(R (R Z7393 u16 16) u122 122),Z1780,Z1780⟩,(R Z2834 u120 120)⟩,⟨⟨Z272,(R Z5157 u78 78),Z272,Z272⟩,⟨Z1122,Z6802,Z1122,Z1122⟩,⟨(R Z2044 u104 104),(R Z7602 u30 30),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5667 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1266,Z6988,Z1266,Z1266⟩,(R u45 Z2311 45),Z3540⟩,⟨⟨(R u45 Z628 45),Z6142,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1493,(R Z7257 u30 30),Z1493,Z1493⟩,(R u113 Z2521 113),Z3847⟩⟩,⟨⟨⟨Z164,(R (R Z4828 u32 32) u96 96),Z164,Z164⟩,⟨Z990,(R Z6526 u122 122),Z990,Z990⟩,⟨Z1833,(R Z7429 u116 116),Z1833,Z1833⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R u23 Z308 23),(R (R Z5276 u32 32) u96 96),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1138,(R Z6874 u116 116),Z1138,Z1138⟩,⟨(R u56 (R u40 Z2063 40) 56),Z7663,(R u56 (R u40 Z2063 40) 56),(R u56 (R u40 Z2063 40) 56)⟩,Z3328⟩,⟨⟨Z485,(R (R Z5761 u32 32) u96 96),Z485,Z485⟩,⟨Z1302,(R (R Z7059 u16 16) u30 30),Z1302,Z1302⟩,(R u109 Z2328 109),Z3620⟩,⟨⟨Z738,(R Z6226 u122 122),Z738,Z738⟩,⟨Z1554,(R (R Z7298 u16 16) u30 30),Z1554,Z1554⟩,(R u49 Z2579 49),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4012 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z750,(R Z6242 u16 16),Z750,Z750⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z7305 u16 16) u122 122),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,(R u113 Z2617 113)⟩,⟨⟨Z174,(R (R Z4861 u32 32) u96 96),Z174,Z174⟩,⟨Z999,(R Z6588 u30 30),Z999,Z999⟩,⟨(R u40 Z1856 40),(R Z7439 u116 116),(R u40 Z1856 40),(R u40 Z1856 40)⟩,Z2953⟩,⟨⟨Z328,Z5346,Z328,Z328⟩,⟨Z1143,Z6889,Z1143,Z1143⟩,⟨(R u56 (R u40 Z2068 40) 56),(R Z7678 u116 116),(R u56 (R u40 Z2068 40) 56),(R u56 (R u40 Z2068 40) 56)⟩,Z3359⟩,⟨⟨Z501,(R (R Z5768 u32 32) u96 96),Z501,Z501⟩,⟨Z1316,(R Z7098 u30 30),Z1316,Z1316⟩,(R u45 Z2335 45),Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4430 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z6304,Z810,Z810⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R Z7330 u16 16) u122 122),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u56 Z2745 56)⟩,⟨⟨Z193,Z4946,Z193,Z193⟩,⟨(R u92 Z1032 92),(R Z6726 u116 116),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1939,Z7504,Z1939,Z1939⟩,(R u45 Z3121 45)⟩,⟨⟨Z359,(R (R Z5465 u32 32) u96 96),Z359,Z359⟩,⟨(R u23 Z1160 23),(R Z6928 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z7772 u30 30),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,Z3454⟩,⟨⟨(R u107 Z548 107),Z5958,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1382 u28 28),(R Z7176 u16 16),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 (R u107 Z2409 107) 109),Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4560 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z6382 u116 116),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,(R (R (R Z7365 u16 16) u30 30) u116 116),Z1768,Z1768⟩,(R Z2784 u120 120)⟩,⟨⟨Z247,(R (R (R Z5092 u32 32) u78 78) u96 96),Z247,Z247⟩,⟨Z1098,Z6781,Z1098,Z1098⟩,⟨(R Z1992 u104 104),(R Z7562 u122 122),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(R u128 Z3188 128)⟩,⟨⟨Z396,(R (R Z5616 u32 32) u96 96),Z396,Z396⟩,⟨(R u56 Z1214 56),Z6967,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u43 Z2243 43),Z3508⟩,⟨⟨(R u92 Z597 92),Z6070,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z7215,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u113 Z2508 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4741 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z934,Z6462,Z934,Z934⟩,⟨(R u43 Z1793 43),(R Z7406 u116 116),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2839 u87 87)⟩,⟨⟨Z285,(R (R Z5198 u32 32) u96 96),Z285,Z285⟩,⟨Z1127,(R Z6820 u30 30),Z1127,Z1127⟩,⟨(R u56 (R u40 Z2052 40) 56),Z7627,(R u56 (R u40 Z2052 40) 56),(R u56 (R u40 Z2052 40) 56)⟩,(R u128 Z3293 128)⟩,⟨⟨Z460,(R (R Z5710 u32 32) u96 96),Z460,Z460⟩,⟨Z1279,(R Z7006 u30 30),Z1279,Z1279⟩,(R u109 Z2316 109),Z3560⟩,⟨⟨(R u109 Z659 109),Z6174,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1503,(R (R Z7263 u30 30) u122 122),Z1503,Z1503⟩,(R u49 Z2527 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4084 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z755,(R (R Z6258 u16 16) u30 30),Z755,Z755⟩,⟨Z1585,(R Z7312 u16 16),Z1585,Z1585⟩,(R u49 Z2688 49)⟩,⟨⟨Z180,(R (R Z4867 u32 32) u96 96),Z180,Z180⟩,⟨Z1008,Z6618,Z1008,Z1008⟩,⟨(R (R Z1885 u104 104) u108 108),(R Z7457 u30 30),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,(R Z2968 u60 60)⟩,⟨⟨Z335,(R (R Z5374 u32 32) u96 96),Z335,Z335⟩,⟨Z1147,Z6904,Z1147,Z1147⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7683 u122 122),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3412⟩,⟨⟨(R Z508 u78 78),(R (R Z5774 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1335 92),(R Z7113 u116 116),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u45 Z2339 45),Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4474 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u78 78),(R Z6316 u30 30),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z7336 u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,Z2754⟩,⟨⟨(R u1 Z206 1),(R (R Z5002 u32 32) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1056 23),(R Z6743 u116 116),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u40 Z1959 40),Z7514,(R u40 Z1959 40),(R u40 Z1959 40)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u40 Z366 40),(R (R Z5471 u32 32) u96 96),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u23 Z1165 23),(R Z6937 u30 30),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2214 43),(R (R Z7787 u30 30) u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3460⟩,⟨⟨(R u107 Z557 107),(R Z5994 u30 30),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1388 92),(R Z7184 u16 16),(R u92 Z1388 92),(R u92 Z1388 92)⟩,Z2435,Z3739⟩⟩,⟨⟨⟨Z87,(R (R Z4566 u32 32) u96 96),Z87,Z87⟩,⟨Z906,Z6406,Z906,Z906⟩,⟨Z1772,(R Z7373 u16 16),Z1772,Z1772⟩,(R u56 Z2789 56)⟩,⟨⟨Z261,(R (R (R Z5148 u32 32) u78 78) u96 96),Z261,Z261⟩,⟨Z1105,(R Z6788 u116 116),Z1105,Z1105⟩,⟨Z1996,(R Z7573 u116 116),Z1996,Z1996⟩,(R Z3209 u122 122)⟩,⟨⟨(R Z403 u104 104),Z5641,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z6973 u30 30),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u43 Z2249 43),Z3517⟩,⟨⟨(R u92 Z605 92),Z6102,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1466,(R Z7229 u30 30),Z1466,Z1466⟩,(R u113 Z2512 113),Z3800⟩⟩,⟨⟨⟨Z149,(R Z4761 u78 78),Z149,Z149⟩,⟨Z960,(R Z6486 u122 122),Z960,Z960⟩,⟨Z1807,(R Z7414 u30 30),Z1807,Z1807⟩,(R u56 (R u40 Z2846 40) 56)⟩,⟨⟨(R Z294 u78 78),(R (R Z5258 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1131,(R Z6834 u116 116),Z1131,Z1131⟩,⟨(R u40 Z2056 40),(R Z7641 u122 122),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z3317⟩,⟨⟨Z472,(R (R Z5716 u32 32) u96 96),Z472,Z472⟩,⟨Z1287,(R (R Z7029 u116 116) u122 122),Z1287,Z1287⟩,(R u109 Z2321 109),Z3579⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6186,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1514,Z7274,Z1514,Z1514⟩,(R u49 Z2531 49),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z764,(R Z6280 u16 16),Z764,Z764⟩,⟨(R u23 Z1589 23),(R Z7320 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2714 113)⟩,⟨⟨Z185,Z4876,Z185,Z185⟩,⟨(R u92 Z1017 92),(R Z6678 u116 116),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1890,(R Z7466 u122 122),Z1890,Z1890⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z349 u87 87),(R (R Z5380 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1152 23),Z6913,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2155,(R (R Z7703 u30 30) u122 122),Z2155,Z2155⟩,Z3432⟩,⟨⟨Z512,(R (R Z5782 u32 32) u96 96),Z512,Z512⟩,⟨(R u92 Z1344 92),(R Z7141 u30 30),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u109 Z2360 109),Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4514 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z829 u78 78) u96 96),Z6336,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7341 u16 16) u122 122),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2770⟩,⟨⟨(R u65 Z226 65),(R (R Z5015 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1078,(R Z6764 u16 16),Z1078,Z1078⟩,⟨Z1976,(R (R Z7534 u30 30) u116 116),Z1976,Z1976⟩,(R u109 Z3150 109)⟩,⟨⟨Z381,(R (R Z5588 u32 32) u96 96),Z381,Z381⟩,⟨(R u23 Z1172 23),(R Z6954 u116 116),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2224 43),(R Z7809 u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3465⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z6037 u16 16),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1412 u123 123),(R Z7193 u30 30),(R Z1412 u123 123),(R Z1412 u123 123)⟩,(R u49 Z2491 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4570 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z921,(R Z6430 u116 116),Z921,Z921⟩,⟨Z1777,(R (R Z7389 u16 16) u116 116),Z1777,Z1777⟩,(R u23 Z2807 23)⟩,⟨⟨Z267,(R (R (R Z5152 u32 32) u78 78) u96 96),Z267,Z267⟩,⟨Z1114,(R Z6797 u30 30),Z1114,Z1114⟩,⟨Z2038,(R Z7597 u30 30),Z2038,Z2038⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z5664 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1253 u96 96) u120 120),Z6979,(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,(R u45 Z2308 45),Z3531⟩,⟨⟨(R u45 Z622 45),Z6126,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1489 u30 30),(R Z7239 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2516 113),Z3829⟩⟩,⟨⟨⟨Z159,(R (R Z4789 u32 32) u96 96),Z159,Z159⟩,⟨Z986,Z6502,Z986,Z986⟩,⟨(R u107 Z1827 107),Z7423,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z298 u78 78),(R (R Z5271 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1135,(R Z6852 u30 30),Z1135,Z1135⟩,⟨(R u40 Z2060 40),(R Z7656 u30 30),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z3325⟩,⟨⟨Z481,(R (R Z5756 u32 32) u96 96),Z481,Z481⟩,⟨Z1296,(R Z7054 u16 16),Z1296,Z1296⟩,(R u109 Z2325 109),Z3595⟩,⟨⟨(R Z696 u30 30),Z6202,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1518,(R Z7294 u16 16),Z1518,Z1518⟩,(R u113 Z2558 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4276 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z774,Z6294,Z774,Z774⟩,⟨Z1610,(R Z7325 u16 16),Z1610,Z1610⟩,(R u113 Z2725 113)⟩,⟨⟨Z189,(R Z4912 u78 78),Z189,Z189⟩,⟨(R u92 Z1023 92),Z6713,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1924 109),Z7489,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3105⟩,⟨⟨Z353,(R (R Z5433 u32 32) u96 96),Z353,Z353⟩,⟨(R u23 Z1156 23),(R Z6921 u16 16),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2180,Z7714,Z2180,Z2180⟩,Z3437⟩,⟨⟨(R u43 Z532 43),Z5791,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1358 u122 122),Z7167,(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u45 (R u43 Z2383 43) 45),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4556 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z6350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R Z7349 u16 16),Z1742,Z1742⟩,Z2780⟩,⟨⟨(R u65 Z233 65),Z5023,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1093,(R (R Z6770 u16 16) u30 30),Z1093,Z1093⟩,⟨Z1988,(R Z7541 u116 116),Z1988,Z1988⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z387,(R (R Z5610 u32 32) u96 96),Z387,Z387⟩,⟨(R u56 (R u23 Z1205 23) 56),Z6960,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u107 Z2235 107),(R Z7828 u122 122),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3493⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z6054,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1447 92),(R Z7206 u30 30),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u49 Z2502 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4584 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z930,Z6450,Z930,Z930⟩,⟨Z1781,Z7399,Z1781,Z1781⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z273,(R Z5158 u78 78),Z273,Z273⟩,⟨Z1123,Z6803,Z1123,Z1123⟩,⟨(R Z2046 u104 104),(R (R Z7603 u30 30) u122 122),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5670 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1267,(R Z7001 u30 30),Z1267,Z1267⟩,(R u45 Z2312 45),Z3542⟩,⟨⟨(R u45 Z634 45),Z6158,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1494,(R Z7258 u30 30),Z1494,Z1494⟩,(R u49 Z2523 49),Z3848⟩⟩,⟨⟨⟨Z166,(R (R Z4839 u32 32) u96 96),Z166,Z166⟩,⟨Z992,(R Z6570 u30 30),Z992,Z992⟩,⟨Z1837,Z7430,Z1837,Z1837⟩,(R u49 Z2902 49)⟩,⟨⟨Z309,Z5302,Z309,Z309⟩,⟨Z1139,(R Z6875 u116 116),Z1139,Z1139⟩,⟨(R u40 Z2064 40),Z7664,(R u40 Z2064 40),(R u40 Z2064 40)⟩,Z3337⟩,⟨⟨Z488,(R (R Z5762 u32 32) u96 96),Z488,Z488⟩,⟨Z1304,(R Z7060 u16 16),Z1304,Z1304⟩,(R u45 Z2330 45),Z3632⟩,⟨⟨(R Z746 u16 16),(R Z6234 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1563,(R Z7299 u16 16),Z1563,Z1563⟩,(R u49 Z2587 49),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4081 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z751,(R Z6246 u16 16),Z751,Z751⟩,⟨Z1572,(R Z7307 u16 16),Z1572,Z1572⟩,(R (R Z2626 u116 116) u123 123)⟩,⟨⟨Z177,(R (R Z4862 u32 32) u96 96),Z177,Z177⟩,⟨Z1001,(R Z6590 u30 30),Z1001,Z1001⟩,⟨Z1861,Z7440,Z1861,Z1861⟩,Z2963⟩,⟨⟨Z330,(R (R Z5353 u32 32) u96 96),Z330,Z330⟩,⟨Z1144,(R Z6892 u30 30),Z1144,Z1144⟩,⟨(R u56 (R u40 Z2069 40) 56),(R Z7679 u116 116),(R u56 (R u40 Z2069 40) 56),(R u56 (R u40 Z2069 40) 56)⟩,Z3373⟩,⟨⟨Z505,(R (R Z5769 u32 32) u96 96),Z505,Z505⟩,⟨Z1317,(R Z7102 u116 116),Z1317,Z1317⟩,(R u45 Z2336 45),Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4431 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z812,Z6306,Z812,Z812⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z7332 u16 16),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(R u56 Z2748 56)⟩,⟨⟨Z194,(R (R Z4956 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1038 u116 116),Z6728,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1943,(R Z7507 u116 116),Z1943,Z1943⟩,(R u109 Z3134 109)⟩,⟨⟨(R u40 Z360 40),(R (R Z5466 u32 32) u96 96),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u23 Z1161 23),(R (R Z6930 u16 16) u122 122),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R (R Z2205 u108 108) u122 122),(R Z7773 u30 30),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,Z3455⟩,⟨⟨(R u107 Z551 107),Z5970,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1383 u28 28),(R Z7177 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 (R u107 Z2419 107) 109),Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4562 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,Z6386,Z883,Z883⟩,⟨Z1769,(R (R Z7366 u16 16) u30 30),Z1769,Z1769⟩,Z2785⟩,⟨⟨Z249,(R (R (R Z5117 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨Z1099,Z6782,Z1099,Z1099⟩,⟨(R Z1993 u104 104),Z7567,(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u128 Z3198 128)⟩,⟨⟨Z400,Z5617,Z400,Z400⟩,⟨(R u56 Z1217 56),Z6968,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u43 Z2244 43),Z3510⟩,⟨⟨(R u92 Z599 92),Z6072,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z7218 u30 30),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u113 Z2509 113),Z3774⟩⟩,⟨⟨⟨Z139,Z4745,Z139,Z139⟩,⟨(R u23 Z941 23),Z6466,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1801 43),Z7408,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u56 Z2841 56)⟩,⟨⟨Z286,(R (R Z5212 u32 32) u96 96),Z286,Z286⟩,⟨Z1128,(R Z6824 u116 116),Z1128,Z1128⟩,⟨(R u40 Z2053 40),(R Z7628 u122 122),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z466,(R (R Z5711 u32 32) u96 96),Z466,Z466⟩,⟨Z1281,Z7012,Z1281,Z1281⟩,(R u109 Z2317 109),Z3572⟩,⟨⟨(R u109 Z660 109),Z6176,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1506,(R Z7267 u116 116),Z1506,Z1506⟩,(R u49 Z2528 49),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R (R Z6260 u16 16) u30 30),Z758,Z758⟩,⟨(R u23 Z1586 23),(R (R Z7315 u16 16) u116 116),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2708 113)⟩,⟨⟨Z182,Z4868,Z182,Z182⟩,⟨(R Z1011 u28 28),(R Z6622 u122 122),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z7458 u30 30),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,(R Z2970 u60 60)⟩,⟨⟨Z341,(R (R Z5375 u32 32) u96 96),Z341,Z341⟩,⟨(R u23 Z1149 23),Z6905,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7697 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3415⟩,⟨⟨Z509,(R (R Z5777 u32 32) u96 96),Z509,Z509⟩,⟨(R u92 Z1336 92),Z7115,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u109 Z2356 109),Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4475 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z6318,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7338 u16 16) u116 116),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2759⟩,⟨⟨(R u1 Z213 1),(R (R Z5012 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1067,Z6745,Z1067,Z1067⟩,⟨Z1962,(R Z7517 u116 116),Z1962,Z1962⟩,(R u109 Z3143 109)⟩,⟨⟨(R u40 Z369 40),(R (R Z5472 u32 32) u96 96),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u23 Z1167 23),Z6942,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2221 43),(R (R Z7788 u30 30) u116 116),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3462⟩,⟨⟨(R u107 Z558 107),(R Z6010 u116 116),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1389 92),(R (R Z7186 u16 16) u122 122),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R (R Z2458 u16 16) u64 64),Z3741⟩⟩,⟨⟨⟨Z88,(R (R Z4567 u32 32) u96 96),Z88,Z88⟩,⟨Z907,(R Z6414 u30 30),Z907,Z907⟩,⟨Z1774,(R Z7374 u16 16),Z1774,Z1774⟩,(R u56 Z2795 56)⟩,⟨⟨Z262,(R (R (R Z5149 u32 32) u78 78) u96 96),Z262,Z262⟩,⟨Z1107,Z6790,Z1107,Z1107⟩,⟨Z2022,Z7574,Z2022,Z2022⟩,Z3211⟩,⟨⟨(R Z404 u104 104),Z5642,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),Z6974,(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,(R u43 Z2251 43),Z3521⟩,⟨⟨(R u92 Z608 92),Z6110,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1477,Z7234,Z1477,Z1477⟩,(R u113 Z2513 113),Z3810⟩⟩,⟨⟨⟨Z151,(R Z4763 u78 78),Z151,Z151⟩,⟨(R Z983 u87 87),(R Z6488 u122 122),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1815 107),Z7416,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u56 Z2847 56)⟩,⟨⟨(R Z295 u78 78),(R (R Z5268 u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1132,Z6835,Z1132,Z1132⟩,⟨(R u56 (R u40 Z2057 40) 56),(R Z7652 u30 30),(R u56 (R u40 Z2057 40) 56),(R u56 (R u40 Z2057 40) 56)⟩,Z3319⟩,⟨⟨Z475,(R (R Z5753 u32 32) u96 96),Z475,Z475⟩,⟨Z1290,Z7031,Z1290,Z1290⟩,(R u109 Z2322 109),Z3589⟩,⟨⟨(R Z693 u16 16),Z6188,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1515,Z7287,Z1515,Z1515⟩,(R u49 Z2532 49),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4214 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z767,(R Z6282 u16 16),Z767,Z767⟩,⟨(R u23 Z1590 23),(R Z7321 u16 16),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2718 113)⟩,⟨⟨Z186,Z4878,Z186,Z186⟩,⟨Z1018,(R (R Z6682 u116 116) u122 122),Z1018,Z1018⟩,⟨(R u45 Z1892 45),Z7470,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z350 u87 87),(R (R Z5381 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1153 23),(R Z6917 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2175,(R Z7707 u116 116),Z2175,Z2175⟩,Z3433⟩,⟨⟨(R u43 Z519 43),(R (R Z5788 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1345 92),(R Z7142 u30 30),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u109 Z2361 109),Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4515 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6338,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7344 u16 16) u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2777⟩,⟨⟨(R u65 Z227 65),(R (R Z5016 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1089 u87 87),(R Z6766 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1979,(R Z7535 u30 30),Z1979,Z1979⟩,(R u109 Z3151 109)⟩,⟨⟨Z382,(R (R Z5598 u32 32) u96 96),Z382,Z382⟩,⟨(R u23 Z1173 23),Z6955,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2225 43),(R (R Z7810 u116 116) u122 122),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3467⟩,⟨⟨(R Z587 u16 16),Z6042,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1441 92),Z7194,(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u49 Z2492 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4571 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,Z6434,Z923,Z923⟩,⟨Z1778,(R (R (R Z7390 u16 16) u116 116) u122 122),Z1778,Z1778⟩,Z2827⟩,⟨⟨Z268,(R (R (R Z5155 u32 32) u78 78) u96 96),Z268,Z268⟩,⟨(R Z1117 u30 30),Z6798,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2041,(R (R Z7600 u30 30) u116 116),Z2041,Z2041⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5665 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R Z6980 u122 122),Z1254,Z1254⟩,(R u45 Z2309 45),Z3536⟩,⟨⟨(R u45 Z625 45),(R Z6134 u30 30),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1490 u30 30),Z7240,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2517 113),Z3830⟩⟩,⟨⟨⟨Z160,Z4793,Z160,Z160⟩,⟨(R Z988 u87 87),Z6506,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1828 107),(R Z7425 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 (R u40 Z2856 40) 56)⟩,⟨⟨(R Z299 u78 78),(R (R Z5272 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1136,(R Z6853 u30 30),Z1136,Z1136⟩,⟨(R u56 (R u40 Z2061 40) 56),(R Z7657 u30 30),(R u56 (R u40 Z2061 40) 56),(R u56 (R u40 Z2061 40) 56)⟩,Z3326⟩,⟨⟨Z483,(R (R Z5759 u32 32) u96 96),Z483,Z483⟩,⟨Z1299,(R Z7055 u16 16),Z1299,Z1299⟩,(R u109 Z2326 109),Z3596⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6218,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1550,(R Z7295 u16 16),Z1550,Z1550⟩,(R (R Z2574 u116 116) u122 122),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4330 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z775,Z6298,Z775,Z775⟩,⟨Z1611,(R (R Z7327 u16 16) u116 116),Z1611,Z1611⟩,(R u113 Z2726 113)⟩,⟨⟨Z190,(R Z4915 u78 78),Z190,Z190⟩,⟨(R u92 Z1026 92),(R Z6715 u16 16),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u109 Z1925 109),(R Z7492 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z354,(R (R Z5444 u32 32) u96 96),Z354,Z354⟩,⟨(R u23 Z1157 23),(R (R Z6923 u16 16) u30 30),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2199,(R Z7728 u122 122),Z2199,Z2199⟩,Z3439⟩,⟨⟨(R u107 Z542 107),Z5797,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1360,(R Z7173 u16 16),Z1360,Z1360⟩,(R u45 (R u43 Z2393 43) 45),Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4557 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6358,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,(R (R Z7351 u16 16) u122 122),Z1754,Z1754⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1094 u87 87),(R (R Z6774 u16 16) u116 116),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1989,(R Z7557 u116 116),Z1989,Z1989⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z390,(R (R Z5611 u32 32) u96 96),Z390,Z390⟩,⟨(R u23 Z1207 23),(R Z6962 u30 30),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2237 107),(R Z7843 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3495⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z6058,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z7210 u116 116),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,(R u49 Z2505 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4586 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z931,Z6452,Z931,Z931⟩,⟨Z1782,Z7400,Z1782,Z1782⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z276,(R Z5159 u78 78),Z276,Z276⟩,⟨Z1124,Z6806,Z1124,Z1124⟩,⟨(R Z2047 u104 104),Z7614,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z5671 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1275,(R Z7002 u30 30),Z1275,Z1275⟩,(R u109 Z2313 109),Z3553⟩,⟨⟨(R u45 Z637 45),(R Z6162 u122 122),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1497,(R (R Z7260 u30 30) u116 116),Z1497,Z1497⟩,(R u49 Z2524 49),Z3854⟩⟩,⟨⟨⟨Z167,(R (R Z4849 u32 32) u96 96),Z167,Z167⟩,⟨Z993,(R Z6574 u30 30),Z993,Z993⟩,⟨(R u40 Z1849 40),(R Z7432 u122 122),(R u40 Z1849 40),(R u40 Z1849 40)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u23 Z310 23),(R (R Z5317 u32 32) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1140,Z6878,Z1140,Z1140⟩,⟨(R u56 (R u40 Z2065 40) 56),(R Z7665 u122 122),(R u56 (R u40 Z2065 40) 56),(R u56 (R u40 Z2065 40) 56)⟩,Z3339⟩,⟨⟨Z489,(R (R Z5763 u32 32) u96 96),Z489,Z489⟩,⟨Z1305,Z7079,Z1305,Z1305⟩,(R u45 Z2332 45),Z3633⟩,⟨⟨(R Z747 u16 16),(R Z6236 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z7300 u16 16),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(R u49 Z2591 49),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28625 ok28625)
