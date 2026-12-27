import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s29983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 57349) (lf 57349)) (node (lf 1008911880453079192) (lf 138548666662936) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 6272631652368769122316) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 96768432144426) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 792726454291169416) (lf 138550545711156) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8560262138234951729288) (lf 801728704534691860) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 134152364916786) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480971) (lf 878300893047848976) (lf 10671480971) (lf 10671480971)) (node (lf 855780697633505422) (lf 9372081013107238862932) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 16175079633) (lf 1044926383753330726) (lf 16175079633) (lf 16175079633)) (lf 13577312605488242360368)) (node (node (lf 1237015) (lf 1008913530458210348) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 1099008065611399276) (lf 103915996995733) (lf 103915996995733)) (node (lf 761883) (lf 8560036937906308562980) (lf 761883) (lf 761883)) (lf 17114816755))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 7822284261949826400280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115489988768) (lf 846770197829599244) (lf 106115489988768) (lf 106115489988768)) (node (lf 15638241445) (lf 9003074050948594499626) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 123159127523406) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832771213) (lf 90169885884436) (lf 14832771213) (lf 14832771213)) (node (lf 16175177963) (lf 15839232108) (lf 16175177963) (lf 16175177963))) (node (node (lf 10035389090457605750796) (lf 1080953530968047640) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62126769446929) (lf 122607358967856) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 96767761121328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 10330573028832560988168) (lf 1080973874818842696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825623063) (lf 103364831543304) (lf 3825623063) (lf 3825623063)) (node (lf 1663131) (lf 8707655926492527198244) (lf 1663131) (lf 1663131)) (lf 1139548161054703836))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 1035920284480454790) (lf 105563719991326) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 801717703244398604) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 12617908272) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3162479) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 7379472335485979164702) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 9002812830075578630164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 129757942218856) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 13423370312) (lf 114910844559497) (lf 114910844559497)) (node (lf 16174686353) (lf 950373881725190182) (lf 16174686353) (lf 16174686353)) (node (lf 1777875) (lf 1098976176351641650) (lf 1777875) (lf 1777875)) (lf 16980549845)) (node (node (lf 221195) (lf 94567664025616) (lf 221195) (lf 221195)) (node (lf 35737953443865) (lf 7010555456314998652936) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 8707718976887310499876) (lf 778271) (lf 778271)) (lf 1148555359906676926))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 139649252048936) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 738678309348737038) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257833) (lf 8781713125362212110384) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731940485) (lf 3375485) (lf 9731940485) (lf 9731940485)) (node (lf 12819243175) (lf 7822347327737772490804) (lf 12819243175) (lf 12819243175)) (node (lf 62127843434513) (lf 801730904363253796) (lf 62127843434513) (lf 62127843434513)) (lf 17114718439)) (node (node (lf 46732801155093) (lf 878300893987373086) (lf 46732801155093) (lf 46732801155093)) (node (lf 1089970077883973778) (lf 1098994319501459506) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385289) (lf 1098982773421408318) (lf 5973385289) (lf 5973385289)) (lf 17114783975)) (node (node (lf 8191210140627843104918) (lf 8855211853688846254096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 8707529812508821061644) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 936839987327336486) (lf 876645) (lf 876645)) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 846766899294666764) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 97867943788586) (lf 1876069) (lf 1876069))) (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1044923084413141012) (lf 1695947) (lf 1695947)) (node (lf 16040943819) (lf 12751192120) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 1144021517400522768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176731336846) (lf 950340894631034892) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178546321) (lf 792727003643379754) (lf 132505178546321) (lf 132505178546321)) (lf 132507192074449)) (node (node (lf 10268893331) (lf 1135014320561684532) (lf 10268893331) (lf 10268893331)) (node (lf 134702322573461) (lf 6493884492663606050824) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007643) (lf 765702100364902436) (lf 1007643) (lf 1007643)) (lf 14020088513050675347548))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 8855364980474223640600) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 8707628891700623392780) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 801737494453698608) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416781) (lf 123159530176596) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611341) (lf 765693304271880212) (lf 15906611341) (lf 15906611341)) (node (lf 15906726061) (lf 114361960628286) (lf 15906726061) (lf 15906726061))) (node (node (lf 97316511015053) (lf 10940039198) (lf 97316511015053) (lf 97316511015053)) (node (lf 11216124835161333661712) (lf 1004399484933111844) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8117540287063797563540) (lf 936845490254381104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329415253)) (node (node (lf 88520954929289) (lf 1080980471888609364) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228276263) (lf 1098966279136378888) (lf 4228276263) (lf 4228276263)) (node (lf 6510321749) (lf 7010564478907416199204) (lf 6510321749) (lf 6510321749)) (lf 9335178535360133824700))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 123155906297886) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1062926485121597452) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 8707718983484380266544) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 7822230222052832739358) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 1098959680723943444) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735787)) (node (node (lf 7674638256168252850312) (lf 15033720928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 106114751766673) (lf 122607358115888) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777815) (lf 114359947362360) (lf 1777815) (lf 1777815)) (lf 16443416757)) (node (node (lf 1302559) (lf 113259361976336) (lf 1302559) (lf 1302559)) (node (lf 1414197357364789290) (lf 1044909887320424456) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1826975) (lf 9003074047650059616292) (lf 1826975) (lf 1826975)) (lf 3187075))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 113261241024556) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 855771899660582926) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 134152230699056) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 16040583345) (lf 8265042170506912530496) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192721) (lf 936838893184614436) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946281)) (node (node (lf 117108257235091) (lf 954870333990141982) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579237) (lf 116012436029496) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 1071971071261786192) (lf 5973286937) (lf 5973286937)) (lf 16510779624)) (node (node (lf 88521357598865) (lf 8855446040869469945872) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592287) (lf 747685508469276684) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 104464745218086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 106115691421873) (lf 90169349013516) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852630117) (lf 1062952877561839658) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3391835) (lf 92918464454789) (lf 92918464454789)) (node (lf 129204227498123) (lf 139650862661696) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197963) (lf 10738630676) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 1099008059235991608) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898509) (lf 756694357796782104) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 1098994316951322636) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745107) (lf 855777398426681386) (lf 1745107) (lf 1745107)) (lf 1085498367919587504)) (node (node (lf 10671546503) (lf 954870336271843392) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 78074452492296) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 9002776810074652622884) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 9371900836136794882072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 792710503989641228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 97868346441776) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3260777) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292621) (lf 131956428636256) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472298791052) (lf 6567833605142233874452) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980517101) (lf 127556503011396) (lf 16980517101) (lf 16980517101))) (node (node (lf 88520417976457) (lf 11544059948) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953460909) (lf 122606552809508) (lf 12953460909) (lf 12953460909)) (node (lf 729159) (lf 1098975076840013872) (lf 729159) (lf 729159)) (lf 13724904574675183108148)) (node (node (lf 720660063086346376) (lf 1144046259834699888) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362543157) (lf 90169080578056) (lf 4362543157) (lf 4362543157)) (node (lf 1843421) (lf 855774093315080228) (lf 1843421) (lf 1843421)) (lf 14093884496544902398014))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 94569274638376) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 8707718963693170966540) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040680) (lf 107763951239216) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887652990688889487364) (lf 3195253) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 8855392005370522796062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 107762072190996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192058063)) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 1004417077924724784) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827015) (lf 1310776) (lf 1827015) (lf 1827015)) (lf 9298262528114529304756)) (node (node (lf 10551960982613777367054) (lf 138548129792016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139101174472885) (lf 134149546344456) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 8707628905994274553894) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 138550008840236) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 96766553096206) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 11945836594) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593097067841052678) (lf 3441023) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16040419495) (lf 8855446067257749012544) (lf 16040419495) (lf 16040419495)) (node (lf 16174948559) (lf 1098968479770247204) (lf 16174948559) (lf 16174948559)) (lf 62129856913457)) (node (node (lf 117110136316053) (lf 1135014319085289502) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412517) (lf 1728568) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368537) (lf 15570567272) (lf 14564368537) (lf 14564368537)) (lf 16376463576)) (node (node (lf 123705863954577) (lf 94568200896536) (lf 123705863954577) (lf 123705863954577)) (node (lf 1040447) (lf 87970325921804) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 6567833617236861780010) (lf 1876163) (lf 1876163)) (lf 3522833)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 8264916047727113371672) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305052832) (lf 91268860657676) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778560549) (lf 8707746001783609655338) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 131954818023496) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906463885) (lf 738671706507608084) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314408036) (lf 12752224318) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 26939175837705) (lf 900827138058944536) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672337) (lf 1062965520469164052) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 1062942981286101034) (lf 1744981) (lf 1744981)) (lf 1085497268139327664)) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098977826827436180) (lf 765699906710355976) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 846773497975144484) (lf 1728715) (lf 1728715)) (lf 139105067180221))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 9372026936926361485336) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 8560081960708442816524) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 1062946276330897456) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 139654083887216) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139655) (lf 96766955749396) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 127557308317776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114909770817677) (lf 12885426211) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879653521) (lf 1099000915631702052) (lf 11879653521) (lf 11879653521)) (node (lf 974919) (lf 855781796473192498) (lf 974919) (lf 974919)) (lf 16443662517)) (node (node (lf 972865490711117960) (lf 7600743184681767469072) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362543129) (lf 91268592222216) (lf 4362543129) (lf 4362543129)) (node (lf 2072797) (lf 1098968476816965668) (lf 2072797) (lf 2072797)) (lf 140204578889919))) (node (node (node (lf 2617368583) (lf 3473729) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061861) (lf 116559507521576) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933166948361) (lf 129751768203276) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960214593576) (lf 114361021104176) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 95117487743115) (lf 3252619) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 8855301938875533361192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 134150351650836) (lf 62127843434569) (lf 62127843434569)) (lf 16175194319)) (node (node (lf 12013756563) (lf 878294296917508126) (lf 12013756563) (lf 12013756563)) (node (lf 434227) (lf 116010422566962) (lf 434227) (lf 434227)) (node (lf 1630359) (lf 129754989854828) (lf 1630359) (lf 1630359)) (lf 2023667)) (node (node (lf 105014166282391) (lf 8264898028930557345808) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551351550132) (lf 6272559594774731063308) (lf 138551351550132) (lf 138551351550132)) (node (lf 8302034753247350751392) (lf 7674638259462424887334) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227913))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121808009) (lf 113261777895476) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 738678309751390228) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 114361155321906) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 10939924496) (lf 9731956871) (lf 9731956871)) (node (lf 12819161231) (lf 8855392031758801862734) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595473) (lf 801732003874881574) (lf 132505178595473) (lf 132505178595473)) (lf 62129722499121)) (node (node (lf 954862087250813074) (lf 1008913530189774888) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864341) (lf 1827004) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564270233) (lf 16375873652) (lf 14564270233) (lf 14564270233)) (lf 1040507)) (node (node (lf 123708011454617) (lf 113259898847256) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 1044923083876270092) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 7231916403891613597738) (lf 1892547) (lf 1892547)) (lf 3375385))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 1008911880453079184) (lf 139648178307096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356228145) (lf 6493992581253686394892) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 801734195918815274) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044931881915957412) (lf 139650057355316) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8560262142083443769480) (lf 87970862792724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1540152) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369638) (lf 1004379691844468744) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15101206673) (lf 1062940782262845478) (lf 15101206673) (lf 15101206673)) (lf 132507192107241)) (node (node (lf 2080579607) (lf 954862087988478004) (lf 2080579607) (lf 2080579607)) (node (lf 134702859460787) (lf 720652915320127496) (lf 134702859460787) (lf 134702859460787)) (node (lf 680011) (lf 91270471270436) (lf 680011) (lf 680011)) (lf 17114816747))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 9371810764144247308312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 7010528436916257636364) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 129753781469226) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 131955220676686) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906513037) (lf 747678905762365460) (lf 15906513037) (lf 15906513037)) (node (lf 132507057873069) (lf 15973449838) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389090457605750792) (lf 1080971123154092056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 116012436684880) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510330671253) (lf 103365905481776) (lf 121510330671253) (lf 121510330671253)) (lf 16846315699)) (node (node (lf 10330573028832560971784) (lf 1135017070347386952) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228325415) (lf 936836692550746120) (lf 4228325415) (lf 4228325415)) (node (lf 2056347) (lf 9002803831672416895012) (lf 2056347) (lf 2056347)) (lf 1139548161054703804))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 109961766567966) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 7010564465713276665868) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 7231979457584931782704) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3244399) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 7600833264370896437278) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 97866467393556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 130857453863016) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6493974569610265067656) (lf 13826023502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751766697) (lf 14161362986) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827033) (lf 11946688562) (lf 1827033) (lf 1827033)) (lf 16980549813)) (node (node (lf 10671579283) (lf 98965710602256) (lf 10671579283) (lf 10671579283)) (node (lf 11511056563710483300376) (lf 8560081958509419560968) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1843423) (lf 104464611000356) (lf 1843423) (lf 1843423)) (lf 1148553160883421374))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 765699907113009166) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175145189) (lf 9003074054247129382960) (lf 16175145189) (lf 16175145189))) (node (node (lf 11611021453) (lf 3391869) (lf 11611021453) (lf 11611021453)) (node (lf 11879637135) (lf 8265096207105371308084) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192777) (lf 90170691354660) (lf 62128917192777) (lf 62128917192777)) (lf 17114718415)) (node (node (lf 10182836929063844724740) (lf 878307491057238046) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1089970077883973778) (lf 1099000916571226162) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385241) (lf 12751994942) (lf 5973385241) (lf 5973385241)) (lf 16577896681)) (node (node (lf 8191210140627843104910) (lf 7379562399781945344016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 532543) (lf 9002677717688710758412) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1044926379994841126) (lf 876647) (lf 876647)) (lf 3244301)))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 8264852997332330070040) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 7010501415318493364236) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315726437) (lf 1062942977796014122) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 123158187999296) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1925323) (lf 1062937482922655764) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 13153894456) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 10939990040) (lf 1187857) (lf 1187857)) (node (lf 1071961176328683662) (lf 116009215295500) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353681) (lf 801734202898137130) (lf 132506252353681) (lf 132506252353681)) (lf 132507192074417)) (node (node (lf 10671562903) (lf 1144013272338382900) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 8559919828922833928200) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825608356753915930) (lf 846770199440212004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1711436586065756268))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 9298086838244058185752) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 9002776796880513089548) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7010564485504485965872) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3178857) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 131955623329876) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298791108) (lf 8707628896098669903892) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 139104396091621) (lf 127556100358206) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520417992841) (lf 13087522846) (lf 88520417992841) (lf 88520417992841)) (node (lf 11216124835161333628944) (lf 950357388916310052) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9003002018649834406036) (lf 1044931881311469616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 64329148440629)) (node (node (lf 88520954912905) (lf 1144030866671910996) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228177943) (lf 10738532360) (lf 4228177943) (lf 4228177943)) (node (lf 8389402717) (lf 8707664933691781955620) (lf 8389402717) (lf 8389402717)) (lf 1139544861982818492))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 131951999451166) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 9395699724) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 8781505959779352690736) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 9371810767442782191646) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 9932570644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090831)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607917) (lf 950363986791481392) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728711) (lf 127554087092280) (lf 1728711) (lf 1728711)) (lf 139104664461525)) (node (node (lf 10551960965571011592206) (lf 116557896908816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1414197357364789274) (lf 9127264264) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1843297) (lf 129753378816036) (lf 1843297) (lf 1843297)) (lf 3195139))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 116559775957036) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 10738581518) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 855781789896474674) (lf 15638241449) (lf 15638241449))) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468623) (lf 8855337980866691924032) (lf 16040468623) (lf 16040468623)) (node (lf 12396716465226540187664) (lf 1044925284241702948) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 62129856946257)) (node (node (lf 117110136283283) (lf 1008895937332641822) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579221) (lf 129756532932664) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272277) (lf 1062977066146562152) (lf 15101272277) (lf 15101272277)) (lf 16510779608)) (node (node (lf 106113677910169) (lf 9298239956233342550032) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 765699906978791436) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 127554489745446) (lf 1892581) (lf 1892581)) (lf 3293455)))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 7379454317788934766616) (lf 1400995) (lf 1400995)) (node (lf 106115691421857) (lf 6272640659568023879692) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315693637) (lf 12617859114) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325701) (lf 3440987) (lf 92919001325701) (lf 92919001325701)) (node (lf 15771984011) (lf 113263120072776) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 6272631656766815633428) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 15838576696) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854089) (lf 878294296514854936) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672361) (lf 14161117196) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 882798996190953514) (lf 1728707) (lf 1728707)) (lf 8892402629997261095088)) (node (node (lf 711652314142883974) (lf 1008911880586788928) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 846776247694688404) (lf 720657313366704136) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 93469494558756) (lf 2056413) (lf 2056413)) (lf 1711436585663037532))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 8855446045267516456984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295834821) (lf 846773496364531724) (lf 14295834821) (lf 14295834821)) (node (lf 7449927719) (lf 855780690384846896) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3309929) (lf 5033287691) (lf 5033287691)) (node (lf 130304007577771) (lf 138553498501216) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970471896088716) (lf 792714902036152340) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091565) (lf 129755526299716) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 97316510998665) (lf 13087637548) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 950363985986175012) (lf 11879686289) (lf 11879686289)) (node (lf 974937) (lf 11812470832) (lf 974937) (lf 974937)) (lf 13724936101521842143284)) (node (node (lf 972865490711134356) (lf 1144052856904466556) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3825639465) (lf 6494001586253917896712) (lf 3825639465) (lf 3825639465)) (node (lf 16980386013) (lf 936838887815708708) (lf 16980386013) (lf 16980386013)) (lf 14093884496544365527102))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 98967321215016) (lf 31338833174537) (lf 31338833174537)) (node (lf 40136939708425) (lf 104463000387596) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 8560226095687728234544) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1206988890464952330) (lf 3228021) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 8707709976289488486564) (lf 9371900839435329765406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092016033906830) (lf 114359142055956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194343)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 1098994319367241776) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023647) (lf 107764757299268) (lf 2023647) (lf 2023647)) (lf 2023543)) (node (node (lf 86441664369572064459407374) (lf 139647641436176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139101174472877) (lf 78074720927756) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 93469628776486) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3539273) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824393) (lf 139649520484396) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 12617629710) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638012073) (lf 12617924658) (lf 15638012073) (lf 15638012073))) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819193999) (lf 9371954901322555981888) (lf 12819193999) (lf 12819193999)) (node (lf 14027448465) (lf 11007164452) (lf 14027448465) (lf 14027448465)) (lf 62129856716849)) (node (node (lf 117110136283269) (lf 1144021518340046878) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412501) (lf 1540179) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843417) (lf 1071986464424575084) (lf 1843417) (lf 1843417)) (lf 2056315)) (node (node (lf 123708011454623) (lf 98966247473176) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341855) (lf 103364831576076) (lf 8523341855) (lf 8523341855)) (node (lf 1876131) (lf 792726996664057898) (lf 1876131) (lf 1876131)) (lf 3195157)))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 9371720692151699734552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304816) (lf 6494019602851450667020) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906709733) (lf 114360618450986) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131661) (lf 138551887888456) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513093) (lf 7010501419716539875348) (lf 15906513093) (lf 15906513093)) (node (lf 13429734148749317144620) (lf 13154877508) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361882121) (lf 954870333587488792) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 116009483894820) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 1098971778305130538) (lf 64327135043605) (lf 64327135043605)) (lf 1990771)) (node (node (lf 10330573011789929414664) (lf 1144021520621748288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098981675319459988) (lf 792721504474628104) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 7010555471708161441828) (lf 2056403) (lf 2056403)) (lf 139104664527037))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 92369580261406) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 8707655913298387664908) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 1098975073886732336) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 139654889193596) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806735) (lf 801722101290909716) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 8781713142954398154832) (lf 15906676909) (lf 15906676909))) (node (node (lf 114910844559501) (lf 12886237248) (lf 114910844559501) (lf 114910844559501)) (node (lf 16174686377) (lf 14161313828) (lf 16174686377) (lf 16174686377)) (node (lf 581655) (lf 936846589766008882) (lf 581655) (lf 581655)) (lf 139104664576213)) (node (node (lf 1269787) (lf 8855121781696298680336) (lf 1269787) (lf 1269787)) (node (lf 3825541145) (lf 6494019600652427411464) (lf 3825541145) (lf 3825541145)) (node (lf 794719) (lf 11006312484) (lf 794719) (lf 794719)) (lf 140204578824383))) (node (node (node (lf 4765048839) (lf 3506497) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 123156577386536) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 130851279847436) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 8707908134668730171440) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731940491) (lf 3449251) (lf 9731940491) (lf 9731940491)) (node (lf 11879669927) (lf 8855446054063609479208) (lf 11879669927) (lf 11879669927)) (node (lf 44535523123217) (lf 747687708834709540) (lf 44535523123217) (lf 44535523123217)) (lf 140203773485263)) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602810945683) (lf 122607492333618) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023575) (lf 1540256) (lf 2023575) (lf 2023575)) (lf 2089207)) (node (node (lf 105014166282383) (lf 8855193839290336739344) (lf 105014166282383) (lf 105014166282383)) (node (lf 138551351550124) (lf 6493920523659648335884) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714764448) (lf 8560081975002093977638) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293449))) (node (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 116560312827956) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 747685509006147604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 127555295051826) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671497359) (lf 13087408144) (lf 10671497359) (lf 10671497359)) (node (lf 16040583335) (lf 9371900865823608832078) (lf 16040583335) (lf 16040583335)) (node (lf 15101206729) (lf 91270202982438) (lf 15101206729) (lf 15101206729)) (lf 62129454063665)) (node (node (lf 7822230218758660702340) (lf 1080971124227833896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 950373883335802942) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777817) (lf 6494001601647080685604) (lf 1777817) (lf 1777817)) (lf 17114833147)) (node (node (lf 123708011454609) (lf 116558433779736) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 1062937482385784844) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892515) (lf 8560081977201117233194) (lf 1892515) (lf 1892515)) (lf 3424537))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 8265006124671624741008) (lf 6346391613663047041048) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1441187619047669808) (lf 6567779557548658819084) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 8707664936990316838954) (lf 1597603) (lf 1597603))) (node (node (lf 84122371432583) (lf 3490133) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044931881915957384) (lf 109964048269376) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8560262142083443753096) (lf 103364831641620) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 936853181466918968) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480967) (lf 1008913528579162128) (lf 10671480967) (lf 10671480967)) (node (lf 1071953479747289230) (lf 14161084424) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 16174948497) (lf 1098969579281874982) (lf 16174948497) (lf 16174948497)) (lf 132507192107217)) (node (node (lf 204823) (lf 1008905283517022260) (lf 204823) (lf 204823)) (node (lf 99517816152213) (lf 6124949611188743929864) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007691) (lf 6494019616045590200356) (lf 1007691) (lf 1007691)) (lf 1144052860663513322))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 7600959361861928157208) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 7231889365801174908940) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 130853293113386) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 138552290541646) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832672909) (lf 6494019607249497178132) (lf 14832672909) (lf 14832672909)) (node (lf 16980484331) (lf 16376103028) (lf 16980484331) (lf 16980484331))) (node (node (lf 79724190736521) (lf 1135014318682636312) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124835161333661736) (lf 1826976) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704470204565) (lf 855780696961564720) (lf 134704470204565) (lf 134704470204565)) (lf 9224480056519836713138)) (node (node (lf 88520954929301) (lf 1144024269602144328) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825524759) (lf 1044923083607834632) (lf 3825524759) (lf 3825524759)) (node (lf 9224371956932425629850) (lf 96768029491236) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1139548161054572732))) (node (node (node (lf 10000375941) (lf 3178809) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 113260301500446) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 8707664920497642422284) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 7674701315354766327856) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 8855211861385427648542) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 855765297222058004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541573222) (lf 130857722298476) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7674638247921714299016) (lf 14228414548) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318390276241) (lf 14966669354) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777863) (lf 12617777208) (lf 1777863) (lf 1777863)) (lf 16443547861)) (node (node (lf 10671579275) (lf 105562780467216) (lf 10671579275) (lf 10671579275)) (node (lf 4228276267) (lf 96766150443016) (lf 4228276267) (lf 4228276267)) (node (lf 1827023) (lf 107763145932836) (lf 1827023) (lf 1827023)) (lf 9408965512754617893054))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 105564659515436) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877768) (lf 792721504877281294) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 129754184122416) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11610988677) (lf 3416479) (lf 11610988677) (lf 11610988677)) (node (lf 16040468647) (lf 8855392017465150701620) (lf 16040468647) (lf 16040468647)) (node (lf 53331750363153) (lf 103365100175396) (lf 53331750363153) (lf 53331750363153)) (lf 9372026984762366017742)) (node (node (lf 83418980840614172431630340) (lf 900827138461597726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133052920774802) (lf 14161428530) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 1062957274937262148) (lf 6510288969) (lf 6510288969)) (lf 16443580633)) (node (node (lf 8191210140627843072142) (lf 8265006115321614434320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 81373255860236) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 11140530214) (lf 942183) (lf 942183)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 8855148807692109463576) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 8707601870102859120652) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 1098971775351849002) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 3473751) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234443) (lf 131954281152576) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 1071944682177413140) (lf 1663115) (lf 1663115)) (node (lf 16846250155) (lf 13959299128) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 13087473688) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 122606285062156) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 93469226237994) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507057856721)) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 76974940848136) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827037) (lf 7010528450110397169700) (lf 1827037) (lf 1827037)) (lf 1711436586065756252))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 8265096191712208519192) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940559313576148996) (lf 93467883945996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 8707664940288851722288) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3211625) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 138552693194836) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280788394124) (lf 9002776801278559600660) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175177957) (lf 129755123646526) (lf 16175177957) (lf 16175177957))) (node (node (lf 97316511015049) (lf 11275624488) (lf 97316511015049) (lf 97316511015049)) (node (lf 91882494649641645356941328) (lf 1004400584444756004) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 9002984002601856041108) (lf 1062946279820984368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329169461)) (node (node (lf 119307280490633) (lf 1144037463741677664) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544570687510) (lf 6125057697579801018376) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 8389369941) (lf 9002812838871671652388) (lf 8389369941) (lf 8389369941)) (lf 2089087))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 138549069316126) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893165191) (lf 1062952875548573708) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 104465416306736) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 7822320294045380313118) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 12617678868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194347)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1004407182319927344) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023635) (lf 129753110380600) (lf 2023635) (lf 2023635)) (lf 139104664461493)) (node (node (lf 10551960982613777399830) (lf 123154966773776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1414197357364723738) (lf 12617580552) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 12986944728738600517712) (lf 134151425392676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824421) (lf 123156845821996) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147913) (lf 90169483231246) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 1062947375842525234) (lf 16175145161) (lf 16175145161))) (node (node (lf 9961376916589078724614) (lf 3383707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819194023) (lf 8265069192104676802624) (lf 12819194023) (lf 12819194023)) (node (lf 14027448521) (lf 1062939682751217700) (lf 14027448521) (lf 14027448521)) (lf 62129856946225)) (node (node (lf 99516071190661) (lf 1008913529518686238) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864371) (lf 134154579509304) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368585) (lf 1071984265401319528) (lf 14564368585) (lf 14564368585)) (lf 135256306680024)) (node (node (lf 123705863954585) (lf 86871619387416) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956063) (lf 792721504743063564) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 129753513033766) (lf 1925349) (lf 1925349)) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 8264898033328603856920) (lf 1466531) (lf 1466531)) (node (lf 106115691323553) (lf 6494001588452941152268) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 8707718980185845383210) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053936882281627786) (lf 116561655005256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906513099) (lf 6493992585651732906004) (lf 15906513099) (lf 15906513099)) (node (lf 68727060930667) (lf 16375513144) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361898505) (lf 864780748853870616) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 14966423564) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 936842191719497770) (lf 1990867) (lf 1990867)) (lf 1085498367919390896)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 1098981675319574692) (lf 738678308946083848) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 6567833613938326896676) (lf 1810587) (lf 1810587)) (lf 139105067245805))) (node (node (node (lf 4630618117) (lf 3326257) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 9298167903037351002136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369576645) (lf 7010555458514021908492) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 936845484885475376) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885902347) (lf 3342697) (lf 2885902347) (lf 2885902347)) (node (lf 103915460059301) (lf 139653010145376) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472298741900) (lf 7010555462912068419604) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16175177901) (lf 8707908152260916215888) (lf 16175177901) (lf 16175177901))) (node (node (lf 114908697043081) (lf 12080930868) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686381) (lf 1004407181514620964) (lf 16174686381) (lf 16174686381)) (node (lf 729111) (lf 97867272749106) (lf 729111) (lf 729111)) (lf 16980549875)) (node (node (lf 972861642219094152) (lf 83572547584016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639449) (lf 747672308692598792) (lf 3825639449) (lf 3825639449)) (node (lf 1810645) (lf 1044925280483213348) (lf 1810645) (lf 1810645)) (lf 14093884494345342271550))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999399) (lf 105564391079976) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 127552744914956) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 8707800048277673082928) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1206988890263601156) (lf 3277173) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8707655931444491223180) (lf 9372026940224896368670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 9003074038853966594068) (lf 1712209) (lf 1712209)) (lf 140203907735759)) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827363070096) (lf 14161412144) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1826967) (lf 114361827065936) (lf 1826967) (lf 1826967)) (lf 1040503)) (node (node (lf 105014166282395) (lf 6346391609265000529936) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905971885) (lf 720657313635139596) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 792724797640802342) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178761))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289447) (lf 105565196386356) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 127552879132686) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 8707718984583891894322) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 16040583339) (lf 8855392028460266979400) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595529) (lf 765703206855852070) (lf 132505178595529) (lf 132505178595529)) (lf 62129722695761)) (node (node (lf 810731505810817156) (lf 864783498371137576) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 1728700) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272217) (lf 15839002732) (lf 15101272217) (lf 15101272217)) (lf 8523849851)) (node (node (lf 106113677861009) (lf 105563317338136) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341855) (lf 855771899526365196) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 846773498377797674) (lf 1925351) (lf 1925351)) (lf 3277077)))) (node (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 7822230218754297856024) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624304800) (lf 6567806579146423091212) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443580645) (lf 8707908131370195288106) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 139651399532616) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027366541) (lf 8707601874500905631764) (lf 14027366541) (lf 14027366541)) (node (lf 13429788191944845590572) (lf 13960183888) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 44533509398541) (lf 1008895936929988632) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446953) (lf 122606553661476) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632900) (lf 11409817642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679219)) (node (node (lf 10330573028832560988180) (lf 1008916278633300040) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228325427) (lf 801728703729385480) (lf 4228325427) (lf 4228325427)) (node (lf 1728667) (lf 7674638258362913259556) (lf 1728667) (lf 1728667)) (lf 139104664395965))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 94568603549726) (lf 11342766215) (lf 11342766215)) (node (lf 15369674949) (lf 9002803818478277361676) (lf 15369674949) (lf 15369674949)) (node (lf 15638257863) (lf 11811618864) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 6641584558137745408030) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197556239) (lf 7010564470111323176980) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484269) (lf 129756331606096) (lf 16980484269) (lf 16980484269))) (node (node (lf 97317584773257) (lf 12885450816) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953460881) (lf 1004399485067329574) (lf 12953460881) (lf 12953460881)) (node (lf 974871) (lf 1044932980823097394) (lf 974871) (lf 974871)) (lf 139104664576181)) (node (node (lf 2080595987) (lf 86871082516496) (lf 2080595987) (lf 2080595987)) (node (lf 35737953542169) (lf 8707628889501600137224) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 1062952877159186468) (lf 778319) (lf 778319)) (lf 1148555360443678942))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 131952670539816) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 134149814779916) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 8781695110963702595632) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11610988683) (lf 3187075) (lf 11610988683) (lf 11610988683)) (node (lf 11879669903) (lf 8265096202707324796972) (lf 11879669903) (lf 11879669903)) (node (lf 62128917192783) (lf 765702107344224292) (lf 62128917192783) (lf 62128917192783)) (lf 17114718443)) (node (node (lf 1220629) (lf 878296495940796446) (lf 1220629) (lf 1220629)) (node (lf 98968060313746) (lf 950363986925699122) (lf 98968060313746) (lf 98968060313746)) (node (lf 9076798002143725928598) (lf 936853186835775550) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2023655)) (node (node (lf 105014031999119) (lf 7600833256674315042832) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150149804) (lf 6567707499954620760076) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976446263456) (lf 96768163708966) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326217))) (node (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 123157382692916) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 765699907515662356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 9003074055346641010738) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124972175) (lf 878288798419763216) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040386703) (lf 9371954912317672259668) (lf 16040386703) (lf 16040386703)) (node (lf 16174948553) (lf 103365234393126) (lf 16174948553) (lf 16174948553)) (lf 13577312605488510992464)) (node (node (lf 954862087049461892) (lf 1134999476013858856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11363716797751741530132) (lf 14161526846) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 761931) (lf 747687701855387684) (lf 761931) (lf 761931)) (lf 16980599027)) (node (node (lf 864779649745617040) (lf 123155503644696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114325151) (lf 1098966279404814348) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 8707655929791062081578) (lf 1990891) (lf 1990891)) (lf 3473689))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 7600770210677578252312) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1441187619047669808) (lf 738667308461096972) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8929278100447367282850) (lf 9002812842170206535722) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92918464454791) (lf 3539285) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044931881915941000) (lf 113262583201856) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1663051) (lf 855771900063236116) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1098982770468175928) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892837519) (lf 1135014318145765392) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731369614) (lf 1004380791624548364) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353737) (lf 11141382182) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107185)) (node (node (lf 253975) (lf 1008913530995081268) (lf 253975) (lf 253975)) (node (lf 134702322573477) (lf 6272523563778688778248) (lf 134702322573477) (lf 134702322573477)) (node (lf 614427) (lf 6567806592340562624548) (lf 614427) (lf 614427)) (lf 2072701))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 8855337958876459368472) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 8560054939110678544396) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 134151828045866) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399558) (lf 3195235) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 139651802185806) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906414733) (lf 6567806583544469602324) (lf 15906414733) (lf 15906414733)) (node (lf 139104127639725) (lf 107764890763326) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520417992845) (lf 1144021517937393688) (lf 88520417992845) (lf 88520417992845)) (node (lf 11216124826914660876304) (lf 1004393987374891044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9003002018649834406084) (lf 882802294725836848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 84122774184073) (lf 1008919577168183374) (lf 84122774184073) (lf 84122774184073)) (node (lf 7986421799) (lf 1062937482117349384) (lf 7986421799) (lf 7986421799)) (node (lf 1810525) (lf 801730897383931940) (lf 1810525) (lf 1810525)) (lf 1139548160517701820))) (node (node (node (lf 11074117765) (lf 3277113) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 116558836432926) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 97865930522636) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 8560145030894435418160) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3342703) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511117) (lf 9371720695450234617886) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 1062930883168108564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995278) (lf 134156257230956) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 116010288349232) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023641) (lf 104464342564920) (lf 2023641) (lf 2023641)) (lf 16443547829)) (node (node (lf 86871821664394) (lf 109960827043856) (lf 86871821664394) (lf 86871821664394)) (node (lf 1414164371210584090) (lf 855758700152291336) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 2089183) (lf 127554355527716) (lf 2089183) (lf 2089183)) (lf 3162371))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 57728186064937) (lf 109962706092076) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485861384) (lf 87970460139534) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 130853695766576) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 774698310208405636) (lf 3506557) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243151) (lf 9371900851529957670964) (lf 12819243151) (lf 12819243151)) (node (lf 62127843385361) (lf 855774099891798052) (lf 62127843385361) (lf 62127843385361)) (lf 1974385)) (node (node (lf 99516071190675) (lf 954852741804097566) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 116011227922488) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 13154648132) (lf 6510288921) (lf 6510288921)) (lf 135256306680024)) (node (node (lf 8191210140077751713934) (lf 8855301925681393827856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 738678309214519308) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 12617826342) (lf 843843) (lf 843843)) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 9297870665461944008728) (lf 1351843) (lf 1351843)) (node (lf 175926222979120) (lf 9002749775282748817420) (lf 175926222979120) (lf 175926222979120)) (node (lf 7047258149) (lf 11408965674) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 138551351017536) (lf 15772000427) (lf 15772000427)) (node (lf 15772278987) (lf 1098966279941685268) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 15570108472) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854093) (lf 878288798956634136) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605737) (lf 116007872430092) (lf 35737416605737) (lf 35737416605737)) (node (lf 696403) (lf 103365502828586) (lf 696403) (lf 696403)) (lf 132507057856689)) (node (node (lf 10671546515) (lf 900827140743299136) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460757) (lf 720654014831771656) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 8707628904894762926116) (lf 1810643) (lf 1810643)) (lf 1711436586065690716))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 8855392002071987912728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 6567833600744187363340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 9002812845468741419056) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3228009) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511147) (lf 139652204838996) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062963874826322060) (lf 93468420816916) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132507057823917) (lf 134153170223166) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 13087604776) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686313) (lf 116009483042852) (lf 11879686313) (lf 11879686313)) (node (lf 9003002017000365523092) (lf 1071953479075741744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936101522781798452)) (node (node (lf 119307817394313) (lf 1135039060579942512) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437512784544570589206) (lf 738665109437841416) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 15101305045) (lf 97867541135396) (lf 15101305045) (lf 15101305045)) (lf 14093884496544902529118))) (node (node (node (lf 13221798021) (lf 3522875) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 139648580960286) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 12617613324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040712) (lf 8707746005082144538672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1206973497100812292) (lf 3506545) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130303739076749) (lf 7822347315643144585246) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 104463537258516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735783)) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (node (lf 106114751733905) (lf 950373882396278832) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728663) (lf 134151156957240) (lf 1728663) (lf 1728663)) (lf 139104664330421)) (node (node (lf 10551960982613777399822) (lf 131951059927056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557138605) (lf 127552476479496) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 6494019617145101828134) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 131952938975276) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 93468018163726) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145129) (lf 1098976173398360114) (lf 16175145129) (lf 16175145129))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 9371900858127027437632) (lf 11476983951) (lf 11476983951)) (node (lf 15101206735) (lf 1071946882005975076) (lf 15101206735) (lf 15101206735)) (lf 62129856913489)) (node (node (lf 117108257235077) (lf 1080971123556745246) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 134155384815672) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777877) (lf 1099005863165591656) (lf 1777877) (lf 1777877)) (lf 16510681304)) (node (node (lf 106113677910161) (lf 92369177608216) (lf 106113677910161) (lf 106113677910161)) (node (lf 516127) (lf 801728703997820940) (lf 516127) (lf 516127)) (node (lf 1990885) (lf 130853024677926) (lf 1990885) (lf 1990885)) (lf 3457297)))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 7822194189957278826520) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 8560036924712169029644) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852564549) (lf 104465013653546) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 123158724870216) (lf 1417261) (lf 1417261)) (node (lf 13624713357) (lf 6567779561946705330196) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930605) (lf 936853188714823742) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44533509398543) (lf 878307490654584856) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446957) (lf 950356288330924052) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728659) (lf 1044928582776586282) (lf 1728659) (lf 1728659)) (lf 1085498367650955440)) (node (node (lf 31337759285257) (lf 1080971125838446656) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098981675319574676) (lf 747685508200841224) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056415) (lf 792723698129174564) (lf 2056415) (lf 2056415)) (lf 139105067245757))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 9298239960631389061144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495621) (lf 7231916387398939181068) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 1044931877552980016) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 95119232770189) (lf 138554572243056) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 8707655917696434176020) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8781695128555888640080) (lf 16980484325) (lf 16980484325))) (node (node (lf 97317584773261) (lf 13087703092) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953460905) (lf 1098994318561935396) (lf 12953460905) (lf 12953460905)) (node (lf 778263) (lf 103366039699506) (lf 778263) (lf 778263)) (lf 16443662549)) (node (node (lf 972865490711134344) (lf 7379382255796850196496) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362543145) (lf 8560036922513145774088) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 1062939679261130788) (lf 16980353237) (lf 16980353237)) (lf 115457101795695841518534718))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 113260972589096) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 9003074034455920082956) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960348811304) (lf 8781587024572645507120) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1206988890464952324) (lf 3342709) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8707709976289488486540) (lf 8265006128515753967656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 129752305074196) (lf 53331750412361) (lf 53331750412361)) (lf 17114734831)) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 14966718512) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 127555966599272) (lf 2023623) (lf 2023623)) (lf 974951)) (node (node (lf 88521357582479) (lf 7084306408210998558736) (lf 88521357582479) (lf 88521357582479)) (node (lf 105565801316524) (lf 6051198665889813790732) (lf 105565801316524) (lf 105565801316524)) (node (lf 1013431976714764496) (lf 7010555472807673069606) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211529))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 129751902421006) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 104465550524466) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040419471) (lf 9371900862525073948744) (lf 16040419471) (lf 16040419471)) (node (lf 114912858284177) (lf 792724804620124198) (lf 114912858284177) (lf 114912858284177)) (lf 62129722695729)) (node (node (lf 954846693886673028) (lf 954855490918711336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864357) (lf 1540191) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777865) (lf 15973220462) (lf 1777865) (lf 1777865)) (lf 1024123)) (node (node (lf 123705863905425) (lf 109961363914776) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575583) (lf 882793497290637324) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 7010555475006696325162) (lf 1990887) (lf 1990887)) (lf 3326229)))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 7379562404179991855128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624206496) (lf 765688906225369100) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241477) (lf 127554758180906) (lf 15638241477) (lf 15638241477))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 116562057658446) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906611409) (lf 9002749779680795328532) (lf 15906611409) (lf 15906611409)) (node (lf 139104396091627) (lf 15570796648) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398537) (lf 1008913529116033048) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695639569) (lf 122606956314666) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762089264516544363790356) (lf 801737501433020464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 84628054252196339615170568) (lf 1008916280780783688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825623079) (lf 87970057486344) (lf 3825623079) (lf 3825623079)) (node (lf 2056395) (lf 8560081973902582349860) (lf 2056395) (lf 2056395)) (lf 139104127525053))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 98966650126366) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 96766418878476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1062952877964492848) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 6641602572536254922782) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 8707664924895688933396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 8781713156148537688168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114909770817673) (lf 13087801408) (lf 114909770817673) (lf 114909770817673)) (node (lf 16174817457) (lf 122606687027238) (lf 16174817457) (lf 16174817457)) (node (lf 103367511432038938879508502) (lf 1062947379332612146) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549861)) (node (node (lf 253979) (lf 92368640737296) (lf 253979) (lf 253979)) (node (lf 31339638497305) (lf 792708304966385672) (lf 31339638497305) (lf 31339638497305)) (node (lf 1040479) (lf 12617809956) (lf 1040479) (lf 1040479)) (lf 1148555360443547838))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 138549740404776) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877828) (lf 720657313769357326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257865) (lf 127555160834096) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468651) (lf 7822320306140008218676) (lf 16040468651) (lf 16040468651)) (node (lf 53331750412305) (lf 792723705108496420) (lf 53331750412305) (lf 53331750412305)) (lf 140203773452495)) (node (node (lf 46732801122323) (lf 810737553727979550) (lf 46732801122323) (lf 46732801122323)) (node (lf 133052988022946) (lf 1004407182454145074) (lf 133052988022946) (lf 133052988022946)) (node (lf 6510288981) (lf 1062953976402378814) (lf 6510288981) (lf 6510288981)) (lf 17114783987)) (node (node (lf 8191075032088930599054) (lf 8264916043329066860560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135012671898681516) (lf 666609714423037964) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 801731996895559718) (lf 843877) (lf 843877)) (lf 3178765))) (node (node (node (lf 79791760605869319544422404) (lf 3293521) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 131953475846196) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 792721505279934484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 129754318340146) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892722831) (lf 878296495001272336) (lf 13892722831) (lf 13892722831)) (node (lf 16040583311) (lf 9372026969911710318676) (lf 16040583311) (lf 16040583311)) (node (lf 14027399313) (lf 936839992696242214) (lf 14027399313) (lf 14027399313)) (lf 13577312605488510795824)) (node (node (lf 954862087250813060) (lf 1144021519011135528) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996995749) (lf 14966833214) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007709) (lf 7674593222366639472676) (lf 1007709) (lf 1007709)) (lf 16980599019)) (node (node (lf 1008894837821472912) (lf 131951596797976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139650863194270) (lf 10738565132) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925315) (lf 9002803834970951778346) (lf 1925315) (lf 1925315)) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p29983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4774502b8c7e19d2814cecd0049134627c84d0a04f1dd47d350258b6214042eb501d8cc6407430350238a76066a810c5c30ae63e5280fc0750335407634f877f0f41406e3108230a01b1dd48068ed2a03316dc295501781fe3ba27efc0fb040d200e429885b11da2284401889f1fbe07327d2cfa50306228c0e6880d90be203280ac5b10a061762805c3b9201520fe46d883ea027226c808c8db0ff5403e3ae87590c0d40360dc8fa6a0171de47c5500990a6216c47688a11006227c0e685810ba1401e7b981cc9f170fac7c58fa89edf3dbc475440790a6101a802c5c707f607842d187be9f833f0440150038f061e0430350018a2a1e0439245918a2216427ffc0fd09993ff628885b50a553fee288852a8a4f10cc2934ff989e612242564ff7830e3e6a7fac5ab0b76214c44b88e10816174c37c878e9fe7186c35f4ff1890e12ca7f7c5110a4d3fb6450889e9fd705541ae4fe9830a06727f3c1831f3502a62e383fd0dae1f0a053c0a7001202a27f2c3b908113e063318f809fc7200c4768fe190a6102a3e8c6390c361f427efc5350ba13f7607481229fb739cc6df83691d053f66325876e9faf0d647394fd58dba1b843034fd38e721d1c3034fd18dae1ef27e5c75b0b8e1cd439f877b1f953f3e30e87509f9b1ddc3c64fcb8f7a3f2636486cf0c0d3f1e2dd8ed5112e23b44018ed29f8b15ec0d94fc3876a0eb27c4c5bf1f113f0647688969f7f1d4c3b74f898ba2225c476880311d63e22471c5bf11c53ef60e280f303bd210e42f88429f773b547dcc409113e228442d4f8d8b523e327dbc5770cda1dba7dac8971f6723b44754fb18cda1c627d7c7751daa225c47688eb1f4d3eb62dc86b10f4d3eae3ba8fa98b7e1d541f587b09f1b05847c64fa78b7e1d541fa87b09f4b159c2e84fa38f623e2e47588ed10a61022471c5ab1ed63e2c471853311ca22642e84fa1837e1ddc2e0818706b20fbc1e5884b11ca20140e64f9f8eaa0fac7c54f878b863e1a7cec8e511c53e6e2e083e5037e07327ccc8991da93e5e44288a111ce1e327cac5b10bb53e4e3bb8f918f1a3e3e7758ed49f0b15ec7c24f8d8a1e157c29088831da93e2e2df87751ed61ec447188e511dd3e260e6853d0f613e1e2b98f769f0b07ac0c581b29f071e342e88eeb9dd6238a7c0c75b0b8e196c30387830d921ef27bfc0eb02453df628887450d12181a7bdc7350e7e181a7bcc85b1dae202e450880a9eef16cc2ed4f758ab61daa7b9c4091ee3200c7b7c8ed10a53db62e3875b0f7d3dae3ba878c9ed31d6c7b3c7491ecb15bc3b5421f8076087a40cc5b5086614a2323c07d103223743ea46458c8e19142ae406d8422191c03647ff91421ffa7b1c40107b53d8610980bd05760a527afc12901cd3d7634280bd057e0a52791cf2310210e2610a83889eb719f47ac438982aa0e241b14f5981620a2a7abc5770ce61db2218c423086121a644a88689eab3c844074f53893212a42d243df8f360f7a7a8c1551e9f01140ba4f4d8cf61a727a5c44900493d2605780d4885f108c28d842e9e8f204479183249d9708547654f45815a043c0664f438c3a19d246bc04d0a4a05f2422c4690ce91f46381867480db01b412047718fa2235a3b4c7690a8e1dc2411c845104522be46c88ae8fc3237c3f04f418b721e923e3c8270f9a3c02003c7c7000d3cfe08783228f971f2c0034f3d8c4e1afa469c8d31e77236445d4f399e3e0caa79bc4230c2e146c2184f35841e012c1c58236900315b429547d383421f4c40047ab8b3e12c23d1c7a30b261eaa799c0690ab93cc6036855c9e5f18e433a4f2d90ce235646288d49e573c8c45c4f298e3a1f3e43387cf11aa1cc2793c20f008e0b3411747c98cf608343e44f258fc23c8e46f882e8f9302bc3e44f03841e3c0a3e4c69b116e1f24411828a917f1f4445f4f2191ba2062454c20f009e18b411a481d87620c923e6c7cd10391a0e2f487d111511a0634086830b493c7e40c88dd10593c2e1078f0a9e3b206c412c8df1049211646e88449e3712d43ef4f19884a013c316843e8b2315bc29644b591ba208a029c053048112be25a8591095d3c5e24684b09e2b22f43f2c8950fc93c4e3f18f1191b22192787c20f009e18b4119481391761a3e46c88128447185401b8222818f1a3c06382949e1b05541b1c71f06c53c2e315871f06c6003411b4f098fbe0352783c69b1e0b208c46e88b69e070d741af800d0bde08da780c20d00b208ea77fc7ed1dfb23b44014efb80ae18c411d4871919a21c277cc5c30ae6176a77bc5c309de12242664473817a0ac4073446988e611a42ae4ef58d121b92779cedd03ce12160e2802488ff12142a2847e8d131a2434385a49de315e40da4eef8af206da441c8990cb3239444146578cb2177c32b4eed838a0322775c8e51131124624884d28a6f14f429b87b09dd31714222848909da133227dc5c309f616c42eb4ee7891212aa5d9cbb3177e09545e14ee58342200c47687f89dc715ec0db4ee18f6206e640588a111e906c60dc85490361031606282949dbf18bc33e86c69dbb063c0e181e68d731a9435b86068d4f1a9c35c86069db70ec41f1835907593b661ac837c9daf0fa47694ed58b76157c2d485d09da7061c0e64ed18b7613a42b385d49d9f159c2e64ecd817602fc2d24ecb82aa0d82764c209043d) (ReplayFast.packedGroup 6 0x117e3b6842b0c96117a7c8c69309613df624a85a49eb316c42eb4f29902a1f9406b4f0d888a11ea5a8c56f16a13bee1dd90ce9de700fc02185289db310f47f74b518b5e175a5a7c6930f1d27865a88b4e91db196c80e48e58e6e3df246fc5bd21a123762b890c091b715ec07b48d98b563e42468c5bb2011200e2dd8802919b0db479440538422014a463c5c91de51f2615187c8918b0ec476c48c1861e2782268c5c509a1087e30c821e9173082c7ac48b58c2610c2450c3811e19217e12b8efa8447082411141cf8b82073a2eac5bb0ba908ee105823a85170834145442d884610b210ec209043913062de84c08a43143c290451d8a1e14722e9c5bb0ba51ec62df87b083a717040e941cb8b82072a0e8c5c103a11ece2df87b28f5f16fc3d747b78b7e1eda263c5bd098d13162de84c4897f16f425f44c38b7a130a110c2090441086e104821a909f217c427483990be20e2447c8a1111d1f6646c87d89123237c44847cb91be1f2a453c8df11a1218e46f88628fe7237c3f9481191be2042452c8df11711fbe46687ee9117236c445488d91ca2232424c8ed1091214642888c6912b214445a486b90a221aa43fc89510fd1fae44a87ea8fb722543ed4847918a211a3fac8c50fe917a646e85e8800f2374003489391ba23023f4c8dd0fd117a645285e89123229c2f4458b9126162a446c8910b1514fe446853e9117222c29f488f911e14fa7d1c779037e3e8a2e6c5bb0b9943860c381cd8b8207322e7c5bb0b9d149e2b685b50a4d437e0c581e08f6b16fc3da4ed78b823b5a80ac5c3202943763bd906e9fd708547f54f3780723cda7adc20d1eb50d8e10a83629e170e1c78544918b8a124211bc20f046d08d61078234887f109421f47258a2a1c92062c2130189056e28b815a8463083c1184233841e08ca117c20f045d090610882408bb7170c2ed45d98b8617622ebc5c30bad14be288852e8a531444294452d8a2214b2266c5c5099917762e185dc889f109c227429584260a52267c5c5099d132e2e284ca89a7171426947c58b8e1f123dec5c70f791f062e387c086cb08541b24361842a0d821aec21506b90d7e10a835e83cb17240f241df8b92077a0f0c5c903c1078e2e481e28f7f171c3df47c38b8e1f0a7b6c77b1ed940063af90009ebb084c7ae40c78426031a76ec5c91db9436e3258768a1b31dac3b490690eb2407286bc7830f021b3c7c08fd30ed1079e2e481e6a1ab111c2ae50d38a36067a868c1cb0b0e130227bc44509ee120a867c1851d9f159c2dd81a120263b3a866c4890961432e2bb90c98cda1d9a863c03d013d431609f80a68d3f1a7c82050c390962012860c1b3036e05a48264fbd8b923ef227dc57709f53cee34d88659e76219285fc55b0edd221644288e69f2b170c7ca50258b86409285ec6210ce93e0e2dd8f8281ef1d6c3b5876f0e723e02079c0f301ee00922e8c5bb0ba142ee28181fca17317040c181cca16f135c843501b841e406a85ac77b0b8e1d6c3de86dd0dc23dec3b54f798b820f947bc50b38efe1df4303486f91b621ba83ed07d0ed142c620290afa0e20682856c6ab0d3e181a855c77b1fa142363bd908c91d723b42df88eb0f613dde2e18f76a11b171c36b908c9fa3171c7e850a98a0a4242853c7430ed542963bd90a38b8e1d6c7e850a18af61daa5a7cb4f1bb201b42ae509f912e427647688eb212f1de42df83f1212d3e267c4909b8a6a14cc77050998b7e173444b88ed11d6425e3aa87b0a12b1d0c3b450938d621e8a848c1e9031617241a080fb0292077c042808f03861212847c5c70daa1ef42ab80ff09a13ffe2e4844509ee3ffa295c5710a5542361fe87c0a1170384012451f8a1e147a832c5c90b6615d40f685da8ff741943fd4f799ef21032844c8c90e01421e2218464a03315bc80c5085876e0c742065083841e0e52840c76f0c7a157283cc75b0ed50e5e1ca9079072d41fe1db840c9f4b17047d2452b8e9e14aa83ec7030f453b4e2e083f51da541ee1358bb0a0f3012c119507790e21ff2832c8db20c9221645088848fe3217c3f8487591da21d283ac6890c721b924f0c31d063627820d1c03d01cd06660d18535033141be2e3906ea0e70674838d01110ad406628890188a4f144429348198a22206221ac435095d41be36b87c0919723344654f758a923dd2836c5b920d71ac43d050698eba196c3b350678b721e82832c857081d200628885b70e9e200280cc7412031418e5e08dd70492366a295c5110b6e14aa830c18b0b9207a40ef81b7036603cc8304bb39bb609ac5d9506182ce413244fc89f1142216c20750078b82401a82fc5110a5541761f2818308123dc47cd505b9f3a215282cc7791f470fcc770c5bf1dc105ce2df8fa282d705cc0b58024a0af16dc3d4505589121692829c73b0c0d40c62dd85ab0eea40c2770cee1039941467b7840aa09f026477747898dd21e22826c08f010a0092825c353084141263bb8f96a08f06fc41ec3ad079620f4425c8e5109520ee476883aa08b1b7482050438886222647688890a7d41063af87610c0d40fe1f48f739ee63fda81ec5891f4d217642f885ca07723cc43cc8cd10f140e63588505096140de03a81a0a06b0c84207500d8b820fd4806503387a21082818c7b11f6a1742817c3e3081114ae0b8852a8b9b159427185cca05b)) (q (ReplayFast.packedGroup 6 0x1e40cd51c58aee19b423d50d78eb61efc86b87c2a343186c3d1514b87f63db2883c10709a5424e88386549e7b041c8a544678d0a3cf20cec467033a285c5374fcba23e131250bc573204906762338a65234229bc53589f1142e061449989311f9629cc3aa83f121260674531509387a241f63a190929f971dec7e5875b1eda1ef4209907ca38713c438a51c19daa0eb681e8896833b05841da8359033a0eb441d87f8a37f13c426751bd80c2431a8ddc4290b4946862338a6f14e229b453589f1142e468453991b98eaa0fc481851a18eb646840548a3ca3431ddc3ad85bb0b52143c4998931037e45044028efd0cb2223444b912d090e2b7453184d51f6e03dc533854509ae1e24534519d8dae1f0a8cac07702452b762d485ce8f131b54265446794ca119c4f887890b6607cc51e8933126215cc56e8a7322bb060c3aa8fa295bb1dec3ad8f6d0f7a104c83c876f0f4e1cfc39a863923411e26532846714d607cc0fd8a7113e2158c51e89c109f6299c273807515ba1e245394add8ae61d6c3b7864b2282201c43784650b62110c2eb84ef14d1119e5368a65233a2b7450b846713e12f468ae914088cf29ac53385a91daa138c0c2889711364654437901100ea464c0cd910b14a2057453183d10e861da41cd864b04fa119c5e851b18cd61da28ced19d14d91e263ba81830b5a44d40df83f3100a201c4058ee11f3a21bc80888f50a72066c3d9846108ca146c3c4519d95ba46c42a48547142e29945358a7114ce3b5445187f11136404443788991f3a225c7d984e30b5227c48ca810b03fe467403a83fb0f7e1dcc2d181e701d2048c3c6878f0dee119a8dbc72d1f9946d61fc86e30f8546c65388a6b142e2b748d88a66a36718e480151b193e23b5444c8659225a298c44b8fb309c616a4499893114ca4654085919303fe29448ce875b20f20fec3b787bf0e8e198480151959dfa45048ca51af8f7e1f0c83c876f0f061e0431c861d0c0d46b680187bca3573b548d2c3ef037e225c77e90e095bb15dc5368add234a29ac76a88971f6646727c4c1bf07e61de47c451a9808e08da115c22b0505469e11e8280a34b285c53689f1234a29ac2d48ed511321964290816114c61d0c83c51a58e4e41e28d1c623234319fc303519f87f21efa56eca6b14e22b744f8519b9e2610b289dc0eb2276130a56ecadd14d94666339876e95bb2b742d68a171daa13a444b889911363ecc32c9011030a467c28e919b085629cc8cc875b07761dbc3398a50a33f1c9c3b5875b233b425c53951998342464c038919914a1465e07581ca95bb285c5368ed5113219644f88add225a298a56eca6d15ba465c532519b8eea3e742d6878ca26b06fc89a5197a32a0eec7d78a510ce645845394add94da3b5444d901114ca46540c181a100e2226432c85ad15ba14742159197233319cc88c519794a23b5444d901114ca46540c181a11d2a1d1c8cb8e3d082e3a0a8cbc25b049e09a46dd8de51d1e4026119863f0012090256ec72720122b728cac9c103de28f256eca510e4e06140ce81a102ba146c7458f0f073636ec20b8a1984b638f250bca19142e159c56e4a198ac6157c50c519380e63bea8c8c86b102d1b7e03985ab1df51b6e36f86db0c0d46263de87bf0d820f848c484c4a31f113c2ae518d8aea3e528c5c1871f45462643d880d039d409e0c39027230f1d5444588f0a30b3b34073406980d2113a474c1870395213e1e5884f11d1460e7f685d0a3030634051517f8172039a222c445099545f635c917ba1661e828bccfed0ba545de044818d22911a7e355869ea2eb1ac42828718a2e7156c0d951718b4212c28b7c66f212945b6314843ea2d703ac0e751698af6459e337876ea2cb079c080c101020a00928b1c0e921ef13c424490f6a17f42fc8a44ee789e23b9a8b0c75b0edd134636c84d0a2bf08f4037515d9f82173a8adc097036145663bd91578eb61ef28aac097036d45462e485570a9645428a9c4c502261c028a8c7c503aa16928a7c75521dd45363358606a297122426951498af606d28a3c55b036d451643c889ca287062c0db514187de06fc870513f8eb20d7a89ec6c3098a130c29d913b8b0e072a89cc6e10dba3dea89bc55709a544d61f990b8911f16fc0c28755111e23d43d75133897e40ec3d74877a02221da898c55b03c144be3378768a047110c075887710de1192233c46708ca146c811512d8b5a05843968520a2571d047f751298b3e12ca893c05d0141449600a8174a24723c40c2888aa2431efc3de83e10d820744261911f90f2202288ed0b30b49446e3ba87aea23312042ab876ea22f01140735115891612aa889c5850f5d44462c487b0a07b3bf47d9903d1da51b2e303848f0d96132a887c6790c16194c34d88a5115943fe01f80a091bf006c0ba4877900e21dc46f4fa787ea43fc7d3510d8d261bfa885c185076a0682884c48d0959441e44888aca20b188c3b651038b6643f2880c573202943fe47a880b03a143f62b985d6a1f703fc26750f981fe052287bc6d9099d43d63cc85a4a1e73ed42e850f1831e0092877c7750f6143b62d084d2a1d70ff47b650e9911623c43db50e78912132a2eec5730bb943962c384c09107173c441852082b7063c0ad50e38d1e3b22868c68b0529433e027862d046d430636a901d8ef61ef2804c6730ed1) (ReplayFast.packedGroup 6 0x109c3c451c5884a109c8e2530d84f64bba985c1bf10714c262b78528907320e40e65307844a0d0c14353058e864c0e2bd9078a60316bc29443c98a4a10fa1e3c3c90b120f1a8a6c66122991a1e31c86870c0d4bfe2b987938eb646ba3c5c78b0afe1e4a97ec09d0ce60a1a97dc5ab075a174a97cc57f0b123e9297bc3e1241d4bd604391a68da71b4c3668606a5e709ec1194f1f80b23c7a42fc20b10bd46f609991bca5e304d4073526b84260a542ff8024964b08145924b21808e49aa58fcb1d16420a6458f52ef8c424bb60238232a5b7170c2aa85c90a864b6c0d94b45871e1daa58acb57162a0a6c5a252eb837e42e2974c62104fa4b9e0208232a5b309dc96c52e58fb6205294dc29b25354b8e3878354a5c30fc455752df8c86090296ec47901454b6e101813103694b2631f82409693018402e830496532de41e78b290b8e172459fc3e3167b0fc41f78aca96530f3c9644b27964e2d24594824716792c9e96d8b2704b22cfa96dc24d048a2cc23e4c6130f914b6631f92d780c2090296ac67b05154b4e33c869aa5a312ec76f52cf807e028a791cf231e7d462e3aa918aa59b3d5495d52cb8b563e22964cb7f0b8e17241ff52c780ae4ada962c0b105154b0e33e828aa5831bc495fc62f0ca54af608f8326a577016495b52b980b208ea95bc63304754ad63548606a5670164318823aa563225c56e52af8ede1dac32d8fd295bb157c56e52ad8b86172410152ab8476194c954c89510414a9e0589299a5320c8a952c5750bb54a8e2bd876ea54300d42168f13019d4a7e0168ec89027185494e88130d354a6e057929aa53b00cc764529b8cfa0c9c94cc82505154a5602c9294a52f0c9c79280d0a52b18c478fc3271e3e08ea949c5df0bc61a6a948c86b0fb947f6057828a83bb0fdc0ee50158aea07dc80a41dd83de47f20ebc1dd03ae107a947c37506d63652946d28d06ea0dac6d5528d9b6e0dbc7365273992233cc1ba8d50a257017c0d392728da315bc2db912a88971b4422584caa23b16e488e528b88ea187c021843ea513159426b85cea50f054c0608024a50b159491652838aca1752940c5310a76173c7e081cca4ff1374361927f0f5e14cc29c85cf228a12fa93fc8f311ea21e47f684bf0a62173a93ecfb90ba136662b284e3110d35ce6198d99055638fa6b6c66b0ed934be6b98d2f0dee35b293dc2b9247949e6007801d01cd49de31286290f4549d67208dbf054a313a939c03f014949c61cd926f82aa0d926c5d26f1b1630841508c089b170a8c6c5526f989a36f414f8e10a4db002400a8176a4d7189c11952698686106a441c55f1105499e1e28e12a4cb1fc4451526383d6078241cc55f1071498627785d69eef07e47bb525f8c5608c26c5c2ab1b154976023822ea4b702f486852598d163d8292bc3591ce137a673b839f1bd1310614c829d0536369c73691d7188149567669116a4a738c471e836d06d60da47348cb923ca3692928c20f0426364a6e4cd911b920a746d1524f9b4a30441548dcaa49b0f1468e524b9aa249261b48cf2a48f031c3459245818a169270bce171c9a0a6414e829b1b863ab48eb8c52a4870ea46f24e6f9a8e0da46734dad84f208ba660ccc11b5a38b414c8daa9b5b0a741508d949b0f006c0be4cc19c0a37c41538d86992f39bc6608dad06f2325a660c37706ea3302737ce6f19760dec6d35241a482301414c8c2ea4830a7c14d8d94a47f30746f882a51b0d48f63138230a47701140be474ba25a3b22355c5b70d561d2c3d05239898648de2be85cea46b012c29752338096013c2945231875a1742917c583097d48b62d585ce8b83202443c88070b8203ac221888b0b0613022c2c585097d489e7f792271ff548ae35387a6a4533fec7f78155244f01340ba481987de3a622b6c56d1031489602280490a5103ce90680f2a44742cc3d340f381e6410690681e503c6064424240f9a0821f0a07ac0f501f20092910c091010e00928ebc04723ad487e80190458f7e41143e04ecf89ca3b3a90ec5670ba1486e26e8886a3f707bc8fd52198ef2221a90bc59f095548562a485590901484e1538d8ca42348341ae51ed813647b2907c755206148360e1818f03c1482e8c8842ca41314240a5415b8386056a903c5b9240b1af43d352038ca601f43ed88b2a403070c2d251ff8b3e1f02878c19121e147f607d81e2a3f70fdc8fcc0fb03c947de8fb85db0a8e152480251f78b2a164c1fd913123eb0fec3df504387ee07922dec5bd208541663aa9058a3e73f2c0e951f187f21f0a7cbcf970a4147be61e829f1bfd44b634787e2a093158c2d6872d209244b28f6c6710a1211fa8f5c5490bb547a68f491ed23d637d28f6c299054a30828f5c29f186547a66cc8d8b053630228f3c299054a30aa8f2c04b23c718ac11b51e18d660b4a767c0751d9d43a622190e8a3bf15fc2e84fb58f6a3ed42e7447788ee11ac2ae51dd8c7a18ec2ae51a18c3a46828edc20d0532087a8ecc755110f221c2e751d78c4e0b3c11b51d5a0261742442c8851ed5474e7f685ce9087210c47b51d1a13a2382412c825105d473e27485d2a39b0fa40c388d10811472e45f869aa3931d6c0544ee78d623b9a475c7b70d821c42443c8eb112d20e67e08adc82ff16e435884aa82f305fc006817886fb1484443883906f9471e0838ee88337))) (q (q (ReplayFast.packedGroup 6 0x10f68f1843d046d505e3ba878e9ed71c9c7b554158a2e14541b054138dc6500a21ac4ff086950463da85390b0947362b383b92399503e77482eb08894bd619c92f4a80b01cca02540d89d2464a85ccfed101648742c090b89dc3159c0c183f50eaa48c497c85811dc1502e3aa8ee09ffb15bc7fe5179a2f223d277dc0791df550161dd81a0a1cb198c3b44ae590ea3bf407581d1039e14ec8724ae195c2137457240c9891a03228ddc51323752bae27485d493c750144f184e915d5502625984af09121432a03cd931b960a8c608540589ca138c4f353558b563daa778c21526a9022e0458ef0a80703fc27984cf8912133aa00c6bd0f514ffe3bb85ab13723bae775878e8feb1fd4433451d8b5214729fec7770d2e1e3a9fdc315063629429fcc09d1de146fe24491bea0ab171482a534189124d0289ec0eb22794fde2518499099548e6216923790c622b28a2c0eb2275443624484ed088a12c4360910ca27744ec29d84c4888b12242768444824701d409144c190123bf443c8897246e13023dec7bd0f7e1b041f09239039e16042c385cf228a130a9fac0eb039648e64048efd10f2225c91c53f3827204dc38c50398b7240e29dbc339276d40a62a7818d20514fc60dc81d2a28f151c8a353ef8d862a1a9f6c77b1f594fae007802102e94fa604d834514494f9e42583cca7cb00342f78360a7c733cc1228d06a7c30554025817c879301341e453df862e102a9eec2ab1a594f6e401840aa7b3138c2ea4667850a0a043338236a7af18b421f53d590a220829e9d18310b54d3e2dc80e30d7a4d3a9e8c04b045d4f3e26b8838a79b2eac67982491a0d01462bc816f00a14f2e1a086d70d62141438a53c9900610229e3cfb90ba94f1612792c6a7872a0c0b08aae944b13fc51250578e9e415a9e0c77b20d9134607f84d090e321c4843406780ce0902312c6250c463fba9dfc87b101a072a9dec33302854eee1f78fa4a7731a1406253b781ea050a9dac693261e0a8c1548df2a73316b49cc40918122050a7d2c5ab1f49430e86183cca76714140a553b1812605b40d853af9dfe048a9d6c1bf0f814eae28284ae887b10f429753a98a0a051a9a7c48909e612c29a6c85d0815276e190840a918323049a7934d13b54e9e0df916a9fc70c54205443b93e208944f7405188763bcc912923300a13e467f181cc8f1712242798f910f15416e2d68fcc944b038c0a5478d8eee416c3c64761864203ac3b045d989de17624dcc5ab0ba126de4db84e109ce28924dbc9b709b226e24ddca271452136c4dd53a59a662eac12d8cf2881f0c7420753a3987e2f140868c7095b70c6c56d53a19cee333c1b78dc28e7b1d3439e8606a73f1f343f14ed79dfa3b5a7a5c4271e954e763f087d6a737215c2064fc99f921ef29ccc1610e594e5e14c8dbe8c8f217c02b8646a72b0c3c2074af387ca0fcc5795393808e4daa427c84f1f994e463218284a71f19141204eb58c0617fc2148eb4a71b09e49765209813248229c5c0751755162e445858aa713012c11a538780964db2938d27107294e1606385a4a7071a1414a5381841e084c168537f844a0b429bec33708314dee1a58420833f01e40cf537981d613029bbc05d013d4dd69ba8d4ca5db18ac16192eca6eb322c0cb8ba6a6e7060c8cb53718a8616929b7c33108314db63138236a6d718ac11a536989f2133a9b3c77b0f4d43ee27c86d921f54d960618308a6c73bac7e6475f8ebe46729b0c34b08354d7e3518606a6bb0fe48ce534189ea4d029adc3f908354d663ba8886a6af0cc420d5355841e0e4a9a9c62b0f5148661f99218a6a3060c7d1505ba0b6102a9a7c8c1062a29429a6c31d062e29429a5c65d0cce400a9a4c2950bda08da70cc4270a26157206cc0d901be00926e4cdc91c320a9c14c8e209c33398c1508dfe987b30f428d8bda9bf337e4154829b1c3137e672782a31bf145ce2a0854f0365457e2a39172889311248af50f9868213e487c5347a47a08c431587a0a68b017401e80a2a68723bc42583ca810725144a38024810302040008082a6831b64222533f87360e4c38f83648923040c24851eb83c607942ca91eaa67b1b0c89946018bf6084410986010dca0c0a409c2ab10254a5612892949f4f061c7d3533b853647f2934c3cf24d1220e2d48882a66b171c99a462987a24cc21e4c629079146f613991bca4c316c493052638316498a6d6c0411b594c862b99078843f082410f48b5806a22d2450c21511414c062b593009eef15d47bb51f783e647da8f2c39123c9161636185850f651f061e5884d1096202c47793208ec33f8c0e7475f8ec21d7c8018fc90f814ce626b8443097d4cde0f4818b036e3ef482653358a26109c2bd875b0ab949fe3bc927ea6670fe47b653318e861e8a997c55b0ed94cb607f84d29f2f154c2d2472d8e5a3e5a8e9d1d311cd4cae2b585af1fdd4ca61e78420a64f1d6c951532587f2107a75bc4ff26213ad63c285a499933ad472986ed1d6d327e64b8cc906d2327a991c2790465485628493109ddf48547775321837e0fcc98fc7b10a7a073298ec3d30692108298dc011003e039c282817ea6334c5c70582a71be54c5e14c82a11c7145ae1f9916aa62b13c40bf531389aa05fe212842902fd4c462128427013215e423e478989f21e22987cc3118920a7460f47898852) (ReplayFast.packedGroup 6 0x491606386852489539e1e8874f16a24caca72c49b0f45538e1f58f6f081953861b48e7ca9bf00cca6ec67b015e035456ccf1b0515279e13f81b083a717040e949d7837e213a460c8c114ca279c56c831913ad279e188831313cd392e7238e4b0dd23922a6dcf1301a95366a6c8cde9b0b0a8c6c254d99a120a7c5f65029831240a231dc63b23ba11a42b7843e825304dc09481dea9af15bc2db94aca9ab3a0c6df82471bcd3b362dc8ecca9a700341b254d184f6406a8f9c44309b603ac8f954cfa546187498154cd8af64662a65d2370ca953261608daca98f1854155929ca98b159c81845d98b621762a61c6290e865294a565287a50e07923e0c779037e0fcc3e054c18ef20fc49a154bf866210829a1c3592686425aa5ece89082238f2a5dc6b3221952e69e9840aa30714cc8c154b787824172a5ac3ed081640f442954b38eea52aaa58c5ab0ace4f4ca4154af87b23a0a89cc3f925fd213e3bb8359109d40763ad91392039477e8a0877722233bf47fa48d1a3be453a401c85311a2200c7d98533222152b63d287690ed618ec85954ab87723e2a7b7cf6f212d52a61508e12a1370eb484d53c7877a159c9e354a785d6079a356c6ad0c0d52963a394a38c361da2a50c0dd01ca00927efc1e11fbe079a3e3c7c71171527e3ad87c28e67185c399549d8cbe1f12962c61f087d3cb633d92c48f9f115c21647338a3610bc796873289d7146c3e7842e878b1bac1e2422386de088a1e2c4bb09d5088e111867b0542203c25a83c5051602c4634549b86de0dcc67852cd8d6a12ba3b8c7710e6101ae036824100d61572110d2cd0441088e1508222a93318cc1228f1ea92f039c05d81dea92b004c00580a2a9270ae497454918dda4b4aa47c6eb25a5334601b803b19a111ce099803d08e54b9601792e500f95236005828d0465522e410882b291308ec002828aa90f356c6b19485882234caa41c3b9205d3fa61dc8fe8a90307dc95250378ad240da7dec0fd09f23ef2884c755030e20f60df877906b220f27a5c1c303bd11f60fc92a480a302642bc85b5086615b427f805108fa05a47a580db221146060d99181036149366b1924d1a8551fe16692eea8fb0a847a647f582ca1fd42184cc399860dd41b78e709987332c1b48cc2a8f7053c0b15479992251de1b78d42a8eb36fc666836f1ce551ce5e6845b1d3551c637886f71d8951be0a981c6a8db083c1088280a8d70fbc49552e5a5ca087a9dfc6e5060d49960fa80990361048693281209b7b4efc6de5291a52210b269acd471a1a0f1469a546991ce3fb456e500583d6062c3ad9004a50f15ec0db81b300ba00fc94354678082519631082349a4b34941d48d1ea8c7456c04b8f350501518628b851102f9517e1fb841ea1eb1e7c87a5389831607ac82150538e3e0d7a826c18b23f53ef60c58fbd03be05240e1904c91d306fc47446ab8b6e1aac82987a087230e449c4545d80aa00a4086807ca8b7182c318845d0dea194aa2cc60d288e217aa2bc863103535ce26f9436981335cc6045365a6ca0a5282fc57120bd1a363468294a8ab061c985545389aa20e2a28c3590766377a872c75d0eb2181c7bd90e4a89f4c243a8544d86fe0ad4a22836100364d22a25c25d25395126030826f014936d66cb8db504a235f26deccdf19c6099c6754c9999320dcc6dc4d739b7a35cc1528c4c9b7b0aac1538c32981336f46048d72a77f4efc12e82591a954efe69582611a414cc6322918e875f1d541d75121866a444e3698710a21b0f549984f0d89da3c3276ecee901d20c848864cd99192233c43a8fed0ba617542be8531097d16262db877b0f4114ee66c8e9506ea373229cc15302e9048e2728122898f03ec19981e7028a3b740c880d88987131426185392225074626f9145112e4efc89041cf83a2073c29d853d0b0e1624263903b0f6d511e40d886308595116006800b056a0a542fe8360a88700a4305944188b610b2a1fc2b926d92ba608589e315d2139c57845dd87d641447d5450b8a161772830d06103864cdaa1ec75b22d1227e190889f239d14de1f68536a8771dec3719156a8731d6c8da465f8cd2197c801509b837e1de484d85d48a6f3ecc77e8536a28b21d477e9144a32b0c6c8ca51218ba617542be9120a86f16ac2e9513b81d63bf443a8ae507c21f0c360913aa86b137c88fcae5112e447aa19c5ab27f93b6630f876888931d142b78ed8811b02342245345877a4172837c3f920dd14762af851ca50304949a2515389c2454a784c0351e11494e1b392528b83136c2e050278b7e409a8b5c75b26b944de89b87c289830fcc0df80eb09be45ac94084c0a86314e43db542f8d9a3f4a9b1c5ab26c626e2a16c7410a4d50ae1c3871f0ea1509e3a087a2a21b0484065910ca817061ca05537989be509c958511f81d6137c23d85d50b0215f429881cf223e4de2890c53522414efe2c085d2a24303ac9df84c28f7b1efc1f080eb09be1ef429a85312242161c8f95429876210229a6d34d1145509e26f8ae48a6f073c0e885890a6d4a0e272928288f7137c2e98ae5112d111e32f844708f550963568718a8071ecc3609402a3bf3ecc7fa48d187da214c42d88d11f663fb48ef8536a8471dd4a10c3b11f1530261548c08a83f1d743b7472d8b56157c396541d8c42012c11b541b847e0a12a0cc65f0edd)) (q (ReplayFast.packedGroup 6 0x90c30982a3053a09e432a87708fef090c30982a3053a337c5cd826f0fee33dc3188655a5523c022f2cd5b01020a8c14e8d65052e19542f2863111aa337c5f68cf7008e09bca918d21173634c40b2836706f20db48d48c7f1422347a46ac6550c6217946ad80810546359414b88b911aa09b467d8be9008e548c682816506ce0de41b691a918f633e4508c5ef1d9523566b286550c6218bc46a46558c2648e412186130ca9235666d82e519dd22e645c8b9704da2e5245cc27304f2336a45ac613288d219e01e813322fd1fde14b8cdf17da3194020952a8ee30a5c5ca8b9b17062e3c0238f5e8c9f116c017945889d700e4309842f0e6613ac43486970bca0e1e459864e82cb184c017826b085a219c43488d511661cbc34b8656810334340408d130c2605942288d6519ba1a4c14b87710fee346c6878387045e08c402580410c4231f45cc8eef1a2e0de4135819714211fde14b8ba70c560e1c119804717e51dc668782430102344c309816508a2359466e8297070e1dc4a6894c904da345c5cc8cf50c6222e23b8cd6519ba0204689861302ca11441c382430d260a5ca908d092a3e011ca918d1b2352188468b86f70cae22b4431842f18fa10f45cc809d0a4e05e2217c039085d0e1e3b8838b007231f2040cd6519ba0a5c316804f1e1e08dc6868081173209bc1c38cf4810334346b28cdd009e0a5c3168f0f0486059422886930fee33d413682712a42342468b951f0dee343c32b8f35116631f43ed802b032e02023fbcd6519ba013c14b862d046e0e1e1cf8d0b06fe343a0b2cd6519ba0a5c0b287f704da33d468688b51a2618b41c38f351a1d0e1e02782970c5a08dc1c38ffd087d0e1e1c3839f1a1522d60b28d6519ba1fdc13d8d1704da33d431888b50c16090c5cc845b11731954456886308791dc61c5838d18fa346c3b8842e8fef05946b28cdd0d260a5c7878d130c261fdc68b862129a24bbc1198bf300960e3463e8d1b0ee23cda3fbcd6519ba0a5c3fb804b045e0e2c68747f7916a2e646b28cdd052e3c3c689845b005e184c0b2869318fa1fdc5f98beb288622e4006877124be08c468d85ef0a36284c1b983611a15284e56f85b524691dc61c6877091733c3c689822f2a461dc668d851b0ee11fde7878d130c26011c976822f1a36146c2178d0f0ee30dfc68588cd1a19059645a8b991aca337434982972a423424a8f80471a1e0594a3f8f0f045e345c689838b08b609a463e8d0d0362065c5094165852e359466e8d091a1e22d45cc824302ca3cd4310862d1a2e344c22d86f7094b549c21ec02f1171059614b8d6519ba1a4ca90951f008e343ca918d1b0c2222d45cc8c7d0056318c68993d7094a146421e836706fe342c686814f0e3a065c0b287710fed318e0158243052e359466e86932a42547c0238d0f2a46346c308851b18c621ac3ee8d0d032e23340408d0b08b60dfc68b86212351318e14b8d6519ba1a4ca90951f008e343ca918f371a3522d66b28cdd0d260a5c02092e91a2e182c45a95211a12547c37b8d0f1b5a090c1378cf50c6219444558f212572318ca95c12522fd36b614b80412a46346c787822f1a260dfc1c58d0b18fa343428d88cd1e6d22d66b28cdd052e4ba468b860b00821a4c6d6932304f218ac3168d1b1a264aac5f98beb06fe0e2c45a52ab826652540735291849618c402c92aaa30b1e5c3ce9184a05709d48154f5f81723d7a040c07f01020154085917f18c535961508d1c9ab3338c1508d0c974f0a5c92f91e50c56478c8d48243004e013c0208d592a422e9ca68826d252234646458d652a564dd4681820d015e108c02b807f0faa001c0a78f0b1a7d4a461518c7d1a26345c6868cf508b6510c0cb805710d61f7403f4d5984860a5c5ea951f17f62fdc5c194d104da184c5fc8be917e2116c02b8197252201fa5f9cd5917e553b631894ec916b31f46858d0d0a36233445a4ba7974e0a8c5cc532380824c8a672cd0f053e3392954d2a90ca954b6790885ea99718c4a65552b9ad6116c6b24d599ab20a8c6875529aa522fac14c8be6aa530a9414d8cdcaa4f48dc32b552586fe1c8c1b05523871a478aa90d52105520a8c68455219a320a6c696551f97da2fec14e8beaaa3b025c771507f863641faa8dc40910ae54668088fe8aa2f040446355159e1e14b2261c80d11ee202443c80eb0d86130a88cc577223146468c8821ea46b013c91a5513837e3e42a88c34f012e050a0e9c1870eaa0fd40e9550f8886136c262550d83f63be2779c0fb01e648947798142aa170d240f78418a3ff0574a845071a0e2066289bd1ff226d54263a48ffca6df0f3c9b744ef8b6213bc25655078ce6120aa82c75b1ead21c63258870aa0705ac7fd517b8aea16cc2eb87410da242843b4875d0c3e126c8bd550183ee3e1aa7fc57b20c153f60d8915f08f24a8aa7dc33d083d1a9e3ae87590d4d53e604981b4a9ef1d2482f54f58af64cdaa79c3d50f51048609085d2a9e30fe42bd91ae9ee310147b88fe6a73740449cd54ef888a0bfc7745489837e3e92a20c5a10b2a13fc21b80e10959120e2bb8482872318ac1c848b98c1a51022a8c6330cfa52222a5cf21096a3c042f188b888db15442a285590a96477413f846d0ce953b611d92a90ca153ae1fe81070f8a167c2d184d30ab2079aa74c18902ce3f124cdd3351335) (ReplayFast.packedGroup 6 0x1eca677cf55253d3376175841e99b707c42854c8981d6074a2e0c5c10c963efa642c1fd0802067263ec569203d21de07584db0886060c43b903698cb16c423e4c6389b6408a630d23323c52fe62b4807520452fce108820f05051b2e2ab87590d952fc6798933097d7369c1228e2897d3145c9004baf8b723b9a217c187085d0a4e1498304975335f41b78dde974f34041308cda974b1d7432d876e97430e3492f4b9d8eba1d645ce4b9f973e38d46f082451b652e7e5cf8d9d049a35fa5cfc24704b237625cec71923461c5a3fac3b50fe92e6e5df8bb5048a2eba5ccc33f28bd14e641d8eda827716dc28886d10e8240643b48f65084a187c02693eb0aa61d743ac85390c0e42cc09d4b97a4de0d941cd800d25e52e563be8f4097270d4c5c7c1ef083d2e0e2db856f0e82436256fc1f52095284e0fa915494231d3c2c446658cca509246ac0190046064c70c48cd8ade1dba45cc185116b0ee49cd90368cbf1d6c2bb865f0edd22c66f1825d1ba9229e27f84b0908f1d6ca4f91b30f7d20f63ad94f08fef3b9489a47f587ea1d540c2883c8ee3159c397c185280902a61fd906f0152168c898465783ca078c2ad85a323e9164600f8023038e46ea283c1f3147910be1ac9046870f13547ee41638a0e2d4209dc6810f41020630d87030d7d00ae3ea807a804f3594679802701020a8c14e83870056349c5fb8297008e548c986876880570e1c04082a3053a359414b862d009e3c3c79a82372a460d9c1bf802b17da34846988c7f1a3e1274694813b1a5609c40b1413b8c22090c37a813b173609bc0b1c39f19ed04ee38e845d032e195c45688b1114e211c39783c30f0e3d8a015c04f052e18b411b837f1e1e0a8c136802b027612745f88bef073e2fa209dcd491a760e7c67f402b852e3c3c136827b0c5a013c11b837f005634f46a5839f1a0100ae14b8f0f04da18b4991804f046e0dfc1b382431e6a1bd409d88b918f633e467d845d0cae065c015814f115a1fcc0b1413b848604ec5cf8591173904ee09d945a870f009c040829d0d260a5c5f98d531a4635143168f0f264646a4121827b04da2e846ab8cfd00ae12746aa845d28b622cc3ed839f1a6e0e14642807f832e00ac03f41658c5e194c09dd52d1155009e6b28cf30276009c6ad808105460a7414b842f1a562fe46a581651e6a0e2c2f78f2704da3404765839f1a79059614b80472a4635bc6a5802f00e210ac64481b1032e0de428d81651a7a0dfc1c341658a36184c0b2442f827600bc6ad861301020a8c14e8693052e188479a87712a3e2fc45ea94d1032e0d9c1c6837f17fa10bc5f74771852e188479a802f0c26011c97791a92a4609ec1b3837f1a4231fc6988d1f032e10be28d8165829e1fd209dc0271ab60204151829d052e04ec0b28b9b17064c345d24165852e4ba40208d2b1a96548ca648d6f07160dfc644842f1a7904ee6b28cf2804f356c309842b08460204151867b053a359414b802708a2116c22a8165041a1dc458d8b1d19be2f9c5ca8ce902760114073917f0942004c00d949518c2028412188b900b206b4318823b103622443fb838f230a0f723fbccf11fde1c740be838119c11dc602591e507161dc45f68b9b1a5204d407384a10026006c050817d035a3fba3b8c38b23ca012ca648b83174604ec07384a1003605f40ba86558ae23fba0b2c02708b611446ad808105460a746b2816518f22e4c6418bd518fe09e402094c90266028c1bf8061190217961cf8c7a8b230e7c45c41659aca02040b28027052e0a8c5f3845508b60a7466f813b172a1144325803d01ce004c05084eba2be4a8a0b2c69302ca2e9c86d43878b2228720b2c02708b611446ad808105460a7414b838d02ca34c45d4838717f90596013845b08a20204151829d052e05945cf8d2117e20e1e13c80412555059628d8d5b06fe00e4013845508b61144309808105460e1c275816517dd13ae023813b085e2e7413c80a3014e06347e2442f8a3600e43098164827704cc09d8ba2870f146c01c861301020a7468f8165919a10c2013cd5b01020a8c14e8d65052e17940138cdf17da011c793952306ce0e2c69884eb18fd009e2f28d5b010219ec1068297004e10bc0238f2725da08cc1b3838b06fe17ac0b292d7070e19546a0839f1a9d1956309842309d63204641871d0c6209548494165804e356c2f2842f1e4e0dfc1c5836725da19545cf8165175119560138d5b0bca10bc793838b06ce4bb432a864f070d19562f28027085e4bb46ad8f2706fe0b8432a8d611a820e746a746558bca009c2178d5b1e4e0d9c1c5837f02ca34d2217c0811ab61794013861305461a4c14b8655174e08bca64823117fa00240258b830bd62f5421788611e42217c1208be88cab0d9c1c5838d17aa13ac5fe416589d62e4c640871d02c90e1e63d84eb1a09009e6b285e501020a8c5f3865519b62c7458d861305ca33bc1c3842d004e00bc01c8b9518f204cc03091bd0146069c2bc938e870f18bc3748869070d19566b286550c9e2e5232ac6551aca02041518be70266338c1518be7007a18c414b8255116a3c048bf8c608cab18c46b2808105462f9c3098297004e00bc5ca813322fe31846ac82550ca9179630980810546359414b82430bca009c01787f7117218c43b88be7172a04cc8bf865518c11dc63fb88b90c62)))) (q (q (q (ReplayFast.packedGroup 6 0x170c2e9892b037e07644b488d50eb64034493496982e2174c4958943037e0f9450b894f0ec2405447d49259e364b52421c3b1200d05c60b8894a8ba705c40ec83e30ba6210c4a5890f83da4632469c7790eee26ca421c91f142e248a2e9c1d9121a1b9c0b889430bfe17e46ef86e50ba626b484b88f710ba42144bc871d13b6241238ec1e91085174e6ef895703da1b0c6bb4171928605c448785d3084a1c744b886d112d23b5444b8fb311a625bc48d89731eda4c141f0896107623eea48dc3e70f69234e8528731a12e25ca38ec94302e2243c2e987310e3a4cd40c08f9b1dfa225c76a8f308e630f944a18171121e174c84d8f8909ba26a42d489a08e3b06fc1f285cb084a26cc36889aa8ba7174c0c3871c8ba71cc42e9909f12e51cc699a81810eb616ac38e85d311323e747e687272141174e2d592890ba635cc4b284d5262223f238ec5ab0eee0f940df90071f36544c4028efd10963e7444b8ff507960f343c78fcd1daa1c741b6867b053a184439888d30d35243e0b881d91286243c0df891b0b56249476b8896924b4a244d185d2923707640b8890f037e0f9421289251e821b4448d8187107105c60ec81711bbe24324d1c91909aa13748e2892282e307644d1890d1dce3b542d5842512ae251c7cf872702e2508c49b49a383b23bbc4d98925212e23d47f689a313d716a479849a392864a244d185d309aa137c26e89a9262227aa7a0c94309ba26a44914eef884a1b440088023003e00640418ed51dcf225c7d9909712ad26a64a184d709aa4c4c8e289a2934310944d486d1135d130e50b84fb134107660ec84c312853b6e28491c49d4f06148c39096935726b47e389aa8987130c6d9c3b920b9130e753892b12a63cc44ab83e7212e23d447b8edb10ba3e1c0f888fb0772130c2038fe3126e36cc4a74ea78eee52ac4ab41d983b224ac7738eef1d4e3cc621280110046007c00c80830da2254a753cfe71dfa225c7534eef8eb6171c0ca857311a93b9e7f388051f3a06547738e7b26421c9c82d89469dcf06fc1f28fa512953b960df8fc69db73fb4753ced5129507660ec8ee521d6254a6d9d4bb126507663ad8db31dce254c3ad8db31db610941f183b90ac640bc42a88571f3a404482d8fe90a36359c0ec8ea69dcf3db40ec8f869db73b6c4a3440f8782103a772d4b112953b6e3ad856f0b8e386421286d1032a100400880231ed205d41ec85290b26356c0ec87be9cf71094008802326024cac737c74902e9378683c872720b514062b1939882ff14040bf4ddf83164cd26ecc3eb241d36e684f8ed48ae31d240b8c57102e1327e64b8c9f06d60dbc6dc4db38b8615cc70c4dad84fa519a6cec3fb083935fe1fb81ef29f535be0f78b969acb166c2cb855c9ac3159485b4c2398460a9414f8df6984730d414c8c229ab30b045d04d578b6e3fba5fcc18317f11abe357935e9aab21444154d538d023fca6a2c04b071608ba6a0c5730ecd34f6315942a9a770ad41bf93489a6f0ab49914d358cf64cea618c5ab28d246da60fcc31180e0a6460f4d29884a1b42693c9b90a6643ba5cbc3d1172d348e2b3920e972f1d0c314931d084252943b48b95069e2e5c1cbd083072d346e1078dbe9a2f0fdc67ec5c901f607748fd833d190a16740e285490ab601ac2fa8643052a0c1a642c0fb03ba0cf41808309038a4342562c2591bb92b0e73d8e8f073e37aa55fc34f0831210e0c5951c900329cc42181f71002299453683f1126224cc07d83f703ba47ec19e90410b2a15243aa87791de629ac2d48d99157d20061f5884303ee29c4536909711e223d48088fed158627c42b384c31daa3fa49ec8a6314d605744008a66958724c4499818b01f6077c0dd8ac129fe298a560c7792685210e538884314dd2afea208a66908729cc42185050d6224c449985b9157e1d0c836859f0b461df481c88ed025304a48ba4abf92b6298c52883b31aa1210e0c589f1108627561f884c292b70d443378718908724c44998a630ab615242dc874320da1d9c3be88ec89871d54421909683ef29c40fb84c303e23e1a261ca7103ee13ec7c381ed098627c245ad051212d130e7c3910303e629941dc84c3138238f4190850114dd130e0c28f8703e6299418689c114ce22d41f083eb1eda29ca0fbca711a2e130c0fb45078ad64092261c1fb1eee3214200813b033907de2838d1714e229940fb810b03fa256c2ba85b30bae135419083e9098629a47f0903d287629ca261c32107d2130c5728a7310a64c1420683b114c5256e2ba902514dd07de68b895b13e207dc4e0495b94e2345c0ca8d1b03f9141e68b8a711a462b0428381fd0aea256c8128ac492b707f42ba895b24c22b0a4adc9d509ce275453283210dce07f44ad83b1157e4c1484a8ac707c6192c67f86c32111256e0fe857514ca27544ae895b19fa42d45634ac189f62b02203c32107d633fc2034d2394e2346e28191029a2f3e1c5384d13820e43da642c1fd29ce3212687c2471c6d33d63bc8cf49a1b1684255416b82d65422421c8430a5b06141ac8fc282e305c42964d0b82e25422684c57322cd130e27084c29a0b15cc9304cef99de4b1a680c57303e63e5267fcfb310ea1b0c270941099fb2b1419094e299f339bc69c44c387da130a67bc18b01f6077a261c6c3098603ac0e747b58d861d543da4cf5a0a2) (ReplayFast.packedGroup 6 0x1c0437e830d0d26106c0eb84b31ec20c0248fc57723311ef63b0875b0b8e130c23d817f02e2250c7b6915907c21b043de8995123e452c4b688d5030a06fc2bb91f3133d1ef63b084c302e2250c8ac86c10ef61d6c99987bd21d6258a480c6bd0c511e162d5896883b303ac3bc81d88ec3250c0bf84c30ec2255a0ecc4e103b11d8648c8785129514a60df93728987130c4ab890108f605fc4a188fb0a5224344a5895d128e06144c089790ec126060f787618ec224aca3588388a53004401185291ed205d24bcc3fb01f6195a4b9c3fb172514a63ad85c7084a15bc294859323ea23524aec4d709ba250476d894e920f0ed41ac8e6c920b327c64b836d06e23262480c171127d130e0b8893f0986241448088fb07e21d542b3877902fe250c48c921b129e174c4954905920205fc4828d7f12d924068ae84c28ba707bc5cc44c3921a11ee2e988fb120e11ec0bf8943129640144bc895688f705fc48c85d31286130c48084c3133605fc2e98919128623ec8a0880d11ee425c23d89ac920325b447e89730f0b137c4b444c38986241c3c288ff87f24d5a3c2c907266600442e9801f01ce17fc14a8907264e130c0bf89430f0a240436089871b16260447f81d112b9261e99380110be208cc13d935a9203241c469c75b23e11e1621284290bfe17c435f870d010212b42c991568987241c3c283f90022174c00f84c301ce1e143ad9327084a10a42ff949f1eda1efc04085930965130e3c293350eb6241c261857b084a180c2f883d3079e1d444698413034a1efc2c9852891a7241c3c2884b87f20cc420f47858986007c01181c70ec2241c2e9899b1096234c3c289010822261c99489a0930f17fc00f80190212109400885f9052a039c1ee838f22be06c495192d9060a1b943848703095d24062ff801f0046071c4cd884b084a00442f88019083e240407383dd071e457c0d892a304fe028c33694fd0d7e12ba480c99b0ec2008c301836505820f3c67c89888f0b180c2ff87851336007c01181c70ec20d942f88413082e24041e7875113120d645af85b52375240600885ff003e0a540739523126621366118d9b1b1a0a6c605484b884a0044214851300461b443a1879d0f2e05f42d285551f8a104c5bf44c38ba6241c011860306ca05fc4a18425002217c4981899b1eea130c36883d307a208dc0be8fc50826370c66189008987241c9818f750ed2266c3b080190ba6007c084857b0bfe17e446989870822104c0db899125b21b941828289079a2134425880b0985261e48393031eea1da400c85d3003e04242bd85ff0bf2261c20b81b713224b643728331052a0c2a4c3c9072606234c4cd8761130e0f3c4d0c98906b20f2c426880b228224aa4c4c98d131240344b04987a606007c3b480190ba604242ff85f9052a261c33782410601261e2e9801f0bfe0a5400c81090bf24efa480c987120250d44b0499b87de0fc44b949918af6004400c866f0cda028c0db490782e2250c0bf85d31206241c4b1818b133626544bcc4df123225a68bc9096920f265426f83ef223d22060f58b988ba7250c0b8817f0ba607d4a7d8907128605c40bf85d3084a0044011801f003222044bc899106a6249c4b4897f8ae2020a4b4c0110be208d44b483f9131925a62fc80190482008c301836506b20fe44bf896928a126461fc89b092f30f844b8817f12862464483894f242a25e42b28940910325c42af83e102fe250c0b885d3123222043bc8991013225e63aa877912f225024c8c7550abe1464287891903ea15ec4a180110046450c0d8817d172e3adc4c8894112a626662219026932325944bcc4d7110d22064b8817f128605c42e98919120e25e44ab85190022008c0fa81b102fa05742bd91430abe4c0c393838f0a42108444083531dfa45044b74979928605c40bf85d3120e14644c889710bf217c404b80990cea25e48b589a492f314644c8864b12f126460fa801100464c9c4d8835325461da4210915f071e05f24bcc4d700e23584437889b15b925c60bf894a92d30ecc5f549278af645a42ad8a12923324644a54907920e225c0bf89431296137456e89270b563cc2493c4dd15ba18142e6894700a22502483d09d120d24662d589ea920f3bf40bf86e7128605c42e98eb7120e26943738603004617e42f8801906ca45044b9871d048225fc33a864d1585241e0fa85f90be24c9c33a834f2649202619e93248ec306fc49545d38ba63adc4c745d3884a174c4cc86d10ec23bf47d988092282258a404c18b212e266a3b0c99509ae4ac44c847318b461e822e9c9951d6e263c2b284d70ba6258c2d58bd08ba716ac3bb818b13360fc48ec417f82e224fc632817e898723bc8a0873083a70fdc931417f82fe05c449f85b11df207cc495417f839205fc2d885730b86144c011801f038e3ad43ad88d482ff440c0bf850311f505fe4a1817f03a6253c88184d50b66170c0df8183232e03ac0e485910ee61dec4ab81d9901a23dc40488790d860fcca1884c483a713ec0bf80eb220613542d981c90b86248c48c84430b221dec49386c31f964e9a0b8c96902e2174c49581d9128625c40c381d3037e0f9480a8a171f22241c19089ae83a7061c2e181bf07ca16cca80859120b21dec484817f0ec203ac4d089b1098615840e949718ae6170c46a875b2316249a4b4c1710ae6)) (q (ReplayFast.packedGroup 6 0x3a641fe8a3e9c6f1dec20083d91c6e3a361fe8e7987c63a62737c3fd293d38de2c985730bae38dc77c4e3f87fa4bfa71bc401217538663ad8573264218743b74e0b9ce63a0c6fac36b199937a6320844e9bc728ec0f68a5a9bb70bf46f34dd58f020d7a6dac04b28c9367e8a692a29b1f1dec1d88401295d36364248852921f025c19c828681ef4054487902103ee07b44e0857b126624c451e83e31f42061ca898a63064203dc537490f94e6270450b8a6f0642243ca5a8a3c9b031de41f3840902e6460c42d4d7f8232035a6becf25064d35ee53983f51479163e2cc85110b1e3c6423784b08bcf0944959400780b2082c79080070bce4ae26b9c251273e4aca6b5c8af0ca120ae96a882b117e19ec34d4d4d8cfa4b0c378862f1056214436240d19a6a3c6c0684d41877201ea69fc869117a22cc94986529a7748dc3294d2f8c1e092c31886528283050409a82d49a571bcc1934d258c361c3433a4d0f80aa044c03e4cd9a526194264fc04528c105ee0d5817a993315049b847cf822a1f3a64bc63325764f54363481f903e1fac0774c8d852e0a746108f3517b130ce71f8c33054637d2645d3b5261e0a6c7054c29a76a38e2606cc0d054a0aa414d8d8e981b300460682991851300614e82a7180132161bb94e08a6f14dc44b4c7b8cfa4b1c78e828a90fb00a408d807c8f9f1f3c22b8f1110fa0f12634c15502ed319e22a89a8987b30f461b4c1f983e319c6cb829b1b11319e152829f1be5317ea9494d890070fb4401473380721cca611c3ef2211301e1f2909a935300ec4d4465787f6195a5fac1f52a211f3e30987ce97df1d6ca674beb8c2a51f25f3c2a528952e5e30c8b9697c70a7479644678572119a5efc37f1a752f463ad8d40810319fc0404bc9808251221bfc37f28892f0e161930c857b0af49dc4b21859e2c82224c5b508911e263c4809e976f4c5404f49bb89c244f24dbc9b713752ed62d691b6976715949ec4b9b8716012c0ba4b97807610c23d7c7af2076543a466c3f90eb640142bd949f0dc6027c8d782150422257c1f78de91d111d463ae863f254517de2f585f70eba1984466875097273544699826517264b645d54b939a6635441268d0696bf07ac20f4ac387ca544a4f5c1bf0b564f6a4d9c3211ef210342c0885b1fda473a4d8c3d1150526be01e917e935b00f405e92f093572e84a8a49a98c32482c10f49a38c2a3b224cfc38302b20d8a458c2a705522f9a0f0c24f049a2e6a0ebcf950a1906466db82a9180d00de01b859507ee078c0f082dd03ad041608281911766099c1328bb6832304145da8dd504d2378a082c1050322093c1288bc8832304145df82571c6d0416126825504a62f0a021c105008636d412682551b3d041608288b104b209846ed41059afa35ec1338d80808709141258d0e806f00dc02183f704264834441926b003204148204043933e06441218037018e002c14a868509663c3c02193cc933f00dc0c880bd07ee3214073803d008e4f324cdcbcb049236ea4cac5b907b9220e109800b003e030c820459d846208bc2f6800b05290ea65ef8be306da2f7215dc615253d06460c883f705ba107a10dcd2f04361bb43788d6a843734b43748d2a83230fdc9068037018e17240f181e50b2a16742d181c5277215240c58191248e49ac184833d066e0cfc8f58a5104364894024803d095613547ba872714ba27bc9ba869714be296c52c83d111060584529421b818e156426984b10a1a10dc25940379a0e00dc1e782b507ee48344cd40379a0e267c4ca82f7055e0f3c15e82b505760a5c1fb920d06ba00dc5f783a917e900de906835d0802086c1238037102220bc4d183a318d1268e79f8d24843734846a6821b18cd268676485df2571267e4ca82af057a0ad415d829718f60bdc63f840117aa322c63c8c5f043718541228f23253900de01b821b298e4a324cac2af079e0af415a82bb052e341c1fb920d132a26844cd8401048a268c5ea899f1919268e1b783f7241a0d746a149a198fe337c1ba8d20932b34cc6bb8401133609144ca8bd5133f322ca6386ed1e8d266e67383a906ba33824cac245006e086c408882f064a1bb41ae8d5f075234fa4c8c2250ce9262637194ea930f025c8a4498187fa1b8c083913692f71b8c0c583fd020e53ac0f3855721d925e607186b50a0a05c43898971a51605124b7c557090525b62bd81eb228523760be8025031a23724aec2250501142e0fd850a8b0b110c2c2495987721fec7f449438772101a491c7751f4d247e7e09436922713f48e2458587d61612326c64d210d1f0e2128011004615bc2da8fef1cde16d498447bd83ea107a3b0c3fb24c51bf62a3935c890307a40c584808dbf07a40c5904e89870f8c772448187fa47e223dcdcb18b20a7c711418183e244020bfce131c820a7475041718a0a038c966409f82e224fc261810b013e1d844a1897109be05fc301802322d60fe428683651d523a341ce8e78813f1d843ad85c708f615dc70c809f004600643e183fb0325027e3b0875b0b8e15dc70c84c302163edc213842508f60064008891f013e1204325894312e2137c3de86c107f21efc2c981811246257448941818302137c36f86fd12de25644aec31f19b21c0237ec56709be06fc9fa46df89be109421485ff0bf2006412086fd135e1b7c4bd46fd99b2) (ReplayFast.packedGroup 6 0x28fa446c1eb03de27cc4e183bb0632294c8978a7e8973157c2d4850f07e21d543bc85bf037e450441c8805100e1354446888b090e110425c8fbf14f137ce3108f349b83104c7578e8906da39da65ec3f11c99310639a873f0cde444a605ccb506d638aa59acc411be6366c59a8dc1055232f460580c7017a36a42d24df386d238ac1538e749b5349540f7946e9b4f32f46e082991c2932f614e9212993718ac8d44c4198823aa465e4c4186d20dac64d4b0785124f9a483d2531c1e0a6414e829b1b763a4c8eb8c4a842f09c480d4159882e3d8c20983d307a229cc10b8159120e280c54183591b520ed46208e02920f056448383d11ec62a0c1e98a73082e104c5834c85808208ba583c1f513a636a418c8311157217f68978a6082b30f447f585fd07a2085c4838f6315060f4c20b9019155e3e9450181611606150ca0a8a8314e60d7c1ae83b50e46056460f8f53208d2c0e89f876a8bfb0f441e98f02842f0f441e98217057b0d7c1ae85fd00360a5210bc90707a23d8c20983d3042e0af4581868d20cd2c0e0058b03046e18843b44b039b4e2a0a2c6c58d0b2e1e8215ec21707a60f447b18a8308264e0c005936d1b4d085e1e980c7120e0f447b18a8314e6105c10b89051c5e0a941538c851eba0af49c1800b01861d84a3081f5035643d44e98b0302262c1a642cc851cda0dc47484c4397ba0dd465282a1196d2f7698b8df2920f1e6c1e88f6315060f4c539841708261d0439f8aaf20a60d644838da905520a9c6d38f3523522f74621816120a136a61ac8e2b20b238a2483c3591cea241c8284da786b2369c6d49059876a41461f78a0303d6293a4cfc99f0b49412e6558ca5054e324a823ccb3198e0a746544ccf8db2470a628c77907e6333c9d6836b1d11302e62882a71815352e186924f054e0a9462c4cfb9aea105c7324ceba6de3fea5d3cceb174e33ea675d0471a96091c675504784960954671491f89d2247a81fc5a30b2a481281dc5b92801409e0258ecb0bde08d2811c4e923a5407e906835d249940564278a5e9ff71d6c21c87be9fe707d404781b0811706340454fef8b6a15bc7f74fe989fe1af42574fdd83d6062c94390de909f213c51d4fcb879e23fa7e1c75b0872467a427ca5b037e3f0c2d58cbb13de0fbc0df93030e4e213c52987491f8e29627e1d00d14c113de2bc84f69f8307d404b834f28c60a0431082849f7f132c26686c101d24fc43db4fa586be414c39090a092df3edc336896e9f3f0d4c9d94f9b81fa051a6d0c1b50362062c1014c3b981a36846fe829f18753e56205885310b6349e7d98fed1a4d3de66238daf053e38226e6c36906da3732634c17918d20e527b1c4131ed9031606293849c775484a8f4e2f9c763d8c71783691b453d8e1bb836d1b2938ee71d8d9706e238a27b0c1bf07ca4f227afc5770eb643227aac54d0d12403a7a3d14d0ed13d0637492d29e7f184c01a842c9e5b1ba48874f2587460e7c7154f238c1e098c7644c7b815e092414f8c7a8e4b1cd439244b18b7212c2323c0290c8d3c760138bfb1a320a7c6764eef8ade1572775c5b521993b9e310827b0ce93b6e12492e49db3027c90f86e4904b0a740898be3104a0c9a76bd22702f103e63c087831faa03e275bcd330826390275ad4bd1b860da473b4e379d32499c7394dd58422084c1814c3180124492485c6b511bf038c25848cd9b760dac6d747b987de358a3b0c00b11bd10e63dc88d30f761ee43c0835f08721dec20f841d07ba0abc92646259dd6173a21cc7b9087223343b08fa10c491d862d187b908721d84494892b107910e671b87b9087218942e389f3121a242c4fe875b1baa27b41fd81ef293e26d475b89ff09d230c475a89fa9d6f45ac3dc4dd5887237543124e378f7210e4312859323ee11f44f68dd59f4227ca3dccdd50f7229d43bd83d91fad10e621c877b07b23adc3c0835f1fad14062718efa88733adc21c8215076a495a21cc1950eb646d41fc949f087205e428085670b463b5c0ee91f722d63adc31287810ee63b6454f8aab09ba4d8c71b837906e60d7c7384e37813e38dc6694ed98ace4e62280ced723ee1d6c8da83f9293e3adc0ca86250ee6252421c850115513b5e3ad91b507f2527c75b81950c4a3b6c76c84391dad3b6675b8ed90c493b6e3128eb70ee6140276ccfa1125110e62b786e1013e1d6c3c085a30b26171c7ea88e508723fea76bcfa1148d3ade3ad81950c4a1ee43c085a30b3e164c49a893714ea3adc53e85ab0cbe29dc1fc916b236a46bca4f8a7f14f215243608fd509c6110c2e68897113221d47ce84c527fa03a453181e706621aec20f81ff1f9a038c3938ed909653ade3dc8a75126e24d489c4d8f82c22a2265dc1bf2775189676b877b1d6e28046c7878106be0ed41ac862502f22ab40b08cba8c4b1dec4a88953293e1e042248fd48c3b189430e87109daf1dec3dc83f9151d3ade3bd87b9151e0fe43bd895312a21e04a4f932717de1a1a30ec61f0c3a3fba75ac5a30b2615bc7b2876f0c722392754c3751b5110e62f5859b0b26489c7f7801502a210e48c74d8f8ef62a023dcc77b1b1e1ee45404e378cbe14326cfc1ed25491ee61f18eb50f7238dc6c7877b08020f643c08783126a24dc75483b71b3e294a75ac77b08020f6474c4e379b1e27cc6c78e37296229f2754c3e3207e))) (q (q (ReplayFast.packedGroup 6 0x141406f832d06a607d438c8dc320660f4c80d8fa5097226c429d8cc089732864528432d83ea456a093c0df06a607d490480e32066142433291a91bae1ac48ba86711c060a646db40df86a60cb41e984b923c2083c35982d701be1e8c3338139189a049c38a868712b64dac366873c92b70cb41a983d309721acc16b86670272256a5d0cdf51ce5199e98e832d865a0f44062866713622e845ddccf31a86414c7f58d7906f632425d0c0c524952e266e68dbb06e23a525c3d241247d14ee5ee836b0a752e1660f8e2f06d20db46074667865a03141e884b906a61004373810b219e3c0c70686671742406c117923d1b623514020871105fa36dc4d88b89170e2f845c28bbd1be20dcc6524b85970a306a5c4cbdb17762f2414e8b89182a30dc3278c389793315c1b98c4497770a6c1518e2d06e6398a5c3cb871bf200d45de8dfd1bf62eec6e7861308b6305a5dec2a91c3a37446f78bbc970f309c5c38c130c9e3092333c32d1c1a031433380411f3d199e19683d1219e47b470680c509720d4c085823726da188438887190cce2f2409780c50dce38547108e171ae138860628e3a9c2f31ac94a8d069c2b0314a42841e8ccf050c17e86669c1b0cb41e880c506a6011c79391a923ae18843888719026a107c17d86669c0f4db48f187a29bdf09a479c885e982f015c31892028d0f10a460b432d86a645d4196820f23421a1c977931b0cba42cc7d6468786a61a1c25c8c218e763902033c27100cd1cee6108e128d0f0d4c1968421041e4684200819d0e7624cc34340678c7e019a196c4b906a638348f484010216108420d819d126616dc39d8a1914a2381c09592d908023adc373832d105a12d46398e131eb62f8c2a58def0e0637b250cce1514324b645628e3d048a3792562c247158938566dd8da504ca09345d88e11a5b2360a706c4b906a61004210931b026237fc0ce85b70e76381c5288bc5943236ec6d282651761286650c8bcb04b22f1250cc25f1431381e8d0865d0502084485692229c0718fc96c8067029137fe70993971c81132e21384290996027a6fbc0bd1eba1a343d344b98972375e1a985050d62031c38a925b2071370e38a82f724b2051a6cbc0bd052912e61e986b30f46084c1a9841b05ea0a3c38a871109f2027c25c4c4d82724fcc31c87148e7716dc3be873b0f49305e2138d97013d1a1e1a98fad0a0a45d435886868da71b6404f86d29717003c01081771de11a1e3438714970b2e14128824f17152e165c28269182d30ce0a282f70e29308614d8c4e8897167c22590b28f4330cc3d08c2105363132610ce110f430aa414e8c208a77412c29d87a1192933c61bc8cf09b6f29446998d071b6e094480d8d709b6f4f8c6994db19e4e08bc02081429b5338041538e229b4f364c6c28da49b2f13e42664c9d801e00840be4bdd993a2f725afc57b174a3dec87290a0936326c45af83d11c2926c699989b09a5b0054004817c9a3302f49354cfd820241025eecbdd1b2d024667e80fb012130d66d38c3499bf302ca374bfb845e35147f94beda01e1daa14cc02717da0a646964bed804e346214cc29919d922c65f688b119da0a945fd4bed99be4f745f64d8785ba49325afcb5f018a0f446c381791b52104480f803785b600da6d4c0c528bd366e07e9368987700f44d7949696bf03141e883f716bd30366068c3a96bf3e144b6803f031648340f28b5f02fa017409686d10e821da413f8475259d36461fb8fdc994f010497491e30ed131862db90cf18c2355a297c5b70a5d322e1548df0985730ac6548e0d06e6380a615cc2b195a0dac7034c2b86f20db46534bd9994a0aa45ec4be19bfe30ac1548e2097b72f6c14d82a3196d2f6e5ed829d17c130a66458c289b1344bc3cd8c409b0b0a6414e8dca99870a641528c2c98a7314c6d24c3b9876330c1558d849987300c1508c1a986b30d46cd4c9da6323272607cc0f05363642391c3890e4532766c4829d1b6d1e86825829d19391c8e76581550e4648ec2db87a0919b330c4668ca09b0f0f4409d4bc197822cba662c3f51d1132ce32291dd008532c66628cb119660dbc7144cb186ea0da46584cc59b2e4a3c64a4cb5803600340734c539c020a7c61f4c43855630fa61ace49054237da605c00b1b0d2f0659b941516570db45954b479822369414d8d92966b1e7c3cc9244960706ac01f8174933f0aa45a3488da82a267a29dc2890532310a25cc65b1ef5056629d815906ee0de4650415999960dec6dd40c5818a056420b841307a60f448298feb1e060d7415e801b001a3e9458190190ae615dc3aa84b9111a0ed41d989ef13f627f44fb877907e244bc2d48d9913fd12e6200819d13e629ec53e83f1030a12e44268b35147d22361f8888c966b07bc073488d9d0e33141bd8db0818b05641f8888d0f361e5c3ce81590ef2105c20983d307a23a2462980c51c922d2c5a68b351e4a375c6058d9b05420aac6fb8dc1186a031c51f80bd0b4a07ac0f78da913e6039c65a8197007a2f02605d25f219e085c1378e431c8e44645e0845b14ed2cd65a58b3523ca302a629ca6306b239da062c88d0f361e5c3ce841708260f4c1e88b7d1c2e2dfc75680c505520a9c2f68c532352370a446c15908260fc44468e889b8306fc8619140911b0f441e98413082e056465e83f11b82298c4468e15a316) (ReplayFast.packedGroup 6 0x140e2818f5892ef0ee4a8d4967830a0ee41f590b0928f0fac45c488f8d6a1c4a439c3211f21202e06c93b68fa7193403c87d310e5123e24786908e4706340db46fd82da3fca312c0ff018e0c1a2e0d097155d160e1e885b9298511f6075844309b64622225c4f1175e49dc22541cd8ad2110c36187550b0501ae2e090210b8201ac0f981cd142e462c56841cd839a17040358a1715fd073603585c123ee16c423e902103f6272c27d81cd145e2b4457a85731a0a43f43ad8af909aa3f645fc41cd8dfa4092035c06b080207342e085b10c4a202c810847d082606741e78179155e1c8c6288a7a901717042d881cd0dce11f427d8d052042543404f8413082e1e9a312c5c10b6201ac810950d08fa272c18c89fb0c4a1c8a3d3c57325fe1d6c70c80170bf60844007820f0ede19d40508280882b0ed466541cd8b8216c423e85c1204210040e6819d0b8207ec4e5831903e63414720809f082a3a641f883ef12ce4bfc56946258b6213ec68290fd152a2a7c26a80750a5203ac9d741cd839a31942e0c06b155107362e082970399170603585c120422aa22e0c06b0b82272c0fd8aa88b8301ac3128a3115fa06142d8857309f6341487e81f315ee2bec26a8ad30ad214a42e08bf88c4b18944808b0100d62aa427d8d0503e6462c4a38acd159e15a4361844316e6223a312c06b101625dc2d885c302f215cc27d8d050c4a027c35e903f0f461e9c829873f0b36167c3bf9475041e3c6488e900f09664e4c330876e92ef28b44ea8afc901701ac5718ae7143a16c484b83f111ea202c9758ac903e63be24a3ca2d03e62822391caa903e6291a312ce83199a2e841bc83751d4a34f46df45319d0633345d0837906c63a9220ec5ab0eee18920e6c3f9080223fc0ce841c80d701ac5558531039a1c8c54483e3128e2ab49828a7b06b20ec44bb89cb09023dcc5234977913e10242c0857f12ed251e1f185ab0eee30dc4e58481148e44447fb4841a34a2baa391c531108207360358aab13f6159c0c28723148e06fc1f781cd1dfa214c44b8947151252c41dc934513664f7c2ea8aad15c2272a4a3c9fb0e46291c2988cbb26662ab2391c06b1556251c54483e307723ee42b38ed11766175439189ca928f14c40358aab22962ab42d583fb128a251c3ad8ffb23ea197c54a84e3250a22647ce93fd14d649a477d8a5895c32b84535472389ba2d5c54a453180d62aac55787790e4630cc4fd92e10eaa425c47a88f71f663fb442e8d6f151214c44e5871d210a2962298c4e9189a473c5758a9f0afa14c499e4d6f986627ec3918945128e3642619c5670e462abc3bc806b15564b843aa90972016275447788f5151229ec7ce8fed1da2272c0f78d6f155a16ac9fe888714d6135426e80e306923e6c54f4a25a07a225c57585350a663e8a3ffc09914491c8e523918b155d01ae6c691c91b1a1ffc4fd87230b9630cc0354d8d8e462a2455787791f5223d44058ff7148e23dc42e8fed0ffe27ec1f18d8d139641fc9418fe314b22a5453583470cde13f46c7c6b50e3136364a2894721511ffe3918a8929622ab43ff8a472016423455747ff8e46473454447238ffe1c8c4408a469a3706fc8064723837e1ffc3918aad108240345574841928a251c41e47ff93f61c8c55687ff128a251c42083fb21ae3fea420c567155e4b8490747ff93f61c8c5568cbb148d1c8e68d8723110227ea391c5671a36452c55792e10eaa061404789cb0d6218a453d83b50a5a21043ff910b206e01c43918a949a37291c8c59333155d25de6c683ca80d7171c2bd875b287a3f44855859b08720f6c7418d5b20f22e94101874700d61e248018de71a36091c4bb4c338b8e15ec3ad943d18663f4485582030b3641e48b08ba500d6363a570c0e309aa16e435e934f09622b842cf874329e5365621c906e9b1f50f46838d511b1e53a439c8365073e350a6c7c439202a455c3858b9296031de43bb8b0099670d2c9944ca38b720f4c35e93669867141435a817101c60d347d887191e324a2c61982d498af1d0c9e04c4d89d21fb444b88c92506473c54a85a71db930e64e58c3786424d348e74c27818a107a60dc43922ad305650c80428d5b1a843564c1385423992602c4fd013a541a5eec74321b1134e269809e973b2e743b44bbd87824e525d4c3cf26c11aa6354828f05ad2e2635a871096bf036c845496f8eb6527c3df86e10dba1e044b74ac587722b125abd02d153d2b161f5856708122b14a554ac187e606fc5604ac58afe4f4a4b7cfd31e8d256e3608e6e8f6b19cc112809d050d13de336809909ed1c8e27e896e8b0744cc2c1888e8d670fcc3da464d8ad201e43264687a3222e5a07ec6d901fa46fa29dcd8f13e906b65e68dbf04c63a7a0d3c149007a051a093c68706a248840a440df9752328a047c0df15be0d4c06f81f520660f4c29d850522ea1ac438a8df3083e049c0d3808e824f0f4c6eb83530a7645d46f986b101be07d48198c0d0e4633044d88505176e16e40938bdd06da37241e484ab09161b445af80212475069e17d8fc0811f0d4c0fa841f07c229445e2808f010a069c0d694610d66256ca5e8b57158a32cc120495b8d662f1412c824504ba379496c8e8e8d672f146dd8da504ce09347088dc68ce33fac333cb891ce236bc1bb8e808a771ac429d4665980a36541548daa8a77)) (q (ReplayFast.packedGroup 6 0x129c74e8e9b023e186422b89a9085a37fc43587dd1a1e01f46398057205102ce5e68e411b7e096c0168ea1054e268c40a87e5016635fc62740b39c823a846df82a7179a00b412d89a3102220bc81c8e411d4236fc30a82a7179a00b412d89a3102e22fca488ea3102220bc40a8869101e1fa425a8f2116e62ddc26a849d1d3610b422c84531cf23f74639811300aa2f8c70982f11bce0bd495c83231d3218d41d583e90a7e03b40788879016612fa7eecdbf1c820a9c5e6825b14a20bf41404e799c823a846df8615054e00b412d89a3102e22fca488ea3102220bc16982f718e6044c17a8e7906453b7e73a8ff6992f1f8c3478fd48e671e1c13d8ee729a208cc787845106ce1d0c0258e9b1d4a1ccc666445b8de2116a384c7091fbd230e7ee8de684e7183c74e8c731d461bbc25d867d1dbe230c457827304c23a0a139c62f192e194c6f3845104e65252828d1db101e3c8425a85511eb6379c63982772501412e7148c72a08f00f409a92dca08b18c43298895291540fe9e293d50d8d40e674e86f9257940a61778de6a04f092416d8de6a03f1ba495f5007805203349ce8d0e9ff3047401a900701ae178430687df1d3e12d4a498f3fa3fa384a789c4510c263cfc1548f1310d2401c800810f117a3a740578c731ff2384a806c627058a4c8a805cea315b6384a803c035023a466c06b5001806a536c2164ff988f20bdc74f8e771d45376e02b8ddb18e53c4e01a82a91e7e3c4c06b4ff785c631ca40fc0ad0bce016440f4ff3825e028a7f4c45508593f8e70980af25853f566df821f15123f527efc63904fa42f23a5cc4f0052390408c8dbf24ea096c30c874b01ad305e1f68e9888b709a408c929b1c2600a422d860d2582305c4598de70fb651747eec2ef18e53f661758c729e2b035c78a948e95eb02bc0568af49fab091474f92d91bcd2bd657a8c729f3f11c474d4adb85ee31ca56bc9cf153201d44ff40cd815a0434066463784f209ec7cf405b8c6e016c11d45358a6a2b6c578831f15ad14d64f4853513c93f2694a8de69f7f1de47574fb1a7de2a427d2ce991f470f8c7d14355852e0d527d1c3f115213e7ea398e9e9f3727f44ea8a7c9bdf52d455348199bde3e6c1ff88189f372b2c1ff83f11d3128c60df8a309f23275451f4f73a316280a7b7cab51ec7462c5244f4385ca379a7a0c3e507e62a4279cc9c501d62a1a421c1bf030e210a79ad18b156921ce0df88729e5b09d46f34f259496462c55c4f2385ca53525fec2f31d312fde78d92c297ab2f545fb851b17f9220e44193829e2f3c3ca3f84ae9bef0a5c7508df729513c0e14b89b107b93bee642822f009606c277cc155247531862bd874118c23e943334d29869a038c9d449bb87ea502a29ecd2922f507660ec86c3232e26ec29e887911e6446a779ce47036d3bc63a081789dbb0fdca854eaf89b20732756c3e9200d070e0c781c31fbd3aae214809f118a4cb2754c5050d621c4a74ac2fb05053a1e046951693d70f944f5442f87de10ba363c6330d8d3a0662690909c3b036c70e4d6d8e8e35b273bc60b1e8135160718fe88f9f00bc3e74c01855230024d5cd45135539d637792d09ce3095ca2d4c4d884e3132737c385204d2f9e0168f228e4b1d6439249af824a26ba544c60f17cd1b560358a888d931b3c36486d5013e181a6cdc6d51b36167c847463b8bd618ea725c74129ad059612b81648d971d74365442f8eee10ba723c5552051390e3ad949c92f30d344bc4e2f8c1e4a42715c62f1e5915b62b6838f0a4d38a625d8c969723043c5c84e2187fa03e2359c0fb1b6e3bca0dcc1b90d65333e66782e721ed38762828f16989b17c43018c4c9c2f400c3e24e15884e10a426948d187d6234207cc0f9208923463bc88d09c1b1d048354df58eb637d43a487371c1938461f58ae69c1b1d6c21c8fc89c07392ca388eaa9bfb0f84393878c97071b442128b829bf70dac6a145338afe14ca6fac56f0e8a198c3b3490b8a0a242a6f9c8a310ba520a115cbf30da60bec1154df18dae306a241c66d090537be1ff8e789baf09c41804dd19fa644ba6e7c56f0e92540a56dc32115b52e865d0878c9b9b40044624dc98ce62fc2299c173081214f4299907299ef07a467b4dc3899a027a6dbc21104260c026d8c56f0e8241e2223c4ff088d36ae3ad8f671ff5363634086be9adf456c0b38341012e4ec4a3690f9029233d604f80f489070264284848298a3403c95746af8eba1d64357419980f20662602c557180931363698429220e027a619c3eb1f752fe62d1877d03be23b42a4932e97431c9c3b64b578b7245f2580c6bd22192bfe3618cf495fb0bb41404afb831a02140db4af98b723fe2072c32f26fd037606e80e521e2459245ac3eb11692bde19085dc95eb0b747094ae79ede4212571c61f0ce922163b58f430edd1d363f580ec8a43221429046bb8d764ad235bc74d0d6e419a201ce9908063a0a570c16d29f12b4e1fe87c495a309c4184c3fd06112b3e169939305ad2b36101918095930fa41db8fba804308540078021041e05dc1cc49d9a03a4c82462c6e3013e3f5241bd00322ad14e61f18c368a6b0c8418e89d886fb0d64462837d106e14d4299853894630fa40c38f90945f07f48104873830e0fa44394a2d8d7a419a50ec23f200528261a282d48c9b136432649b38ae6) (q (ReplayFast.packedGroup 6 0x36fc15386150166379c122811f1d4606f463982f71c2619ec34d88b7117612d434792d50006268a0dec6f9022e3c7c1938f2b2525047e12282a70c2a523c45b88bb1e421a3c95b8001134502ce7508e41005e3a7437c8dbf054e185405982fd05e231cc70980b58cf63c1c5f140b39d4239040178e9d0df236fc153871500f60bbc1698a6e80f73a8c74e805b98e6133c25d8aa2805f3a847208dbf005e313c02d8de700ce3a7c37b825d102619e433d8ea305e2384a02dc0331c820a9c30a82451346203c40a8817096a1f9445f8d3500b5019e96c800680b73d14a48900a805f3a847208dbf054e1854003849d1d3600ec0178e9f0dee09744d18817117e225466c402f9b7e00ec7508e41054e18545b98b770c9600ac6f38245134626a4343880f102e158479088bf29223a8c0178e1300b602d4741402f89aa01c45b98b7705ee31cc95c805b0c6a1194436888907560bd474c402b80c209dc82340079c822f34059802b000e0a5c03d8e9d023e00bc627873b00ce3a7c134845d032e31cc17786471bcd065e01480ad28ba4e740674067979a3904059802b000e0a5c03d8e9d005e313c014873b023e019c6f38057049e065c751870301020bdc6398145015a033c3f187df0fb21fa443e80ef09b2135c88189e8832f093c0178c4f0052047c37993c510363c843f0882d019e0cac056820b18e500be08f84a716423a6c1218457005e3a7c37d84a4805f00bc12182711d06379c02b807d0fae218c21686171d4a0e7c078cf0b1ce501ee14b8627041e126c2518e9b189e1cec01781190d0a01ec751870505ee31cc02a80ad019e1f8c3ef8f110fd210f474f863901de12dc17a8ed880f7128c627811909363a6c017845b1d3e019c6f393c510361f8406780ab2705019e313827100a752349c14007805602cc5e68e41000e3a7408f8053189e00a406b87e30fbe1f343ec84b500ce01ec74f826908ba21f48038dda80f702cc0158e41179a001c0298c4f00523a7408f80d70fc61f343ef84b500ce01ec70991fd0bc603c46f38057049e08ea078c7030c7219fc313820f05fa09c43e880ed9dd20bec76c407b805602cc7208bcd000e014c62780291d3a047c06b87e30f9a1f7c25a80670e061fa415c82f708ce31cc0a282f10f0e01540568de703ee093c4ef900709ae03ba033cc4f179a390475193c51bce3f8c7518e41179a3a7408f82b905de31cc0a284cf09762772029cbcd000e3a7408f84a7059e2c8474d845700a611fc5334053805e090c1388de700ae01f43ea87d71e42218c21685df0475001e24d84a31d36313c017811901ae1f8c3ef87e50f9a3c443ec84b5106610f474f80531bce015c12793c51d46001c70991fd0bc608ea029c4a3189e126c74d820f0c7e09c4692845109da10b404f85e10c2e47f47528e130d0a3f4c93d402b81662f347208ea10056313c01482a90232035c3f187df0fce1f943e687d9096a22fc4198d351c26019c257862d00a6313c15480290232035c3f388bf0fbe1f8c3e687d90fca20cc25a8d351c26019c74e86f925260bc46f3824f25722b6a029ce9d1d4239047518715291e4f1473b86111bce3a7c752863f04e20e4433a8e83199a1144132805300fd019e15480671d46001e3f4811900520bdc6398055015a0bc46f3824f000e01ec19180ed030a06f41dc8eac80cf52449e28e770c2618446f38e9f1d363a94138804f08de4dac3a4916c80573a840598e4100560a5c0bf80f1179a065c74e811f0df23a8c33c80671e1e090c1948e9f0c16117480f88ab11663c8443f93c5078a230a194c243023e09c46f393c5207e3c8425d882d18e60cac105c2f30805065e24e80671d4603c617882f51bce3a641d18e8280cf3a6c3098bcd00ce3a7c13480b7a8e610f491b901e80cf19e4376802f0c26108c31092ef235209c474183671bce082c9e286331036208434188a50fe6218c4288699085a10c436287870e52116428c85ad1d4a148469e819728f639ca015cea11c8200ac74e86f900ce29bc38a871901662f3472092ef0486096c92d8e13104a0bfc63940679c822f340158e9d023e3a8437c80b301c60adc4e78e130e2a019c639805517c602c44128829096a093c3f5882d0dae379c076832913a60bec60b406785fe03c2015cea101662f34720849d1d36184c01580671d3e1bdc13494731a7e10f2033ce411d42019c751849d1d3600bc02392ef048609c47418de700ae496c709867b016e096c17f8c73254e152c3ea8d4084b73904201841b14c902de085811322fe31ca015c49d1d36184c0598bcd1c820adc709867b00563a7c37b8f3b087900ae05982b71c2619ec0718e41179a019c751849d1d3600bc05b802b04ca3a0a015c0b3179a39044df8271044a379c74189c300ae03c417f8c73254e152c1de802a81e33904201841b138902de7208bcd022631cc17e8de71d06044c63983a305fe3a6205ac67b0c26203c40a8817096a21a445f92d508621a741d383a5016a02dc2d687770b15019e24e8e9b0c26524445b88bb1e4212d478893c5087a379c74f827125de0adc7098be300ce31ca059cbcd1c8236fc016825b016603c462792750e96046474d80d709361f8c3ef87e51d3a1a3c3e684b510664a7c2ef85e108a63a8c79f82f705e231cc95c8de688a7046469540f19c8236fc12d802d0946) (ReplayFast.packedGroup 6 0x379c0008e9b094e313c39d811d05ee31cc2f38f21105a0cac17a8402800318c437d860d08aa0002030ce41000a3a7405c8e9f0df601ec033802f000e030c627811d01da384c05780d30fca20cc193824304a2379c03092de81db189c02082b905ee08cc639826f1f91030e72086fb094e2c8474d824304de183422a8de70c62000632988ab115a3c84431823b000210b205cc07b00ce001474e802f000e3904974827d052e0b3c3e88c4f08a211d47fc8e9a80f7019c0028e9d005e39046df807b1d3e1bec05c92751bfe0bc417b84a71bce31cc74d84551c5d02e66df8e4100f63a7c12e80051d3a045c017407b9b7e00bc05c8e41000e00bc03380c31bce09140028e9d00f6384c0768c4f0066047406b87e30fbe1a3c25a8ec90bc24cea076ce410186379c12287031d3a129c01e8e9b043e26a4407881108a2152c4178c73024a449c2bd8f5905fe106c2018ae90645030e38186390c3619fc10882770fa20bf4076407b80ce001474e802f1c823d746278033023a035c3f1868f0f9a0bdc63982f11bce09144d04067800a3a7401780071c823a8c3798067052e02e402086270466090c1378de70186384c610867d00f5030e3138041046609bc6f392e91d3e3d74627811d018631cc25d881e8187030c9c140b9a4ea3d746ff4067800a3a747208ea30de600bc0038067037a3a7c1058e130cfa02e42538b211d36090c13784550c1a41146f3420b800a3a8c03381bd0e2e00bc74e8e410de60ae453741bd800a3a7401780071c82524c9748e13059e02e633e8c4f23fa047405780b91051019e0028e9d005e39046df80671d3e097408bc24f189e129c05acc671d35019e6df80051d3a390475186f3016a31cc08b80672932379a05ac0051d3a390475186f3005e001c0338de7048a06f462784a7016a3a6c70989a908a241420dec033023a35f406b40b5857e0bcc12d4005805e001c720849b09463a6c6278035000a010431380b5052e1cec97482331d3e09bc6f381bd1d460bdc63980ad021e082c2f341bd800e00140178627008202d414b823304de379c12184a3189e126c74d80351c8206f463980ad021e093695d820ba73e033a0dec007000a00bc3138041016a0a5c1198e8304de379c2518e410e760bcc09ac3a31d3102d601780050c4e001c020820f0946313c24d8e9b006a127c72080b51d461c1433f83291d3e183409a8e13015e035480087e308a21f340de8de70bce31cc09784c9224e027c2868d9f18ca206417f80f8837b0104107806104de190c05182fb09e63b6209ac007000a02d475183291d3e00bc31380410946313c24d8e9b006a390415c82f7046631cc1378f451ae6379a05ac02f000a189c00380410946313c24d8e9b006a390402d8e130d0a524c15c8e9f04661bc4121825b052a0bcc0558c73021e4a5a02dc0af17ee0352002c02f0946313c24d8e9b000e390493a8c97000a3a8c01784a324ea313c24d8e9b006a39047a280d518e602bc05a4005805e128c93a8dbf189e126c74d8035000e39047ea880f102a3c843f28f4501aa31cc00280af1c260bbc6f38245256d00be7208ea1049a3a7c37b860b026a3a740178c4f055204740de8ea300b6379c1288631252a082a0dec60b1cee3c5445e800301731f94069402f826a3a74750824d1d3e182c72086f7005e016c6f382510c6202e40bf82f718e60bd408b85e71e4220b4201832a817306f410540b585ee384a02dcea11c820bf463982f11c2605fc05a402f849a04d438c8e9d1c823a8474f86f7000e3a8c33c802f052e05fc02d8de704a201ee71489af18e5016e7518e9d05de016a017cea11d4619e409a84cb049a1c6474e8e411d3e1bdc003802f0082083c03d8e770172049402e88b7117e0094449883504d2379c12886c71c56136c193426980ba01045ba8b7904de028c9bb857903124e3a09acea1049a3a7c3058e410dee00bc0038135189e0aa415b8ea304d2379c1288631023e384c17b8c73074b043c94a42b79d42001c017824d026a313c15b8e4105523a7c37b86790c5e39dc45b88bd117e3c8425a88930fca20d41d28de704a2179c2a886c5064a31cc70983eb17f90e96020806104de0e9c0518c73021602b406942b7800e39047898f9e826b3a8474f8135074a182c72086f704d2379c1288631023e384c15b82f504b509a6030826f25bd04d67508e9f1c823a8c09a8de7074a0944317860b0dee39dc6b588ba826b04d40208ea11c82018413780a308a209a41d2c297135a05fa134ce2b04ce3a0a126c02f041e001c31092e904d20b5c126863906521a2c25784252516181c39b856f17d90936134802f000e36b413e862100822dd45bc8ea3049a1c54257928b08ea19d431d912b2a1109367508e410dda09a46278007005e4ba414b827d0c42010423c83a51bce18cc1d38c73021e093478f43a780ba3fca1d2c47900c218fc05185050ce909a60038e4125b2379c1268ea11c82001c017826906523a7437c92e9008209f407192d91bce0a5c6d689bf14ba06f436c86d718e6356c52b928126ee0bfc26f84fb1d322ea45798de2865311e438442699c8200bc00392e9056e09f496c8de71d423a8c37682690e2a2974126c24d1d0509a60038b49208d093e08e80331e522a22105cc7305ee384c08fc67b0167472ca45402f9d4239040178e9d0df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c70982a3015e00a40304067800200140038de7005e313c7508dbf05560164a6f8e1280b3000416f800480a72f341948475095d00be7508bc31e462f0c6df82df1c260a8431c870b05d631cc2a5880f0576087c5e68e9b04fe11d4571402b85ce04d2003c00505ca0002002c0011d46001c002900d179a00ac74f802f1bce095c0298c4f15ea00a432792c71d36206c24d87e11d3a046c06740538c5e2f3425184a71d3a3a6ca3986ef0c1a34ec21e402f80563a7c0008007000a40345e682c504da2c847878c4f1d3651cc57a860d254204347fb402b8002001c002900d179a189c1628ea3178609ec62782331e1e2bd4014804b1d3633340178e1300a6379c02b8059103600ac9634059841a108c43187cb1e6e053c0788ea480a700140038001058a189c13d9008805f00140038001058a189c13d8052800b001c75180011b7e00bc0338e9f000a379c02c8c7305ba384c14f8c4f0946129c01d8e9d1d3621a43778455116634ba02ccdbf00ce3a7c0028de70496183c10480071d46000402c92bb10361f84431803b189e2bd4019807b019e088408883671d3a356c24d8e9b08462e5c3e58519029a057c666803f02f500ee30784a3094e3a7474d803b1fd1001675180671d3e36fc307802f000e00040028e13053e313c25184a71d3a3a6c01d8455085a21844498ede80f73a7c5e681ad021a065c22e947309363a72033c02f1b7e019c0038ea300021c3c30d807b1bce02c4709829f189e128c2538e9d1d3602d45e6846d04fe439ca6a886718e612ec52b40b58c3200ec124805708ae511c95b40b18002001c6df802f00f6379c75182dd18e602c46278af5006602d406787e30f9a535495d40b596ea2de40868111179a3a746ad827f08f2349486281af03524772058cf5d000d01ee30d870f1d460b8c8158c7308a20b6c709829f0162313c25184a71d3a3a6c25d803b0c3210b443087e900f64b645e6407b80aa0454077402f9b7e001c03d8e9f0c1e02e4709802f1bce092c05a8c4f006244b494e40b58946129c05a8e9c805f001c05b8bcd1d4619f40338001005e128c171803d026609cc07340b797ce20543f28869006210f405b40b99b7e01ec74f860f000e3a8c00082dd18e600146f3824b2576206c408821f253a02de74d84a7189d01ee6df8067000e000403d8e13016e02e4a6a402f989e2bd401740b9800e186c000870f1d460b8c8158c7308a23d6c41388291e221f940188c4f094e3a6c01d8619085902de7098ea314a209fc13a8bcd1bce31ec9638c4f1036129c408821f1d3501ee0008dbf00ce01ec16d827f29aa294203dcdbf00ce000416e8c731d462f34016807b189e03343f187cd204e294495d8f2c80f7000400382dd18e6015425184a7000a3a7474d8de7022a115c76d4067800e3a8c000829705960acc6278e1315ea19f4017cad90061001e75180011d42001c14b802f00ce384c15182a1189e36fc5e1827926463a7c2f5860900f64b5c056c0b91bcd01ee7508ea31d3e4b5c6f3807b00b2219c6394067852e3a8403392e926460b6c74f86091bce0b746398059017201ee37494ec80cf3a846df82ab08e6313a017c007052e3a8c7508001179a019c03d8e130546313c5e18e9f0c161ba4056802f04d63a0a056cbc31d3e3c3c24e826d1d3a379c22e816480f72f34750867900020b6c6f380b71d3e182c3748257005e030c627802900f631cc08680ad049902de00082db1bce2f0c627802905ba31cc08680ad019e1f8c3e6802b2575019e5e680071d463a8433c80011b7e185415582a1189e384c0338de7049202dc74f86e9005e030e24e82dd20963a7205bcea30c66092475080070542384c1558c4f005a185433c807b18e6088495d881b016e3a6c24e8e9d0dd638a205bc86306ce3a841558c4f0c2a082433c84230f9e2e5c4488e9d0a321cac38d84a11d4a37dc7e7407b85ba0002033cea1000e36fc15080051c2500be5e680b71d35001e7518ea10002001c74f8e77116e12d40178067179a01ec6f380c31c263d6c9618c73015e313c16189ae818709e41568a5101730954741407b85b6384c7ad8ff680cf00bc7518e77117a1f9445d8f11116e3c8421e8e9b00ce217c6f34067800209b416d8f0f1c260b0c62780af00520352017cea31cee22dc25a8f21000236fc0178e131eb631cc1718de704961542018c0331e9100be73b88bb0d1e36fc5f38bcd116e3c8400080051bce092ca6392bb189e31cc15889ae800f3a847518001000e2f0c310827b189e00bc5e68dad1a6e384c05792c310521f9406a80d3006200d40858ccd1d360e4494584750b6a417c053402f80022f0c627802900ce09ec16d82ad1bce2944015c2531d05001e7508ea3000236fc0038bcd0056313c019802f00cf53747094061924a0352017cdbf00023a8c7508007179a00ac627803305b60b7463980ad01aa1f8c34794d5298d00ae13f8dbf0c2a19e40178e130056379c319806118e653543e340618c2a0174940904708a211d474e8e9b291e00ec432842c80570b8c0158c731d3a3d6c782948e805f09fc1588a5105b65352003cdbf0c2a3a8c000802f1c26001c1718c731eb6209c34782bb04be3a0a017c615000a001e6f3824919dd001616d80019c82001c01780051d3a019c03d80410c4e02e474f86fb00c20a5c119824304de) (ReplayFast.packedGroup 6 0x29141da8cc485633efc5278abb052b3e84541426d9546292c53f83b510ed094627d857324c216c42ed81f3018a05941e78251154e462c5224251942e15cc93085b10bb607cc2b48209030a01d422182512a121d24995815d0ed210ac63e864b20ee118a128c40100d606742878319052a09b4527420995462ae41288a4a82cb2a6c5498a9d14861dd40758fa682bf16c42b985db03fa057c0b2820881bb037405c42098ae6498404f893b1c7d05960af875b0b6215cc2eb85db03fa13549308a1709f605944fc89b513ee27fc221832107c6256c10490eb14010826205885310b221d446584bf0e0215f43258ba082cb16c42b985d70bb607f40af9261013e135450b84fb02ca271c4e489cf0ad20ee40c287d3137e43ac47c875b07b235b4710416582be16c42b985d70bb607f426a9261142e13ec87583d902ca0aec3ad857315360ee481788551f3a3d9c6f08a9482cb2a8c54c8ad70ad20ee40c282bf206e1d1c3fe887117a1057e0af816513ea15cc9308a1713f2280c4f989b513fe0ec420341658b6215cc2eb84d524c2285c27d816505622a320b2c15f0ae6498427d81651f460824161c9c313aa274a104c32104110736437864c82cb285c27d8a9915722b5c53f85690eaa442c1f587f9107614b20afc57324c2285c0af8b0102ca27d44fc8a0313fe3e8c10f8afe82cb057c3c38b0103ee16c42b985d709aa498450b84fb1f460594158821f0412271c4e9877903990ac67d18a911f622a1c54285bf088615a43bc81850eaa1edc47888f3111621e49174209841222e454e4209928e0b120b2c9cf151a2a6455c8ad7062a15a44b3415f942e057c4fa8a01140626d457b89fe82bf15cc9308a170586057c4e294b313a5057e50b85b10ae613ec93082c302be0594a84815d0bae13541658a9100ca3e8c158416584122a320afca1709f615cc93082c302ca27144e389c913a6272c2b484430a1e057a0b2ca1709f615cc93085b10586175c26a816515560b2c557416589f6285c2b992610b620b0c2eb84d502ca0b2c54882bb15390b2e3ba82c5039b52ac0e641658ae6498450b84fb02c90b165428943152505962b1850f151a2a8c54c816515710b0e54789d1154a2aec4a18ab6857f027c4a68e2085770c840edc3b903b50ade7d88a8c852b14a477f8294856715b44fb42b193a6276c1dc9070855b27241908dee852b13847bf427987d2102a13ad18b148109ce044848484db16fc753426996be12ba12ec3b514e9096e4e189d3158226f212bc0af124909460df8c88849f354c8828d8c849b275450042498ada287a122d20d19f906e60dc9134839b0734543423b862e27c2110d18b13d9087e18b8321138108362ee8321231626f2105c31d064226fa104d4b31571076e0c287fb206d06f607d93bc835f138457241ad8642065e0c18ac282f715844cc41658886057e2df875522463eaa0abc5ad0a41053e1fb81fe829b151c30e407d8dc6027c109807c826b32d40e3412582ae0d7208ec18f1e95046e21384291b85045e39c90a0822b19bc33680a2805b00b432441118e6a2e52078c623294503be6aa8e7481db002400980e681af0a5c14a40d580824daa069c29701cd033e2ca8d0c819b15bc2bb8f188187164c3d540b98b2644a205bc59522e102d666790e70aae4672058c2e505c2527a056c6211e5d00163018429118a001203fc5111ddd01f617a80f880cf18c43284065940601d454e4061835e06a42ae40598026002c05240579dd63c62029c7371ec900ee2fb8768806743c40f3400381a6000c06b402f821200bc79940318a8a151c32491ac805f0194084402d8a8a1d9a015c1db0409001e3308836800b109c26940018002001401787070cfe001c80682c50c4e2f3435f802d1d3e00ac12b8f4280570004002802f0e0e001c16286270cfe1afc0168e9f201a2f340158c4f15ea00a41728de700ae00c424d8e9d02361174067939d00f900c60008005005e001c162900d179a1c1c313867f0d7e00b474f82e500ce379a016c6390e6500ae8068bcd094e2f0c5908e9b1d3e09b431b860d087a532c6f34007800a00047918dbf005e00140008007179a00ac02c8e13005a313c019829f00621f8c3478ec9043e183c74d8e9f04fe11d43e8402d85ca379c6df8499059604cc1758c73005a3a7c318803b28ae3c02016c67f0e0e186c31c827f25c602042369333099a1b92015c02f000a000424d84a31d36313c16f8e13053e00c4896821e800f36fc0028001005e001c6f380531d3a0164709802d189e0a7c01887df0a9631cc0158e82805b015c01684a71d36186422b842d10d61f7403e81151fb1014e6df802f0936128c74d8c4f0c320164709829f006244b494f402f800a00040178e9f00c200040028ea1005e3a7c0298c4f05ca379c31882e51bce0bac63982df1c2601ee33d82a30f8d014e029806185ca02b2029c0531b7e01845e682e51bce18c416182791e1e3a6c9c68ea505ca379c16f8e1310ce0ba46398f011036218c79b8e371cde3332030c0531b7e0b0c1728de700f63a740308e8280f71274033c64f1d35018602b8e7108ba22b445988630fb610f403f839f1d3633347398385219d014e1728de704960b946f3863105be384c150867b0f8e3f62017cea1000a00043858639000e379c0178c4f00ce3b9c0298001000a)) (q (ReplayFast.packedGroup 6 0x3e4010875b07f21efc3c088d3079e0bfc00380ad123a28d45198a15141623141f786970626529472484171abd02b63ad91b5013e234c37086dd079e001c0588ab3000e213c5588697062602b2058c00705dd02b646990790ed215dc04080ad039a105c0588d511a06091c67641cd877638e2010c0dd07f6527c3ad91f50f06168c0218f69079e001c8da81cd03ba1b8404f8417033a093c01082ef92923f4a174cf8f2865010e06e8f6900d61d6c1e791b500860ba41778a2b141e28dc1f7818709ba4c2a177c3f90eb646d4035875b0f7e027c2af82ef0756100c490865f0789100e16789f8878b06fc5148a2707de061c9e743ab941a0b3c50342ef833a1ee450242e981ba1d6c1fc87bf0b46234c36e86e1236a027c7b483cf01f2001c68b81cd082e06741278885136e14342a481e705fa00841c68fd3173e2442021c0dd0eb60fe43df91b5013e3da403583cf01f2010c1748a5f05de254432f42ef8b522adc2808a9a85d30b9c1778f98808703743ad83f90f7e168c46986dd0dc246d404f8f69079e03e468b81cd082e06741278885075615240f382fd00420e347e98765008625f2127c5a30b36164c3ad85c70aee197c127820f04260ba21d5c8d3039a105c7b483ab00d50086003875b236a14341fc87bf0b3e164c04f88d31ed20f3c3b48021108e020430f84aa8757234c2d4855f1daa4d8c44c87271f3a1da49fe80ad143229720e6c3f919ba195a0e1c5ab1f05037600380dd1515067e2ca85490d6503764fa8a8f01ba32ec52040dd93ea0f6c06e875b01f2159c54785ab03863edc0cf86d514aa2a140c283bb00f23b3c4e28d9b150e135c94484431132226c7ce886f20223f34869846083871d6c3bb819f151a1b5452a875b1312070c543873909ba1db456e85771136073454243a7938a13748168a86838724ec2d5898907fa2a1c26e8add2326226444d89c51f3a21bc071878f0c9a1a4c542843509fe231406187c4833f1d242b7876c81bb067c1ed8915122e1d6c00383fd038603720cfc3db01f22a3c8e487770eb6067c5468a550b56159c4c48a8709ba464c2e789c51132226c07d833301c63e74437878f0c9a1a4c54284ff12e212ba0cfc5ab0ace1d6c4c48a8d14aa2a1c0c283bb09ba173ca84856d113605745429011033d0cae2638207048903761fe8e210f7e186c30f85a301b90ca603c8a84864f104c208829885d349e4606421d89aa1a4ca34879081f303e410e800712920ba217fc00714d90bde0038a8a843b001c54580f9843a3da403582f70e4e03e417f91ab14990bfe7b4806b0b523e4a07cc21d05ee1d1c3938f6900d61d6c8fa83fb05fe254c4a880f885ff1dcc46c42f7843a3da401082e885df3e74a198cbb14950ba63ad91b507f2027c4b742e7997628f210ec3db0486001c1b38297079e08941978a8f127224f44fa85ab0eee1d6c2b38cbb030a29048e48989151a2a1c26e85cf112e226444d8f9d10de3f343c787270c221a547ab8a8508860b9c36a850f0e5216f43ab85e9101e1f7c416821d05d2081c2868ce885d30a5c08580e300060c8c60142e78ade117c7f742db852e0f6a167c5ab286613748e942cb9aa2521c5c982671ae10b162d5902328650afe0fa88088577504c52242b1800e2acc5d98ed515360ab62b6806a84f30fbc7e3426d804e35d20a6c6d707f2375436b906f07f2467407c8593029908366258e3d05523a4a0ecd1411485073e1dc83b113e506be0ae90190a75057e3bc942080ef2e445c6400782be15d4930809f0b623194a4084fb04da06bc00389c512762a14543875b037e11f43c0878308720764a7b864b229a1b540c38a550ac201dc6314007835e057c2ba9261013e16c4a4081cf11f22764136815f0b6252040e783e50aea49846329025139e23e40d7809f07b227440ec94f71396386499085ad0e4e1ce43c688c5000e082a0e7c26d02be15d49309025039e21cc55141cf8b62057c2ba85d709aa06bc13681cf06421d6c89d885304f1073e13680eb035e057c2ba9261013e16c42eb84d5204a13ec4a68a990eb606fc89d847d0fda1e043c1919503b2453452e41af84da16c40af85750bae1354930902518ca520427d81af150a2a1c79c8a91056e110c262887b101a0fd40e741af84da057c2d89481035e08268c589d2835f16c40af948118ca367c2ba902524c209b410684fb04120ab427d815f18ca16c46cf8575204a49841369481041a08241908f41035d08264a68a990a7a2aac2b08208841b0ac44e789d3041a2742158cf411e4a0ab419081af835e3f82136c15f0aea498404f85b1204a367c6329481137a2904494826d13b216c40af8d9f18ca15d4a4089bd204a292c9308a4104da0c84494809f149a0f64a7b8a4726424bfc2d68dfc84db292c1908a45149e0fac67f8fe082bf26cc0af4031943a00c2128c0af15b107663ad85730edd059603a8569215e40d20afc5b109f615cc50b85d724c2176c0af81f3082e03142098165136a027c3d384d50ae627b450189f913ee27fc50086c30eea03ac8a287af03b223843a985811ed61daa0b2c5b10ae6176c0af8413142e13ec930809f082e1e9c0b285b10ae6176c0629261142e13ec4e989c71392273c4e887751d5d05962d885730bb6057c2098a1709f6498404f84170f4e03140f9816504a209b41588a79154e) (ReplayFast.packedGroup 6 0x22c010801d0802001c4fe83db156203e40038a5b063a28c452440f9800e29245588225030e0f943bb8007158645046e0830d0642201414489cd1f3a342c0718aa905aa16b45a740ad8116008400e80071b662922045c0ad0042007400389fd15620f8c07c8a5b076e001c4a5894929fe27343ad898907fa022c55084e11d0903e63ad857b1ada001c6858aa90b5a252c4a494ff139a0c841f1878d08161c9c42c8f570eda232c54b864b0cc2139c38090030d822b4a058c747236102b6010801d08020f6c0038ab10eee02b452d83c1081e215442b8f9d202202c455485ad0f1e1a4c2b183c1000e252c4a481950802061439781a1139a01c403c80e3152e13fc25780b7086e0ff419540b1800e54242b6815d03322a5a056c0070eb60f8c0568aa90ac616b41128777000e06141dc897708120574429885510923e747e6878f0e4e1a4c7ab8399152e0d5c0b283c7139a0a240718a08815b001c3ad87491eae2a5c2b491ff12ed01a61f2830f07823dc2018c75b225e19bc7e8874722c21d7c3dd8030805f1c9c7af40218eb60074200800700d200bc2bd8021287a03e48508d0b1f6e0e3c566878911b625144948ac91259008600e840107b600740178069004229342618d0b15590086010807d0986342c555407d87ca477a010c7770b561d6c0038a4b07c630dc7fa89bd1dfa212443a8d0b01c60ccc15d8a4709ba157c7dd841d26c652e41db86930dda1c9c4278f57044a076401082d4805f007420083db003a01a4017807d140229347f38efd10a606fc0c183e512a625443ad8f691fa20ee45568781080a20e47c0830d09aa363a03ecf69296227b426189fa805f007420083db003a01a4017807d149a28044e881ad156d00be00e8069005e29348e68a00814752c44ff402f8666504c0174069803a10041ed8069003a028c6858ddf015a02c44e88ab7155a0f8c081c5a9186d028e3ad80a3071e4282056c71d29fe07a449680ad0422083c5d340b187c612042d58d0b016252e42af8c39155502c61fe875b131212040c58d0b0af6171c1868103139e25345518aab0636022c26f855f14ba2dec6ae8095044a4bf40584103861a0ff43ad8989090216ac0c58d0b1bbe15ec2e38c37041623e44e589c9044a4bf4570808b0abe13741228b7b012a02c65f880b103562572034c01d08020f6c00e8069020628044e8801d07c60ee48e48ab71f723b42081d1c900fb52c42d589b50a7227fa034c01d23921d6c4c48069156e280455284dd0ace37cc2ea40698eb626248e48333005f1ddc2d5829707c652c44ff89f91fea13744248875286e038c44c88a31f3a21747e6878f0816421439386930dda27bc21d950505aa27dc010c2892672161c1e6401d80d20084981838317de4014993875b0af6171c8da83f911a6027c42387bf00fa00742cd82bf005e36dc20b924c80d30084034943d000e15ec3ad8fb721420e3c05180f9159a1e2446d8975071a45841a08a1881f3003c00888da81471d6c7db943d0af6062c6ef81b3036a236c0f48017001e028a034c00700d22a2a055ccb71c9e146c731406992762a3c010806901f20f6c05580070406213c685875b0af6045c3b687270e721d1c1c78383071a23145d38dbd02060abc16482e105c6321c6738d111abe088c69c4117800e080c4279303071e0e340d88cf31aa24b641238d0681f3008407c8a8f0af61d6c3b68749012a157c36a410387c21f143b981c30abe0fbc52340f987b61d6c01080ab00d2001c19990a1071a2a3c06eca19109d02ae17b80690eb600842bd8d6d0486171c003836707b6089419792fd01ba080c4f194e9276224ec08b81030eda0e3c7e280f90155040e4f180f90205045e3ad81171189040e330832f0af6090c0558ee3011209dc012828d060a040c286844f16461572055c297032a15640c6802501560a34248850d1ad2352468a92c310460f0a06ec0dd07b60cbc112875b004215ec6b68097121e0a04a36866105f60be470a883681bb01a401083db044a037449d875b0af635b419792fd039a1db41418739047e231407c8e16839b037401083db044a0cbc97e806912761d6c2bd8d6d108e03e64c789971206258c2b2884081bb1d6c010857b1ada01a404b83db044a0d14143828128da198406e9335130e400c1c783811b9a1f1206ec55901ba180c75540dd831a06242a7875b0b8e400c06c87c505fa0bc40a282d5093e125468585a50376290413c86d4816319cc33091491f8a45dc96c844f00c22dec5a083a316d102b6a7f86df0be617ec33a40958af61db4393936280d3001c010848112f60ff40c5875b07b615ec056806913262bc457689e50a6a138404580b1058e0b2406180b7294e1f12045c48112f60ff46ef875b0af6062c003850d01ba1db41c783832292056c04580952a2d03763ad85c708ee390c3348515118902c671a8e4507462782034c0ad0042342c36a8a8f1daa2274465855f090225ec1fe8ddf0eb615ec0c585c726c61c9c49d8a55151a27143b684e9063e192c38086c10f8a390c2cd85a31aca477403481e6815b001c54580211bbe342c36a855f090225ec1fe8ed5151e2274465889b10de225c43a857b0eb635b49b187271eae1db4325866112762a345438a85138a400c2218d610f8a1b048a9402181ba45ac010404387de3702010c04301ba))) (q (q (ReplayFast.packedGroup 6 0x1c4411f86ac83330eec1888e3281bb001c4e689fd079e29b4897876914b619b41dd831100e6029c5df8411178d028e021800712962524018835301461ce43a386d301b9028e003804313fa06b4524803106a60f3c89787690cda066412484130145066600387690cda2a5c2b4866306a6252c4a48aa1012a01ac2b78f6718a21d6436680dc812b0fcc3ba85ad0129028e27c84d101fe43e40d3844d014902560c387550a1e16fc0f390e880fb42843b486630d95010e0cc807d003a010c1598a4f09860702021c07d0332028c0218031003a0f6c15980950383342c55740958af6255c4aa906113a60f8c3bb85ab0a1e157c76a8fbb2972225c44d83b7061a21bc53082250cde4bf41438095153a01c43a984e50382344c55341c190ea212422190870b7a0e841e583c70b0e07046a684be85670074051819915210ab62bd8ba50ed250bc388419980fa06641f380a30b560f6c6c08f95061a37642af85651a162a541db87b514b1066605185ab03323e24520419980fa028c49f893b0b560074a7f89c51f4625a490784e50abe2a142b686d480fb01f400e8199034752c45014199803a01f40518a9080fb1ddc03e94ab07ce483c2af8565056627ea03ec0a304e60fc4907855f0aca01f2051c043003a0f3c0cc80a314e616ac7c481eb079e28f2051c199082e010c1e78401006206741e780a2833300c40cc81a3043b0cfc1e782ac834706640218031209a062c1e7827900ba0ac433781e5082212e20ccc043079e00740cc81a3143632ec56341a38b563e2451e4199973200c2051c7490ade44bc3b489ab0971010e14b83db0346105c0cc80a3052e1ddc2d58031003a342c03582b1008644bc058866f0e4e1ce45f986d30e22087438b40438af62e940f58413082e1ddc003884f058a0a240218a4e858b15ec0f581f5052e0b140d48a4f13a60c441f7884d16962d3407689af271e0c02162c297149e274c18883ef109a418c0768240857f305496b8bc485630e341c587691eea4ba48a441a3814600c41588115852e09dc13c866f0cda4ba4a4a81a3067e0a5c62f9383116101764b68f8504f201740b681148563028c14b803106a6107c158915b1f82025c6b7838b05da0a1c386832685630ac40188353000e213c15dc41f07c20b2a040c29725d2317c14c89af01020c12158d04d01450666051909f03310abe9278d4b188633ea156c00704ee09e433792e925b230544274279a5461da41c7915e84ef15ec8a38b450361072e6298cc3168d037628287150e2e196c35640a3852e0f6c051801d04ee0a5c3bb85ab006209e42b389b90386225c44c87271dfa3e743c78693067e072c4e98505000e1da48978f1701b9072e52781bf030614a40e59163154d09e600e80a3140509de16d80a3003a00c414b80210eee280c2b389b90386226c393901113a61dc42fe40a3852e028c1ed427591c2349c473424f985a0aac6c940a3849e09cc051424f8062093c139c5672371093e14b85ab212e23d47f680211a2626d44fc84df25122b7415689f684931b6431290fa814716ac7c489ec8063001c0188ab30146001c00e80311569088e0fa9265209e0e3c7ba41e7830e143c0df85610886222c2c58807097a23a2051c0a30062001c7b140a38062001c55881e7000e028c018822303d20bdc57b89cc8447028c0f380070af6062c01894e91f8a450c0b682f707ce25244a5810115ce077c1398a5a83cf028c01881cd800e2a2ca5989fc8147001c0188ab1079e00c40038a6d0062001c0d689cd06320fdc05184171979028e4a58949014506b61e7802081470914004800b212e23bc7ce93fd0b4e16b46e7806a806300740188abb014600c48c58a4c822f214c4018efd1f6616042bf931e814700740188abb00622adc0518031022e15ec6858a8f12a2254c55683e720c216a461b89d0822f00c40518a8f015b2b1450040a380622adc018801d01462aec52683ad0561028e018801d157600c41e78a7107ee36e403587491eea47ec7b387590146105c4e883f106323932051d20d083e07941b28d8680fb09245104031803a00c403e80ad212e23d47f680a31a163b5455540ad80620074468807d957202b403e8a4e815b16ac1f1895512ae30dca5889d329fe280a045c2071a6500c62d58031011602b408b81648333342c76a806a82cb3e245254117815a0f3c84b88ef1f3a50cc07cd18b147902b61e785ab015a425c47788f50cb23e747f694170d2603e40c581eb12da3e14685815d00d6157c56e851f09aa10ac4a6894f29fe30ec25740f987e2348c4ff40ad879e02b4685806b0abe1ddc2d58755212e0fc444388ef09d23e74a1989c1126224cca7f40ad879e1d5484b83f111de3e74a1994c513e1022e00e808b015a2b540df8cbb07de28e47e38d0b00d502b61e780ad1a1601ac1748a72815b293c65d8a028117007455c83cf003a022c685806b0abe29cc4aa8957058a53fc4e9408b879e16ac00e8a73140650cc2b388e7058a0b3c7f689d3154e17342448fff153900860108d16806300740188275167a2b2c0df8cbb1446342c7e38aee806300745468a910eee16ac7d1914f0eaa23d46cc8fed150a15b436a8add09d20e9a010c33907ee2e3a00ec021003a001c559401d8116008400e80071292252c46d89fd015a292401894b714b502b68e4808b815a) (ReplayFast.packedGroup 6 0x26520f3c00f07290786007839283b7003c1ee41cd801e0f5a0e0c00f07b106b63028c4c834f1df439241a1801e327a0ccc00f2991065e0078f2682e723740ba416d852e241a0b3c33b045504a61b3853081230fdc048411786ce2eea08acbb7089504160078bfa82030e0c44640f98aa63d5206ecc8d180102de3ae9080812b07a47de408187f21e4a036c5b71c1901a61b38bc08093479c607404384720782013c107013e040200ec00f045a0e6c02282d0801f00740368c5700da0124007801d07a2001c0138a8b07aa29b402489cd062a01b44fe82070e8645bc52d806903b6292454b84fd00850126003801d004e2ad43bc83d115160f9c0368949129601248548a49037e502a024c007004e27f40368007003a009c1ea8a6d07a22a2c4a4894b22de012452d8069149101b6040801d260a00741e88007004e2a2c1ea8a6d15620c5c4fe806d003a43ac040c01d07a2001c0138a8b07aa29b45588317116a2ad2036c1971491009e00e80270ef6428c04a4027803a0f440138fa3012a45bc1ea806d0a56425406e82b108160c3450c8a611b722962036c06d01020c3c4f88ac514e502064f78ac514c101b6040885301ba3ecc80c815d212e01b204ac095003a4c14295802707aa0f447d180dd0816041405b80f59b722aaa05bc01d07a24c140138fa30a56037420583d527be087c498893329fe03e204ac0f5004e00741ea8f6d21d63da41f08095016d04165398317157103d6013801d07aa0f447d180b710a603747d9901902ba425c5398ab9062e01b205bc40b08120ee405b40dd90a6216c7d98fed1daa170205bc23b13fd0256429885b1dfa3fb476a8a471fce27ea040c40b07ce29cc5018bbd14c101b6501856712b1009e00e83d1000e02540138081016e080c06e806d1521037600e83d1016e2904013852b23821b5205bc081003a009c29586d50b52157c1e8908d01b9020600e8027260a020205ac18b27f2059c0b681011d0d020600e80270a561b542d4855f07a202544e28a8d09d2173c44b8fb3212e2a42013c01d07a202544e2893b127e020401380b7148242ac36b90dd0d3e0f848a08a111dfa1b5444b8add26f2135405a8a86816f423400e4027810200741e88007012a081c05b8027148102de040801d07a2001c04a820713ea271449d893f07aa29943a1916f14aa01cc18887710ffa16e483680430fde0e1c5fc4081803a0f444fa8567012a2714546808110822902040c01d07a202048758a90810300741e880811519025600e80950a561b542d4855f07a2174444b8efd016e0254240801d07a2025429586d50b52157c06ec05d152102de8a08a40812b007404a93cb003a0f4405b8a41151a02543bd89f512763db48ac86b707c24bac77e889728262314543872509ba0e0456e90190da902de04a90eb0039025600e83d1000e2a4404a8a8d016e29041008027837e009a05bc01d07a22a4404a8a8d127624fc024c7430091025600e83d10103020436a856d150a427c5d94081803a0f444fa856700e316a402e406d803a4f041c7915f2155009e00e86b107a20f54532874320da0ffc59e91410ee6357c4028b07004d003e00e8bb70d6216e429583d50af61d0c84a8bdd20da19b4331800f24f210fc05c40498b721ac42828e1d20da168c061877d01c223b48788128808716e43588bb720da167c06184ab24f232d4024810117f100862b3805c803b010c0038ab3003a010c0108aba80630fb408b402180861de40108a4d037e26ea010c06d08020f6c0188043066a0f9c3bc895312a20084a7f89d10eaa3ea40b988f5076e3fb452f9283044a4bf454d406d80862a3c021807100da0f3c538802100620cfc2dd8d0b022a0ac403584130a1e157c2d4877913a229341f984c1037e1d540c38ed31b822a9440382890db2222c4268c3508824fda036c02103ea010c1e78a7100620cfc2bd8277174a2bec0368279012e090404f809504260202038c043151e008444080308043008402180ac8043010c54780b70ace00c4021833f0ef21d540c283f1004229340df8ed3100e2034808883f11ee1edc360807114be44bc33787490e2e514c0354071830a0eec0d083af00e201e411c8a9b0cda0412010c04312a6254401883cf14e20cfc01083f713a2066452f912f0cde02c439c838d05061b4c11f87170e223f4c2518685109902de0218a0080bb43cc84b404380ba007400380431569028e35a80e30a0a02da036d0f921f6134407f86d9012e031c036830480bb001c0218f6300ba028c2bd80430062001c1ed894b129241841f889cd15163eac47b885d20fe296c337833525461abc1564095867e15ec37e81f529d22bec13c827725b2198c06e405d81460f3c01882b10af6010c003809500ba03d42098a6d07e20cfc3ba80071292252c5248dc1051230d4a5286a118a103d601880a30086025402e821c812b0cfc685806b079e15ec00386fd03ea088c82694e915f609e413b92d90cc6025487d80ff0db2031c1824095813e03744b5899d134e158404a40dd804a03d462886cd052501760f5818b00ba410a051c0a300860732051c775008600c400383cf14da27f405189cd07e2037439387390e8e1d241c6806b0b5a069c52481ff037e43846e0880505123e740138790834f001c1f8894b129229b41fb833f0da6066452d866f0506)) (q (ReplayFast.packedGroup 6 0xd0c003842103e6070c1c6805303f239ec2d785110ae6082401d85c31c164fac3b08c3128de096c3a288e50c0e0a3c34082d31a0a04241828271000e10840f9841b032a3adca3882b084b7014c5a8800706864cac7a3849d0d51070e0328573041200841a18007084207cc0fc81790386382c114ca3f1a362a0a104c35f20a61c843b541c3871a01920caca4b15822ae20b2c661283d0226044872282c71d643378bf30d5e448438882291d290196010834300ca058c112866f17520a0c17d83430cde2e220b1c02100ca44bc0b2816320a6065455a8a7d11020d641f889fd076a0fdc735419580420194897872702ca058c440819523a24d520caca030ace4d8a0b2c163072a008403281630686096c0ca83e1225e1c9c3378bf311c605920cac02100ca44bc39383430cde2fcc0b1841f03fe0b840b2877526aa070c13a856507ea290a0b2c317149d058e161806582c60fdc010926902ca058c0108343032a01947cd8ab480cb0594010834302c606541c582091136404444c8f9d0b560f6c2b3838f13aa41247e6910b00d61c9c2938064832b0fdc0f5838282cb00840b183f70575058e1c38021068605940b18f6f06ae08220b2c393032a342c0358f6f0b5a0c7c0b284e915ba0d5e44b8fb30786425c527431f863e0d5c20f439387260e565248ab5158229f21c9c25b0b56059427483c312d2293a1c3c02107f20aea0b2c16515710aee9348ffa82c70e1c4e64073976a01aa010c07314be01cc15d802103f207cc4f7838d14c21d541e0402180e60aec52d85ab02c6298480a81eb004227ba0b1c2bb02c623fa1c6c00711fd0b0e7e58d9482c7003c2098ffa80e7058c00382bb071a104c20b800f1ff60b0c0398195049a0e5455a839314f90e563bb81950ace16ac0e1838f0e4e0efc3b48bcb1b5a28621c6c2bb02c6104c0078ffb071a0e540f589f30726280a1cacffb149e28fc1c9c3f107663a221c6c2bb02c6001c209800f1ff60c7c20b81c903fe15ec1c68ba5057e083c1eb438d9ff60e3455a8ab107e60e7a1c6cffb07850c7e1e281eb13690ace2bb82b2848f1d742bb94188443091c5d84209a86e26e4274856713fd058e47f831f06620aec0f981f904120e343aa839308361de41f087b111e24044110807307761cbc5e58563014e058c0354393857623fc18f81f903e60cc41c68393077638f48c5839487270aec47f831f03f207cc1988221071b280c50b83bb072638f2104c20913790c7e47f82bb074207fc19883f7071a273455a89fd07760e8c18f936115610e8e1f88e32871b0aec1d081ff071a0fdc9b0438d874223fc1c689d1074628021c6c3db04e6274c55d85ab07190e8647f82bb03d60cc41e783a107b22924527892b149a16ac02e89690aca13541888a4287b30aec47f81eb079e0f1419883a107af3cd48c5831792ae45041f78efd286a225c5539283062e2a721e7c2bb03d623fc1e783d71492293c52683d914950f5e47f83cf1e6a0f0e1e187791f1216044dd43c395760f0c55c43cf857607ac1e243cd9b8e3a3c12f8bce87470e8c55b43c5937a27444e692cb13a50aee1e782bb14b60f1415d83cd13de297c1398a60878b0aec80a83fb19d50aee15d884b079a27f455a83bb078a32cc53e8c23173229221e2c9cd15620cc41e242bb90960f341eb834b05750f5e1eb83db07760cc41fb8d211a8e0fc41c943db936a280450189ff07b313a43c243d786620f541dd8d2107263b841ca43d59ee627b21e6c331079a0f460038420879b0f3480a8f8512da00fc496892f04890f3e00394be879b0cc415d43cb857e0f1e2bd82ff0ed21dac6d6914687073e144b69389241a00fc0838601004d0d5e2af85ab07c21ddc1e38755110e0d5c7c4838286af0f844e78d9906ae53bc4e343c793a6293c4208ab8878b0c7c69043c3923e45021cdc1ef0692517a14ac39b0b563e2414a43c1a6a228ea1d3c3d3074d0ebe3a083ab8d7a1e8a1d3c6bd284e01aa1d1c5670ee2404c57543a1841e084c35a82d2872f280c4f6839713e50a5614a8a4e873f0c7c726439b9f22293a1ccca0313da2b044f943978eaa10ba1cac9bd063e292a1c9c9d3063e2ae2126cabb049a2a021c7c9f300422a0a1c6ca030ace47543b8438b93a6270c4ea89b4870f27444de8cbb13690d961b28a5a870713a45254381957629347708a0086cb29844f78ee114750d5e26e84e913910cae670836b19c50c9e59485110ade11243a485270ed2014c7ba91dd13220ab218dc7750ace070a18cd0a10d4e1e8a18bc4f5062100162f880048627003c9be43119f6e19b45ce430f8af6160a17fc39101aa06c217bc37718f10bbe0fa931c85d336e403542e1980a53320f3c215041e079a168c023084a1b440be42cfa492350a122c3f704890b2e6a88d43073e341a0b9c009002a05ca164c6e91cad09ae5c68c4b04d63152162d033214e18a43a18759201a0ab20abc72702ad0ace3ae90d4826b04d4035419f801e356a09ac1ef07ee47ec0cf81dc817702ec09a403b8cc200ea02dc29b00b50ac60038e9e822b04547d640dd85520372156c00f24e10a4e00783de8513003c99f4279801e0e5a0a6c33f029909de0078f0281cb003c07242498aee111a11dc00f1715010e18680428473003c55f422d801e106a115c00726f5014e3ac80528447003c82b421d801e) (q (ReplayFast.packedGroup 6 0x397209fc13f0dea1bbc730413f8592395209accc90de61be475f41298de21bec75d40fd85ee320a058ca4b26a227fa053c13f0256046c910407986ee35e2039c8b100e60a6203bc2a31c0101ce05e911680cb0b7c16e8e1480c333cc6ba82ab17fd014e2b3856513ed007600e839b00a601dc4a4894b00c2003c039801d069229240c3822d15be029c4fe8a970ad245ac0328ab514b60eec03c4053803a0e6c058806100e60074029808f001e2b7c1c040a780e600741a485090621014e2d5807300c2003c00e8349045a0f8456f80b102ce029c2b3805281cb1414447406180c201dc53e801d00e6174c030807701ca03f43fa8a4881fb02c4030807715690396094806100ee27f2030c01d00e6023c09a8a810b5604d40588a830eea04d409489f30ace0394039801d1dc21d5451f81ef01fa29e41f8888709ae018209ac01d00e6023c09a80b10252093209ac135003a01cc09485d3052a27b45608182826b039400e834900e619bc5f9912f025225cc3c48df500d604d482489ec826b01cc072912f1ff60f8439385ab13ad04a600e8073124e039603b80e514fa01cc0b4801d01ca01dc0478ab31f42292203cc0790fed039600e8073011e3f0c09a816901ca2a0455d8a4d0fea2802072c169026a3f0c094816301ca2a0a0b1c3b302c505a603985d30039058e14a8396826b0074039808f00ee41340b7412993de05ac53040b1858601ca03bc073003a07ec115407380e6240403980b100ee007417783a7027629f44fe816102f21052058c01d03f64c7203bc077120201ca03bc073003a01dc0f7931c80ef02c4094807701c904a6039890100ee01cc6518a8281cb28fc77089f280ef0d9c03983d301620e9c1d78179003a4c740f785a90abe0f4c2e88ccd112e058477e807681630074177807381ca001c0588ab30162058c0ca80e5001e001c00e8ab514fa25244a589d5212e27f447781691f3a01ca058c163032a0394007801d01622aec55b8a81049a1de41f894c10eaa1b7c2c08d99153502c60728195003a058c0f7800f0b5602c45418a7f0eea0fc484b812911de23d453b8f9d1fda1b7c3c789f3030a4fa437c8a53077652f2058c19301ca065400e8163001e0d240ee81bb2982255c058813483270074826816382c60654072800f000e0e520b1c19501ca003c0b18abb149a2b04540416381ca0654007801d069216ac0c981f502c62a0c1f8877702521ffc53b4193852a0e620b1c0e5032a001c007801d069207d42bd8afb0eee058c0b7c01d03ea0d2480a83c703261d4460a4163865a025ca8e815d28da0624396806b02de058c405419581ca003c7e14193803a07d41a483cb2029039600e8edd01c906162b3922c82d7275452941699f0a05a4a7a4129a13229fa072c01d297e07ec0fa80e5156227f45598a490eee23fc55a913507e606e44068aa111ee500a072c129003a0d240719381297e07d447f8381003a07d40fd80e3030a089407292f5051a064c3e1816a830b16ac0b385671372226c80888971dfa0d940c281932a121d24293815d033607620c9c5ab02ce159c035819300ba293a0c9cfaf03070fbc0534129803a038ca5f81fb03ea23fc0c1812913fa29f45598ab51562292403587c1037240f42da8e83154223841b6878a830723fc00e94bf03ea0f5414a824c82cf27b47c48a0282c7255c4958ac1126d03fe07f8cf482532acc4fe904914f902c650190491505029e5019489149d01de8a089ec80c34fa453b403b8cc2506a00ec03b1202007201dc01d07a60cc420d83f72666059c39a87410e7e414c030803b0b863ddc2d9857302f2382c541893501621d7412381650ede029c31f8077182a4dac004800d032602dc5828b5504ca2dc203bd18b15790186011801105a204a201dc01d0b7200741e983310836059c39a807707ee07fc2bd873f0e824ccc0c189c302c602c43ae8165254618f435e9207159e166c2cb814f05e601840c68189294200ea0c1c01d07a60cc420d81670e6a01dc1fb81ff0af61d04829873f1c1632740d280b10eba4a8c0a7920682cf00741e983aa825304a44b0918b1319058e4c58985130647044af414f8b36165c8ee90b2821306241b140b1a16648aa03bc01d07a652fa032c34b225e19bc112873902ce2fcc141871105f208fc3518e151ba1014e97b936080774e8c03b811302322f4a010cde51772097c6c1401d80760074010895100a601940ae80b080cb00841a1805307a200740fc8a0103e6293401d926907c24bac40390110306274463e84fb1535014e00e8ab313a200ec010834300a64ca40a7926880a708941a192fd1a162a6c03584e5265249a40f583e128aa293201dc01d004200ec029800711fe0932029c34303f20f4201dc01d00763f0c126403b9f860074010834312a2254c55d8ab30ef236441f8875513a2254c4a88a4d144a450455b880d22d219bc47b86af11d50076032803b003a141c193401d804200ec032800706864ca420d81f903e608ec2b98165016249b400e805309f643fa029c7390ae6089400385c306864c1c140876305da235402940b18ae605940588343000e08940f0828906b6008c303828f00a71aec169401d844a31a400e803f15f900ee032800700420d0c210841b03f2070c73d803b02c6342201dc06500420d0c003842103e60e3411480650042) (ReplayFast.packedGroup 6 0x7c073802f0be2019203ec01d0022007c073802f0be202a405a806580fa0cdc03240b58152026400e8011003e039c0178005084a17fc01185f10d7e1b4405a85b900d605dc0ff8103066e08cc04f85c5084a10a42898023003e071c2c890f50f2a33945ea4103803a00bc00885f1206608dc62f40a9803a004400f8023003249aa032c23300ca105c78e407d803a00bc00885f101ee30340078236800b00140cf807d000a0044301802306c20b448af81b125464b64165407d800a356c03e8083803a076a03ec6030c0a17c4054807d06ce24fc47d89530762048448c894b113e508c4a789570d92306a03ec93f015200142bd809f12a624dc2ec80230032004400f84250ae2020c4a5807d098624aa054c0051f0e02a44a58787013e23ec49f892b1e620fa48e089570eb64304081894e815300147c3894b12321e1c6ef814d12ad00160548004829b3cc42af805c80fb004400f80190046377c4ab83eb084a483ca11855f12fe24da002c09f00fa0534a1c8004829b01f40fc894b084a1b44035892b28d63b92002c07d03f200740178005002217fc2f88167046e026435f814c82cf2464212857100d6255c4a5855f246224aa0a6c065082e0aba03ec12104050196017807d00ca3022090c005016904562bd90be81ef1e84075c2d7005d02d604f8425085213ba002c57b013e004400f80e7003a001407580a98022008c3028ddf004e07b408d8919129613544b48956800b004400f80e7003a15ec04f85c50a26008c30284270bb224644a580050316377c0138f3d238e157408d86c112ae25047d1875309aa02d2002c011003e039c00e857b013e176448c80990196180c30285f101ee231400284cb01d2135404080a881ef0ffc59f8d6281d7498410140b58aca3ed2054c8fb0242252a04cc09f09e21b642654081927e23ec190894e80fb0b646c5802e80a30314000402f80a229941f1802e80a3014453983f1005d01460408051147a07bc01783e11a2e08e47fd405187de00be4998931005e014441e802f00a203dc53680b513e201f453881db2912367451e407d805e014407b8a6d229628f40df8fc71b6229aa028c0f714da02d40408a7300fa299c02888010131014607b8a6d14e616ac8a788f51fda014490e89f080a302a4535807d14ce02044988050815301f453380f714da29cc3aa855f01d6026651e8ee113e202d401780810132451c0d8904f299a091c7ba8a5123ca0cf415f407d805e03dc5368a730eaa01f453789331262159427180eb015228f45388ee113e20c3c5318c6114d616a490c40f7816a4082075c07d14de03ac05a808114e602a440040b5810200bc0fa89f103f629b40f78a3d1dc229cc200819d1b625224538407d805e02040478a7100fa29b405a81f503de0b9c4f840b5805e02040478353012b076c210407d8a160202017c02f14da15cc2818080805f299404080b5039a00bc07b8095147a00bc26a89331262053408a8a7129124d8c4f8872700f904564988114812b00bc49880eb14de025408a8a70812b05340408933126216ac4dc94b911460c3442e809508120ee44f8402f94d2059c26b84dd14ce29bc336816913e205ac51e816f241e4d8c0178a7282df13540408a7127da3eb43589175100204dc061416ba9124d14538907d14c505a653484dd14de135c533866d09aa02040b48099090629ac23f85571daa10ac44c86590a3a1c9c86541678abe159c535816913e1053604085670aca27c427b8a6681ef29bc271901714cd03ae04084dd09c629a48168a66816b02d42b385d5114621747f28a64816b02d45398a6501d6298c07b8a711b620ec47dd8a6a81ef299405a8a7301d6298ca1b88a310ba50a2075c9f101d628f468584c314d503ae2408080816b29940408933126202d40758a3d158a53fc4f840eb81d63b844f840eb816a03ac97d8a7081d714ac07b40b58eaa298c532808112624f1c4f880b50abe15940b38a6a816b1eb404080a9016a17541d68a3c816b07a440040a98b564d62040c0b514da02044e080a9147a03ac539903d112e4a0c0b78a6709d24d0453740f7a38229aa075c0a9147a02d45368081138250e43718a6522b229c41f289eb29124fec10f89f1287a29ba054c0810152427c05a8a6d0102270494191c714cd02d66828080815326045394081816a020453280a901ee28ba05ac0a903ee020453280b503da27c407594b314e503ae0408a650152001c74640b5a04202a2040c0a91a0202a451e902114d227040758401015207dc499893103f206742b58081124629ca054ca69138229b405a8a65015228f40e894350d82234c6bd40a994da02d45328a691382137c499893107ee02a4537814d14e605ac0c1883d13e1060e9998a710b56503452883131ff505ae53281eb02d505364e08a6914da137c0c140a994da24cc0c28a65029a02a40f5819c816b29a44e08a6d09be02d40c2ca730307427c0b7cadd286e4a0c5358a71285a299a05ac9c114d229b40b78a3d2392100453489c114da137c0b78a3d07c607341fe8933126229bc10f818307720edc1d889f114a2298c05a850d1d2d060e206885b1fda43aca1b8a7082df0fa4a1a416b94ca0fec6d5819c82d329a449884df09ae27040b3c05114cd04a618681290269019e12a806682c7036c24684b0827f04fc7298e5b0dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x3140078411242201ac4d880e70f36199a073c0ab018a003c2089211003a00bc78e806b818a007401789b1001e3c3c6ac80f1247a406c64293d11df614bc615811b00d60a8c1d4816104d627ba055c01d005e26c4007816d1e1e48f4118822f27a2497c2ce852f0bde0034035836101ce02ac091812117920dcc14d8be082db03140b6801d005e22c400e83f7110505b6062816c829f031403e8411241a078c0cf81e50b2a16840268549031605d43cd84b2800b00140a741f7800a09120fac005063100ce002803283e700145af41ed800a31020f5c005201d079e0028f4683c300146c440f9800a03e20eec0050ebd07660028b5683a7001439e41d1800a43c20e1c00529fd06fe0028e468377001435541b9800a4d2a06cc00501b106de002914c835b001499b41a7800a4472079c00501e5067e0029040833b001480e419b800a1b6a0cac0052165059e0028f7a812b00148014089800a231a032c0050d7101460028606804b0014012404988f6501c150824e802f01240fa834f00a20074017827708320014024809703ea3b8c0c4857b01120d3ca36801716be1bf49db405180a200740ed804903ea0d3c20c83670af6005a028c36700c9005e002804903ea005c04b834f065a0074028946d1426062417c8b5f17e901960248097069e0cb400e805103ea451c2bd8ee30f7a1dbc8508189042e1d0491d82ed02cd012602480951eee296c04a80650092007c51d8095037e4ccca608a6080231e6c00841938a5600746304095867a07d400e809480930cf402441918a82153c0db4187879a061c13082631795061e83d8dba8267001409980e11de505a605c9346809307d40248420820b00746cb4069800a09a2024c1f50486007408287bd0106061c3cd81690b721e6401789b1043201a40c8800f002e01242bd8209034d0126002807d003a00bc024835f16be3d4c0a98904832349141768b26830f090c00e81050f7a061c1768c14830f007401780831362086412181051b4d05b600e816c82eb05d40bc804d1aad03f607e818706ea33c20c3cd4f06f6338a0c2c18528ee0caa0c2cc8119060da463c40fd81fa323a0c1cecb0ccd05de1d883b314a905ce04181c082d7369471e83691c61055e12c8265175903fe07f8b2f16da0dc45ac40ff81fe2cac59b40ff86d20ddc5b040799aa201e46794049983e012407f837906ee3b2c0b58157192905be5a18b5505362c4a0b6cc5f005d05ae7658361195232b4006837726da324a0b4c5430aa61daa010c0211336094c1104167803a00bc8f4841318bd055e14d8bd681cf055c5f080e70a362f620abc29d054630f2078c01d01e103760ab816706d603746524167991630720abcbdb053a0a8c1b58c2e829b30a4091836b0241046e08d814d1cda0dcc748414d82360de41b58e7c824738b4622829b1c0904865ed8caa8237335465f836d198d041e3328e2d054a3112081c66519420dac0c840ff970a2e1a078c3370b39039e6fc8c24816b00141598f7a809301248f78da2810309b4017407d80fa0202054c567077a49f2050cd1d19e60a7c5ff40998376530203ec07d126a026410a81c11fad027e6798d4306e235e204cc9350132057c4aa40999eda0f848758935108624a2042c32f005d020649d807d80fa020400e802f1362084c10782150cce1e6c042830d08223ad404c8daf1c120a8473f409984220e749214085810201f400e802f1362083c10a86670f36084c0b6925319820da46c292508103020c03ec935041e08547ed4075aa3223c2038c593242d018671e8e0f053a3a4a00bc017010a01840d8406583ea26c419e842080c30014009817280a30a14a0e828080570014007801d0e86425431481e70222186c01586a51e8d00ae156827929a608ca013c005129a003c3a187a301e2392c5558563004e01c45584027800a1e8c07885b30ae652b2011cee11571007e0f580050af63e144b6900502ba007c68582c500d6157c6c8895503ce055c4a8401f800a008c4b68f85007e007ca6081bb03a5008e002900512aa364200fc9350489004600e802f0022105c0304019866600ba008c01d055e00ba002c005013e13cc3028011004603fc08d4005800a252c50b8026800b009c028801f005600144818065035a23f2002c027035a009c489801f00fa263c272805100ea172c00280110032028404f820509e22e8a03ec02b003e172c00280110032009c48980a100a201940d6820527162592015c01f005624240138913134a01442e58005002200640508081271500ae04c85cb000a004400c802712260284028801f0c0618142f886c91c2a527c015807d2962240a04cc027013e10945d78952810306b410240658ace0fb485c92f911ea1ecc36084cb1c2a135407485370ba90146002890c804f0014486801f000a004400c88fb004e15cc2bb82070131009e028801f000a027c00880230c0a109c2ec8ef7004e07f2028c01f11f6253c00c80110102001404f84251296081c02884e9114622743f888cb00ca1b04380864b1e1a0266050807da7162502032c09f1c2a11140748123128101464a589190ace13a42e7401f803a004400f8023003249ac04c85ff0be2007403286bf00a201f404c85ff0be2007403286bf0022027c8e3810707ee007c07385f903ca15242ad8103066e2212032c01d0022) (ReplayFast.packedGroup 6 0x1cc02e8497041e058c0e885b9004e088c0468f188057141400d86b101f6014c039805d041e058c0e88031026216e404784ab00e2122c01581230f5100ae029820f04b6074c32e802b1d5101762dc8215039a065c038935280a716e4358850506a20854257807125da065c3d4401b868203ec282820f00a607bc08e81470292017c01840138a0a083c009801b01b6387403481450b6a013a018c50501f601cc107806b03be085401880ce80a7083c02e80530a0a2a3c740809519b62aca029c06f00a6141407d8073041e0bc403a81d105f600cc04485950b4208f410a8031095501d606d81c5019101be07d82db00a6017403780db038a032417a8fa480df14141078e8100a61b3407d807300ba074406b830107c201bc0a3806b03be2c8410a80ce80df0b6c0f8806f15162a4413989f480df01bc04c89fc80df068c2d58275282e1a4c0bf405f80be07ca029c50501f601cc107806f00d607bc029406b8a0a051c06d806a80a7141410780fb00e601bc02e807501b601ac0f881e9015202b43498f5d094e47b418383e100a502b6337871280eb141407d807300de01740a28147043e09bc04d809703e21c4c34986a100ea1234776822907c2014c054ca8b13fa2acc04cd4b31569014e02980991522483c5474099a7fe02560568aba80eb09bc11d830480e7011c020814480df00c40e686210e2501ae08e812680bb141407d805d00d61b5c3898ad1043901ae07080db01f6141410785c90c4e12a4018849900d61b3c36481dd012a145401385a5002a0754093406b841e00c40e8850500d601bc0dc871680df03ec282820f004e0054043806f22a2049a035c50504e21c5a02ec0fb0a0a0514020821f0dae0c24389826f0061013e04d8f188063189c0e6816c805719749c840278b922fa4107802503e6013c2564023988e2f941b98c5c803f009c00f8ab905d202c200fc027016200ac53f802314962ae400f80988047009c058802b14fe2ae43aa83f5004627fc00b89cf03262adc3ba9031286a3e9c2b28aa301d23ba454c4023804e008c058402b9572009c058802b1496342c77089fe80572ae401380b1003e27fc2b3802b23722ada015c02b004f2a3455c894d004e273c07383eb006201ac4ff856700ba159c2d485ab15562adc80c815d00ea425a035c1c314963e242d385a929ee2aaa018ca7f157200c4a118ab680632ae401380e7017629fc7dd8409155600c480c8a4b02ba01ac4ff8533015101ae0138a7f157201cc4e7402780d6009c05dc3b114fd009e035802715720ee44ff8d0b01e901ae55c806b02be29fa035cab9004e2b144ff83eb129a01ac55b920f1a16157c555406b958a27fc00783eb00d61d0c451885d081a0c540fa402795722ac401380ed156e1dd47c58ab91562009c0768ab70b5e508c1dc8a7f29ee27fa013cab11572046c55b918b02be02ec53f802713fd020614b8080805f237c01740e581ca00ba13cc90b005d07d60fa802e803b007401740a3814600ba0dec1bd005d09ae14b92e684d30a5c88b42659a5200ba131ca2d005d0986903802e84bf0a5c7034091852e024212dc2971935095614b8ca684a74d3c017424f9a8a00ba126c2971969091e14b82bc848b0a5c9224141828200ba11fc297118108ee14b938284730a5c4d6423792f200ba0b8c171005d08ce14b952284630a5c149422f852e433a116c297235108ae14b868c84530a5c9b24227852e478a112c29726d9088614b938681b30364017421f852e4ba210ec29725dd086614b9252842f0a5c8f24215852e3c3a063c297018d084e14b8f0a8423089c0174209852e08da102c2c1005d07fe166802e83fb0b1c01741fb857200ba0fcc2b5005d0796147802e83c70a3401741db852200ba0e6c2970465067e1a6802e82f70d1c0174175866a00ba0b6c6b5005d05a616a802e829f0a5c0ed4123852e0732090c345005d046e5558ab9023652cc4ff411b957216c428785751b3e13ec9308a4b153205ec55140f3a07600ba078c6bd005d03b65a880070e82539436840e7956226cc4e740e381c600ba05dd065149502c65588d0115721d5463280b0813327544ff4073813233da035ced525062aaca168a98806f07ac3b64011801e0314008806b018a26c40078037002e039c0c280f102f100de0088037018a003c00e802f01e601cc58e8b1b19c202ec4588b3518bd02ee0628b1b163a007401789b1017603b410e8c7929361e6c3cb9385053103ce00e802f057a0d7465a8c5e80e7004406289b101e6347c1b8836f1a6231fc3cd807281e7007401789b1002200dc06282a528f2031400e802f00e61e643cf80ed18be2c34585924481db03140398799003a00bc05d81a11eba2c7c7a94073803a01cc01740819e1e48f492e816880d70074017923d24ba167471d401181da01ac04089b10022199a076c06b018a26c4073c00f017e1c7c7f580fc817f003c1af406b8102003c00e8231045e4f940354081867a003c00e925d018a26c465a8081008a03f41b181848103007401b80bb01da32d410e800f24ba01f406289b11a32009405f835d01ce0202078c9b1001e064c09d4081803a0202073c00f0f321e6c2538c99120a355c91d40ab81c203ca01bc037018a003c03e81f7008a0fdc00e925d136248440c24037818a003c05580e705ba053c01b40e78156)) (q (ReplayFast.packedGroup 6 0xffc39f879d0e6a15ec036830303ca01445bf91dc80db18e40b38b7f0d1101ae1c880d5036900ee09e813102d100de007803b00e200dc037806c806f1c9c00e803700e601aa01bc01d148201c45468007151627d401b803b0e4e013c007807d006235c46ba8f8d0dee1ba436a8d331aee1cdc3a0874502420bac03f819b1e7231aa03fc00713ea2a2c548831b151d01c60bd804f001e01f400e81ed038101b601b803b009e003c00e806d040a18ac03884eb00fe086c60d801e80ff003c03e801d03821d043ce8cdf01f24a8a038c07f006201c4648407f801e05e4039c741038101b601d8075006100de01d801d006e01cc45081c10e4e00c4007813b00d901ce007806f871204247e2403780de00ec007803100fe00dc3a0807280ff00c400781b11b5a2332039c07300eb0b3c6a84073842236b40be81511dc501be339800f003a01bc0bc83c90da20702037c03b00620614138806f00e337ec6a8406f99021794641406d80d614ec648406b8062001c0198a4913da3e34523403b80d6007400382030242080404b800f00fa00ec01b819d0e821e743cb816707fe2cfc00f81e500de01b466f914880db007400382030242080404b857b009e156c0c4876f00da071c0b480c11bad01be027812116fa2dfc0f280970af601c4344818900de01b40b4407196fe1a24701848f06061d8c6e4406f9c0609c4181406d8242003c03e81ff234e0362035c01d000e080c0908037001e01f40f040698356081a032c80f2539018e46680308087010c0ab80de80bf28ec0198a5480bb505407f405b893e3df202cc71f289d015e59f83ff19f1013e0788037803a070201ac00f048d00ce1f48843006300c4003800f14f900c601a8031001e29d2018c03108020702018c00f00fa00c42d48a7b0ade1d04224803314fe41a40ca806c8067003c01885a914f636c4541857d07ce1004091942d14ee00cc53c825313860c849a692828067246c36188f310f24ce2018c00f0062072401b8a8300660f9c0278a7f186e270c09d800f0e3a3844529404f801e00c40e4803300fa2e0a01bc031039236c40194031801e100403e80310246070401b8a7f009e2a0c21c875b00ae3d840ce90a1039d015e2d48a7b0e82098a027cc071f12138c2d48a77285a29ea01bc4010382003c018807d1be22a0c7c485a9170629ea019c031001e00d40198a74806b09dc00e4033801e00cc541840121d60702019c00f1b7229ea018c00f147d00be0f49142804f073c12e89f48027048c00c4003800600cc0e0800080070604009801f009e16e43c3810b0b92009c01b80f101c6094c018802f040a015c45484b3006a016418e80031c02399472887e7117e014a02bc037009e00c4017820504a6038c0788013003e16e43c3810b0486084401a805b00ae30fc73282570005015e121810b00ba316400180af0fbe12d414592c30cee3b1402b86e480bb042c376867b0dee017462d82510005017608580fb00ba315463a80031e362f8a02ec0fb0b92163c1388dad0c720c040de81d51de9016e7008e230df21bdc70d8e1f09fe4b1438e813a806b038c2e484b30b32168402c80351c02388c37b86ed1c3e41d471240358216000c3ef84b5015e00d496a8eb280b316842cc8c3f18b21bdc3768c5520ea316a01ac5a10b32042c2e48003006a1f7c3f388bf00a6399402d8ec51dea015e32180fb1bda152c63b40538c263d3201bc033024616e401b8081009e097c0238339184100de00780008063003c029402f81e2038c13080eb01720484454402780662a2c02b804f0b7200cc0098027045e020401780e10246097a017ca75003e2be415b8a8709ba1c7436881af02f22f946698caf054613fc14d802f0dfd009e02b8033002616e407880e304a6009c45484b3090e1b440184027802600cc0278057006e098c12980e301e216e41088741004e00c478c8ff0806f038c078820f0efa1dfc05c862d1152048407b8797036e033401b4057801e015c029c0f101c6098402987a280af003c2dc8033041e1d0c0e181110f4a1e8c4fa80650efe189c0f3821514aa09ac12483291799013e019804f02460002029c59f0b721e543a784b3114e3c62027c5b901e2038c0fc87a304c2167c05c88a70792406478c4033841e07bc00e83f703ee0cf40558090805f00bc46488751f6600cc5458ab51542161454b4033919e3fb4464887515ba2abc54f8a950d8617342be9338805f00bc55084d9152d00be27184dd1525009e27f85b90026083c2e480f1049e038c129802f02c618b4061801f0b32122c0e881eb016a0acc23480f30dca08140134031803e1b545458a91150e16a493f4027827e04a437b8134803717d424581a68027083c2e4850501f6006c0cf816d02e2028c13280e300e618b40a280270026029c043809b04fa074428b80571e3203942da86891bd200aa013c0fb0a0a006c0cf80e3028a09940f481710c5a01cc10785c9004e016478c80a503a216d40318279091600ae0f5807e804f006c0b680e3033e05c4454800f01ee078c07d85050036067c0718171086608dc0b6800f01ee01cc051820f05ea00ca00dc0fb0a0a006c3588053004e05149d580c3045e0854111804e804f006c029820f0a0a1ac407d807300ba00ac31680270efa065432e86d31d51009e00d802b045e141435880fb00a6) (ReplayFast.packedGroup 6 0x5ca015c01d001e011c3b44027801e3fec0024025803a003c0028ffb08720252010d4711cca1ba437b8e66800b008400b8173089216d42b785110b92003c03e90190e82048c05482630efe0654002802b0c8a190401640218012003c0bc8021004e332a010c031001214ec0078007004227f44fd8a03004e30ca010c00f0062001c0b093c3158a2aa200bc0090062003c0038201002e05e40198c90802f008400b802520320b6c01b8ffc802f001c00482010062005c80c804501f9005e0038009040233cc121856f0a3200c400780171ace1b4416d8686804b001c0048201001e2e6c02581551a8600941138036804b00c46bc836d1aa100860038009040205cc2b780090062003c3a085b70da248a4454809e803700240078ef102e5004e2088012802f14942919229013d00260178009001e414a004c01b002e15ec007807d001233dc0d6815302b5006e00d857b007e2e940178727004a003c0038173002200243a08da100d634b40ae82410042020200dc025002200bc0b980090036003c06a8062807f02440b9802f004a001c2bd803f1b420e440ae87270e8200242e4818b0246023c0fe809300e6061c04040738af602dc01780250ec61574056888508d601ca049c03116762d941b48b70811f0094003857b007e36840178391001e01f40ce8031003e2f140b5820b14a900260178123001100fe01780250062003c06a808f02e60024466801b831617240178741001e15ec03e803f28c205f405b81530035023e01280310122023c11f821881230094008408598b21bdc62a406f9d661bdc75840698b2a1cc2017c0250af6003c01890a10ed23dd43ac802f1b6a060a017c031001e06d46d6835f120900962bd8031005e00943b48f75036a09f40ac402582e600bc034806f024600dc027809322ee026c2bd800f00fa1e740b387970e7e1cd405f815b004a071424981db0d22018c07c809880df01bc0178031001e45240c58189006e0d8c03888cc80df01a4091808480d300bc034841713ce13aa034c017003a00bc2bd8031001e01c40b9879b0f2e03140558fc5036245cc028855501263b34069404d818a05ca00dc01b02cd00be017833700d2013401782db010901a60178031001e42843b4875904f6060a026c02f0af6003c3a0879d0f361e5c03780a5005e1e743a0857b0f2e01bc3cd809b001e01f40b3848b09660f2402694cd28c23e5a017c09b001e01f4017854d0aa605cc04880970ec61d040b38287009601a204bc173005e1d64007809b00fa025a048c173005e1d64007809b00fa024c04880978ed219ac0ec40918aa61534007807d0e82059c034c17d02a6006a017c02f02e5011616d8036805f53342bd876b079245a404d800f00fa1b443ce81670f361e5c017923b034201140df815300d23b8c062809102724452048d2ad003501a604b81ab20aa122c0eb84aa805f15ec3b5879b0f3a53341e49169000e00bc04b9408805f53342bd876b07921b443cd879d22d2001c03480c502460024017940880d3003c605879b0f3a15ec77181912286155401b80690112337c0638090817708e425540b9870a4f8205ad0e3117500ce019853a8163003c77c86551ea100ce01989ed02c2291a035c57b031601aa008c01102e5011e0238621041102b630f8844815704940d9405d8062003c02e40a9831e062c76b40a380662712028c0a91961010e028804316b501be0078c0b00fa07f413481370265008e1868d4b014601bc627800f006201c462e8023041217bca268c4706da312a051c30d05520a6c7508e23006201c476380ab00960dfc05140ab85523a84007830d00e23b1c018829b1c4608242f7944d1cfe0db474940238062012c1bf80228153040c15282a718920da408340a78b862c92040c031000e296c52a8a590b520202052c5a102a6235c259408f811e0d5204dc57b02c9023e047809b1d05023e19d833f02ee023a051ce7f06e6335a04dc175067e048a04ccdad0edd025617a9156810f18c4043405597c6044c02a874d105101b60368099012a2c241bc8b10813301b458c83791701025634982a900da2c5c1bc8b52812308ac2d2400b801650fa02cc623094e0162047c0310001006e2f6801a805b1d74016408d8462013a044cc0d02d1021e14e811e81030ec41be407f847607ea039c0f1095d01c60a780698f3a1e6c034800f045e096c01882170426053406384b280d301c43498069001e096c01882170c56084c06e40718466002c5ef8069001e096c10b803100e60aa40384073843200c2038cc4706d62f92037cc2d053a3162034c00f04b601a4106406d961e267c5b540698f36053a02fc00700d1015e1a7801080a301441bb836916c5014659c836d1659010e5b783711661002601b800f00120bfc00e81c120a601f4018819d00ad002600e81c10e7e1e74007857b006e01f4021820503f20e4406a823500d60454004800b001a153c96481c7033a0ffc59f806d0605010e00e803700be003c829803100de01442ad81a9034a06349518cb12592010a037c01d000e00641014051801e414c00e81c100fa00c40ce83ff167e01bc9d0801d001e01f40e0819d07fe1cfc3ce87410af600dc66f8d2d00a24a8c2a981eb01f24e3c0f2830280df2d745b383691665014600e81c10e82003c69680372592337c03e819d167e))) (q (q (ReplayFast.packedGroup 5 0x31745f28f7902aa0d8a01ac023003a06640208024804700740078255004500ce0058e271d8e0a7473440238046002c00e8021082e09b2011c4a9094e008c017c03102b202c433340238f36020a010c00b1b4e00846d440138016004a00cc13100bd004e0e580348023006400e8013002200c401188cd00be01d2011c019003a004c0038023005e0044018838924e500be00c801d00260044018815900be01e200cc0110016032c024801300620064046802f02b20a7c02f8cf28033032c008800b009200c400780830f3619c40ac40138026013c00c8011001600ec6ba401380660044065800b001e01f40e58049025a09fc30d870f00264b64185867f0c721f44a078ed8806700cc00880cb001600dc0e5829f027a33ca01bc03300320044065800b009e05a40a08dcb1d8204b475e860f18ee00dc76282e51bda092c2a58064806f03bc7ad4035809e05a2019c0190022032c0058e23009e072c09e80a0805f002c6c980311c4e0ddc70740198022002c06586930112012400c40118082003c008936b1b5a1da2008c0cb03320104012804f001e36b4005826f0022387c7118e011ba61bdc1d28c6f1a3a04ac00e802d800e008e004820680230664065826f04860104012804f001e36b401180111cbe377473286310cf6182c0594025801e089400d40118dce09bc0cc80231bba003c6d68e5f0c62090c003801d009e3994008807b0dea31c472c812f0992143404e808a8047066406580230486003c6d6829b003a013c01680250dce004401780330dee1bec75e8035064620b42a58c77025e271201ac04f003a001c085810f1aea31dc264850d013a081a019c6e70536013c05780071d8219ec69a86f9253212d475c810b021e31d4264850d1e1211c4037402f876200c2012c02d0536013c05781990196008c121800f1b5a00c40198ec1005e0a2c2f083b1064a00944184033853606640658023048600c469a802f896a20b440e402d8536013c057826f001e36b46f58ded0dee182c4154025915e019a011c00b001e38f4707829b009e05a47498dad1d1e1bdc01188a90f923a2a011ce930c161bdc121826f010e3792010c00b1b4e3614609401b8016008c7328077187d002e0058024802300847618ec10dda397a005c12300160cdc008400b8246006c007802d02e600bc005807e805f006c018879f0f3601741228035008500b63cc8172803700bc01680710062003c00d905300a100be0168009001e01f401880c702e6004409d858d00d21da40bc866b0cc201b40d3402d801e00b408285ed045a0bb406380bd045600240b980110276419c3ce828105064a2c05d402d984e) (ReplayFast.packedGroup 4 0x3d4403a4015803e00440188015026249ca00ac0150022008c01240158062007c46681590066013c008800b001e00dc7078dbb1d2619ec1b18173002a1e5c01a82430012431a01bc033009e007c01880371b960dd466b4037804600dc0e0801f1942004401981fd1b4a002c6c9803102b2233401e87870f3a1e5c08084971b8a00e43098053116e22ec25a8f1117c610b463684510012449a01bc01f00620564008803303fa002c1ba8cb9195e096433d81730f2e00d630a8031003e23340ac803300221e1c3ce8101092e1a7466880b48067008c09140258b924b6c053401f8022002c00781ff0332475c030801103fe003c8eb819904b600cc6d6800b00620de401a8025003e0a7470f4025801e00448eb819903fe096c01180311972009410c4035806200440ff800f23ae066412d803306f20db40118cd71cfe009616d81552a4a419a00fc031002207fc00791d70332096c019837906da08b42f685eb0046002c03e829d0dee32bc70482db02aa549405c85890376007a008c0110016003c6168c4b006a06640208dad187e009462a804f18b2021401b8c1904de4dac3b440378c1619ec13386312916225403340358022312c018800f18220dd41b48be5188e05545818bfe80470044005800f006200740118c4b006a30441bb837506d2)) (q (ReplayFast.packedGroup 3 0x35d40048c6b021a004c699820506b2045a009c0a300a900263c3800717fe00240088bab040a34cc08c804f1aea00a40058d1d015e0342004c04f1aea00445d5800b1a3a001c5ff801319e600246bb8beb11761a3ca6382fd2799002663d82e31a0d001e004800f000e00741268f4f002a003c003801d049a3d3c20b80c50032096c01540198062003c0108159119a12a402c4015803a002c018800f04da475c93940078016003c0038207002a00640ff801fa3ae09b200cd273006100560038207002200c4007876102f23d44134851903fa07fc9d28cf3013e1a1c2928d66802300c400780230022007c00a80190012) (q (ReplayFast.packedGroup 2 0x15c004801b02de2c540a1814b03961e6402d8225018200340e3914b0005002604180070b72015c00480210f36129c017400981060314005800f003d001e003804d005a001e00580070062003c0b98009003a09b4050879b044235446bc8379192100260b9800717fe002c68e80af00222eac0188123009e) (ReplayFast.packedGroup 1 0x80070006007401383fd0009001e001801d002d000e09180070022002c0078083018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29983 : (runProg 6 (evenMask 217) (s29983,get4 s29983 0) p29983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h29 h30 h64 h78 h87 h91 h92 h93 h102 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z826 u78 78),(R (R Z4919 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1625,Z6933,Z1625,Z1625⟩,⟨(R u113 Z2517 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z166,Z3707,Z166,Z166⟩,⟨(R Z1036 u92 92),(R (R Z5125 u14 14) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1887,(R Z7177 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4000,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1195 87),Z5862,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u102 Z2089 102),(R Z7315 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2865 u64 64)⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨Z1339,Z6694,Z1339,Z1339⟩,⟨(R u45 Z2301 45),Z7406,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z5015,Z907,Z907⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6962 u30 30),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z7628,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨Z1102,(R (R Z5173 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u102 Z1984 102),(R (R Z7201 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u102 Z2763 102),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z377 u16 16),Z4106,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1221,(R Z6248 u16 16),Z1221,Z1221⟩,⟨Z2178,(R (R Z7333 u16 16) u92 92),Z2178,Z2178⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z590 u16 16),Z4608,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1363 27),(R (R Z6770 u16 16) u30 30),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2326 109),Z7430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u91 91),(R (R Z5063 u14 14) u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1784,(R Z6982 u92 92),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3818,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1132,Z5213,Z1132,Z1132⟩,⟨Z2018,Z7246,Z2018,Z2018⟩,⟨Z2787,(R (R Z7845 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z398,(R (R Z4156 u14 14) u78 78),Z398,Z398⟩,⟨(R u87 Z1237 87),Z6378,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2226 107),(R Z7351 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4753 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1430,Z6821,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7464,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,(R (R Z5087 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1859,(R Z7053 u16 16),Z1859,Z1859⟩,⟨(R u124 Z2663 124),Z7682,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3873,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u87 Z1179 87),Z5632,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2059,(R Z7296 u16 16),Z2059,Z2059⟩,(R u87 Z2831 87)⟩,⟨⟨Z475,Z4204,Z475,Z475⟩,⟨(R Z1304 u91 91),Z6526,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2244 43),(R Z7375 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z773,Z4809,Z773,Z773⟩,⟨Z1572,Z6913,Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R Z7525 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6937 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2522,(R (R Z7587 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1042,(R (R Z5151 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7183 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2719 113),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,Z4048,Z348,Z348⟩,⟨(R u87 Z1199 87),Z6034,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2094,(R Z7320 u16 16),Z2094,Z2094⟩,Z2872⟩,⟨⟨(R u107 Z542 107),Z4464,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1343,Z6719,Z1343,Z1343⟩,⟨(R u45 Z2311 45),(R Z7413 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,Z5038,Z922,Z922⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6967,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7633 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z193,Z3774,Z193,Z193⟩,⟨Z1111,(R (R Z5178 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u102 Z1989 102),(R Z7217 u92 92),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u102 Z2770 102),(R (R Z7807 u64 64) u128 128),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z382,(R (R Z4122 u14 14) u78 78),Z382,Z382⟩,⟨(R Z1225 u23 23),Z6304,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2203,(R Z7337 u16 16),Z2203,Z2203⟩,Z2952⟩,⟨⟨Z596,Z4680,Z596,Z596⟩,⟨(R u27 Z1371 27),(R Z6777 u16 16),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2330 45),Z7436,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,(R (R Z5068 u14 14) u78 78),Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z6997 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z7663,Z2626,Z2626⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨Z1136,Z5241,Z1136,Z1136⟩,⟨Z2032,(R Z7255 u92 92),Z2032,Z2032⟩,Z2815⟩,⟨⟨Z404,(R (R Z4170 u14 14) u78 78),Z404,Z404⟩,⟨Z1241,(R Z6456 u92 92),Z1241,Z1241⟩,⟨(R u107 Z2230 107),(R (R Z7356 u16 16) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2988 124)⟩,⟨⟨Z724,(R (R Z4761 u14 14) u78 78),Z724,Z724⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z6843 u92 92),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7484,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,(R (R Z5095 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1866,(R Z7060 u16 16),Z1866,Z1866⟩,⟨(R u124 Z2668 124),(R (R Z7687 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u87 Z1183 87),Z5756,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2069,(R Z7301 u16 16),Z2069,Z2069⟩,Z2841⟩,⟨⟨Z489,Z4232,Z489,Z489⟩,⟨Z1309,(R Z6546 u92 92),Z1309,Z1309⟩,⟨(R u43 Z2251 43),(R Z7385 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩,⟨⟨Z808,Z4894,Z808,Z808⟩,⟨(R u27 Z1578 27),(R Z6918 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2505 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4939,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1653,(R (R Z6945 u64 64) u128 128),Z1653,Z1653⟩,⟨(R u49 Z2527 49),(R Z7601 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z3735,Z179,Z179⟩,⟨Z1078,(R (R Z5156 u14 14) u78 78),Z1078,Z1078⟩,⟨(R u109 Z1931 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7764 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z357,Z4058,Z357,Z357⟩,⟨Z1213,Z6094,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7324 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u107 Z556 107),Z4568,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,(R (R Z6747 u64 64) u128 128),Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z7421,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z5046,Z931,Z931⟩,⟨(R Z1756 u38 38),(R Z6972 u92 92),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2579 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1124,(R (R Z5183 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u102 Z1993 102),Z7227,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u102 Z2774 102),(R (R Z7826 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z390,(R (R Z4130 u14 14) u78 78),Z390,Z390⟩,⟨(R u87 Z1229 87),(R Z6312 u92 92),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2212 43),(R Z7341 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z612 u92 92),Z4720,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u27 Z1414 27),(R (R Z6792 u64 64) u128 128),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7445 u92 92),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,⟨Z996,(R (R Z5073 u14 14) u78 78),Z996,Z996⟩,⟨Z1837,Z7012,Z1837,Z1837⟩,⟨(R Z2650 u60 60),(R (R Z7672 u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z270 u38 38),Z3843,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1142,Z5299,Z1142,Z1142⟩,⟨Z2047,(R (R Z7277 u64 64) u128 128),Z2047,Z2047⟩,Z2819⟩,⟨⟨(R u65 Z434 65),(R (R Z4182 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1246,Z6472,Z1246,Z1246⟩,⟨(R u107 Z2235 107),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2997⟩,⟨⟨(R Z749 u16 16),(R (R Z4766 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1558,(R (R Z6883 u64 64) u128 128),Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),Z7497,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3328⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z1019,(R (R Z5100 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1876,(R (R Z7117 u64 64) u128 128),Z1876,Z1876⟩,⟨Z2673,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z325 u23 23),Z3883,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1187 87),Z5779,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u102 Z2078 102),(R Z7305 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2847⟩,⟨⟨Z501,Z4248,Z501,Z501⟩,⟨Z1316,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1316,Z1316⟩,⟨(R u107 Z2272 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨Z812,(R (R Z4906 u14 14) u78 78),Z812,Z812⟩,⟨(R u29 (R u27 Z1585 27) 29),(R (R Z6922 u16 16) u92 92),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2509 113),Z7567,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4961,Z894,Z894⟩,⟨(R Z1672 u92 92),(R (R Z6958 u64 64) u128 128),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2532 49),Z7614,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1096,(R (R Z5161 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u102 Z1979 102),(R Z7192 u92 92),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R Z2755 u38 38),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z365,Z4088,Z365,Z365⟩,⟨Z1217,Z6218,Z1217,Z1217⟩,⟨Z2155,(R Z7328 u16 16),Z2155,Z2155⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z586 u16 16),Z4584,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1357 u92 92),(R Z6766 u16 16),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7425 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z5053,Z936,Z936⟩,⟨Z1771,Z6977,Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R Z7648 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,(R (R Z5189 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1997,(R (R Z7237 u64 64) u128 128),Z1997,Z1997⟩,⟨Z2778,(R (R Z7836 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z394,(R (R Z4149 u14 14) u78 78),Z394,Z394⟩,⟨(R u87 Z1233 87),Z6344,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2222 43),(R Z7345 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z617 u92 92),Z4744,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u27 Z1419 27),(R (R Z6805 u64 64) u128 128),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7451 u92 92),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1000,(R (R Z5082 u14 14) u78 78),Z1000,Z1000⟩,⟨Z1852,(R (R Z7033 u64 64) u128 128),Z1852,Z1852⟩,⟨(R Z2654 u60 60),(R (R Z7677 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z276,Z3854,Z276,Z276⟩,⟨Z1146,Z5378,Z1146,Z1146⟩,⟨Z2055,(R (R Z7292 u64 64) u128 128),Z2055,Z2055⟩,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z449 65),Z4192,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z6494 u92 92),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u107 Z2239 107),(R (R Z7366 u16 16) u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z756,Z4794,Z756,Z756⟩,⟨(R (R Z1568 u78 78) u93 93),Z6904,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2483,Z7506,Z2483,Z2483⟩,Z3353⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨Z1027,(R (R Z5120 u14 14) u78 78),Z1027,Z1027⟩,⟨Z1882,(R Z7173 u16 16),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R (R Z7722 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z3978 u14 14) u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1191 87),Z5839,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2085,(R Z7309 u16 16),Z2085,Z2085⟩,Z2856⟩,⟨⟨(R Z508 u78 78),Z4296,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1323,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1323,Z1323⟩,⟨(R u107 Z2277 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z822,(R (R Z4914 u14 14) u78 78),Z822,Z822⟩,⟨(R u87 Z1607 87),(R Z6927 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2513 113),Z7571,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),(R (R Z4920 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1630,Z6934,Z1630,Z1630⟩,⟨(R u113 Z2518 113),(R Z7578 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z167,Z3708,Z167,Z167⟩,⟨(R Z1037 u92 92),(R (R Z5126 u14 14) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1888,(R (R Z7178 u16 16) u92 92),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4012,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1196 87),Z5956,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u102 Z2090 102),(R Z7316 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2867⟩,⟨⟨(R u43 Z519 43),Z4446,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1340,(R Z6715 u16 16),Z1340,Z1340⟩,⟨(R u45 Z2306 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z5020,Z908,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6963,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z190,Z3764,Z190,Z190⟩,⟨Z1105,(R (R Z5174 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u102 Z1985 102),(R Z7205 u92 92),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2764,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z378 u16 16),Z4108,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),(R Z6270 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2199,(R (R Z7334 u16 16) u30 30),Z2199,Z2199⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z591 u16 16),Z4616,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1365 27),(R Z6773 u16 16),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2327 109),Z7432,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R (R Z5064 u14 14) u78 78),Z989,Z989⟩,⟨(R u43 Z1789 43),Z6984,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z7660,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3821,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z5215,Z1133,Z1133⟩,⟨Z2020,(R (R Z7247 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2795,(R (R Z7847 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z400,(R (R Z4164 u14 14) u78 78),Z400,Z400⟩,⟨Z1238,(R (R Z6446 u64 64) u128 128),Z1238,Z1238⟩,⟨(R u107 Z2227 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u109 Z657 109),(R (R Z4755 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1439 u60 60),Z6824,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z5089 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1861,(R Z7055 u16 16),Z1861,Z1861⟩,⟨(R u124 Z2665 124),Z7683,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u102 Z289 102),Z3874,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u87 Z1180 87),Z5638,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2066,(R (R Z7297 u16 16) u92 92),Z2066,Z2066⟩,(R u87 Z2833 87)⟩,⟨⟨(R Z480 u14 14),Z4216,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1305 u93 93),Z6528,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2246 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3080 124)⟩,⟨⟨Z774,Z4859,Z774,Z774⟩,⟨(R u29 (R u27 Z1573 27) 29),Z6915,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u49 Z2495 49),(R Z7526 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6938,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2523 49),(R Z7593 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z176,Z3719,Z176,Z176⟩,⟨(R Z1065 u23 23),(R (R Z5152 u14 14) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7184 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2720 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,(R (R Z4050 u14 14) u78 78),Z353,Z353⟩,⟨(R u87 Z1200 87),(R Z6038 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2095,(R Z7321 u16 16),Z2095,Z2095⟩,Z2873⟩,⟨⟨(R u107 Z545 107),Z4466,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1350,Z6726,Z1350,Z1350⟩,⟨(R u45 Z2312 45),(R Z7414 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z5040,Z924,Z924⟩,⟨Z1731,Z6969,Z1731,Z1731⟩,⟨(R u113 Z2557 113),Z7635,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z3793,Z194,Z194⟩,⟨Z1114,(R (R Z5179 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u102 Z1990 102),Z7223,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2771,(R (R Z7811 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z384,(R (R Z4124 u14 14) u78 78),Z384,Z384⟩,⟨(R Z1226 u23 23),Z6306,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2204,(R Z7338 u16 16),Z2204,Z2204⟩,Z2956⟩,⟨⟨Z602,Z4692,Z602,Z602⟩,⟨(R u27 Z1377 27),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2332 45),Z7440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,(R (R Z5069 u14 14) u78 78),Z993,Z993⟩,⟨(R u107 Z1827 107),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z7664,Z2628,Z2628⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1137,Z5276,Z1137,Z1137⟩,⟨Z2043,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2043,Z2043⟩,Z2816⟩,⟨⟨Z405,(R (R Z4172 u14 14) u78 78),Z405,Z405⟩,⟨Z1242,Z6462,Z1242,Z1242⟩,⟨(R u107 Z2232 107),(R (R Z7357 u16 16) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2989⟩,⟨⟨(R Z746 u16 16),(R (R Z4762 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨Z2435,(R (R Z7485 u64 64) u128 128),Z2435,Z2435⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,(R (R Z5096 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1869,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1869,Z1869⟩,⟨(R u124 Z2669 124),(R Z7689 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,⟨(R u87 Z1184 87),Z5757,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2072 u38 38),(R Z7302 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z2843⟩,⟨⟨Z495,Z4234,Z495,Z495⟩,⟨Z1310,(R Z6554 u92 92),Z1310,Z1310⟩,⟨(R u107 Z2269 107),(R Z7388 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩,⟨⟨Z809,Z4899,Z809,Z809⟩,⟨(R u27 Z1579 27),(R Z6919 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2506 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4943,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1654,Z6946,Z1654,Z1654⟩,⟨(R u49 Z2528 49),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z181,Z3737,Z181,Z181⟩,⟨(R u87 Z1084 87),(R (R Z5158 u14 14) u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u109 Z1936 109),Z7189,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2734,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z359,Z4060,Z359,Z359⟩,⟨Z1214,(R (R Z6098 u64 64) u128 128),Z1214,Z1214⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2889⟩,⟨⟨(R Z559 u91 91),Z4570,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1354 u92 92),(R Z6748 u16 16),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5047,Z932,Z932⟩,⟨(R u102 Z1768 102),(R Z6973 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2588 49),(R Z7644 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3799,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1125,(R (R Z5185 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u102 Z1994 102),(R Z7228 u92 92),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2775,(R (R Z7829 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z391,(R (R Z4132 u14 14) u78 78),Z391,Z391⟩,⟨(R u87 Z1230 87),Z6318,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u43 Z2213 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z614 u92 92),Z4732,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u27 Z1415 27),Z6794,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2358 109),(R Z7447 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z997,(R (R Z5075 u14 14) u78 78),Z997,Z997⟩,⟨Z1841,(R (R Z7015 u64 64) u128 128),Z1841,Z1841⟩,⟨Z2651,Z7673,Z2651,Z2651⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3845,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1143,Z5302,Z1143,Z1143⟩,⟨Z2048,(R (R Z7282 u64 64) u128 128),Z2048,Z2048⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z437 65),(R (R Z4184 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1247,Z6486,Z1247,Z1247⟩,⟨(R u107 Z2236 107),(R (R Z7363 u16 16) u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2999⟩,⟨⟨Z750,(R (R Z4767 u14 14) u78 78),Z750,Z750⟩,⟨Z1560,(R (R Z6900 u64 64) u128 128),Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7500 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3339⟩⟩,⟨⟨⟨Z158,Z3660,Z158,Z158⟩,⟨Z1021,(R (R Z5101 u14 14) u78 78),Z1021,Z1021⟩,⟨Z1877,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1877,Z1877⟩,⟨(R u124 Z2674 124),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨(R u87 Z1188 87),Z5782,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u102 Z2079 102),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2850⟩,⟨⟨Z505,Z4252,Z505,Z505⟩,⟨Z1317,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1317,Z1317⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7392 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3105⟩,⟨⟨Z813,(R (R Z4908 u14 14) u78 78),Z813,Z813⟩,⟨(R u29 Z1588 29),(R (R Z6923 u16 16) u30 30),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2510 113),(R Z7568 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z904,Z4965,Z904,Z904⟩,⟨(R (R Z1673 u92 92) u128 128),Z6959,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2549 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨Z1098,(R (R Z5163 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u102 Z1981 102),Z7194,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2757 u38 38),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z366,Z4100,Z366,Z366⟩,⟨Z1218,(R Z6234 u16 16),Z1218,Z1218⟩,⟨Z2175,(R Z7330 u16 16),Z2175,Z2175⟩,Z2893⟩,⟨⟨(R Z587 u16 16),Z4588,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1359 u92 92),(R Z6767 u16 16),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),Z7426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z959 u23 23),(R (R Z5057 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,Z6978,Z1772,Z1772⟩,⟨(R u113 Z2603 113),(R Z7650 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1129,(R (R Z5192 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2006,(R Z7238 u92 92),Z2006,Z2006⟩,⟨(R u102 Z2779 102),Z7837,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z395,(R (R Z4150 u14 14) u78 78),Z395,Z395⟩,⟨(R u87 Z1234 87),(R (R Z6346 u64 64) u128 128),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2223 43),(R Z7347 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2978⟩,⟨⟨Z618,Z4747,Z618,Z618⟩,⟨(R u27 Z1421 27),Z6806,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,(R (R Z5083 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1853,(R (R Z7035 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u124 Z2659 124),Z7678,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u102 Z277 102),Z3861,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u87 Z1175 87),Z5408,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2056,(R Z7293 u16 16),Z2056,Z2056⟩,Z2827⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨Z1290,(R Z6496 u92 92),Z1290,Z1290⟩,⟨(R u107 Z2240 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z758,Z4795,Z758,Z758⟩,⟨(R (R Z1569 u78 78) u93 93),Z6905,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),Z7507,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3357⟩⟩,⟨⟨⟨Z162,Z3688,Z162,Z162⟩,⟨Z1028,(R (R Z5121 u14 14) u78 78),Z1028,Z1028⟩,⟨Z1884,(R Z7174 u16 16),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z3980 u14 14) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1192 87),Z5842,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u102 Z2086 102),(R (R Z7310 u16 16) u92 92),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2859⟩,⟨⟨Z509,Z4300,Z509,Z509⟩,⟨Z1327,Z6606,Z1327,Z1327⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7399,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u109 Z3134 109)⟩,⟨⟨Z823,(R (R Z4915 u14 14) u78 78),Z823,Z823⟩,⟨Z1608,(R Z6928 u16 16),Z1608,Z1608⟩,⟨(R u113 Z2514 113),Z7573,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z828,Z4922,Z828,Z828⟩,⟨(R (R Z1646 u16 16) u30 30),Z6935,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2520 113),Z7584,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z172,Z3713,Z172,Z172⟩,⟨(R Z1040 u92 92),(R (R Z5148 u14 14) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1889,(R (R Z7179 u16 16) u30 30),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7742 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4032,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1197 87),(R (R Z6026 u64 64) u128 128),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u102 Z2091 102),(R Z7318 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2869⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4450,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1341,Z6717,Z1341,Z1341⟩,⟨(R u45 Z2309 45),Z7411,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3153 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,Z5022,Z920,Z920⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6964,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z191,Z3765,Z191,Z191⟩,⟨Z1107,(R (R Z5176 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u102 Z1987 102),Z7215,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u102 Z2768 102),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z380,Z4116,Z380,Z380⟩,⟨(R Z1223 u23 23),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2201,(R Z7335 u16 16),Z2201,Z2201⟩,Z2942⟩,⟨⟨Z592,Z4620,Z592,Z592⟩,⟨(R u27 Z1368 27),(R Z6774 u16 16),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2328 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R (R Z5066 u14 14) u78 78),Z990,Z990⟩,⟨(R u107 Z1815 107),Z6988,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z7661,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1134,Z5218,Z1134,Z1134⟩,⟨Z2021,(R Z7249 u92 92),Z2021,Z2021⟩,⟨(R Z2809 u23 23),(R (R Z7850 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z402,(R (R Z4166 u14 14) u78 78),Z402,Z402⟩,⟨Z1239,(R (R Z6448 u64 64) u128 128),Z1239,Z1239⟩,⟨(R u107 Z2228 107),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u109 Z659 109),(R (R Z4758 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1477 29),(R (R Z6828 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7473 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,(R (R Z5092 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1862,(R Z7056 u16 16),Z1862,Z1862⟩,⟨Z2666,(R (R Z7684 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u102 Z292 102),Z3875,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u87 Z1181 87),Z5639,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2067,(R (R Z7298 u16 16) u30 30),Z2067,Z2067⟩,Z2834⟩,⟨⟨Z483,Z4220,Z483,Z483⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z6530 u64 64) u128 128),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u43 Z2247 43),(R Z7379 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z3092 124)⟩,⟨⟨Z775,Z4863,Z775,Z775⟩,⟨(R u29 Z1575 29),(R (R Z6916 u64 64) u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4933,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6942,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7595 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z3721,Z177,Z177⟩,⟨(R u87 Z1071 87),(R (R Z5153 u14 14) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7185 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2725 113),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z354,(R (R Z4052 u14 14) u78 78),Z354,Z354⟩,⟨Z1201,(R Z6040 u16 16),Z1201,Z1201⟩,⟨Z2100,(R (R Z7322 u16 16) u92 92),Z2100,Z2100⟩,Z2878⟩,⟨⟨(R u107 Z547 107),Z4468,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1351,(R (R Z6730 u64 64) u128 128),Z1351,Z1351⟩,⟨(R u109 Z2313 109),Z7415,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z5042,Z926,Z926⟩,⟨(R Z1754 u38 38),(R (R Z6970 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2558 113),Z7639,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,(R (R Z5181 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u102 Z1991 102),Z7225,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u102 Z2772 102),(R (R Z7814 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z385,(R (R Z4126 u14 14) u78 78),Z385,Z385⟩,⟨Z1227,Z6308,Z1227,Z1227⟩,⟨Z2205,(R Z7339 u16 16),Z2205,Z2205⟩,Z2965⟩,⟨⟨Z606,Z4708,Z606,Z606⟩,⟨(R u27 Z1383 27),Z6779,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2335 45),Z7442,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z994,(R (R Z5071 u14 14) u78 78),Z994,Z994⟩,⟨(R u107 Z1828 107),(R Z7005 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R (R Z7666 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z268 u14 14),Z3830,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1138,Z5279,Z1138,Z1138⟩,⟨Z2044,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2044,Z2044⟩,(R u87 Z2817 87)⟩,⟨⟨Z406,(R (R Z4174 u14 14) u78 78),Z406,Z406⟩,⟨Z1243,Z6464,Z1243,Z1243⟩,⟨(R u107 Z2233 107),(R (R Z7358 u16 16) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2990⟩,⟨⟨(R Z747 u16 16),(R (R Z4763 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R Z2456 u64 64),(R (R Z7488 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,(R (R Z5097 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1873,(R (R Z7081 u64 64) u128 128),Z1873,Z1873⟩,⟨(R u124 Z2671 124),(R Z7693 u92 92),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z321 u23 23),Z3881,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1185 87),Z5769,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u102 Z2076 102),(R Z7303 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2844⟩,⟨⟨Z499,Z4236,Z499,Z499⟩,⟨Z1311,(R Z6562 u92 92),Z1311,Z1311⟩,⟨(R u107 Z2270 107),(R Z7389 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z810,(R (R Z4904 u14 14) u78 78),Z810,Z810⟩,⟨Z1582,(R Z6920 u16 16),Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4947,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z6947,Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z7608,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R Z1093 u93 93),(R (R Z5159 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u102 Z1972 102),Z7190,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2736,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z360,Z4082,Z360,Z360⟩,⟨Z1215,(R (R Z6100 u64 64) u128 128),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7326 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2890 u128 128)⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨(R Z1355 u92 92),(R Z6764 u16 16),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),Z7423,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z5049,Z933,Z933⟩,⟨(R u102 Z1769 102),Z6974,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2590 49),(R Z7646 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1126,(R (R Z5186 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u102 Z1995 102),Z7230,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2776 102),Z7833,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z392,(R (R Z4138 u14 14) u78 78),Z392,Z392⟩,⟨(R u87 Z1231 87),Z6320,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2214 43),(R (R Z7343 u16 16) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z615 u92 92),(R (R Z4733 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u27 Z1416 27),(R Z6796 u92 92),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7448 u92 92),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z998,(R (R Z5078 u14 14) u78 78),Z998,Z998⟩,⟨Z1849,(R (R Z7030 u64 64) u128 128),Z1849,Z1849⟩,⟨(R Z2652 u60 60),Z7674,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3847,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1144,Z5309,Z1144,Z1144⟩,⟨Z2049,Z7288,Z2049,Z2049⟩,Z2821⟩,⟨⟨(R u65 Z440 65),(R (R Z4186 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1253,(R (R Z6490 u64 64) u128 128),Z1253,Z1253⟩,⟨(R u107 Z2237 107),(R (R Z7364 u16 16) u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z753,Z4769,Z753,Z753⟩,⟨Z1563,(R Z6901 u16 16),Z1563,Z1563⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7502 u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3351⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,⟨Z1022,(R (R Z5117 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1879,(R (R Z7166 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2677,Z7708,Z2677,Z2677⟩⟩,⟨⟨(R u87 Z329 87),Z3885,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1189 87),Z5803,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2081,(R Z7307 u16 16),Z2081,Z2081⟩,Z2852⟩,⟨⟨(R Z506 u78 78),Z4274,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1321,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1321,Z1321⟩,⟨(R u107 Z2275 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z820,(R (R Z4911 u14 14) u78 78),Z820,Z820⟩,⟨(R u27 Z1591 27),(R Z6924 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2511 113),(R Z7569 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z905,Z4985,Z905,Z905⟩,⟨(R (R Z1674 u92 92) u128 128),Z6960,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),Z7623,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z187,Z3761,Z187,Z187⟩,⟨Z1099,(R (R Z5164 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u102 Z1982 102),Z7198,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2759 u38 38),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨Z369,Z4102,Z369,Z369⟩,⟨Z1219,(R Z6236 u16 16),Z1219,Z1219⟩,⟨Z2176,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z588 u16 16),Z4602,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1361 27),(R Z6768 u16 16),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2324 109),Z7428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z968 87),(R (R Z5058 u14 14) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1774 102),Z6980,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2604 113),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,Z5195,Z1130,Z1130⟩,⟨Z2012,Z7240,Z2012,Z2012⟩,⟨(R u102 Z2780 102),(R (R Z7839 u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z396,(R (R Z4151 u14 14) u78 78),Z396,Z396⟩,⟨(R u87 Z1235 87),Z6356,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2224 43),(R Z7348 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2979⟩,⟨⟨(R u45 Z631 45),(R (R Z4751 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1425,Z6814,Z1425,Z1425⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7457 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,(R (R Z5084 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1856,(R (R Z7036 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2661,Z7679,Z2661,Z2661⟩⟩,⟨⟨(R u102 Z283 102),Z3866,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u87 Z1177 87),Z5494,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2057,(R Z7294 u16 16),Z2057,Z2057⟩,(R u87 Z2828 87)⟩,⟨⟨Z459,Z4196,Z459,Z459⟩,⟨(R (R Z1301 u91 91) u93 93),Z6502,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2241 107),(R Z7371 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z767,Z4806,Z767,Z767⟩,⟨(R (R Z1570 u78 78) u93 93),Z6906,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2486 u128 128),(R (R Z7511 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3359⟩⟩,⟨⟨⟨Z164,Z3691,Z164,Z164⟩,⟨Z1031,(R (R Z5122 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1885,(R Z7175 u16 16),Z1885,Z1885⟩,⟨(R u49 Z2694 49),Z7728,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z335,Z3984,Z335,Z335⟩,⟨(R u87 Z1193 87),Z5856,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u102 Z2087 102),(R (R Z7311 u16 16) u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z510 u78 78),Z4306,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1330 u30 30),(R (R Z6626 u64 64) u128 128),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2299 45),(R Z7401 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z824 u78 78),(R (R Z4916 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1618 87),(R Z6930 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2515 113),Z7574,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z829 u78 78),Z4930,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6936 u92 92),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2521 113),Z7586,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z173,Z3715,Z173,Z173⟩,⟨(R Z1041 u92 92),(R (R Z5150 u14 14) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1890,(R Z7180 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7746 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4044,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1198 87),Z6032,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2092,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2092,Z2092⟩,Z2870⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4452,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1342,Z6718,Z1342,Z1342⟩,⟨(R u45 Z2310 45),Z7412,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3158⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z921,Z5025,Z921,Z921⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6966,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z192,Z3767,Z192,Z192⟩,⟨Z1108,(R (R Z5177 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u102 Z1988 102),Z7216,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2769,(R (R Z7802 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z381,Z4120,Z381,Z381⟩,⟨(R Z1224 u23 23),Z6296,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2202,(R Z7336 u16 16),Z2202,Z2202⟩,Z2946⟩,⟨⟨Z593,Z4654,Z593,Z593⟩,⟨(R u27 Z1369 27),(R Z6775 u16 16),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2329,(R Z7434 u92 92),Z2329,Z2329⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3585,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,(R (R Z5067 u14 14) u78 78),Z991,Z991⟩,⟨(R u107 Z1818 107),(R (R Z6991 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z7662,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1135,Z5221,Z1135,Z1135⟩,⟨Z2022,(R Z7253 u92 92),Z2022,Z2022⟩,⟨(R Z2810 u23 23),(R (R Z7851 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z403,(R (R Z4168 u14 14) u78 78),Z403,Z403⟩,⟨Z1240,(R Z6454 u92 92),Z1240,Z1240⟩,⟨(R u107 Z2229 107),(R (R Z7354 u16 16) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4759 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R u29 Z1487 29) u30 30),(R Z6840 u92 92),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1007,(R (R Z5093 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1863,(R (R Z7058 u16 16) u92 92),Z1863,Z1863⟩,⟨Z2667,(R (R Z7686 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z294 u78 78),Z3878,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1182 87),Z5642,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2068,(R Z7299 u16 16),Z2068,Z2068⟩,Z2840⟩,⟨⟨Z488,Z4230,Z488,Z488⟩,⟨Z1307,(R Z6538 u92 92),Z1307,Z1307⟩,⟨(R u43 Z2249 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z776,Z4864,Z776,Z776⟩,⟨(R u29 Z1576 29),(R Z6917 u16 16),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4935,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6944,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3722,Z178,Z178⟩,⟨(R u87 Z1072 87),(R (R Z5155 u14 14) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1930 109),(R Z7186 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z356,Z4056,Z356,Z356⟩,⟨Z1212,(R Z6062 u92 92),Z1212,Z1212⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7323 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2879⟩,⟨⟨(R u107 Z551 107),Z4556,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1352,(R Z6732 u16 16),Z1352,Z1352⟩,⟨(R u109 Z2314 109),Z7419,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z5043,Z930,Z930⟩,⟨Z1755,Z6971,Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z7641,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3795,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1123,(R (R Z5182 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u102 Z1992 102),(R (R Z7226 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2773,(R (R Z7817 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z386,(R (R Z4128 u14 14) u78 78),Z386,Z386⟩,⟨(R u87 Z1228 87),(R Z6310 u92 92),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2206,(R Z7340 u16 16),Z2206,Z2206⟩,(R Z2968 u60 60)⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨(R u27 Z1385 27),(R Z6783 u92 92),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2356 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R (R Z5072 u14 14) u78 78),Z995,Z995⟩,⟨Z1833,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1833,Z1833⟩,⟨(R Z2649 u60 60),Z7669,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3831,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1140,Z5292,Z1140,Z1140⟩,⟨Z2046,(R (R Z7271 u64 64) u128 128),Z2046,Z2046⟩,Z2818⟩,⟨⟨(R u1 Z414 1),(R (R Z4176 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1244,Z6470,Z1244,Z1244⟩,⟨(R u107 Z2234 107),(R (R Z7360 u16 16) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2991⟩,⟨⟨(R Z748 u16 16),(R (R Z4764 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1556,(R (R Z6877 u64 64) u128 128),Z1556,Z1556⟩,⟨(R Z2457 u16 16),Z7489,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3324⟩⟩,⟨⟨⟨Z139,Z3654,Z139,Z139⟩,⟨Z1018,(R (R Z5098 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1875,(R (R Z7106 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u124 Z2672 124),(R Z7695 u92 92),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z323 u23 23),Z3882,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),Z5778,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2077 102),(R Z7304 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2846⟩,⟨⟨Z500,Z4240,Z500,Z500⟩,⟨Z1315,(R Z6564 u92 92),Z1315,Z1315⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7390 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨Z811,(R (R Z4905 u14 14) u78 78),Z811,Z811⟩,⟨(R u29 (R u27 Z1584 27) 29),(R Z6921 u16 16),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u113 Z2508 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4960,Z883,Z883⟩,⟨Z1665,Z6954,Z1665,Z1665⟩,⟨(R u49 Z2530 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z184,Z3758,Z184,Z184⟩,⟨Z1095,(R (R Z5160 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u102 Z1976 102),Z7191,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2749,(R Z7770 u30 30),Z2749,Z2749⟩⟩,⟨⟨Z363,Z4084,Z363,Z363⟩,⟨Z1216,Z6186,Z1216,Z1216⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7327 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨Z579,Z4576,Z579,Z579⟩,⟨(R Z1356 u92 92),(R Z6765 u16 16),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2320 109),(R Z7424 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z5052,Z934,Z934⟩,⟨(R u102 Z1770 102),Z6975,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2591 49),(R Z7647 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1127,(R (R Z5188 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1996,Z7234,Z1996,Z1996⟩,⟨(R u102 Z2777 102),Z7834,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z393,(R (R Z4140 u14 14) u78 78),Z393,Z393⟩,⟨(R u87 Z1232 87),Z6342,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2221 43),(R (R Z7344 u16 16) u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z616 u92 92),Z4742,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u27 Z1418 27),Z6801,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2361 109),(R Z7449 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,(R (R Z5081 u14 14) u78 78),Z999,Z999⟩,⟨Z1850,Z7032,Z1850,Z1850⟩,⟨(R Z2653 u60 60),Z7675,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3849,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1145,Z5377,Z1145,Z1145⟩,⟨Z2054,(R (R Z7289 u64 64) u128 128),Z2054,Z2054⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z446 65),(R (R Z4188 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,(R (R Z6492 u64 64) u128 128),Z1254,Z1254⟩,⟨(R u107 Z2238 107),(R (R Z7365 u16 16) u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z755,Z4789,Z755,Z755⟩,⟨(R (R Z1566 u78 78) u93 93),Z6902,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),Z7504,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3352⟩⟩,⟨⟨⟨Z160,Z3683,Z160,Z160⟩,⟨Z1025,(R (R Z5118 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1880,(R (R Z7169 u64 64) u128 128),Z1880,Z1880⟩,⟨Z2681,(R (R Z7711 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨(R u87 Z1190 87),Z5806,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2082,(R Z7308 u16 16),Z2082,Z2082⟩,Z2853⟩,⟨⟨(R Z507 u78 78),Z4290,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1322,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1322,Z1322⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z821,(R (R Z4912 u14 14) u78 78),Z821,Z821⟩,⟨(R u87 Z1606 87),(R Z6925 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2512 113),Z7570,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,Z5012,Z906,Z906⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6961 u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z1101,(R (R Z5172 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u102 Z1983 102),Z7200,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2762,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z372,Z4104,Z372,Z372⟩,⟨Z1220,(R Z6244 u16 16),Z1220,Z1220⟩,⟨Z2177,(R Z7332 u16 16),Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨Z589,Z4604,Z589,Z589⟩,⟨(R u27 Z1362 27),(R (R Z6769 u16 16) u92 92),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2325 109),Z7429,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z969 87),(R (R Z5060 u14 14) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1781,(R (R Z6981 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R Z7656 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,Z5209,Z1131,Z1131⟩,⟨Z2017,Z7244,Z2017,Z2017⟩,⟨Z2782,Z7843,Z2782,Z2782⟩⟩,⟨⟨Z397,(R (R Z4152 u14 14) u78 78),Z397,Z397⟩,⟨(R u87 Z1236 87),(R Z6364 u92 92),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2225 43),(R Z7349 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4752 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1427,(R Z6819 u92 92),Z1427,Z1427⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,(R (R Z5086 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1858,(R Z7037 u16 16),Z1858,Z1858⟩,⟨(R u124 Z2662 124),(R (R Z7681 u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R u87 Z1178 87),Z5619,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2058,(R Z7295 u16 16),Z2058,Z2058⟩,Z2830⟩,⟨⟨Z469,Z4202,Z469,Z469⟩,⟨(R (R Z1302 u91 91) u93 93),Z6504,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u43 Z2243 43),(R Z7373 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z772,Z4808,Z772,Z772⟩,⟨(R Z1571 u78 78),(R Z6907 u92 92),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2490 49),(R Z7512 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩⟩,⟨⟨⟨Z165,Z3694,Z165,Z165⟩,⟨Z1034,(R (R Z5123 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1886,(R Z7176 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3992,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1194 87),Z5859,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u102 Z2088 102),(R Z7314 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z511 u78 78),Z4312,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1338,(R (R Z6628 u64 64) u128 128),Z1338,Z1338⟩,⟨(R u45 Z2300 45),Z7405,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z825 u78 78),(R (R Z4917 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2516 113),Z7576,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29983 ok29983)
