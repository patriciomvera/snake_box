import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26204 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131954482479132) (lf 90119) (lf 90119)) (node (lf 303139) (lf 950352990869733412) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 7674647265562168016932) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 108807751488355205487820840)) (node (node (lf 110512261243017) (lf 7600815242275805528080) (lf 110512261243017) (lf 110512261243017)) (node (lf 32438747488267) (lf 7674692286165279014920) (lf 32438747488267) (lf 32438747488267)) (node (lf 936862535504150670) (lf 7674728336952530599984) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507191877809)) (node (node (lf 44533509398537) (lf 109961766567966) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215841098488869093392) (lf 7231970430594467725324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 581655) (lf 3293449)) (node (node (lf 1253401) (lf 13422395464) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 1044916484390191124) (lf 8120639529) (lf 8120639529)) (lf 778319) (lf 3539277))) (node (node (node (lf 7158066364012550996100) (lf 107213927055404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 134154579509304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 6567833615037838524454) (lf 57729796874249) (lf 57729796874249)) (lf 136904835670185)) (node (node (lf 13624500363) (lf 136349106503696) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 6936642381429482881036) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 1098981670956531768) (lf 62127843418185) (lf 62127843418185)) (lf 16712114405)) (node (node (lf 97316510998665) (lf 11274911784) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213598867) (lf 6936714440123032567822) (lf 133603213598867) (lf 133603213598867)) (lf 5973385289) (lf 3391773)) (node (node (lf 972865490711134344) (lf 131955623329876) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105016045559963) (lf 846768000148668454) (lf 105016045559963) (lf 105016045559963)) (lf 1990885) (lf 3539287))) (node (node (node (lf 7231862348606289805445) (lf 13825761358) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 7231790284410349322248) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 6936768498711723900970) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1925293)) (node (node (lf 94567463469188) (lf 100065759117336) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879686285) (lf 7674584201973245181964) (lf 11879686285) (lf 11879686285)) (node (lf 123709085524113) (lf 9003056050843736145988) (lf 123709085524113) (lf 123709085524113)) (lf 2039929)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 4094107685) (lf 87970862792724) (lf 4094107685) (lf 4094107685)) (lf 16711885001) (lf 3309863)) (node (node (lf 10478020865789331144716) (lf 8265096221399022469198) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 936852087324147772) (lf 4094009373) (lf 4094009373)) (lf 7047258149) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 113262784528460) (lf 40133852209157) (lf 40133852209157)) (node (lf 92919941079177) (lf 8560036922513145774088) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493458444) (lf 9002857878166480322602) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16040911055)) (node (node (lf 711647915559436422) (lf 13422362652) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049810471) (lf 6936768482219049484300) (lf 61026049810471) (lf 61026049810471)) (lf 102762974726248130400632900) (lf 16443482301)) (node (node (lf 954846693886673028) (lf 1080987063388209198) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 6567806583544469602324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810587) (lf 3506487)) (node (node (lf 105014166282383) (lf 1098994316951322636) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 765702100364902436) (lf 1630403) (lf 1630403)) (lf 16040927463) (lf 756694357259911184)))) (node (node (node (node (lf 1204357) (lf 900827138461597726) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 950362886474530852) (lf 1351843) (lf 1351843)) (node (lf 4899528711) (lf 936838887815708708) (lf 4899528711) (lf 4899528711)) (lf 136905372803303)) (node (node (lf 7379454317793767399558) (lf 9664053264) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102815948431499) (lf 7674728314962298044424) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 846774590507515954) (lf 1712209) (lf 1712209)) (lf 132506789224625)) (node (node (lf 10035389090457605734408) (lf 123155906297886) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11216124826914660876304) (lf 9002857861673805905932) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1777863) (lf 3375377)) (node (node (lf 10330573011789929414664) (lf 131954818023496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 9002857866071852417044) (lf 1531963) (lf 1531963)) (lf 12986944728738600517712) (lf 3457359))) (node (node (node (lf 2483134469) (lf 13086851118) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298439) (lf 1044949469739245648) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 9002803832771928522790) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150634525732254580904)) (node (node (lf 15944059559941) (lf 8855337954478412857360) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538393350157) (lf 765699906978791436) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418129) (lf 1098992666072973368) (lf 62127843418129) (lf 62127843418129)) (lf 2023543)) (node (node (lf 114910844559501) (lf 131952670539816) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089973376418857106) (lf 6936741461720796839950) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 8120967257) (lf 3359007)) (node (node (lf 1946378259) (lf 136355548954736) (lf 1946378259) (lf 1946378259)) (node (lf 105015911276715) (lf 936842191719497770) (lf 105015911276715) (lf 105015911276715)) (lf 1990887) (lf 3375457))) (node (node (node (lf 2617368583) (lf 15033172003) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 936836692550746120) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 9002803834970951778346) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1876141)) (node (node (lf 43431850270727) (lf 113259898847256) (lf 43431850270727) (lf 43431850270727)) (node (lf 6936768500368374268044) (lf 6936723446222775697420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1008921229322158224) (lf 8121131065)) (node (node (lf 12013756563) (lf 12214255662) (lf 12013756563) (lf 12013756563)) (node (lf 7852204069) (lf 6272631656766815633428) (lf 7852204069) (lf 7852204069)) (lf 778333) (lf 3359023)) (node (node (lf 85837127663780156267462668) (lf 950362884595482632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 936856485370658884) (lf 1564735) (lf 1564735)) (lf 15638241477) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 1008922877850550356) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 7674611221371986198536) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 8781695107665167712298) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856913457)) (node (node (lf 927828394321764486) (lf 15033171996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34637770711055) (lf 9002803818478277361676) (lf 34637770711055) (lf 34637770711055)) (lf 134705007206549) (lf 2015470)) (node (node (lf 2080579607) (lf 113261912113206) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841239) (lf 6567833605142233874452) (lf 105015642841239) (lf 105015642841239)) (lf 120960373571738) (lf 3178813)) (node (node (lf 855771900802187414) (lf 116009215361044) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 42336097181701) (lf 8781415881189735350308) (lf 42336097181701) (lf 42336097181701)) (lf 16577847527) (lf 107212048007184)))) (node (node (node (node (lf 1204359) (lf 92369915854888) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 116009885696042) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 7674692301558441803812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608430249)) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 1053936882281627786) (lf 720654015100207116) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523155985) (lf 1098976173398360114) (lf 44535523155985) (lf 44535523155985)) (lf 16443662515)) (node (node (lf 114908697059469) (lf 11274666024) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318323159184) (lf 9003056020057410568204) (lf 97318323159184) (lf 97318323159184)) (lf 2023635) (lf 3522835)) (node (node (lf 10330573028832560971784) (lf 15033172044) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 67624059232299) (lf 765702107344224292) (lf 67624059232299) (lf 67624059232299)) (lf 1013430876934635680) (lf 3391829))) (node (node (node (lf 11074084997) (lf 13087752250) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 6493884492663606050824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 7010609516003201613862) (lf 128106595147913) (lf 128106595147913)) (lf 7449960491)) (node (node (lf 42333143932933) (lf 1116971880478769168) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460059301) (lf 936836692819181580) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192721) (lf 7674728343549600366652) (lf 62128917192721) (lf 62128917192721)) (lf 2040055)) (node (node (lf 114910844690577) (lf 8855392010868080934952) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825623061) (lf 7010609502809062080526) (lf 3825623061) (lf 3825623061)) (lf 8120901657) (lf 3490079)) (node (node (lf 10671579283) (lf 8265069196502723313736) (lf 10671579283) (lf 10671579283)) (node (lf 855787295844221082) (lf 846774597218435122) (lf 855787295844221082) (lf 855787295844221082)) (lf 1925283) (lf 3514795))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 6567779555349635563528) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 882798990016839722) (lf 15772278987) (lf 15772278987)) (lf 62129856897103)) (node (node (lf 43433863667727) (lf 136349643374616) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060971) (lf 6936741460621285212172) (lf 61026184060971) (lf 61026184060971)) (lf 696403) (lf 1121531563521933528)) (node (node (lf 46731190542357) (lf 13825065006) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852236821) (lf 6936714443421567451156) (lf 7852236821) (lf 7852236821)) (lf 680011) (lf 3244337)) (node (node (lf 10551960982613777399830) (lf 950349690724188172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638307647519) (lf 1099005863165591656) (lf 34638307647519) (lf 34638307647519)) (lf 1876133) (lf 3408249))) (node (node (node (lf 110510650499207) (lf 9663905808) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289417) (lf 7674638242969750470664) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644899552838074382) (lf 846773490995888176) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7584161873)) (node (node (lf 26939175854093) (lf 116553870311452) (lf 26939175854093) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 9002812825677532119052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9003002018649834406036) (lf 16510730430)) (node (node (lf 10671562903) (lf 136351656640566) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220062870) (lf 801722101290909716) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510321693) (lf 3342661)) (node (node (lf 88521357598865) (lf 116008409301012) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681079912863791333380) (lf 6936768495413189017636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959) (lf 107212987154460)))) (node (node (node (node (lf 1335435) (lf 11543085091) (lf 1335435) (lf 1335435)) (node (lf 774711505958748292) (lf 950362887279837232) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729259986953) (lf 9002947946860493013028) (lf 57729259986953) (lf 57729259986953)) (lf 128108474212521)) (node (node (lf 10403045515) (lf 113259361976336) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131685) (lf 6936615359831718608908) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192783) (lf 9003056040948131495986) (lf 62128917192783) (lf 62128917192783)) (lf 66528306045013)) (node (node (lf 97317584773263) (lf 1008898681950552104) (lf 97317584773263) (lf 97317584773263)) (node (lf 1080961228892078224) (lf 792721504877281294) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 2023575) (lf 3473689)) (node (node (lf 720660063086346376) (lf 123159127523406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 936838893184614436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 843877) (lf 3539285))) (node (node (node (lf 13221601413) (lf 13423108168) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 7674476113383164837896) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 8781496947082539794470) (lf 128107668971721) (lf 128107668971721)) (lf 16040943819)) (node (node (lf 774698310208405636) (lf 86871619387416) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 6567779557548658819084) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353743) (lf 8781587031169715273788) (lf 132506252353743) (lf 132506252353743)) (lf 16577880247)) (node (node (lf 7674638256168252850316) (lf 102266124582956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7852236851) (lf 8781496933888400261134) (lf 7852236851) (lf 7852236851)) (lf 14564368537) (lf 3309861)) (node (node (lf 12550627467) (lf 1008919572671742028) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 114359947362360) (lf 1548349) (lf 1548349)) (lf 8929278100447367282850) (lf 3178857))) (node (node (node (lf 13356032135) (lf 109964249628744) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 8560027915313891016712) (lf 57728186064937) (lf 57728186064937)) (node (lf 44535388872717) (lf 7231970447087142141994) (lf 44535388872717) (lf 44535388872717)) (lf 16175194347)) (node (node (lf 87420906365063) (lf 11543085084) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123601455) (lf 8781415867995595816972) (lf 61027123601455) (lf 61027123601455)) (lf 1990867) (lf 136905708339416)) (node (node (lf 117108257235077) (lf 16643981358) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 6567788569145960087572) (lf 1499191) (lf 1499191)) (lf 1007643) (lf 3522869)) (node (node (lf 88521357615247) (lf 116007872430092) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819292319) (lf 6936723459416915230756) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 756683905322778640) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 936823494652919816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967695) (lf 7674692308155511570480) (lf 131405666967695) (lf 131405666967695)) (lf 16175194345)) (node (node (lf 44533509398543) (lf 10603577374) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695688745) (lf 936825693676175372) (lf 62125695688745) (lf 62125695688745)) (lf 974937) (lf 3293443)) (node (node (lf 10671546503) (lf 116560715481146) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 846758097833099284) (lf 31339772715033) (lf 31339772715033)) (lf 15101305045) (lf 3457353)) (node (node (lf 88521290481808) (lf 10738098232) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026937276696404162) (lf 9002803831672416895012) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 66528037642313) (lf 13086851100))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212987285534) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 950356289404665892) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9002812838871671652388) (lf 1630279) (lf 1630279)) (lf 108807456308923179341512744)) (node (node (lf 6198790635083801870468) (lf 8264898028930557345808) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 8560136001704948105224) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071971074416656526) (lf 8560172052492199690288) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16175145169)) (node (node (lf 10035389073414974177288) (lf 10603823134) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11216124826914795126824) (lf 7674692288364302270476) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 974871) (lf 3326217)) (node (node (lf 31337759301641) (lf 113263120072776) (lf 31337759301641) (lf 31337759301641)) (node (lf 8120639513) (lf 1098959680723943444) (lf 8120639513) (lf 8120639513)) (lf 778271) (lf 3359055))) (node (node (node (lf 872488965) (lf 1335342) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 950367286131720252) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 792724797640802342) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579048063176)) (node (node (lf 7453250302387237781643) (lf 900799095412162576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 7674512144379207122956) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388905489) (lf 936856480001851448) (lf 44535388905489) (lf 44535388905489)) (lf 16712114389)) (node (node (lf 114908697043081) (lf 113260972589096) (lf 114908697043081) (lf 114908697043081)) (node (lf 837769598262853778) (lf 747675607227482126) (lf 837769598262853778) (lf 837769598262853778)) (lf 8120901717) (lf 3440925)) (node (node (lf 972865490711117960) (lf 136353669906516) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 103916399648939) (lf 936839992696242214) (lf 103916399648939) (lf 103916399648939)) (lf 1876163) (lf 3359067))) (node (node (node (lf 1105927) (lf 13826023502) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 7674512142180183867400) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 7231916403891613597738) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1974501)) (node (node (lf 94567664820356) (lf 102264782405656) (lf 94567664820356) (lf 94567664820356)) (node (lf 12684992677) (lf 8560027917512914272268) (lf 12684992677) (lf 12684992677)) (node (lf 132505178546321) (lf 8781695128555888640080) (lf 132505178546321) (lf 132505178546321)) (lf 66528440393785)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 4094107669) (lf 846764700808478740) (lf 4094107669) (lf 4094107669)) (lf 14564270233) (lf 3326247)) (node (node (lf 10478164980977407000588) (lf 8855446074954330406990) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1423171021246398492) (lf 1044938478381236284) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 6778560549) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 116561319460940) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 6494019600652427411464) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249052440094493409292) (lf 7674728333653995716650) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1080995317913796814)) (node (node (lf 7600770206283894702214) (lf 622620) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770743823) (lf 7231916387398939181068) (lf 34637770743823) (lf 34637770743823)) (lf 102762089264516544363790356) (lf 1810621)) (node (node (lf 116558232961156) (lf 102266795671606) (lf 116558232961156) (lf 116558232961156)) (node (lf 93696104730989123407757334) (lf 765693304271880212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1728715) (lf 3178809)) (node (node (lf 105014032031887) (lf 950362884998135822) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 6936741473815424745508) (lf 1663171) (lf 1663171)) (lf 16577798375) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 107212987531294) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 950373881590972452) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 1044925280483213348) (lf 13893181639) (lf 13893181639)) (lf 132506789404841)) (node (node (lf 7379454317793767399556) (lf 1008885487811018768) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129205167038635) (lf 8560226073697495678984) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523156041) (lf 882803388063350834) (lf 44535523156041) (lf 44535523156041)) (lf 1085498367650955440)) (node (node (lf 79724190736521) (lf 131951999451166) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390276241) (lf 7674701295563557027852) (lf 97318390276241) (lf 97318390276241)) (lf 2023641) (lf 3408145)) (node (node (lf 10330573028832560988180) (lf 136352864600136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638710399027) (lf 8560172037099036901396) (lf 34638710399027) (lf 34638710399027)) (lf 123709890896033) (lf 3490127))) (node (node (node (lf 4630814725) (lf 12215148598) (lf 4630814725) (lf 4630814725)) (node (lf 819747502366670982) (lf 5239505895649074839560) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614661) (lf 846767993437749286) (lf 114912455614661) (lf 114912455614661)) (lf 9150666052579047833768)) (node (node (lf 24740957921293) (lf 927820693310636048) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124849165) (lf 792721504743063564) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 7674701321951836094524) (lf 62128917192777) (lf 62128917192777)) (lf 8121147447)) (node (node (lf 97317584773257) (lf 136350717116456) (lf 97317584773257) (lf 97317584773257)) (node (lf 8929061901273685835922) (lf 6936768483318561112078) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6510288921) (lf 3408159)) (node (node (lf 3959660571) (lf 927851479636213832) (lf 3959660571) (lf 3959660571)) (node (lf 105015911211163) (lf 1044928582776586282) (lf 105015911211163) (lf 105015911211163)) (lf 1892547) (lf 3408225))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 6125057697579801018376) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 801734195918815274) (lf 1663051) (lf 1663051)) (lf 131957100675244)) (node (node (lf 25840603766799) (lf 116558433779736) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349415) (lf 6494019602851450667020) (lf 26941189349415) (lf 26941189349415)) (lf 1080978823360086160) (lf 66528306077753)) (node (node (lf 7748434236364146507923) (lf 12482723886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 6493992585651732906004) (lf 7852204053) (lf 7852204053)) (lf 761931) (lf 3457327)) (node (node (lf 10478164998020038557708) (lf 950373879711924232) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 34638576148527) (lf 1044949473497514064) (lf 34638576148527) (lf 34638576148527)) (lf 15638241445) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 1080980471888609364) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 8560054936911655288840) (lf 97318121808009) (lf 97318121808009)) (node (lf 100948774286038799349235726) (lf 801737494453698608) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7584211025)) (node (node (lf 927828394254614662) (lf 16107044892) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61027123585063) (lf 801717703244398604) (lf 61027123585063) (lf 61027123585063)) (lf 134704470204565) (lf 2015422)) (node (node (lf 3691192343) (lf 116560447045686) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 792714902036152340) (lf 105015642742935) (lf 105015642742935)) (lf 1810525) (lf 3350935)) (node (node (lf 855771900802187406) (lf 950349691261059092) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55531042054213) (lf 9002776810074652622884) (lf 55531042054213) (lf 55531042054213)) (lf 16040911047) (lf 1080971122617221136)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 950362886877184042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 8560136017098110894116) (lf 1646665) (lf 1646665)) (lf 136905372803301)) (node (node (lf 10403029131) (lf 102264245534736) (lf 10403029131) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 6051171644292049518604) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412361) (lf 9002857882564526833714) (lf 53331750412361) (lf 53331750412361)) (lf 16577880243)) (node (node (lf 88520417992841) (lf 92364077383720) (lf 88520417992841) (lf 88520417992841)) (node (lf 131953275011240) (lf 6493920524759159963662) (lf 131953275011240) (lf 131953275011240)) (lf 1728663) (lf 3375385)) (node (node (lf 88520954929301) (lf 16107044940) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576115755) (lf 801730904363253796) (lf 34638576115755) (lf 34638576115755)) (lf 123709823844512) (lf 3424597))) (node (node (node (lf 13221568645) (lf 900827140340645946) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 630578718380752904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 7231970444888118886438) (lf 128107132035269) (lf 128107132035269)) (lf 1958123)) (node (node (lf 42334217805837) (lf 8855364976076177129488) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 1044923083876270092) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573321) (lf 8560172059089269456956) (lf 123709085573321) (lf 123709085573321)) (lf 16712130791)) (node (node (lf 6493974569610265067656) (lf 8855446054063609479208) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852204083) (lf 7231970431693979353102) (lf 7852204083) (lf 7852204083)) (lf 15101272277) (lf 3522847)) (node (node (lf 10671579275) (lf 8855365006862502707272) (lf 10671579275) (lf 10671579275)) (node (lf 855787295844155546) (lf 936846589766008882) (lf 855787295844155546) (lf 855787295844155546)) (lf 1990851) (lf 3539297))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 6936714436824497684488) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 1044928579018096682) (lf 13893197963) (lf 13893197963)) (lf 62129856700463)) (node (node (lf 81605370723237347941498886) (lf 7822320290746845429784) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 7231889365801174908940) (lf 34637904994343) (lf 34637904994343)) (lf 679955) (lf 136905708437736)) (node (node (lf 5704458261) (lf 14227767342) (lf 5704458261) (lf 5704458261)) (node (lf 7852040213) (lf 7674584206371291693076) (lf 7852040213) (lf 7852040213)) (lf 679963) (lf 3309873)) (node (node (lf 10551960982613777399822) (lf 950356287794053132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 6272640672762163413028) (lf 105015911309471) (lf 105015911309471)) (lf 16443547845) (lf 3424633))) (node (node (node (lf 92919001325703) (lf 1116971880478375952) (lf 92919001325703) (lf 92919001325703)) (node (lf 792726454291169416) (lf 8560081958509419560968) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131405666967755) (lf 1044931877552980016) (lf 131405666967755) (lf 131405666967755)) (lf 7584161841)) (node (node (lf 44531361898509) (lf 136347495530524) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189365777) (lf 846753699786588172) (lf 26941189365777) (lf 26941189365777)) (lf 9003002017000365523092) (lf 8121098337)) (node (node (lf 10268893319) (lf 109963645616186) (lf 10268893319) (lf 10268893319)) (node (lf 3825655849) (lf 6936777493816350752788) (lf 3825655849) (lf 3825655849)) (lf 6241820749) (lf 3375433)) (node (node (lf 123705863954585) (lf 950362885400789012) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 7231916400593078714404) (lf 125908377215173) (lf 125908377215173)) (lf 9076870068535266164902) (lf 107213926793244)))) (node (node (node (node (lf 1597579) (lf 11544059948) (lf 1597579) (lf 1597579)) (node (lf 1026915284316102818) (lf 116010422566962) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874309) (lf 9003056033251550101540) (lf 57729796874309) (lf 57729796874309)) (lf 136905372803273)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350187) (lf 6051198665889813790732) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412305) (lf 936852081955274808) (lf 53331750412305) (lf 53331750412305)) (lf 8121131093)) (node (node (lf 114909770817679) (lf 100066832859176) (lf 114909770817679) (lf 114909770817679)) (node (lf 1466419) (lf 846764700405825550) (lf 1466419) (lf 1466419)) (lf 1108004269683425430) (lf 3490073)) (node (node (lf 7969714099905612644488) (lf 131955220676686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665754) (lf 1044925284241702948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106994141370981130044981282) (lf 3359063))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 8559919828922833928200) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 9002857875967457067046) (lf 128107132035209) (lf 128107132035209)) (lf 16040943787)) (node (node (lf 79174300680324) (lf 92369177608216) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318390243469) (lf 738667308461096972) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573265) (lf 8781695117560772362300) (lf 123709085573265) (lf 123709085573265)) (lf 2023655)) (node (node (lf 7674638256168252850312) (lf 109962706092076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3422855189) (lf 8781695092272004923406) (lf 3422855189) (lf 3422855189)) (lf 15101272265) (lf 3326245)) (node (node (lf 837756402512576650) (lf 1080977167783411788) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124077) (lf 127554087092280) (lf 4094124077) (lf 4094124077)) (lf 1876069) (lf 3228009))) (node (node (node (lf 7305658333200028598407) (lf 927851487487967304) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 6494001586253917896712) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249052440094493458500) (lf 7674692304856976687146) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16175194343)) (node (node (lf 113809185431687) (lf 376860) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026184060943) (lf 9002776796880513089548) (lf 61026184060943) (lf 61026184060943)) (lf 1728659) (lf 136905574121688)) (node (node (lf 83572884127876) (lf 1080973869248479278) (lf 83572884127876) (lf 83572884127876)) (node (lf 65425170178103) (lf 747678905762365460) (lf 65425170178103) (lf 65425170178103)) (lf 104576584825608356753915930) (lf 3359031)) (node (node (lf 105014166282395) (lf 950362884863918092) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015844192414) (lf 8560036937906308562980) (lf 105015844192414) (lf 105015844192414)) (lf 7449944167) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 92368640737296) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915957384) (lf 1044909887320424456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405532717199) (lf 8560136023695180660784) (lf 131405532717199) (lf 131405532717199)) (lf 16175194321)) (node (node (lf 26939175837705) (lf 100066161770526) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695688721) (lf 1044912086343680012) (lf 62125695688721) (lf 62125695688721)) (lf 729111) (lf 3514795)) (node (node (lf 12282224791) (lf 123157785346106) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136297) (lf 855765297222058004) (lf 66524279136297) (lf 66524279136297)) (lf 1843421) (lf 3375437)) (node (node (lf 123156108132504) (lf 14161281080) (lf 123156108132504) (lf 123156108132504)) (node (lf 954873085387358340) (lf 801730897383931940) (lf 954873085387358340) (lf 954873085387358340)) (lf 66528037642281) (lf 116559171977244))))) (node (node (node (node (node (lf 1106053) (lf 10940039198) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 950357388916310052) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 846766893926121508) (lf 5302198343) (lf 5302198343)) (lf 108807751488355205487591464)) (node (node (lf 7379382255801213173892) (lf 8855193839290336739344) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 8781496930589865377800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071971074416623758) (lf 8560226095687728234544) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16175145137)) (node (node (lf 10035389090457605750796) (lf 113260301500446) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 91882494582086001678942224) (lf 8560136003903971360780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 103367511432038938879508502) (lf 3244301)) (node (node (lf 31337759285257) (lf 116561655005256) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 7231970434992514236436) (lf 66524279021593) (lf 66524279021593)) (lf 1843297) (lf 3408207))) (node (node (node (lf 2483101701) (lf 1597486) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1044951124644003900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135164195684672269221896) (lf 6936768496512700645414) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9150666052579048063144)) (node (node (lf 1155085) (lf 7600959357463881646096) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 9002677717688710758412) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 1098986069003108408) (lf 62128917192781) (lf 62128917192781)) (lf 16443547861)) (node (node (lf 97317584773261) (lf 116559507521576) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089973376620322978) (lf 6936723447322287325198) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 5973385241) (lf 3473693)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 792727003643379754) (lf 103916399648923) (lf 103916399648923)) (lf 1876131) (lf 3391835))) (node (node (node (lf 1006706695) (lf 14228414548) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 792721504474628104) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 7674638261661448142890) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175112365)) (node (node (lf 1171471) (lf 109961363914776) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 8781388846397831544844) (lf 11611185293) (lf 11611185293)) (lf 132506252353681) (lf 8121147449)) (node (node (lf 12013707411) (lf 131952938975276) (lf 12013707411) (lf 12013707411)) (node (lf 7852236857) (lf 936836693356052500) (lf 7852236857) (lf 7852236857)) (lf 16711884953) (lf 3162411)) (node (node (lf 10478164998020038606868) (lf 9150666047623862812768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685107373) (lf 1071960076145508412) (lf 12685107373) (lf 12685107373)) (lf 1908965) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 131952334995532) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 6936741458422261956616) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 8560172049193664806954) (lf 1695823) (lf 1695823)) (lf 1974385)) (node (node (lf 927820697673220230) (lf 13825064988) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 61027123585067) (lf 8560081960708442816524) (lf 61027123585067) (lf 61027123585067)) (lf 102762974726248130400632852) (lf 16376365244)) (node (node (lf 116558434312324) (lf 109963377180726) (lf 116558434312324) (lf 116558434312324)) (node (lf 93696104730988573316399126) (lf 6936741465019331723284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1728667) (lf 3359035)) (node (node (lf 105014031999119) (lf 1044913185855528974) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 7674611236765148987428) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 954870333990141982) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1098994318561935396) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 1098968476816965668) (lf 15503794375) (lf 15503794375)) (lf 136904835915977)) (node (node (lf 1006739467) (lf 1080943082922688528) (lf 1006739467) (lf 1006739467)) (node (lf 837764100167843978) (lf 8781587002582412951560) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412365) (lf 936846584397103154) (lf 53331750412365) (lf 53331750412365)) (lf 1990771)) (node (node (lf 88520417992845) (lf 136350046027806) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030833297) (lf 7674728317161321299980) (lf 132503030833297) (lf 132503030833297)) (lf 1777815) (lf 3457297)) (node (node (lf 84628054252196339615170568) (lf 13825065036) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 8560226080294565445652) (lf 33539064487979) (lf 33539064487979)) (lf 123709622460577) (lf 3539279))) (node (node (node (lf 9463472261) (lf 13087719478) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999074) (lf 720652915320127496) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147973) (lf 936839987327336486) (lf 128106595147973) (lf 128106595147973)) (lf 9150666052578913616040)) (node (node (lf 42333143965709) (lf 1008885487811264528) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292621) (lf 87970325921804) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 8560145037491505184828) (lf 53331750363153) (lf 53331750363153)) (lf 13798705064518622167094)) (node (node (lf 114909770817673) (lf 8855337967672552390696) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094107699) (lf 846754799298215950) (lf 4094107699) (lf 4094107699)) (lf 8120901705) (lf 3440927)) (node (node (lf 2080595987) (lf 1008916274136842312) (lf 2080595987) (lf 2080595987)) (node (lf 102816351084699) (lf 846773497706807344) (lf 102816351084699) (lf 102816351084699)) (lf 1990891) (lf 3440993))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 6272631650169745866760) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 9002812842170206535722) (lf 5302231115) (lf 5302231115)) (lf 1957999)) (node (node (lf 43432789811215) (lf 123155503644696) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994347) (lf 6567806579146423091212) (lf 34637904994347) (lf 34637904994347)) (lf 1080987069898670224) (lf 8121032761)) (node (node (lf 1220629) (lf 13422362670) (lf 1220629) (lf 1220629)) (node (lf 4093943829) (lf 6567779561946705330196) (lf 4093943829) (lf 4093943829)) (lf 1007709) (lf 3178801)) (node (node (lf 1302559) (lf 950340894631034892) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 1098992669026058320) (lf 34638576148511) (lf 34638576148511)) (lf 2007269) (lf 3277175))) (node (node (node (lf 84122371432583) (lf 1080987068958376032) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289445) (lf 6936768480020026228744) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465358) (lf 6936777509209513541680) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7584210993)) (node (node (lf 1187857) (lf 16643981340) (lf 1187857) (lf 1187857)) (node (lf 61026049777679) (lf 6936777489418304241676) (lf 61026049777679) (lf 61026049777679)) (lf 9003002018649834406084) (lf 1949886)) (node (node (lf 3691241495) (lf 123157516910646) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 6936768486617095995412) (lf 135802505322663) (lf 135802505322663)) (lf 6510321749) (lf 3547567)) (node (node (lf 855771900802154638) (lf 950352989795991572) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 46734143692805) (lf 6567833613938326896676) (lf 46734143692805) (lf 46734143692805)) (lf 16040911015) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 13087604776) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 1044928579018317866) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 8781496945983028166692) (lf 57729259987013) (lf 57729259987013)) (lf 132506789388489)) (node (node (lf 11476770955) (lf 109960827043856) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578863022218) (lf 6272532573176966791180) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434569) (lf 8560172053591711318066) (lf 62127843434569) (lf 62127843434569)) (lf 1108019665060905138)) (node (node (lf 97316511015049) (lf 927833887449923624) (lf 97316511015049) (lf 97316511015049)) (node (lf 131953275011216) (lf 6567707501054132387854) (lf 131953275011216) (lf 131953275011216)) (lf 2023623) (lf 3408153)) (node (node (lf 84122774184073) (lf 16643981388) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624193450035) (lf 90170691354660) (lf 67624193450035) (lf 67624193450035)) (lf 123709823778976) (lf 3473749))) (node (node (node (lf 10000375941) (lf 107214866579514) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 6936606350433440595976) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 7674692302657953431590) (lf 114912455598217) (lf 114912455598217)) (lf 1925323)) (node (node (lf 81000834017446539126980612) (lf 8855446040869469945872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992683) (lf 6272631652368769122316) (lf 12684992683) (lf 12684992683)) (node (lf 132505178595529) (lf 8781532987974186729532) (lf 132505178595529) (lf 132505178595529)) (lf 16712130743)) (node (node (lf 7674566190327676371080) (lf 11543101484) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094058533) (lf 7674692289463813898254) (lf 4094058533) (lf 4094058533)) (lf 14564368585) (lf 3195173)) (node (node (lf 12550660251) (lf 8855392028460266979400) (lf 12550660251) (lf 12550660251)) (node (lf 846779546229620890) (lf 1098976176351641650) (lf 846779546229620890) (lf 846779546229620890)) (lf 1990819) (lf 3260771))) (node (node (node (lf 13355835527) (lf 16644333688) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 7231862342004387381256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053955576127045770) (lf 1098971775351849002) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13503521126143666995246)) (node (node (lf 87420906365067) (lf 10603446300) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189316623) (lf 7674611223571009454092) (lf 26941189316623) (lf 26941189316623)) (lf 1745107) (lf 136905708437720)) (node (node (lf 5704491029) (lf 15033172014) (lf 5704491029) (lf 5704491029)) (node (lf 11363716799950966112276) (lf 9002749779680795328532) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 1007691) (lf 3391797)) (node (node (lf 10551960982613777367054) (lf 950357387305697292) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325111) (lf 6494001601647080685604) (lf 12819325111) (lf 12819325111)) (lf 16443547813) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 6198817656675055681552) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915957412) (lf 7674647250169005228040) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912858300559) (lf 1098975073886732336) (lf 114912858300559) (lf 114912858300559)) (lf 7583965233)) (node (node (lf 26939175854089) (lf 92369580261406) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695688749) (lf 855760899175546892) (lf 62125695688749) (lf 62125695688749)) (lf 778329) (lf 3187075)) (node (node (lf 12282175639) (lf 12482871354) (lf 12282175639) (lf 12282175639)) (node (lf 3825655833) (lf 7674647256766074994708) (lf 3825655833) (lf 3825655833)) (lf 6241820701) (lf 3408201)) (node (node (lf 123705863954577) (lf 950367283447365652) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 7674638258362913259556) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 1335324)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1098994319501459506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 6494019617145101828134) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803241)) (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 6567707499954620760076) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 1044938474622779448) (lf 62127843434513) (lf 62127843434513)) (lf 16712114419)) (node (node (lf 114910844559503) (lf 102265856147496) (lf 114910844559503) (lf 114910844559503)) (node (lf 3959873587) (lf 936836692953399310) (lf 3959873587) (lf 3959873587)) (lf 1777753) (lf 3522841)) (node (node (lf 972865490711134356) (lf 136353267253326) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105016045559987) (lf 1098968479770247204) (lf 105016045559987) (lf 105016045559987)) (lf 1892581) (lf 3424599))) (node (node (node (lf 13221666949) (lf 1335372) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 720654014831771656) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 6567833617236861780010) (lf 128107668906121) (lf 128107668906121)) (lf 15772246187)) (node (node (lf 774698310208405636) (lf 94568200896536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686309) (lf 6936714439023520940044) (lf 11879686309) (lf 11879686309)) (node (lf 132505178595473) (lf 9003056046445689634876) (lf 132505178595473) (lf 132505178595473)) (lf 2023607)) (node (node (lf 7674638256168252833928) (lf 11543347244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852154917) (lf 738678309751390228) (lf 7852154917) (lf 7852154917)) (lf 16711950553) (lf 3162407)) (node (node (lf 33537051025421) (lf 1080987063388209228) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094124061) (lf 134151156957240) (lf 4094124061) (lf 4094124061)) (lf 7852597349) (lf 3309929))) (node (node (node (lf 1122313) (lf 954873085252239432) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 6936723444023752441864) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 8560136020396645777450) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194319)) (node (node (lf 113810124972175) (lf 12214255644) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770743847) (lf 6567833600744187363340) (lf 34637770743847) (lf 34637770743847)) (lf 1744981) (lf 2007261)) (node (node (lf 954846693886673028) (lf 131948912148526) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 6936723450620822208532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810643) (lf 3408183)) (node (node (lf 88521357582479) (lf 950367282910494732) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 6494019616045590200356) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 7379454313390888255504) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044931881915941000) (lf 7010609499510527197192) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405532684431) (lf 8781496952580097933360) (lf 131405532684431) (lf 131405532684431)) (lf 16175194289)) (node (node (lf 44531361882121) (lf 102265185058846) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695672337) (lf 1098955282677432332) (lf 62125695672337) (lf 62125695672337)) (lf 974931) (lf 3547567)) (node (node (lf 12282159239) (lf 131953878499386) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 882786895388934164) (lf 66524279136281) (lf 66524279136281)) (lf 1810645) (lf 3391821)) (node (node (lf 123156108132496) (lf 116011094507580) (lf 123156108132496) (lf 123156108132496)) (node (lf 1026930679425286276) (lf 6936777502612443775012) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129453998121) (lf 116561319460892))))) (node (node (node (node (node (lf 1138821) (lf 13087522846) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 116009483042852) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 882795691481956388) (lf 6912811079) (lf 6912811079)) (lf 108807751488355205353373736)) (node (node (lf 7379454317793297612932) (lf 94567664025616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90068884478223274941366282) (lf 7674701293364533772296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071970524325265550) (lf 8781695110963702595632) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16174948529)) (node (node (lf 10035389090457605750792) (lf 116558836432926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11216124826914795094032) (lf 8781496932788888633356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1777875) (lf 3293455)) (node (node (lf 10330428896601853558792) (lf 123158724870216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511308765289750265880) (lf 7674692292762348781588) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6510288977) (lf 3440975))) (node (node (node (lf 4630585349) (lf 109964249595950) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 1098994320172548156) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 8560081975002093977638) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8855486620552901755048)) (node (node (lf 42333143932939) (lf 8265042144118633463824) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055082509) (lf 738678309214519308) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395921) (lf 1044949469739221048) (lf 53331750395921) (lf 53331750395921)) (lf 1117027414004498644)) (node (node (lf 114909770817677) (lf 123156577386536) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089971177395601554) (lf 6494019603950962294798) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510288969) (lf 3522845)) (node (node (lf 2080612379) (lf 136354475212896) (lf 2080612379) (lf 2080612379)) (node (lf 103916399583387) (lf 846770199171924010) (lf 103916399583387) (lf 103916399583387)) (lf 1925351) (lf 3318163))) (node (node (node (lf 2617319431) (lf 14228676692) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 846764700003172360) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769480) (lf 8560081977201117233194) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1974445)) (node (node (lf 43431850270731) (lf 10201169944) (lf 43431850270731) (lf 43431850270731)) (node (lf 12684992653) (lf 9002749775282748817420) (lf 12684992653) (lf 12684992653)) (lf 1080987069898670280) (lf 8121131113)) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 3825508373) (lf 1098966279941685268) (lf 3825508373) (lf 3825508373)) (lf 9150593986187708924056) (lf 3195179)) (node (node (lf 10478164998020038606860) (lf 116009215262728) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685099180) (lf 1098981673909780540) (lf 12685099180) (lf 12685099180)) (lf 16443580645) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 131954482479180) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289447) (lf 7231889363602151653384) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028331806735) (lf 8560226092389193351210) (lf 61028331806735) (lf 61028331806735)) (lf 7584211049)) (node (node (lf 927828394321764490) (lf 14227767324) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 61026049810447) (lf 8781442889593360089100) (lf 61026049810447) (lf 61026049810447)) (lf 102762974708232082422267924) (lf 16577847487)) (node (node (lf 1237015) (lf 12214435894) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 9002776801278559600660) (lf 105015642841255) (lf 105015642841255)) (lf 1663131) (lf 3391803)) (node (node (lf 720663361889681550) (lf 1044951121556996110) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 8560054952304818077732) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 900827137522073616)))) (node (node (node (node (lf 1138823) (lf 1080971123556745246) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 950362886608748582) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 7231970443788607258660) (lf 13490512007) (lf 13490512007)) (lf 136904835915945)) (node (node (lf 2885787659) (lf 1116971880478523408) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578930204834) (lf 9002947931467330224136) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62127843434573) (lf 1044932977064607794) (lf 62127843434573) (lf 62127843434573)) (lf 8255365235)) (node (node (lf 97316511015053) (lf 94569274638376) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030800529) (lf 8560226075896518934540) (lf 132503030800529) (lf 132503030800529)) (lf 1728711) (lf 3522833)) (node (node (lf 10330573028832560988168) (lf 14227767372) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064422427) (lf 9002947938064399990804) (lf 33539064422427) (lf 33539064422427)) (lf 123709823844560) (lf 3375445))) (node (node (node (lf 10000343173) (lf 12483584058) (lf 10000343173) (lf 10000343173)) (node (lf 1035920284480454790) (lf 6272523563778688778248) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 1044926379994841126) (lf 128107132035271) (lf 128107132035271)) (lf 1925227)) (node (node (lf 42334217707533) (lf 1080943082922934288) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686315) (lf 846764700271607820) (lf 11879686315) (lf 11879686315)) (node (lf 62127843385361) (lf 8781505966376422457404) (lf 62127843385361) (lf 62127843385361)) (lf 16712130803)) (node (node (lf 114910844559497) (lf 1080956277062467624) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825623077) (lf 1044913185855307790) (lf 3825623077) (lf 3825623077)) (lf 5973286937) (lf 3473695)) (node (node (lf 3959676955) (lf 1080973869248512072) (lf 3959676955) (lf 3959676955)) (node (lf 855787295844221098) (lf 97867272749106) (lf 855787295844221098) (lf 855787295844221098)) (lf 1925315) (lf 3473761))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 6493992579054663139336) (lf 57727649128485) (lf 57727649128485)) (node (lf 7181279307) (lf 846770192461004842) (lf 7181279307) (lf 7181279307)) (lf 62129856929871)) (node (node (lf 43433863553039) (lf 131951596797976) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349391) (lf 765688906225369100) (lf 26941189349391) (lf 26941189349391)) (lf 1080987069898621072) (lf 113643491687329514818043960)) (node (node (lf 1946361877) (lf 622638) (lf 1946361877) (lf 1946361877)) (node (lf 7852236837) (lf 738671706507608084) (lf 7852236837) (lf 7852236837)) (lf 761883) (lf 3211569)) (node (node (lf 10551960965571011592206) (lf 116009215295500) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576082975) (lf 1071984265401319528) (lf 34638576082975) (lf 34638576082975)) (lf 1876165) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 83572547584016) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 7231916385199915925512) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 9002812845468741419056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856716849)) (node (node (lf 9346855575561) (lf 927851479636181020) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 8560090967907697573900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8117540287063797563540) (lf 16510730430)) (node (node (lf 10268893331) (lf 131953610063926) (lf 10268893331) (lf 10268893331)) (node (lf 1107986125593821334) (lf 9002803822876323872788) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510321741) (lf 3178821)) (node (node (lf 855771350710796430) (lf 950357387842568212) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926090784102505085681668) (lf 792723698129174564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577781927) (lf 13087473688)))) (node (node (node (node (lf 1204363) (lf 1080971124227833896) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 1098994318964588586) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 9002857874867945439268) (lf 40136939708425) (lf 40136939708425)) (lf 136904835899561)) (node (node (lf 13624254603) (lf 9664299024) (lf 13624254603) (lf 13624254603)) (node (lf 1417261) (lf 6493893502061884063756) (lf 1417261) (lf 1417261)) (node (lf 44535523123217) (lf 8560226096787239862322) (lf 44535523123217) (lf 44535523123217)) (lf 2007157)) (node (node (lf 114908697059465) (lf 954855485616799784) (lf 114908697059465) (lf 114908697059465)) (node (lf 131953274978448) (lf 666610813934665742) (lf 131953274978448) (lf 131953274978448)) (lf 1630359) (lf 3424537)) (node (node (lf 88520954912905) (lf 116562057658446) (lf 88520954912905) (lf 88520954912905)) (node (lf 94902964506261946789871642) (lf 846766900637040676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 123709555343520) (lf 3490133))) (node (node (node (lf 11074117765) (lf 1080971125435793466) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 7231754255613330292744) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 8560136018197622521894) (lf 128107668906181) (lf 128107668906181)) (lf 1925291)) (node (node (lf 95117487743109) (lf 10200776728) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234445) (lf 6493992581253686394892) (lf 11611234445) (lf 11611234445)) (node (lf 114912858284177) (lf 8560226102284798001212) (lf 114912858284177) (lf 114912858284177)) (lf 2023667)) (node (node (lf 7674638247921714299016) (lf 100067101294636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094058517) (lf 8560136005003482988558) (lf 4094058517) (lf 4094058517)) (lf 16711885013) (lf 3227941)) (node (node (lf 12550627475) (lf 8855446071655795523656) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 103364830920760) (lf 855786745484361882) (lf 855786745484361882)) (lf 1597603) (lf 3309923))) (node (node (node (lf 11208417415) (lf 16644595832) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061833) (lf 7674584199774221926408) (lf 31339370061833) (lf 31339370061833)) (node (lf 42336231399437) (lf 7010609518202224869418) (lf 42336231399437) (lf 42336231399437)) (lf 13503516619794991923246)) (node (node (lf 113809185431691) (lf 11274616860) (lf 113809185431691) (lf 113809185431691)) (node (lf 61026184060967) (lf 8560054939110678544396) (lf 61026184060967) (lf 61026184060967)) (lf 1728707) (lf 1121531563521933528)) (node (node (lf 117108257235091) (lf 16107044910) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363716799950965997588) (lf 6494001592850987663380) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 614427) (lf 3506485)) (node (node (lf 86441664369572064459407374) (lf 76971384438796) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 747687701855387684) (lf 12819325087) (lf 12819325087)) (lf 15369543845) (lf 3539321))) (node (node (node (lf 92918464454789) (lf 86871082516496) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 846751500763332616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967751) (lf 7231970450385677025328) (lf 131405666967751) (lf 131405666967751)) (lf 13577312605488242360368)) (node (node (lf 44531361898505) (lf 94568603549726) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189333009) (lf 882782497342423052) (lf 26941189333009) (lf 26941189333009)) (lf 729159) (lf 3252619)) (node (node (lf 10671546515) (lf 113262180548666) (lf 10671546515) (lf 10671546515)) (node (lf 8120639543) (lf 9002812830075578630164) (lf 8120639543) (lf 8120639543)) (lf 6241755165) (lf 3424585)) (node (node (lf 123705863905425) (lf 1098994317488193556) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907571875973) (lf 8560081973902582349860) (lf 125907571875973) (lf 125907571875973)) (lf 62129454227529) (lf 1597468)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (node (lf 1026913085091496068) (lf 116011093688376) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259970569) (lf 6936741474914936373286) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081)) (node (node (lf 11476885643) (lf 131951059927056) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898341) (lf 666609714423037964) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395977) (lf 1071960072789655608) (lf 53331750395977) (lf 53331750395977)) (lf 16443662549)) (node (node (lf 88520417976457) (lf 109962437656616) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602945163411) (lf 1044923084010487822) (lf 133602945163411) (lf 133602945163411)) (lf 6510288981) (lf 3375389)) (node (node (lf 972861642219094152) (lf 123159530176596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559979) (lf 792724804620124198) (lf 105016045559979) (lf 105016045559979)) (lf 1925349) (lf 3473751))) (node (node (node (lf 13221798021) (lf 1597516) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 6936615357632695353352) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769540) (lf 792726996664057898) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1974507)) (node (node (lf 94567664820362) (lf 10200924184) (lf 94567664820362) (lf 94567664820362)) (node (lf 12685025453) (lf 7231862344203410636812) (lf 12685025453) (lf 12685025453)) (node (lf 132506252353737) (lf 8560226106682844512324) (lf 132506252353737) (lf 132506252353737)) (lf 16577781943)) (node (node (lf 82814444134824463330082835) (lf 113261241024556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852154901) (lf 801728704534691860) (lf 7852154901) (lf 7852154901)) (lf 15101272217) (lf 3227943)) (node (node (lf 33537050976269) (lf 1117024657037197388) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 882808891795603516) (lf 33539064438813) (lf 33539064438813)) (lf 7047258181) (lf 3342697))) (node (node (node (lf 40133852209159) (lf 1080973874818842696) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318121824421) (lf 7674593206973476683784) (lf 97318121824421) (lf 97318121824421)) (node (lf 12248998395249496195084) (lf 8781496949281563050026) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16040943823)) (node (node (lf 113810124955783) (lf 12482723868) (lf 113810124955783) (lf 113810124955783)) (node (lf 25841409253391) (lf 792710503989641228) (lf 25841409253391) (lf 25841409253391)) (lf 64327135043605) (lf 2007229)) (node (node (lf 116558434312338) (lf 1080977167783411758) (lf 116558434312338) (lf 116558434312338)) (node (lf 93696104730989123407855654) (lf 6494019607249497178132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810635) (lf 3424567)) (node (node (lf 105014166282391) (lf 950373879980359692) (lf 105014166282391) (lf 105014166282391)) (node (lf 1614019) (lf 6567806592340562624548) (lf 1614019) (lf 1614019)) (lf 7449927719) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 756683907336044560) (lf 110512261177481) (lf 110512261177481)) (node (lf 32438747504683) (lf 7231970428395444469768) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071971074416656582) (lf 9002857881465015205936) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132507192074449)) (node (node (lf 44533509398541) (lf 9150422816960100646942) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695639569) (lf 7010609501709550452748) (lf 62125695639569) (lf 62125695639569)) (lf 974919) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 136351925076026) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 936830091722686484) (lf 3825541145) (lf 3825541145)) (lf 794719) (lf 3457357)) (node (node (lf 123156108083344) (lf 116011228725310) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670170696942895236) (lf 7231925407792333471780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500509225) (lf 123158389325852))))))
set_option maxRecDepth 524288 in
private def p26204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x354e2148d518f22353e3ee87749a9b05542724d4b82aa07123c9c7d50f253526272818b1a8f1e443ee87149a8b1e443ee872a9a8714f46994d4189ca1e4c3ea8723038934fe2f086e89a7b1ac430485b90cb21ba269dc175033934e63588d378dd2196c32c86d51a6b1a7435085b88e631ec439847218fba1c82699c57b0b2534c60e28d1b8e521f7c38f4d1982e2333a3ecc5370da9084e2958588805700ac109473d80d61cf43ec86fe9a2317c42f7851a8b631af437543298b5a16c40a4832894f316c42d3804f045d295e01a80c08e371ec438d47358b8a18921e1c5c50c950b1e16383c282fb05f439a46f58bce1bd23edc7db0152295c53c83491a61343e04f85688ed3083c3b440c38b9a1b9205fc0bf000e030a67cc5410a3533162f6863b1a3608ca547c637051d2a3634285c50bce099c3124229841e08a2545c5e704ce085a544c50b0dd12a1e0a28323841e0c8a53ac20f06ce08b252fc20f0651290e0f083da915315e427847db950202a452b834114f11f2e04d82908f77179422043c3806a0f0a3c5c09701811dbe10785a70b5a08cc008832a8ed3003c00b82330b520caa3b1c14502c51d1629a851a8e7f19e431346fd807a33e2369c6d30a161b6a37bc7510f961eea37ac053046513ae319864a87df079407043c381821b8c04b43ad841233121c3c6fd0e390b3602c851a850b0f7c200422181da02ea10bc053045d05f63ed874e815305f405483890412085c53c828514ea0a2c547834b04410a2e1048d0e8443290c01d814504421684194421794f2085c53a817d01520e2410482c315020d0c1a28a43151e08a60a28d12842f05f410b80a914d20e3469a421785622a0410b82cd14e9085e10b8145070d085e0be80a90712082411442078fb21cf20bec209040a081c5348a75078629e41f7821705622a041a1834514862a3c0a28d130d220a2414583a9075a05f21f7ca79040e29d41028a6904123444521803b028a08842d085d506522a3c1d1834515010f0e1028a6904121744159821a815302a410485d10436087c161803b15020e1e69b8a4286e31bdc39f428584120cc41998a43050a2a3a054c0a914ea082453c832d06620ccc5408a43151e00ec2ea82c304410b3653c8209065a0cc41998a8114862a3c15882858076175411040a984123464521803b0152174411040a994f2297c68c8a43041202a455f8691151e0d141e28a8081530dc45348217052e34645218145007608d43c58a7106b20b3414287450dea1d343b187690ede0b0c1628a8114720d145478303060202a436083870302056a074c6350ad102a6332878b14e222a426e84eb07862a2405680a907ba19cc33683ef15162a3420980e8850b1e2c1428a70859b29a41668a7094bf346452181450412344c5478a79068a34d2166ca5f059a0d9c54343719a32290c0a2820905622a041b882299a2608a21b8c2b11502085c1d483ad05120a2c1b886910451272e18184e98e7a1f643a64371950205f4114ca8f068a29e20bec209157e051401d89cb02fa0f8c2b484e902c505f62dc8021045216e401086bf02fa0dc268ccd3314d234441588d189a6f0d0c53c4d1184123442699cd331a6e29e2142c285058a28e269bc3431a6b0b0c5404d3394f20d0c1a58a811a662a3a142c08f053a0a12699c78b14e208242ea8221001200dc6898a39073a0a7454382cd12691e2e53c878b14860d0c1a58a811a631b7c54747478fb61d1a697c2bd1a5b08242e8821a9a5718dc1484d2984120882693c3df007e175c1fe4d2587be00fc2eb83fe9a470f7c01f85d70801348610485cb0435347e3ec87449a3b18dc325478b80760af453c8209139608842eb85d5151e0ccc53a814502c6056c29c857d0f15346e00782909a3329e41a18a809a2f15f42784d1583be07f2689c69106511cde3e58736852718f405082929a2329e41a1833106962a0453a8a8f0746343e2ea86910652002411048b38af214cc2c848af8e1222ae3ef872881d3178466940e781ce003c07448a98d221a9a452c8a5115e22ac250848b1165229668788ab1152123c4524d0f9a1e26bc24889b29a1f12a424e89aa915f12bc2518497137522ae45588af092a228a686c0470bba0892685c27b04e6172c3114d098b8a188a683c0a10ad134162838099013a15a2681c09b0c6e0a52680c7c90ef1297e52f8a71059629a2316c53b09821642315c62d0b3a18aa67fc2fb05e6251252cc4d50a66146a21bc243046e2962216c437085a146a67ec63b0cc533ee66a81ef089306cc0104443889214242214cf987be13ac2e9840099ef18e42b44cf58a86067a679c5430341181e3d586058fba1e422ccc6070b321812678c57509c6070c677c79319db1f543914ceb8ae2070c2c48ce98e421f743d54ce7889a11723c5c2090442058c2ea84ec8df71bec3c54ce58a7612cc670855f0b1d338e205848499c3102c259848099bf18ec14a4cdd831e336e39487df0e2533662a281a0834706ac1de839a8333068c286819899af0e9c04f829299ab05dc0d881ee99a7171c3114cd18c8219242dc4ccf836a07a2666c31d06c1332e28a850b0a93020422244f589a213d42a484e4999323441ba8970998f05b40e840978126025c2b44cc58076088255fc145064d29561008212946f29540148025146d295655f802314a9) (q (ReplayFast.packedGroup 6 0x164c2c781f90912130425d893b127e01a4202842685e3086c2bd8191034e160c487853f1b52350c2c781f7110e372c4a282ff0d6235ac6ab86e9079224dc3268cc7126a1cbc11180cb0f921d2c1784dcb8912160c6d384b9127624fc49e8067019a101422680ad020611ac6dccd2b0e1136a6487821b128e14fc2bd81911a66355c2c781f7126e221c1bd8d411abb243c443894505fe0c646e5893c9a9b15dc6dc4d418912160c6d384b91a7a24ec49f893d0ee60334202844d0fbe357269ecda7097224ec6e4893e9a2f14dc68b4c298aea35025d1c5450da91d7e35886d489fb0f9c211421b928615c40c8881b103e086c0d38583121e1ac46b58d570dd20f2449b893502da331c1b982230e521cb43ef87d50e261c7c3c787a90ebe0d8c1ae84f909fa0c6c5d18dc70b12353445e85451a7a1b444a283130bc219d41168c2897470cfc19c81c48df31cb46c483628007000c3d386f88f1317142dc44f182d2062a238c4d50afa36a210dc191039a250c5d181fb03fa251c6e9890f0322251c6f485290ae2069c2c18d571bd624dc394872d0e5e0dec355816d0fbe1f543e487cf0e3e1e3c3d4879d0f1216242448df5127601f42a1821b0d9e17d422385150806102c3748505127e19342a8893501a211c210dc90f128e24dc1bd881b0322069c34b86e50772190c0e2821b029a0d4c6f38a0709e225026f4c571034e160c2af857d127a25046f4893b098637bc6fb87a89747250c4a38ba31bfd380649e80bf015a129c5584dff8322221c2948571034e160c6ab893717961ca43ef87a90b1237f6253893c9747250c4a38ba31ba537ee0b483851b8d2e8e4a381910a52069c4878ba3117a05a41c28dc70e2637de3ef87291bd7355c49b8bcb9be224d25d1cdf70986251c29481911036069c2c1890f00fa37f40a68deb19d629246fd80a504ba091409e813517962a2c5d14dfd80fa06626f5c07d0a86130c49e8deb091a24fc2058685088d37ee2618bb89bef251c0c885290ae2160c49d8df7091212f42c4893f127a1ea4202844d0fbe1e0c2358df981a224d26fbc947121e37dc1bd8d57126d37de5dc893b1beb127c49e4df382ea33ca6f8c58307a2331a6f3c4d102aa379a6f7c5290b12123449f8ded881636026f5c54300fa04f409d8091018200e401a84410a2e066a6f4c5290b0617fc24f83e70b121ea43d687df0faa1ca43bb84230806140420281cf127e031468cc4bd0901064668c819111ed1ec668087188f2f1ec43cb4de78d361392387c76d0e1d35763c1846a9a571f7c3c1471d841a34aa0c8c90f0e3a251c6a181f3117a0dfc38e89471a8607cc45e890f03ea221c031857b0a7a206c40f81b51aba379a0c3c19109f6061a6f3c6d50da6144435986af0b8a37962b486350b71357634b86a31282053c26885750a4a35740c8471d836a15ec4878ddf117a14c41c283d70dd61bb42d8850b0a32144432689370b1e07bc2b4816b091211e4062844b1b8e24fc38e858108da1db43c64de383ea221a6f0c57b0bf617fc4a28da71275377e2bd8ddd83e636b268ccd1911ed34f63588d690da21a5469e4d1789aa345a6edc3d71ad5376624d85710afe11346ea87090e1a1f7c3e487830f5e11ac27b85889baf134429181550d3615d42724dd5815a12440824dc98bfe14b40338405092e109a68cc94307ae16c448783d71ad6251c1c085290ae215fc49b8d19117a05ac6e387170de61f5437689450f5a19741098dd1127d34661eb81b502e234640f88dc903dd374e37989449b93221c49b881b121e24d4188822305ee37246114dd1891a24f23e3c7c90f8d182635986090da1373e2b8857f0d462504268851f1a9a181c2c44d4d8d2e1a8c6a689409b9b053c6a44d178d46345a6cfc5251b3d372e05f80ad15bd3726029822a9b8f053c0c54dc58d7a0f643754dc39a62062a676c577015a1c5c67681c29b831a5c3724dbf82f636f60da81ee9b7706ac1de814f038936e605681c29b6f05542ba869b1a8136d62ba815102d235226d9c5330b251d9e23c80e68ebb01f467940758c0a1f42036c07500da00821cdc36107361d743ee87669b6313441f384e09b5f00b405e475b8fbe1d6a6d6c53f0b251e6e3ef879b0a0936ae35b86bb0b7136a629c84f09b4f12fc6d2c53b0b1d368e3e487889b4301940c74d9f82a2062a6cec6ab06ee33326cdc4c50b29366618e81a2999f0f5c6674d97897a12126cac6b50da9184e3098d938c7e16e26c8c5010311363e0d880209b1b149c25685889153135445447338eda1cca6c5cbb7178e0d245cb4d898faa1d7a6c3c7d50e2d361635986af0b71360e28287130fbe1e6a6c0c65d08fd35862bf81af0b121ea43ef8169079e35826b1cd630e5135fe295857f035e022c0e8469589b21a526bec2e718f935ee1eb86f09af303742404d7789aa13c2276c4d509d935d63198679078535ce0e28d318e421c5266dc1a702d234c40e8408b99b6062a044c089000a022a6b8c57b0dc934f63098d3c8e7f17842e2873e9ad31ac434e86a11ad135be0aa8d409adb05446a0c4d11a8135ae35886ea9ad31ba46b3c6590cb616e26b2c51f09a205a40a981d11a8a13926b1c7df0f51358639481d09abf06cc06a81e69a9314942688d489abb351c2724d5b8a82186c36c4d5987a605ec6674d5787aa16c26aac40b088d) (ReplayFast.packedGroup 6 0x11a4695877a8fbf16046f041578a72055a3eec56d1ac91f566cb8b9e8fa715d46b747cd8b06336a3e4c5751ad91f0e2688cf08f8315fc67547bf8a5635820d0c35103411ede25a8dec8f6b15fc6c6402b8b8600aa3d3c20b151d1db61068a8e886f083466243f1848210da143c2491a19074e2c181d2844b080c1124205840a0a1a1eec3dd07e1139e26884e688d7160423544e589a21392270c4d109c1075e2c181d6839f160c0e741d58b060752237c58108dd11a62c0846888db1604236413f8eda04fa3acc76d0eb11dfe3e4877e8e1b1f2438647118faa1c423d2c7d50fa51e7e3ee879e8efb1f743be47558fba1d522adc7df0ab51d963ef87648e931f7c3a4476b8ed61f0a3d1c76b0f7d1dc63b587708e0f1e9c38347018f4e1c02356c7c10f9a1ab22cdc7b50b351e863db859a8ab71e8c2ad479f8f4a156a282c79f0a091e763d085048e231e74282413f8e2204fa6fbc16d03a3160c0e84dbf8a5616262bf8588851b0ea414785ad051a005c52f47798a8a1de2109c54304251bd610586f48f9708343e542178416085a681c20d1a05344e1078d1299bf083466f421f8412087a1fcc3df07f10ffe1ef83fe99af083466b414b89b6052a10ec2090439086610482188463082c1184233841608ca146c20d051908be105822e845b082c11644f389aa13ca277c4d509dd11561f1845487f70f7c1fd43fd87be0ff2208c3e108210a561068294851f08341474291841a0a42195c20f06550c9e1078326864b083c1924abf841e2afa1e9c3d31b7d378e35b86949517082c5454293841a0a4a309c5f50da5182636a86d30c121abc3094de1839e155c2354dd3881612dc2234dd1802205826bfc1691afd37262a0861b0da134fe35d8d3e9b531a9434f8d668e97054c3a54d938c7e36aa6bccdd3128d1b6e205851a83430d2c1a98c0482af06740d0815700d910062a0881f0c3612fc36d86d90a2a10fc22385d3006610026b4c6b10db135763ba8715031214040b4842711ee12bc6f14d4f8d2e1b4a6a0c40519ce109469ecd4f0ef934e60ba819e81b33544211407580ea1b3a06ac0d501b2008269bc171199d338e36885f50ced1e462c1816903a11dde3ea87768f0716e469a86af0da11c9e3218d928e2f1db4393470b87721b9222bc57b0e51084e0b881f100fa066a0c8c57b1b4d037e48780df19c622f410989430af614f42c7848908ae25140c884c1096624f4443893f0aee02b4226806305fe0424385867f8fba1df42304191921e24ec6718191127219fc2bb893c8cff22f40348dbb06fe053c271c7231b0e061a22bc0df0426250c29e857b0b1e206c40f86b11ad21ba433f86d08427243c0c8893901be338c22b8945117a161410989371b8a07ec49a8313078e0be41de8bac842714ac2b8857f06f205ac6e387170faa1eb410984a51279115e45e85710afe24e40d586b10dd2193432e893f09c614dc2a089411276124c202821308ae1ea42aa87df0f0611a2271c6b1103e206c69b445782a2134429585710afe084c67587a90f561f7c3ee87a30f22156c27184571279338e06f8ce30d621ba45d186a109d5338e06f881b103e151469c47798d6a1b62115ce01110d037e0c8890f128e037c45e83850456250c2bd8de10ef236a447b8d5d128a243c4a3838503ea1654316893b0c5601a453d812f126a0be46394779921e06444a380df0456250c2bd88bd070a14c46d3893b1b5223dc6e28729126e221c0b58dc70e321f243bc8d3d1b92163c49f850b17971974374472983ea366a115c8bd070a14c449c81ab0de6251411588f71bf61c4c3ef8b9f0e522f2c49f422b8ae215fc6e2893702d6371c38b87d50f5a162449e84a7091a221c6cb893e81bf037c47b89470322243c67189430af6378429f85930b1e07dc24488871a82251417f8d79127e033449e85771baa1c2c3ee877d045535e64878887128a0bfc18c84b30c5624f405f80ad15c9338e49c81ab0ae2374c29488f70b062e7c49f8bcb0e521f7c3d48dd10b112f2e2c18bcb126e1af437583c91bf2074a5cfc65d0dd21bb435e83da81bf037c6ef89428367102c25b8d7881bf251c3798947121e14a42b8857f032225140d988871bee24ec06f893f093616243d587dd0efa24f4115c0ad1bd1037e4438dc5126e206c487865d096a338c37680df126a0c440f0822b05ee088c5cf4df78afe206c40f8d8d0f5a1f543bb8dc9127e37d631f865d0c8637be6d586e89bd3113423041b382e207c43ae8d97127e37a40f889471b8a24dc355890f06f614a42bf81711036207c49d85ff1bea101449e844d1bde1f7c3c1846b08d2031432681e70dd206c40d9850b00da06826f7c7cf0d9e1a5c1e386e49bd7088c6164d978cba037437485151b2d37a60f88171128e206c48785610afa07a40f3893d12820f6406280d901ba24dc1158935127e0dec111848d1bd224ec2618c2c9bd3113424685290afe17fc1f38405084611ac3b9cd2b0ee5379e26884e29b9702b40e347b1829e15d43a5c69b1a9117f62c9858f05e313140fc421b8aea37320c8c21b0af606440e6890f05e222f40b48da9128e350c29e81f90b1e1304262837f1276251429785fd0e961ec46e34da9917a05a40d38583039a14c46fd87130e321f7c3e487290ef207441e488bd0a6237842bd874b198f142c375474b917a))) (q (q (ReplayFast.packedGroup 6 0x70c1dc81a51c09353e45e85250f26353c2724e119bf6236445e81510a4a017c443893d015a2514385848919b617d4310893b00ca0f9c701ce031ab9383e02580849c1b0f5c3754e0b8dd61ba41e4864d03aa11b4704cda30e5d381e0a98d489c0b1b942b485cd0c6a192a551c5f708891c2e02f8887117a37ec38581911aca250449e88d9017e05440568aa29273017c0fc470b917a37ec2bd8613128e14c402f8887128a23640fc8d650b1e2504285853b0aea054449d8dc50dd601942fc893707ae35740b5837d12721c846a481ab0d2e1c2c0e24e038aee1c843be81c30aae1172551c941127a017c44388bd1276019425183e714722a8c586802f07f5380601780849bff005c0ad4d519aa213823efc72d0f0e1f7a6fdc05f03fd364637989468d8733dc23d84548ca3102c240418f82d60df40c7464f880a11aa2cdc0a904f9114e2e686d680bf017c24484530b3637e209dc30f00fe187c09e813b088600e404880c08b3724f4229805f091222f40fa88f711b205a42bb864f0af60644309893b128e163c297853312820544361859a8c9f24f422988d9117a07d447b816900be336c4a284a1091e24ec49f853b00fe374c31089470a62053c32786508c2714f42c7445380be122466d89430c260c3c49e849f091a24ec49f807f0c3e374c221853508a604f46c7c0391adb173c142445380be250c49e849f1276122466d807f0c26187c221848d127e0c3c0fd81b301ba114c09b8039018134360b481a7039d184e3098d0c9a8f1ea445581ce8c27250c02f8cdb1a8e251430e893d093e123449d8613127d358668d81ce9a8f12ac24c893b127e2ece03f85410c42374a309c07f0a82374a184c3e71bce04d622d80d98efe1e52030c57301b1017e02f830900c224f4260893b098a251425d893f117a14bc30989470bf204d420288d90aee2ecc06cc3e701b2379a5d9c941149314cc699479d884634f422d46138612017c6a1430980be22f44a18d610f5234ac30981670a0205ac0b4893711ee0f6435e81ed018a037449f83090de1184e0c188bd1286184c6b087ad1b0e14ac328c3830315184e45e89430a56018402f8cdb1036207c0c18d610f5a361c309805d00de01dc08b818902ce05a447b8d5f1b1e079a309c943030619444a08613128d19464a388d90ae222f42958d610f56181466d84e51bce1a5c1f286511ada24ea184c64d08dd060e45e8135829e2362030c0610af6017c2ca8061917a1e740308383128d018602f879d00c2250409a8b450a6e15f435184ed179a00f40ad8333028a2eca09ac8bd0f3a0e0c0a680611282345c4a34061928622f4295830900c21e742b685890f5618146a340619286251c09a83090ada22f4295805f19b629242c4807f0f561eb449d86050eee361c27281890d2e140403041358612250c2b688bd0a561e7402f805d030616243d487ab11561c8446c813511ee0dd445e89371ab2364209ac1a70f82073c05280c5026937e62bd85949bdb194c2374de18a7a165a184c153117905f652a817d0611371e226846a9adf155c235479d80be2ee20a5c1770295112e2f6823280bf22f402f894707061e7446c88bd00be251c298844b03ea130425d88f7127a24ec49f81a702d21134202814f03161c4c4558d2b03a211a41e4864d0dd935b61f3893c8f43000c3d0479d917a017c4a383831ada23643ce805f128e07d447b88bd02d214c4327818e9adb22f402f894712860e0c45e88d90d5a1eb46c3879d029e061a3cec8d900be251c6b781f511ee35b4361c8bd02d2069c2c1853109a215d40a8864f1b3e0df449b8d8d127633c43c8872b0e6618146f384e5082e1b0c3ce4d8d8af63692327c1a70e2622ac3274d6f917a017c4a38383089735bc4a0857d09aa22f446c89430d5a1eac39087a91a5615c40fd8d8d0a0205ac49b844b1b2336ec49c444b836a0f4c2b480c501ba112c235893e9b1b22f446c89430d5a1eb46c3805f128e14c46e34d798b920ff26b7c8bd11b2250c35687ab0c0a017c6eb89469adb25046b2c5790a66163a6b0cdbf0ade24f26a3c6c909c934366bc89429a0300fc2eb8d2899e30f242d84ceb889a11a2356c5711b7d1a3e35185370da613b46bb861706b5017e02f86138a6e336c351868f0da6185c68b857d0c251a3e31086d28c270d6c27645f78a2a1b621adc03d07f906b62be84ec80bf236445e89410a4a15d40a8805f035a04b449e835b0b12250c0fa84c111ee24ec0b4859b87ce06246a38de6835b017c46c88bd128205442ba852519b624f42cd807f12760f9c6f387950f3234041c38d9108490186309842680bf236445e894102a215d429284d10d82207440c805d127a166c1ad8589128607d426084c5097623dc49d8945127e160c0d3816900be01841f38405089a1f0c6f380a70f1e1e543cc88ab1a56156c3cd8d01070e11a434784231b3e17dc0d6435b927a22f44a081510aea149466d87ab0c0a379c272835b07ce1a5c49d86518a82188422285150dad166e46c88bd02a215d42928cdb0b36379c3c7860511561eac2c4894303ea23dc0d381690c9f074449a83d1079e24dc6ab89388b370f941f3893b0c42110a1adc941117a0f940a98de6835b1944327859b0d5a1e841ad8003035a1e4266dc0df11b13316017803309dd2e7e2e685cf0da2145421f4a8f88b6) (ReplayFast.packedGroup 6 0x1c424a2c14f128938162468e05127505966b1893a82bf0594004815e9c7b36cc2374e3b8a82186c21f4e39800e021271bc521061138d60e88d4509c938ce2408cfc820f0bec0834e2d8c760a42715c6870b1d369e704846e9a93054c1ba8d48928f361c0c4494586ea062a4a0c095052124fe1f18568927b03440e74415882a1b3a49dc56d0b1124de1f38cb091ef14640f748d987a2032c0ea4887915637da40fc1af10370f3c0e946118c2218642dc47538b9a1a3e31985b8885303343a9846c81bf188436c40c9819a040a02fc0cd039d000e02f80030a7e34cc001805f0a7e07dc0f9888711ee23640d3893d0aee02b4214894501be24ec251868f0af2359425c893f089a1014066846b0f0a1c843be81c30192339a347c05f000607dc443893d01be24ec46c80ad03e623dc0d389410803148471640df8852251402f800303ee221c46c893d015a07cc47b81a70a7e369c06f84bf0102187c2bc8443088e250420083e50456251c0a685230f8510a602f800303ee221c46c893d015a02fc0f988f70a7e206c40f8665095215ec2c78e2b1276132c34789470a5a17e421489411c5e1a7c3528e310dd21aec35e8cd3126e0ddc57d4e318cc2197c2dc4e2f9aee13b40ac8dc18b9e0ff23bac6ab06ee1b3a214c577034e0f9c3e1814d1b821cac3ba84230852140402e81d1033e0f2428c86ea9b831c8430281c709c20ee46e0468f9c5624ec02f857b11b2037c34789410a4238ac49d805f000607dc46c8887127a02b40f988f7034e38b44a04e2b8006017c29f857b0b1e07dc46c80df110e24f425480ad0aee07cc47b81a70966020449f844d019a38ac0b3850119ea11ac0a689350f0938b61f381550f8538ae254844d019a38a60e7867f0e55250e37486eb0c9a0f244a1846e9c3f069c0e844118822146a70ec0cd0c9d36a627080d908c5250e3c6873303a5174e38f88ab1a5606766a981ce8277174c1fc405f9036207c02f8e1d1c4e000c02f881f1036387471488d901be250c0ce81590afa14e42768d931c3e1ba433d813a833b15f429c8d771b5206743744e299c3a017c40d881f1c4e000c714819700be056440f881b1c3a236406f857d0a7213b43218d931c3e0eb4374861f0cfa09f2714c81f1036000c02f8e1d0afa14e46bb8e279b5238966c986e89c471ea42c44e21819a2c7270fc64307f93876001805f0a72250c4a286f3128e1a8c3af4e1b881611fa70cc55508c1385e0d381c49b27190c6c94e1580720fea0cec5190339017e02f893b128625042b6851f127a127c1f385890f5618146f3815511b10ffe2e983fe9c2710146754dfd81b600826fdc0530465166e20d85f5083e166a6e7cd630b111b2e69f86268c2f1ac437445d7815a2c32115c5090a2e067a0ccc6170b71017e4a189410ada147c02f88d901be187c2eb8199029a373c4a3893d027612242618589110e02fc3d580ad1566181427286cb155904ee46c813b0455066600180810331175e02f88d901be187c0018081128625042b6851f1b9e251c6fd8dfd127a175c44384a70b1238163d58e038c0a375a2ebc61f09860c3c221827d007a175c1424dfd8006020467a4dfb8a86145c0b88447098607f26e7c61f000602042a186d31ab614546e78489088d37a625385889b67368c3d74d5d9aba13926c8cde71abb18143d585889aa7140423548bd891a33aa02fc943128a236406f8d910006150c02f481d879a06bc6fb47538aae073a0c1c40b0999017e3108d68800722f402f8887000623640c18753103a15ec0c8893b0b2616540328533091212e44a0893d127e15d405683e71a81353e29d84bf0b2d1d4e02f8887128a1d4c254893c8ea7060c001857b1b66000c0c18d43128e20744a288bd00be221c46c894102a2353c49d80650bf21d4c49e4d4f8006060c67fc57b018d24d639081c28307250c49a8183117a236402f888712861ab43d5877d0ae214ac49e80ad0f82155c2304cdb82d60df46cf493580be37f4443481d800622f429585311286350c4a3481987ca11723a9c3e70ae6354c6f3470b80720ff2213cd870fbd0fa604880bc8353181427241878c3a1b4a084c405019a1f7c3bb8426818f14ec2c9400380be221c66d8235117a207440c870b091224d433280c71276019429788d903fe162c2c684b9127a24fc05685771a820f941f383e91282053c27686a3128e0e0c0c387150e321c8438681c30352000a064c3e5029a13ba063c9350e16017c25f81fe8007040c08480c9018e033c18180030ea524d6385848900be221c45e89451bf6162c49e8d4f128e14c449a894109aa23642bb80ad029e381439287210efe37a449f84b3127601942fc8d5c926b22f46a789470a6224f43858dfb0b16017c4438573126a144446c80ad02a2381439187931bce13941f38697127624f43858dfb096624fc22688bd11b2054402f8887015a15cc2c584890dca0ee40e5846112731dfc3924935917a353c4a38531127a37ec4a2870b0912017c44388d9015a054449a893b00ca0f9c2fc8e02926b37ec49c88d900be221c49e80ad017e1c2c259893f110e1bac0f08935062a33fc0678a969a9f1c2c6fd858d0b16336c6a789411a2e1a8c276803d0da63846310861707f9353e02f8887127a37ec46c80ad0aee1c2c2c6858b117a054470886d90a22353c3918e058396)) (q (ReplayFast.packedGroup 6 0x1fda0b2c16503a105860aa81a71c69022e1ef8eb7108e35ac1e4857f001a007c3f7816102a63c0c045882d1aae371452f8831100e35fc0d78b3f06661f72045c51f079205ac1ba87f71b86022c41883d7100d3c0e1ef8eb7108e1fbc0a9851f1e0620b40b583750316361c3d6893b094a20fa781cdc503f53c06157864a9dff1ad477ec1750a353bee42785b89df315143af460f8de6213a2acc83f07ce211a184c5770a5e054418443998af213ba1cbc3990ab20e5a0ccc60f03311f2629287c89def14fc6994ef5813638b2779c005001e02f2778c7ab12753bbe002800701d53bb62f3825f0b960874002822e8eaf02543ab44e9841e08341da4287809213a2101c203050d3bae39d8600843300dc10c4ee9806e0872773c11901cd3b962f3822c9dc706bc3c84ee18b9609bc018821c8e731c0439c4edf8b4e192a182c29d06093b762f6822c9db7254406688889db3013c1174ed78bce08ba76ac2071d993b4e29389849d97011c7654ed18bda08ba767c12309993b3602482ed1d97177c1124ec98136337a763c1a70ae2070a762c7a91277147c49d47a38f461d0a761c48d10fd1d1e16783018e8e0c0210bc5ed042d140e2a286d886bf0d0c1a38c1686bb0d7c281835c9c8f15042a28086832b06547234ec18c6e0abc3e54305811e0c1274ec6330bda19ec74e4ebf80522952182c63105a20c143a3c74704091dc602485dd09d30b5418284e904491c0e3b887029d7b3af45b8834d17f53af619b8335169d39de202849308d5323628c86e90dd617b41b5823296eb1a4419349bb96ea2dfc604833b191926ce016810b1ced26be4d989af092626ea5bacebd16ea0d1c6004ebd865e0cc45a94ebb828e0da419349ab894a26aa75cc48f092a26b24d5c499095626aa4d9c48d093e26ca75bc5370afa1a8c27640c98922032275ac4e519de35326d4c5211b51114e2e284529d67014c7394eb189ee14042c48d6303a13abe31b85d10566192a756c37b044630ba755c57d05093a26005801901812bbe0568aee8173002c00c80b894b7106c4d74a4b94b6093c121825b1495296e7448255047a296a744ce89149d2ba65fc82ab15d13aa67548c13160a0a9c63d4ea99d522b941528ac29d530aac1548bf69d4f145428584b7087d2b065608c1105422c0a560c2a3053e2b0256acc5b15aa0aac5f24ea5821e04a42404ea3847a090c5f84ea18cf21cd20ecc1d90132038274fc01b001a030274ec4790cc5357628f8d5c9d371b345794e998d9a313a0b2c51f02c93a5e1de87d29d2b19f432543578d360d5a553caa9053e2a9a749c31d15d53a466e781ce9d1f0a6414e8bfb16322baa746c57d1d171a942e784ec8eb31c5439081c086af375c0aa87990eb20d5a744c24917a93a1e13582189d0b18ec1474e8382d63a062958dc29cff005c0b14dfb9bf639fc601834b169939fe1a4834716ed37ee6488b7106a62fea64cc34915e130f661e8c990d92323a61ec6cd0d8e3242577caeb0d9a2bba56ecc3d15720a6456e4db78a4636da61ec2a1053a2fb2566cacd187a0a9c5ef41cb8bda37ea0e0c1c10a9e072a73ec46d1cf7152c2c444b58c3e12d273cc0391cef024405d4e75807600fc2774e7384661aec2f686f09c4f389c3724e718cfe1eaa737c72f1b461cb42c180cd080a1c442a8c55108d524d649a872a9cdb13b47368d768d270c9434986ea9cdb00f40ad4e6b8c6a1152282c5a70c45112601a803909dd03560f480d483d7368c28241798b8a09da06ac0d503d207b40f58179089139a603b806f00412c6601b8b189ccf0244072473b8f461cea1d8c1b5076139960da81ea9b3b16b43534ab780fe2ada5d8cbb11b3a0cec19b8b9697632cfc5d8834d172507a60d8817703d1052e0d8814a9cc7147c2b8872b11561c8430287a90386379c22c85889cc3147c2ba84a7015a16243e087ab0aae19fa72fc5c102f91d3e6eb8155077a0c743a74e5d8e021ef26e1c14f0ae2370c6dd4e5b88f2133272cc02d01753126226846c8e633124398881c9caf36ac375430989420c22045c1510a4a069c0454e4b82da10141e88e4a91a7148c29688d29cab14ec26084468eef1ddc363842280eb148c03a84e49b9b15d40b58dcc9ca7069c3c84e518a6201940c74c4982da3122727c5ad0c95393622a85688e631cc43b04e4b81a2369e6d381d69c9303445954da98ae60f9c6d44d9d96860cd459e4c49879a3672045c16d011637da5eec0eb09760382565c4e50e9f1d3c1aa473795d20a8462447058e6e1c1255bc61f0986110a55acab517ba2adc62082ab15952f7614c82a7054a2b4255bc29f05422b8255acab517e22adc1518bdc956b392455a82a917c5392614e829b15792b6e14c82a715b5391e0a0817e9ba316a435347d1800a374220cc03b082b1754694418d89a210543c787990c0a1e6c1c387d1031a106436744f582d2022c3c844e7807a0a1220bc57306131134184441589a213d42738417031a1c4c1c3879b0fae105220bc417083e1e6c3e786ce885f10e4217851a8bcb17942f1851a9c8b15b42724e4382d2022a06cc57308c203642724e418c8e02f258cc5d1058a34a2548c3e71bcd1e5e00382908eaf0adc38e474f8f2e1d5a3a3c7470e9d28f65488a3d01f62c6225ac40b096a111a71fc1a70e3e22ac6f888889be702046f946c58d8a) (ReplayFast.packedGroup 6 0x101473d4ff589363faa2a7c0d10a9d3fce7a682c89fe3066413e4fef8c1a1b62193c4db09b20c9a7f6c49901a2194c73e81d49fd734ac45580cd1adf07540e985011add3fa61c1837711813f9e1e78962927f135c49f4fe39fc6225425889889fcb17ac3314fe3895a12ac44f4fe189b21a9a270c56d09c13f7e0668429885214042374fdd8196041a40dc1af10353f6e34d8f949fb3017469c4e7b8e5e22ac6d187a91cf611aa2a7c6e90dd619341e48e7d03a6153c2ab85891b6611b27ebc49b0ade16243d488ab1a5606726f4c56f1bd13f562a78588833b1134066819c9cfb1cbc4558da30f5239f240dc0cb10353f4e37286430d4d3f460b4874b87061d2a7e7c3bf12f53f361e881a71bed3f2e1de89769f930ef44a54f3d894a3cf26b3cde31acd3f1e1df800289cb05442724fc582d21ec61c187b09f87002c00e815a9f83190c78d4d779aee13cc29a8d269e373c6c3754fbf895612944c04fbd8c9a3dea7ddc49f12993ee61c1838111753ede01d81629f6b34fc6844fb38a1212020acc76b0e8501062a1815900813ec632383c69b3715ec6cd4cc7998e34ca7d7c1a7029e13d27d6c2411d953eae107820d075d3ea601d8f46884b101424584248df305b41e88df104461be27d0c495080a03447d04f6d8a2a142c30f8f6c9f4f12340688c489033113440c4fa58bf217fc4944fa382da075a66bc63719ad3e861e786531b4d0bbe32982ee9bdb10146f64cdd82d233740e74f9f815a0f9c3e141c78aee02cc0e34f7f9efe074a7cec05301c1103e1f3840f1c25331622480ba80830fd466284491cea01027becf7d0cba12e42af847f0a2a1ba2709c48b1c2524e6226893908b938063e88e009f3711dc28d4f8387ca3e0a2e9c0cd089a174c0e34f998e2e1e327cbc4c50b2d371e2468dc69ed717ec2fc891e881f3dac2074f9587ce103a683c37712dd103e291857309c105ce0b9840e8de3341c2b444b5810212d21eac6bd07aa1bc27c9c3db0dd53e4620584b70ff93e3e068894289fb128427e4f798a763de2683cd0707663e3631e845499cf12446734e1d8946113470e4f8b8a221ba27c4c59d0cc522a629988a89f0f14ec20584b308813e167b988989f0705341cc4f818c9a33aa7bfc8af02093df632e84b91512163a7bdc6bd0dd13de6259858e916712ec4594f7792fa17e44b94f7580fe34223cfc44d0f3d1cf610180470e793dce24780d11e693dc624780d103ae382479a4f6f8dca1a7c6684f6d80fe111a7b5cda30f293da6650834d18193af675e8c0519120cec5bc4f678b4616ac31146f584e61bd413e4f6581223d8e02580e0886b10d42198d2304f90fee1fd83f91a4e00cc2e4827c9ec319ec3744f5f8b9e0fe239acd3f0e693d762e68ea09eb700ec6944f5981220382727c14514bd1d160508294881f103c3a2454b8b42393a231c209041a0b2222fc45f0a96118a7abcc71066e31aa7aac50b0a1a0dba7a9c27d04e6179c6694d79886635e27a8c0cb05f604127a7c4750ad13d362e8821e9e9712ec22a4f49819a11aa694c5d11a5137f606b8dfc9e8f175410f4f45915623627a1c40b0e893d061e78ee29e7f032c17981049e7b12344cd4183888a060c2214f3b819a250a79cc5cf09cd3cde24184870816133a683cd07076536762cf8d9c9e6b194c6244f33800a001c0704f318a7612cc6aa4f2f889a03340e78e0908d538662a68e188e9715cc3a54f2d87c2135c28d4f2b89aa15f404b4f298e6a171476f4f278a0e144c0cd4f0f841e082c1b74d5198ee31fc26f8b6c95ab01f47878ad48ffb111c22085c905091e7e26885730f3d1fee3fd87fd0041108e6a884229e4b12dc3284f238d7a1adc1934f218a7612cc2c84f178a121642780c4bb0b22142428684810ace079a548c57315211dc612187709b9715dc6e5494582d62512361c55f0d8501862908060973f17145cf4eb98a623c5a750c6371e0126be4d589ae9c2f126475c4d5d8ada35721afc34b06bd23660b688d8831f14c40c744d38ae2385a09fc4d3027d32362f08ea0832b015c646404d809a0652743c0311d0d234e29888d2840314f43af402b840200aa3d3c2af0f4d3c7e157876c8f23054c295856d09ca1e3c45587909b23147c2b68d90873314cc1cc4f1d8af6184a78dc6b71ace1bb23a2c4d50e8911a6249840508d13c662b486c3813a1b0a547c44d151d3c5e355837d0d9d041e03281069cef113473b4f1589ae0f842a286b10a353c4e03f84c69e23121c2634f0f8b56168c3148a4b0c493c3603d86269e1714cc2bc84ec9e070f7c1f085ab0b4614ec260843f088201fc31247e981661fa271dcdfb17060cbc5aa4a6184d60872525c4c31e050fc65258e3b07e22f6c1268a6095ab0f7c1f0854308892b065608ad49e130eac2b44f07894636a20e4c717039115262a183df07c2187c2a441618aea0582782c4d707c23bf635e8efc90c331dc59982cf18b1216e430848d093e216a430c86109262162738c56f091a1134738893a9e070f7c1f0807d0a86110277fc4bd1b013bee24589369b030f8c1f08d809c77292c5398bf70476309a71ac3df07c238ea045cefb0b72183c0454dc38a8a135c1f08efe8fbb0ef40d581c48aff1ab46748dba81170f7c26b83e110ae1ac46b58eb70792211c28f856d0116151428d816702e2201c3af869702c2)))) (q (q (ReplayFast.packedGroup 6 0x18223a7c69b06ee1d3a853c16d02c142960aa8d5ca1470df46e650018ade40026f8c571034e373c6f847778eee1e1a850cf71091e14044a1509f85f602b47bf509d8a321c0c0da83d7208636f437683b70cba4074791417f802a007c0bf8f2c984730bc1278c22a0570f44815509b839e1ea484cc4fb0b11425e6128b2b05be31026a0c3e71a8137860fb8de098432a1c6104cbd8d4632f284ac6f312dd08b61168edd0d761ba20ddc01b003e06ec49f50938d2e35c2848c5a90c51337603181af19b93db62ba8f6c9b4f069c6d345d38aee174a77dc1a709e90bc652482f11ac9389e2be8e26873713e41cd4e958ade162272ec50b0bf9296e2098f5f1df51ee6022841f00d639742cc460388b2296a103c6331d29080e2ed86030f72081c1708202a11f14e4276508d852e34025e8c12921110f0e34283c2977717743d14a61806229825c8c0331b810ca61d2832891e723cc5c882ab174d23ce15182a1172d21ce3648873015602bc4794bab97560a8c5e148b191622ef43668bd091631b243638bba90e722c40598872a1170a745d34aa9955e0a6c5545089852e02fa66cc07b19b135be3c2872b1add2a8e2a08aa281bf150435a80dea107420c3b7508780ca125c081508581223902841c78f1a56384a840c1b50ad113962ba84e481b3155c06c44e3829e138c0e0507f815a067438480c8a0fb00b4042800f017541ee2ba8151038541e63109064a0ef15043af50719e1622a401e85790a6641c42c750758aee02b467350738afa15a2838cd790da541be0fb8d429c2b07dc2cb4bc988260f9c2518ab11c2a2f225bac3af076606dc5ba45d3834e02b424885d2a0db067438f506b83ee3bda31ccd350ebd115631c8454a0d3150436c50678b921b42832c541088d418e0da83d7076500062ef863105c20002631cc5d186e0b7c59b47a3844a1e8c3004a6998c6107c5344a37804e28da830c49f127533ce0408cf2a0bf1a7c1de831d06ea0c94644505d8d4614dc3af4093812602ea82dc0130032039282cc20f041a0eda52fc4d914bd415e45089a905f62562522caab01de291282ac94b11f20f344a44fe58a3633dc7f2505382ea05c41ed505199ee11cc22a4f4f83c63d3a7ecc14d1fb1413e2bd858ea09b355c74286e8a097384c293856f207133e631386250d6a33e20f3c125021e079a7b4c52502d2069c0aa87cd09ea0d140b04cbd8afa1b925c1c6cd197906865c181a11ed10ce619c834520930d3c5fd504786723242822d04506660d245fe5045980a0cf46444d2184da348265ec6c91979369e2028497019a369a6a5c5751a95410e0f88d36a08307cc2cb503f8a8a037a773c1e11dcd3a1e15c8e86a07b15dc6dd503b9b2619f437450399b66162281bc4530c9540d632686e89ec33d8478e4fff8b061e1c3c687110e663ffa819c1b507ae1bac37685190a223c646de4f999f3236ea7b0c6b11ec10d763ad835ca06305ac1be818aa05f144c283819ea05b17143694bc7a05a2d0c5e3834b176d40b68168b41068a2d1a816c34306a22ef22cbc53f0b2d324e14b864a96ef121c2654739a05a1ce4649834f066a2dda816d02d205e305c19f8bfca05f0cdc1a88c02a05b2d345a8833916a9324e39c8b73067a2e2239cc353069a0cec6494205804e1ce40354001844a00041024e799cf226cc220502b81a207560b681d49b4b13046d2502983ee36b26d0c52f1b41409e2b784a71b7d40960258e66a04706c40f3419d9a5622ac0d3819c927315dc4548f0b029a0f9449c81c08d8712ec3614183a03e060c2675021881a111205ec01b001a02f280fc5410a7a133a228c451090d0bfe44482ff12ad4076008801701c907260e4879891e315b42b7857111e1406e104820b04e51ce639c802a9d8f198c3744d61834e35847634e91834e14a42b88e908c5b07d4316501984fa09d402782328e070f5c0da86eb0dda146477a81ee87bb1c0c1ee50178062172c10f501589b613540b150138dc615a2808c6910649403e022802301de01aa806c0fb148d402e6eb81550f321c5c0e050098096021400380e48de30f5c0da86f091ef3c6447b4ca183ea353a648cca11806324c1a08c909943402460b832f19414026196833518193a4e0568e92a00f197430b5005801e08ba05ac08d0169400e02482d5044934465f78c0b04862f5a5a7cb4f067e3032208cd1108211f360a787cc9bab113424880cf08da36e46ea41438286056a083c4af020d3cc60408f30a003129c6e788d88d87037436181f50abe1584240851703cd3ffe2a981d69cfb1ea473e4e29889a12440668577015a069c7144ffd8752337a7fdc36703953fe61598d289fd70c8c19280110b5208ca7efc0ed1fc6261c25789a497072de45c1834f169d3f560aa83c115413a5e0d58e969bc313146f0463d8c7a0a427b6c1510f993cd64158f0182ea1ad47874e7d83aa074c27d8fd48ddf34ac4558fde88df1cbc73e8da309ee11ba214c0cd115634ac7f583c90dde19342144eb5891e3cd2361c1f51e01159e2b386c2973f15045cf4e458a3e3912270c51f09c12a462618f6c8edf148454847458c7a1d123b4c36707521da43b78294831b14bc0c64e7b8aea3ad220bc495082d38be2be8e2e9cdf125c7374d4189163502306c60d0da112b629384ad019a39ea7fbc621088917de28485f69cf7) (q (ReplayFast.packedGroup 6 0x56c27742318c8e000a0bdc4d707c214e477e409385060a04049817b0fca205442b8843003616ac00a8dc5105a08c441280e506f6033c1118b228507201c0d782810fca05ec42b88430506213c2948fd7107d0a0e0bd88570126205414087e51086033414184290fdd0a0e298838519b90a06049881502f6215c00685ab0b460054140884f20d61fbc1c28283107618a404385ff14f50a0e0c88f02850305ec42b85850126210c14188570502201c195883b080a14a441f8e950f5222ac695881d117a3ef4416432b8502205442b8ad509861fbc1ca8385107e12345dc4281902a215c2d58015050220ec56a84c30fde0e146e2883f105a08c4412848d1bd50a062d185ab082618a440a88570bfe00546e2882d04623ab4412409382f6215c42183df01261f9414087ef20d6213c294832b156e20ec249883f0ade388c41f83df156e20ec202830f071234ac45e8e770c9a3dec2d7801b0b560054412829504660bb416d82e718390cae0bd885701261f9414087ef20d60a0e30788528503024c3f283df0502214c55b883b02f6210c1418dc5104a20b442983cb10ae0df40b586ab080a1fdc41f844d0916115c42786ad0f521d6c6958363117a0bb423542838502214c04987e502f6210c40383df156e20ec20288570a621604141882d0656213c24986bd0a9e2092195c1690a6213146b287f7108e13440a888251e820f3c39686c51df50a0e4038169035e101429881810b020f7c355837d079a207427a82830e5a05341ca8711109e13441cc884685070df43558169080a14c42c0881d0e5a27e438842818716199404987e5046a05ec1c488430b5e006c2d5832b082612547b38825052a198c3298c69198609fc141828100060c2c64387471676046c5e7454987321064785446d835e3e821cac58503f50cae332817b10ae024c19587e48717199404987e502f6215c2fc832b90763c0c307409382f6210c049842910ae1fbc1c4857b03763714416837d003e16cc19587f707c6135c2b481a501da1604006801b107e02ec22680ad15d6275c1c58aad03b62bd21c5c577072a0e2c2ad4429871215ec6ef81ba8127024c429817b0c1e215a0c7c3df1aca156458640938712063c427883f032220ec1f184d70af615a40768843001a006c00a87f70376024c0568ddf0fde021441280e500ca033c515418f82f6215c421849b0a5210a40c78549107616243d48d2b104a033c73b883e831f10a4421849b07be0f843f78dbf031e1ea402e80651a5620ec30f84450a1620fc22686e9104a1934067846c885315c43fb418f8fde210c24d817b10ae36fc3d487ad1b0e063c41686bd108610a46e28806895b01942568541107521ae2d785b30b6e16ac2d190ce895b0f7c1f0805d00ca3fdc41d417b82f6213c6e184ad108620fc24d86170c9a1fbc81387a91a56312406788249053153c414485d90d6431c42e433b867637ec199833d169d370e3f284ad0fde05ec42788430b5e16cc2db85ab0b461fdc6e1883b218e433a6e1c3df09263adc6e14dcf8f523a526e1c84702a215646c847eb81161faa525cc9110d24124822486999220d1482244ad908605ec52588690fca12b478a8806895b213c24d854507be16bc2d985b707c216ac2d183cd095a022c41d88530c36111441f87f700ba41c2525cdc3105921a60bd8a4b108520366e78e1e8fff0f7c406456d8ada1ffc2ba88688adb15c42b687fa9d8b1ac42d785ab1d8d292e2d785b30b6e16ac2d18a4b07be3adc7628d2b107e434c7094ec5909e124c7628846949720ec52590cf8116214a0bdc17b21a2433c403417ba1a2201c41f83892182211c3f787f702a214f40bd882d003e16cc195800d02ba006c86a87e5017602b418e8a9ca1ab07d46a150d38c9a185a868c57b039a0e240dd4cd983e23362867c1f31a85203675b880c9e2b05c478a50cd87be3adc43550c38d62430c85f50cb897e38d2864c57b03753a562468e94a18f130c71a486987be3adc43447fb87be003400f801b002a3adc3fd4a7b80d229ea862c6970401430e6b581df1a8543061ef800d003e056c1cc44f1834e35cc278417f9aae38340bf4e3b83e634ca49fc1b5127d0cee6fd8e3b06620cec60650bf8a7a3cb285ec26f202d05ee35a817b1e5942ee03c813c8f9718dc3e5457f8ae215fa85cc3831c0d42de57e86cd16212eae09380be95772eac559455b8ab61c7c6e54a2d81e228b23b9cadf15760a645674425880a0f9c22684250ee611aa22ec77f08b91f0e0d5852f07ce02b40a887c2a16b3d1c36950b394a609045ec4cd982e23362858ccf71b5542be0568da8a0ff1a8c3724c73847231ca0c6c69b031941c6248907e884f1dec230410980ca14b40b481090d9a109a2a9c6a320e1017e73787110aa6017a836c1a720da35327cac79b0f1e3e52213c0cd092e10140b484271b41041e0b480cb020e075a7c4c4bb1c2930be3198f8909d5105673a8414965f30bc59782df18a542b631986628823078407342cd859a1042211c52107ce122c2028422a1570c5456f509f834e032c84f50a9834e1f227fac1a709a6346c0e84ce999d2372a7e1c43b099d39f63488abe895b03342568ff51cf91d563aa87149bcb15f426a8eb70d46345c36987d907be172401e8fc30d661abc0a18de49d070dd47414107915e041a304c5370d46) (ReplayFast.packedGroup 6 0x1726011873c885b055473143ef95aa25520f2c57b1e4102662f086e70b920fbc0f280511e660264755856887df1724216851b0c4614dc7af405180a20fba2e5c5cb04da189256ac9570de625621d6c54108810b0e2e882c307592a96736815e94f714cc736480b90161ed24d6c9ad14b9297e0aa814f1195292e0038dfe8fe70f8404986ef0fe522f61ba88bc946f054c47345c78b92171c27644ab8a4e12ac6f84a2b879e15ba3dac5710f69285e1868002942717444fc47a38092177416a87a2840308042e386d8935b26b461b406d80da066a1c9c14f16e60e4c5b24a119b4a07e2500c2df05ce30e24fcc2c913db2ad400141798ba205e24ebca6d049231ea4d6c25517b124fe26d8a5e927b15146ca48bd863a322215ac2b500051e2610684d909ae1e22451c20d09b2135c31b85d10b711e2631b8788906b090c41a42b18562000a019c4d50a1e141c6b68f5f0066111a431c3670895217626a8d228ea7136426b875290b707840fd48378586000a2c5c5d50db21a9a23aca110b16280441b884313da0d2c23a48598aba1b9241bc58b1402135426d8fb7142620dc508484389aa136c7db4837868627b241ac5dd200520ce16b8fac90631574283858e8d1f178434748298aba141c7154827824a07fa2c5c58b14211a3e26c84d70b8a1a3a410c0331ad91c1e33e90ac8b170d041a48a1308eb1b7c50b4035806a4052233c5070ad1034e2338ecd0e821c1c069435f883a116443f861f114507666938fa909d9027600a801b01c101ce410835f03c23b9c08c81fd0b1614440fc853f09720c5c18a809d08ea07640298073057a09e2410c1e102320d7c3b386e8903b06841ce833a901f147c800480d8a4236c2405cd63103520262a180811aa91a2634484a9094a229a344c8a3096226b22b7c4a9213d0d7e0f081191005027608c81e1013a1a2440141a1834215bc1af8b5106922e222f2c5e5208a3242401c59703f917968238a4a8adf06841af8341068a2d5223ac56908ea163a04ec119062e09c40f081f903fa14fc2f2819f0a2601440ec80e1013a15ba2f2c11903c23ccc2f28099013a40542b745e5823207840fc819303fa14fc77380e100aa00447998163202a29642bc85e50d62163c2598d088adf15bc0fe47ff9ef60f6a268c26509a11dce3b987ff17de0a745f047ff854e0a8461f47fb87f204ec83347f99c62185a3f9c01b002a038432e84868d031a0472d47f18aea3da23f4c5312061108e2b984228fcf1af482647b380ba28da3cdc10b1ec9139629284e48acf158c2b34747856a335a10cc2c5043102860508f8c8c7b028431e470f9b02024a377ceff01250bce17980028d8b124479744178a42105a21ac5391c5d0fee21a83fa8c5315cc71b461b8d66179c281460f8ae220322a6c16d1fe913460278ed086530ca467b425998161b1c606424b84961344688823f048e2fda125c2591846092c1298c2684b32f5c5ea825917b5134611b823d18e5124e54f8aa506662a721cdcccf0a3235ea0c7c1f70925040e1de831d079a06bc0b683750f9a3bec2a6839a8193148c2688581080a3e52049c7f70206024c0648843109e20fc294844d091a3a543d48d2b031e0344412418f9aa63a42081c1031086064432380031d3e183c26287f7107e20ec059848b031d183e049810310861fdc32380030322186c3f2883f089a15dc3078427833a109a30dc0ab0fd1165e2bd8595209e14fc0fc438586fa36d2081c1030b2e024c0648843109e1fdc36085811aae20b4355816d070a1f948358f0321821fbc41d884711a610142688d8319b50e16714883e8207214c37980c88127024c4188103109e0e1440345ff86fa086a2ebc5191c19040e081880689df1aac0b5879a83df15f449f41038126210c1ef83e10036005441881b5127e0f5c70686ed107e15f428585190c9a123466781ef01ca044c081811b088103262ff880710ae032429e88430bae1ac46b586e909de42fc0bf83c90c9a432c0b38de10fee20ec6d387e48c1f124424587e68baf03242ff90c88adf15ec2b444ef9d8a215a1cac1a703a50326064884e870b15ec49f40c990ae03241c283951bb6024c42185850b5e16cc2db85ab0b4615bc41990c709dd15be24690d320950e560498ddb10690e1642b8ec510ae032430b90c710b6210c32683851016412c4044385a18e0e1442c852710b6210c3588828870b431c42d884307be3adc33283851a561ea474a893b0a4e21721c2c64d218e384c7d38826820720ec4238e131b6624ea071c5271c2634ac6e740c990ae17fc1ca80150036038c3f2858510860f7c1f085d70992150430d844500ba0e1424d80c910161ffc2b7851f0fe2162405687b30e1e040a064c3df1d6e126c307893b01921ecc3fc870f020602ac32388208c1f1fec8388862819341c424d893b0f661c3c06480af0c8e1fca2ebc49b1c6a175c0668b1d0b0a07f22ebc3df001a006c40587ff10120f9c05d85d70fe10e562c284cd002a006c07188430fca16bc2d985b70b56168c0458585101e219c0fe83948bff215c6ed8597812620c22adc54108890e16066838489df022c41b4493898a165a235c169034e24f2214c571034e126c066846f0dde426a1cac4911c410e2e62d8c45054a2f921c2c0cf10050cae0f881710eb90a0e2a18efc85030f7c006801f0afa))) (q (q (ReplayFast.packedGroup 6 0x3a47a54401815a1002212c52109161092710cf33050915862b086e49bff069c0d588fe896b150c25a4ad5815a2b540e047d38d2e1f4a6fdc00f0465154637583c90aa1370e5d082df174d36f62908f9e9a6f07cc69b49e593ca1bb26d3c4951b4d35f67068d7d16ad36c63d58e949afb1aec67e4d3980960392671c1191429331e0ff85d698431ba43208daa96bf2cac6be8c4096af0f5c3764b13936609ca50ace0d07ae14646de4a1196262d7c16f8b56876f0f5c0da83b6884f124421347f387c61fca4f2c65d0125219643388651c6116b62d485ac857f0afc0014943844630845ab46cb9df21a8466c85450d621b6419586ca915f053469c47d58a821b422d6c5ad0cc51c6622680d11286140470547138e321a5c3e38ce28aa3034485044f586c6268c4a98551120e1c4c46581a70a62355c4b583d106fa28dc27a47139196241c0d3853112a625e47a088ab0f521c4c4cf898f204e3a5444d87d5132d1c4e4838f7d032222bc4cb89850d7a034420289430916263a2a8c3630aa2267c4c7871307ae355c37685d70dd619740ff8519132e36f4246811b1c451c4e4bc8dc51b6225aa2a8c9531346232c1b18f7d132e37140c8845712d6261444d80cf09df16042988e51092e10143898d2b0aa213ba457c57b115d0d8e4d083631bfe3bdc0f981f7120e226c4a9898f145637844bc8d5712d51e1e50880c68e2b372c4c747118af640ca1b1c8cb134637ec4b58dff0af60d8c81989070e221cb47e689528e2314c46774363931e268c4d08dff1bf625ac465897903560d8c44d87111c422612388c5f91ca21c541c387210fae372c75c83b921250d8e4bc898f0af6268c1be86ab02d614c44d08da5130a3ed42fc8dc303ea1b0c6998cc7181a265c283850d0792254c3268581080a357c7098cdf08aa1e1c2b48d890e22078c1b189e505be2852711c9a3119625ac1be815f146e2dfa710c89b0af63de44cb895317ef0bec5fb4dff93462684379899e9bf7232c2d88d571b8a0f244bc89071dc61cac390903d131d11ae7b98e0908d537b679f80cb0e1137ae68d81c680fb150c03e8f90936b129424f89b4884f02b42bb844d084d0db6065836d1ea137861e8856e9bab3cdc2664dd38abe1b926e7c0cd080a125c4a146f986f61be26e1c9070e62268a6dac6b11f2536ce03e8f0c9b633a0c4654da781a237b26cad09d1c19364624380929aef1c0c8314d5b9b0a356a667c0ab0381175e2eb8cce8213125c0844bd780fa2f5a457ce5d1f250db64578d0c86d7028478442cd86d60db4166490f874e02842b441d99cea07647a38d768027002c00985450a820212193c323064e4202164cab50592243a6bdc6471af5297e0a88c26946f297c51b88b69b17313c16f8b2c9a8f246c1ba88ba98ff307411b823b0f452ba66a38ae9054a0a9c5844ae995d231fa6a3cc1717f20aa45634b4b96960d445fc4bf59ace37ba5a4c4d508921e2a1c5c38b16920a7c6a34b4997ea304256eca9b16922d2a2d0c5a121212b3656e8acc9b031dcc6c08af49b07190c75b8d85007a37246e04d81865e0ccc6394d7b800a003c06047a394da0a7c53145bd8b7a1b1c3d147b996422fc41678be285b7317c16d8b28804f009c3dc4d63846617bc3744cdd8b5608ca621c3e319b92b8e6238ae5054631ea48bcc7715c60a8c62146f78dee0c1a489c9171ce2244a6aac29d05523172419ca6518be20cc60f4d53946a2c1c4198ac897eb0e2c14d8bf49a8f316c14c8c789a332e5c5d382991759321e1f083e308fe024a04ac095190d34466c286d88f2f1e5c10e4cef9b0e2512676c3d1214d20362b9880c97df2fbc6028c4f053231c25f7cbef187e0a945f04bef853e0a6c5f74bd58afa1a7c3724bd397a62f5414d8bd8983b307460f829918493076152829f183933761f08d19012531b60af81a08f3f16043cf4b6d893e183a5b4cb6d16d22daa5b6cf5716d32da41a18c6c96d32db41968b6898db0cc46364cdb85aa307a66bc34b17391ae626a9072863f16d435c8021063e1a52661c6df1985040e0a781029997002c00e816299871a543934011802200140b141c982aa15d40e48dd69923361436a4c8989420f9c22f4c87805a03025b7c57d082b340420a44f38afa13ca5b3c29d16d22dbc1998b6a89db13b45b18c55067e312a276c4ed16ce0cc462644ed86960ccc5b04415882a13b2639cac7053a2faa634c0071cfd28161998a04805f065c017815a98a7005c00480c096930a745a44c4586a62dac14c8b62984f0f9c24f8d908287292c0a18e4c98471ac48344c0d951234ca605c1690a56183a1fbc3f708852fde3298dd49687033c75a434d869a2edc5cb834716850d365fb8b95069a2d025fbc34106862cf25f6cd8b17da0d3c1a28b9497db2ef41a08b9c97cb2f9444284a510fd2f9625884a7125d2f6e5d181fa97af150c6e94bcf896e198a5c4c15119da367a5aac1551cc11ebe81381691a8d1c26384870d11561ebc84c81ce851f0a4431e828f037215a25a7c1a71b6d2cee30c8cca9647415459183cb07a223f2591cfe711f5295e04b8a56963b31543638c5291ef144447b4af595ea2c74637832f17f12c761a4833317d92bd663a8bef067a31aa1adcf0b06b622a256accef0edd0ec61eb83b081cb026c0724a558b82095452a473d8b3a3b7a312c69d0d29) (ReplayFast.packedGroup 6 0x275e0138b3480b3275c51f40578bce3b5c02c8056a00b17b48028e2c9c8f391c36c4f098dd21af4116461b8ef2186c11942259ef6358a07ac0f504492db62938b6c99bf15a4784809f19bd400e0aa8362a0031d344ab4ff78e9a0fba58dc0f116353f5e2a181fe9f873f0c63c42db85b62eb239dc73b0d9a2eda57fcaff05ba2b4407e8c5a95ff32ac07e8afe8cab19540398bc297770bb45dd4cdb8c2e0fba541caaf01de2c6a4ebc9d7160603bc59a49d781fa03dc54c49cb966a0b7c62d4835852e0c5216ac2d5139620d23a6ccdb212d05f60be8c10846f08dc5f8424393ae090c1208a82848b30943a68a5c847f0914120823e848b29b41228c70846f08e411b8c70808f3e4c7eb8bf08047011c01148178116205a7f8ca47155e03f45e04eeb972e2e8411c8bb69c1f077c0fd4dc38e6a315c6c5c23b025608f267ccac914ba03f461a4c579252249c379892a80af015c67c488f8bda3b74447822e9863186c36c85410111223e0078d5719bd1bf680f86fd0305222e44786f3111530ae2818e0f04f130162fb907894fb299416e8a7c94ef301453b42eb97063322123c2eb048e327411c8c12947f2a0451a80f3147d29fe6028cb314ef108453f42e385c629da602c41b083a2a0a5fecd8b18552f8e54c8b25166e17045904b738e762e822eecdc3163508f65cb8ba1047a2f0a174c47513c60b7c50740259786291c5d085dd00490b8e1718b2505ba2ca2171c2e905c6307a5a8cb3117fa0cc45a84b31865e0d1c5b94a77966230c416f8c5684bb2f8c5ec82df1641091e12382ea84a7094c6098a5304ba3012129ca7704a2094c5414a77993a095453b4ebf997631741738b36848f091c11e8c04995f2c1c56882e7153126b65838ac905c22b422adca0105cb0b94039855a8e772abc5cb85c18bba1704300873b1d7d08ee4d6823b047a092452940258b8209547758024978b299454282e7147d08ee6098a83047630da2adcbc517410b962ad82e518720b7462f455b98ae32bc1708c3085d730dc5ec825318550b9617582e5183d1326243855b09913f9e56480f3164928065008c39183e0b9c5924a019fce28041708b389fcf317c1768b2883b314cc0ec4fdd83f62eb214acd5705293f5e11d8a6c844b08945704fc381ee2caa687c8eb11d21bcc476402d805a02ea4dcc9b911d5021e0078007010d0286050836b1a1d02a67cc80a8805b00b4139424f849e08dc1218c12849f2f641278c369f7b17842f486d89f6f24a417f82f7113d3eb6018901721693e9e62d82cb18691f9e24f8cb0886f1f9c21b4fa181ce38347644f9f9786090c5d04cdb99b62ca41658b2499b70b3c66d4f9d947e0b3c5324f99820203ec5814f8d9f1a2a0407c8a3e9f2b09d42f6901885b70b6c58d4c1797b22c8460985bd182d008e011806a8dfb1bf43684d1f81363e7261dc9931342262461389a496bb238c47088e50846239a513c09b00a1288e61d8c3309be2d72054ca3501fe02a207ac0f5146a03c451f40f581ea03ec54c49f381f62a1212dc25b048230da11fc23f14ed1d3612b8c2a8607289c51184df13e500065328a8514ba0b2c18187510e9a0dc468f800085b703d452342d185b60b441678b38849b0934529825b18250936127824d15053e4e859824d046e29727c6c10101ea2cd24a0c633055e0a3a156c63b055a25027b9c0f10ee13da67648d5703953d9e0948f65858202fa7abc6831f853d2e33d84ea94c3174415e8a609e8f173c3854f3792da255411189269e6726444cf83e7130d385e46f88db079623724dcc8db05f621c24d8ce17136212844dc48ad894222b2033c86f118a019c45d4edb9e663b6c06580d111313cce43b8905019e23e23a2c6370e8a343e68782949e5f21c406688e49e5b262c4ca83e713453c8643b80ad12053c365798c050542313a68ec2971cfe14cc2bc8d65149213140938131052e3472781c5d3132d3bfe4c483e713253be605580b3112d305660a8b070542317a68ecab51d163472662c4d519893b9e2e9899c9dc7403455740699dc621ec03488949dc70194031891e95ab054456a4edf819e38d2768c0ad12412f165e282e1174d32b676c81368cab317465682dd186d089653680ef1655056631880470bbe0b8411281590ca91dde74d8b0483db0f841f180931e5a037424386e703d9103e20787771c250ec61e283b099c7338c2eb4ecd885e188a304c5750c1106a639581bf03510fde03c83f69d8f1a5c6d44ec59a563ad240cc81907313ab67cc8e1294ab124483646c5834e1b12522c56314891a0608e8680833b12440ce4025804a2952312c6af0c4935e601c8d788cb3196c32c865d012616e274fc6170cb2196c80380931a692f2626e8bc89d23406c7f842038492080a522c55f20a128f62578fdc858f00d41634a2d947a291407a8a2c998b025c6624e7f9a0215222e3c5c70c4536e66dc90869cef06d41eb905903de3f0271ac44d1c6901b60b881f11abe01b273ad03b0d0e1c3a736c3c50005398618580029b230f841f18d909cbb1a7c21a4e4d8afa42c271bce8312dd2cb664f8c4f05ce2cb2459c1f711652a1e1ce8a86897b024c25e8c869c6b122c3274e2fa03a3352304c577131d039675b83df0c11015602a847d01c938ae01f84429c5312040494e23836a07d42bd8d330b2a141c28684671abe)) (q (ReplayFast.packedGroup 6 0x35ac13d806f1ad21b4c28386dd1e3234140f180ea81c704dc03b807f1ff21d344ae895f12c2038c4ad43218ec60004319866114ba0c7e06b80dd01b62ecc33085d1041235ac358863309d6349c10a87e71a6a1fe42f18dfd063e0c841ed47e78b66022c43390cd10be21b41f387e690b734d45d1885a94bb082407c81371a6a09bc3694763800218cc3b18a5d0cc6178452fcf1304ed29763b180010cc22ecc239827300f627e4000827517223adc6b5878919be1b746364a239c1e146a3b1c0010c661d8c4f9c6630bc21f523b1c5d104121ac400086330cc22ecc23c8eaf09d6349c3a682151d6e209469a85e3129a253c4a988db07ce05543b18b849397227c44e86f311412716466837d12d926b64d680009363272c61a49ad9b5e13aa4d5c5d109d524c631985e10e7e198c23e83ac925f09d413985e11ee900ae0158ae0925b1d343ab81389067120436e88178a121d7a408cd5114460b2c62c8b6509be31823eacc23098d1dae106874d10211d4635887d48e873f743398bc2828f051c1914741946e30ea382cd3519211b460398ff08d5f3abc3a6466d95fe29f216ecc3518b60b74655466b925e24c44968f5f07ce0a9a32bccb71502107c65846318c6615045cf90650bd60912317cbc30ce62eb22dec5bd0cea19c463d45e38d2a33422efc093098e36143ea45bd98f219cc65b45bb935626c2122c2450da21a7440b8d348ab7091c00140f394ca0a8452940f1849e174410f4095812a03c407942e585ca2b82271c0ad09c5087e12780230062087a220c1131f3e2eb21f4c67d0cf209d21b8c29d16050c1e62e829d16090a9e5808c33181e170465941799176248448f892714be24920bbc177204503e61f083e31c51025607c8a98811f364461040018002023c1838eae811f000431b820d060e023c04d871d0dd21adc35d8c210c92433a047c2a700020dc411a8d910c6e08343748c211b56000c0bc85c50b9a02540478ea886e30c1c15386170e6a093c62b408f811e1b1c5744307860e0002079cb2b01e631e2183c20d1c4a191c00d871c854f000418385d1054d0c1e7608d9105d718dc1068dee854f00041068637055e3b046c882a71f160dc41838f1f1aae0c4c30b828f0dba09e4095807b05d62eda1b8c001055e0c54183c001041a39d2153c5c51bdd02d631b828e811f3aa404785bb0b9a2ba405a82a7184a31f4595804917750a9e1538c1681f32b8407c8b028603003c71c42e5849e30945f885c118f50b5e58d8bac816b2b8456485bd153100b65b98bc280572fc40168b2b18ee00a40158705016903c607f80f116690b2625389a484b7282450c82a713b502e605c825b18f23e64540425b81fa03fc53640b995c23e6451a408f811e02e2122c6af102e3612121c2bd1a4108fe0188e468003185c00040238486008c612402d98ee116463c4001805a000401882d71a521ba435d86b70ba2082432090cf184105665828b031d36129c4e240b998fa199c63d400180020b9405c802305ae09ec62b40b9984a310463e8a6d18f6090c3338158811f19b43398cba8047090c1224001805a0b9416b8001047e008c07682090592315c69f8d0b07d2044425b80931842000c05c866d18be0a745834023800203b416b82e5184a31f47728a6d011e2b8439a82351d961d043808023082634242f186e8811f000416b82e5005a086411a866b0ab631e408882c88003364c016825b046a0b5c17285d104121ba469f86b706e20004336808b1872317c58383070c5e0b2c047829d0601000644f89ad01f6299414e800087d31ba428a850b0412321c2208c211a010dc66128c4118fa3b94536866b0bbe3b2c318855b0e8631e43b584cd08ca195a183c9f3160d0b1616283e884b70b5c39a424584b6297205cc0b9060e1d441b88d53053a20ca11fc23f04893a8e3238d28815302a45368ae101fa31e26c9c02d183f0b1405f42d7805a082416b84bd897a38924d6cb0715922b440ac8a348cd719ac61242d7805a0b944d682d70412191c37480031b2602e441249ad85ca36447c940b99dca26b414e80b885af00dc84240b9983e0b5c62f402d805a0b944fc80b91d460b24806c10b04e53a8e01682e513f212f47c98dd5821a3466323888d9a32000a445c88b111919ae6208c7d02b229b22adc66b0cea31f2016c55b01720b944fc82c9012200b22adcc1305cb0b942ad8cda940319c43358cba81873754500855f0185280632586351ba90b9650082e51d4528065008ea3904639d26d7c5cd2059304e75189f8943f304c58282a118b9091e4798aae8473283c5048239143d02e605c82470c2e315a123c2470172093c30b873485931d3466d4237846e309205cc2471b5e0b2405c84bd0c7e190c7e1c8131bdd02e631f86470c8602f405c8dee9f3b0bcc43d4daf848e093c3418c871b5e3e4e3a686e91046364a772cc2518820b8463e4ea38c8e02fa127c24f184a3a8c63d4047808e3e4c6124daf8c8e000c55a80911dca042c6d74ee5808e31fc5ec4247848e3b941728cda984319246104ee5848e1a143238311022a08ec17289109dc734d437242479402336c12388111ce9091e342824696bf015c77242d19dc62eb212ac2d116bd09361268bf114da095463d402794da2cac6388c7718f61b340134f8d9f3a29b2541cf8d1f8629b251fca83148d) (ReplayFast.packedGroup 6 0x3ff40bf81e282b318cc2f08931027a0f7c42d41399b5e00ac00080130d6235ac09b813902b216f427590010566093c49441598b8a178439f8d751b6610f421884630d1e288a015c01300561cd462b824f004617440188117010f08741598ff680570004319802b08f227ca015c001002600ac358808709d6174422989f9049e15147428d77125207ec3a140878002004c01587d50002004c015829702de198423984b702b208545c88eb708c6192414b8d6b0d82004c00086330566337c127866b0dba09140458de30a8a021c7fe4215802605e67d689f882b319240008013005618cc011815882df283c4f18a1913b628943398f7282b3118c3308055896e00b612285450a6e05e446b402b8c6617142f0873f096e10e404984eb08c618e2012c62f0059004e0158013058200940878314804b00ac00982c1004a048418a40258056004c16083150056004c000802505820ab41038c2f1aea173c2e68dd31d4a142428a845307de318c16489b0804b0b040948314802700ac11a800100aa0564760816f062a0a5c15e86490d020094009821517822f0c5d086710e7508561f78001062a1a04760863300e6195416e86eb0ce217a435b8851050d004e3588d690da6308c28180130d3a30ac804800d0ff1009618a8297042a35ac03986c117822f0c5cb8671004905be0b7802b02b2047408c805504bb2f045e18bb70ce21b344d4416f80560c2c4d6415980aa00ac11a800102de0c5414b82af057a192416582a705c60fbc4e58bfd18c626c412e86cd1fce19c42e08159137d0b8e07c86b11ad21b4c6118503002614dc34e8e311c0222945c38c11068e326a165c02b02de0c541578055099e0a9c0408c2307de07fc2ee42a7805605bc18a82bd00aa09e2142c4cf0c921ac437e81830ea2345c1ef82850d3a002c668416f80aa00ac000830b000605bc1538a610256091c5e08bc313fa2edc33886cd128226a436e86d2854f0a9c02a8eaf04f10a9e15383ef02de015463189b10ce226a43668bfc859319c42218a7713110a9e0b7802b061600043588207185e1734229826f9ba63eca0b7c02b025e0c2c02a8001040e174413c40a98de623b44868df112e10156015800104e2178438380551d8211e4054816f042b0fbc4e58cf90da219b20b7c02b015200042f0870700aa11e41388d6b0c4201cc7f8889f17823f8c4568688815300ac02a8ec104da0c2c08c855a80ab00ac00085e10e0e09c42e28055062a05bc15780a882df0004319805901f2272c0b787e31dc505be2af883281531784267862107de272c17482e3147e1b9c68a8ecc80ab0c2c6ba402b800200ac02a80a90bc219842de875712ae1d3413d810b204902a60158b1900aa1d5c05485bd04ee26cc80040a980562c6458980a881b72e845d682cb174d02a60158757015200043198b1900aa03e43a683ef0d621884139907d1746208c69a40a980562c6402a80a90b7a09dc08f810b125a255a054c0010c66198c0158757163201546ba80b7015240343a640a987de255c5d98e111d6e25544a7894d12a63efc49b40558056000458c80550bc21984767827680ab00ac000863300aa396c26787570e9a0fbc41286b1203e188422988230f0501560158b19024609ca015c0010056036c05489f900aa178433085e90b7a3e8410a4055815227e4106800101b600ac0b78ec91dea026c1378ddb00aa3d8c13b426f800218cc4e5828701721adc7068f6280ab1e240008ef50c923b24319866308f6015410686b11ad60a9c1d4809919be1f9c0f1c6dd0bc505be00086330cc602a44fc820d01b600ac07c809503c6272a054c0db0056000431980a90cc617842de816e842b025444f416f9d5e255c4c9889f134a129c0b740a981b600ac75780a907de272c0b780b904de16f4164899281533abc000866101b600ac2ec847d08f602a461180db0b7a000431982090ba23abc27582151b821f9c75b8d350f0615144ab815f132626940b78811136902a600086330056036c10485d11d5e17646b586b10c4209bc34780990fce02a465e8d3511362e8c444815f1021176604a874d1111036e015800101b627e42668e5b099e198423982a7139603d47ab8274854f08346b586210ea21b743a98cde81b700042e884eb041200ac00086330566133472d84cf0cc21d341f788250c4234d43a8402b8002036c015892e81b70a9c01583ef000218cc06d86630bc217ac2de86af0bb23bd40b7827b00fe0eaa2ecc2b302de0eac03f8443088e14d469143ab935e26dc4de848b138505be7d38c7881b7000401583ef054e1984357847d01ae037406d85d1041218cc2758215050e13642d986b717aa00840b7826f00f601fc2de874082df04f40fd816f0a36150c68542a7800218cc15386630bc2297c0008633054e198c2f0802b07de3abc3a6811704f50a9e01583ef0002198423c84b70e9a34247578274850f19248678cd081c716cc867402b81da08d400086330d8235ac3b180e313f20eac33185e104ee16f4037807f00563b2404d83d701d500ae2ec873d17220a5c01582a717c60a1c61b8ac90c0630d21d5c0e313f208343b18d6b000218cc3308bb30642035c23d8ec91dea3ff41d586490c4a1ae43fc8f5f0fcd0c8607c81e39a6a374c40b848081c71d8c00086330c9a0c8433185e10b7a038c31986630bc2))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc1198255001e1c72021c633000217b4331820b00a2011c0218757086e192415982871b56136437580990dba337c3a284731aae04dc027844a808f168c07140438c66000410580470c92010c72b404780a2000c4d589f917de13ac6ba85cd04fa2e0c09185bd1351010e373805107de18cc00085ed0cc60654076820b052e0a1c5ea806f1632363c05b886101321a440218dc5008e01f403d8df31ea501f60af8bb0808f047c0fd807d1ea5010e3dc85ed046a112c7ca8043009e34242098046813318cc2f686631ba6378c79283671a123e52037c4d913f209846918133026e218424484b708ee146c28e854703e202440378f331aae0d9c3798695134623b46ff87d281233bfc4d0406f81523cca028c0010bda18cc1058d6b1b5e014421b87690056005400d8295046501466d78633000217b43318bb3041601442d983df104a022c4308865219a0f9c42f40519b5e18cc00085ed0cc635ac358820b002634d47188cbd04c6378c5d188630fa20682023c2051f1900ae6c28d350bc5009655185f71e21008e284851508a5004e69a86d280030004009865d004600940158e670122001472040258002004c33c867d004a093c01187570056197433d86650e9a011c43c8919122a126c63c8b35196e0e2c16a8c34808f009400083e900250096011802b183d008e01580010026197433e8023008e27e469c8001002619f402389f90cf2093c33d809504ea0092023c013004600c475140238056004c000867b0e1e197433c867d0c6602e4011804704ee27e43f080251f423bd43228daa804b0004009802b10f2197444088830cf619e433e80251d0a35dc7ce8e4910e9009633282971d860092023c001002619f433d80b900561c3c32e8633041217446d58f1b008e3e8420880db1111011e2e88001002619f433c80230cf602e4015863300a221e43a682b30f2d00ae00080130cfa00ac037804704321d5c08f8d18808f004c000867d008e27e404c80030e3a18f412d809f0ad2083433d870f0c861b7478d828d1acd011e037802b00261744018804680df00ac00080130cfa01bc10c87571baa0004009806f0eae029433e8679004600ac33d870f0cba1dac3a68919122a389c489406f8002004c33e802b0cf61c3c32e8137027a01bc4fc86471de901be10485d11e36078477780478c8e0872015c001002619ec33c867d00561d5c023810b00fe047c06b888d0eae1d340768665052e021c012402b8002004c32e86790cfa00ac06b827713f201bc0898ec90136175c07540d780a201dc69480998c8e004a043c94f1f762552028c0130002011e33c867d04f500ae00980010cf219f413a8001002619f433d813700ee3a8a012cc79166a32dc3b88c348027004c012821900561cd462b824f04760b0409083188057004c01282190002012c0158051049e011c72d85bd1f6e24cc5f28c7880a300ac0098025009635ac3588219000218cc2f0873f0a82198c043809100a21b6c34782391025021e3ab8219008e1d3417f82368057004c012804b043200ac1278047022216f449440478eae1d34488402b8026009402580010b8a00ac023810b1262363c01c808680970b041894047800235d40008013004a00ac07c873f0bc218cc15b874d0cc63c94411802d8abe3b8a015c73f043202940918d79096e011c75b8921124e248c7388924804b004c012831700260094016802b1b8500b615e831280570094009800106260af40158119023a0454025823b102618c401689290b762f02016c0131026192400086330cc200b2025c115023a004c1898649000218cc2f0873f1262198c2a0804b00163e44043ceab20fd012e1ef800100261cfc2a085e10c6618e2015c02500260c4c15e804b0056362c409402b809600ac00980250626192415e82af000218cc02a85eb0cc2026409580d7047a021a06bc5410ea210fc351882081330004319802500260c4c32480550cc20af4157823b0c62021e49485bb1362244202ac0f90cc61e0c69a826e809700ac07c8013004a0c4c15e80010c66178439f86630a823c94205855f1ba63b8c351800b0ffa04ac7758812805700940098313057a0004097802b0476204c012801306260af40978001005608ec24486490c66012c33084c70bbe150481086970d460f9446b8609124a2484493892309c2113409a404b804a004c18982bd025e0004015823b0c9218cc02a8662805718cc2f08bcf0e7d009600980250e6a03c462b4025804a004c0008d6b010e159c72d802b0d621b0414b8463013216f47db82e501ae012c11f40d78172008c44240998d6218cc2f0873f0d1e198c2a0847d0db602641d68a2702f1021e00086b1004a021c2ce85d10b9a114c4fc8dd30a12407c7194087800200942758463010e035c04a81398b7a227a06bc013000218cc266901f0cc2087c12240878002004c27584630c66178439f808701f234d46e986510cc5021e000801309d600947ab80f511121d34159804710f5009600980250e6a315c01184410026009439a8c57049e17440118031010d00960008139004a00ae77a8a1309d500960158001002604e406b86b10d820a5c0ac804b022608fc127802482b300ac00080130272035c2de80231251035e2b38d6b0d6218cc2e285e10e7e35d4331854108c6035c34781591b6601e47f98ec919be) (q (ReplayFast.packedGroup 6 0x179c2e286231ef61af43ae86330cc61bac7a18ffb00f900a67b48b56804f001401289f91a0600043e580530c92355c7b48cdd05d500960128001000a014c1058027005238947bd8cdc8053072c32e8dc501cd009e0008025041612f40128647000a00040e5865d1b8a3bbc69440258002001402982250002098c2e88005041618cc2f68e9d008e16e42de8bd51a46110c0488cb3059232c2011ca7f0cad004e00981870002082c74f40138002004c0118001002636bc13486d304c208d4002820b01da003c08b810b00fe01dc08986370f9616f414b8853131236145e186d90a6e0ffc4d0802907da0fac20d817d18f1004e6b58005004a1bd4009800106ce185c1ec86330c4a027474840258002001402982630c36004c58c81ff000a0004168889f0c2e3a742de40139b5e0014000820b00261bd413e822701be355c68189f902223d1c6b5861706ce18cc6ba87e70055004e00080050c2e18cc2f68e9d063e198a007c10b04c227e2002c001000a003c13284d11e11003e0008005001e3b642f68f08801f0004105800f0186003c32380050002098401284371825003e00980010416003c6c88050801f0014000826104d2004c0278025041617b47ca86bd032a1bac6ab8dc513960fbc43180270eae003c016800305e62fbc5958c410d9a032c13f88fe805b18cc02382870bc6136436e80971cb1009e13089cb13f202543b6802d0149004e0008005009e00940138ed914f23b5c2d58012804f001400080250047185c02782690c361b4c130820b0c6617b47ca8d3501be00340424005800a00041058e750046001431f86470c8600940008027043202f47798ed7045e09342f68fc2804f008c00286470006000478490051a5a2ad2011c0050c8e009405f80050002082c73a80050002082c06180f5004a00143238003000219e433d8437156a2224680800f088621842cd8894800b00940118f650046001401280010416010c31985ed0cc6272c0ca82db1506133c23b80271755010e3ab8005004a00041058d9104aa010c4454023800a0094000820b00460c544e5819500b228fc047802d899a133c2058641041617b4013c28709b21adc7eb851a8047001401280f51395003e04c8c7a800b00940118647017e009c01186470002082c65e863f004a0014342867d0d0e34b402c889b1b22094c2fb80a910fe21f42428a5b1101001601380230002001411785ed00ad00163238005001e3a8c38e89f8804f008c3238025017e0004011820b1cea008c30e80010416009c07c868b0bda01ba013c0230c3a191c000820b197a1994012867b009617c407a823500060fec264863d004d008e0008023041635ac784822d0c6617b43318367045e36bc31280150ff1008e0128023005a0b0418a402d805a03ac0128a83027100b601180eb004a035c0c140238002082c07580e301f2185c31985ed0cc60154016802281c703ac0128001041603c4071831481e30094000820b01ea185c31985ed0cc60a142a5843713f217443f587f881d70094000820b0bce188430b86330cc6133c19040e5841617b4718870681c719243208183203e0f7c68840c39b223892054cdaf1ab5029616b8aae8027082c6d780131b0a30c202bcd910151012e3458d910c8618fc072802d0f0614242a08f5f0991010e5418c210185009602180250cfa000402b812901f20292012c02500ae012c02140d7997a363a021c0010416010c6218e250086009402b80010bda35ec1174043804a0004784802500ae086400086330bda198c76c822f002a010c1268c570c6617b41058012808718cc021402380461202021c5ed04163234021873e80df18fc009405780ae0094784800080af009400085ed00ae19f433d8cac80af0094037800106260af42f6822f002a18cc76e86bd09a2082c3248cd10dd6136453a80570056094c62b406f8002009444789f90ba213ac2f6822f000a3fca021c4b71e4a03e401640258002010c13380250252035c3ab830f19b63afc0718b2d0d9a0c2c13280ed04161cf44d48ebf178a03e411a8daf0bee3014009870b08a201bc1d589d681c728043338cb880df01bc65a40d78086009409480f9061e000413380010bda18cc09281290416004c12e406f96660b9c62c402580860c3c0378cdb0616000c000826504ce097c11a80d7178a3c3460a8a1f195e1b343338025082616643de8701201e036e59482a1164100960008043061e0c2c03780d70e7a00942e783fd000a3dec11940d78e7a18dc3d382911aae37ea012c04306160c3c39e806f00060004132826704be082c7868c15143e1b3433389a91b22004c2fb863508a200941d58ac0817303cc51a406f8002010c12f830b0006099c18785ed0c6610dc50f8f0d0d9a198c10385cf0b9a36bc3728dd30afa3c944ca89a3131623b41f380b31601010e0378043188602a600080a584163892013c02704aa0c1c05280a90d9a1bdc2df85990c02107c2ed8a84814b029458040299602303c659802918ed02a664f8af3060a313a052ccb5060a316204dccd503f501be021806f0001026659b82cf18b901be32e867b0cf217b43198c430416190c3238e270e4e004c78d8003086e13640378b191b1e3e5413e8ab7059a01ec2a340298052397a037cab504c204da021c0431b220004105861700a31ba46108f7b0bde) (ReplayFast.packedGroup 6 0x7d47118dc50d8634cc60680510a0e14345c08d5f018e11542b481b1064e2dc418e8f7712fd015e03b80270772015c0fc8a4906c6050c5a7813480af009c05f83c700ee0ee402b85331d1a023c36f835a811f14cc2bd8cc51b8a01447bc808f0d2e404402c809701ae2284749897e81af15dc06b8183015a224c4378dbb1a621fa20c1c1c115d61c8c18e8d870fd2230a06bcd65029a053c1cc88c310de10cc18e8aee812f25bc4488969012e25240c58ec480b3231c4ca896712ea14c40a78945063a016202bc0271b8a014405f807707720d8c0af80c30306015c7da8b81018e063406b88a0818f25bc4b285f912e1015e013807706c6030c0af86091b8a014405f857b07723de4063818714862c5c0c5818d1142015c4ce418d8d361d3c6e688c2831725a444880cf1291061e0618dc500a215ec37586ed0d2623dc5b881a5038a1c8c3c98dd712e20c744bf418380a2231c4ca896702ff1a6c6e640bf8af6009c6ab8e6d078a40cc0288ef9017e07e4556417d834e030c0ac81c51182221c38f4179912e253c4c780cb027905be0d389a9132a228405684a91b961c943868f5112b1056686290a881af234456a898a805b231c0168f6d06fa035a0a1c877120607e445c8ad519fe240209ec1a71a96346c1ca4139834e174c6e5896912a23d1438f4135921a23443f8802d079216c4664407784623d840138297078e355c2bd9033027a02cc2bb8f7d0772050c03b897112b204e41e8818f0f9a234203bc02707720a5c1e38d570af640cc09e80b30286069c0c88f7d00ee072409a818f01e2048e36f843480ef355c0c0812300ee13d20a1cd570af640cc09e81911efa2414486890111f616040a188b9031e3b6c43b8e35012a34ac04b41438d560ddc0c0814f02d6048c0c684f4827b06447be898d12ce253c4c089031ec205b406883d1034e26540eb86ab0a5a1cac7378605112e375c2628d65131d04e677388a0826b232c091c57920660bc208bc69b2171035e6788966814b16746e84027804e15ec8148da5014a185c78e864d0976238c07188e111ca420c82e88e6814b035c013857b1b4a40a47da8117078e238c47688eb116e238446f8383094217e405288dd194e0c7425d8c8f0d262a1c8088b81011e28da052c57b1b4a238481488b71b8a235446d816908da239425d8d650149045e06b80270af636947da90291aae23b47f488eb11c203942fc815f146e2e02072c3c51cda15ec26a8d65149214cc5b78b49097604c4487877281af3ec47be80270af640a439485fd0a161bac374865b0dde0e841ce846708aa00646614027804e035c73680e5022e0d646da88ec822f009c06b8e6d01ca165c244857b0376238c47687f511ba235446f853d0d62350c0d7820103f2236c49e87190d3a1fe447240e590e2377c001864701ca238c47688eb116e14f4358861720ba038c254816b06ea193447389b90ae614947038713031503966e288dc804f21c4072857b078e1b0432388e311d6237c25480270b2e23540d7873111ba1af47bd88db0ece206c06587190e5e23943868f7908ee3ed447085f9147a279c58f88b70b1a3bf2013cddf1b8a3fa46e288dd1bbe22dc0b588df0af6385c46d80270ec21c6c37d8da111c23de45a188e4821f1af46e740e59cda035e4388297078e15ec08780d711c602fc18a88eb11da14f43588d6b07420392087c871052e0f1c6ab80d711c602fc05788eb11ba0bf41bb90aa81af035c7b088ec81af0a5c1e38d571efa238c43888e511ba236c2bd819101ae113435580cf2066238432788d50a5a10140b683d11ffd042e1f38521080a103a054c3e70ae602a207ccd45101903260b586ab0191037e3ca855708b900d635a8779127a05d406f843b085e33d449f80351f5227644ea832f13a103ce292894481e33c0c44d40eb92d6232c44d898506ea019427140e585fa199405789d301d240da012c5210049038e0a68d17146d035e251849111dd030e26e8a36817b23147e289008153101454740a591c6239c46a8fd1116d02762988099829e0e0c77d4097815a1c7c3bd81c11f0641d204ad00b120d023e26a857b14f622a40048641028501f60d788de80bf1014296858302da1aac02f87de80ef15d47f4802d11f61a6c0b58e0680df369c704881e80b31d541aa4057819e256202ac3831329013e027886e80a712a4257898080a33fa4664404f87062282025c1a711f9011e2cf850480873bd4732402d82d2069c2ba81511ae6367a015c16b02a21d646cf40298bf20c7464740278d5605ac66640258ae63502009c4f511cd003e450898b09462652002c5c5040d00060008005001e004c08a82650622191c18b40138026003c000820b1ce9004e000800500260094002800f1d82000401380291ef61af43758e9d00e600ac0018315021e091a015c30b05823fc44e540298002009c113800f000a2a2c3698daf0d3a185c1058633219e0392013c001000a014c01540258002003c12f8d2e801f0004002800f0027085c784400f80020014009826100a6003c01289f9005a1e6a012cd030052347a007c20b001e045c3e58f69190e3082009c005004a004c02180271825010e00280250026009c6ea89f8804f191c3e5401380020014029802700263d64016cdc50057072c6b140138002004c0ca8005004e0434012827d0dea))) (q (q (ReplayFast.packedGroup 6 0x336423e905a80ef161404b864700ed055e049870f1e9e364203bc15701da16140c18dc520ba06ac0bc83bd063a01dc05684a71b961c7c39287210eb61d9438687ab1bd213ec27c852907de415c1e58105072e0b7c1b241578b0a025c32385850306417402b853902e2272c0f88d5f03da055a0c1c1ab00ae060c0d1818d077a06c44d1898f0a5233a46f441b1877a06ac5aa8db71329068e0d18363034b2d5403b41a39b8a06ac02b8d6b0d620f240d2903f077a068c4b5898f12a6249418e8dcb06e6088c1ae871e83470ef40d58b551a961c843d581a3132506960d585710b0a00b47ef85890f561c841de8d4b0e29068e258893a8307060c2c28647012d06362a281879d3e1d7a0c1c58500ae060c0c3832b1395061e6e2818300ae1ac481f822d06560e2444d889f1122222443d831705f2055418e8942830737140c186c106c61d3c0bc41838306371402b88a1113622544488d6b0d620f245d186170c9a05543f286970d421a7472287f90f1e22643b28d2b08d215546cc41839b8a015c2b886cb134626a44c5897112b205547df83cb132a1dbc1f3878f0f2a1d943bf8d990aaa116a04bc389078e3f1c00040599ed63e944c440578b0a01640ff8dc500ae175c0c68183030e12c40d2405780ae161402c81ff012e175c0c5c6470305015e2c2805903fe37140c585d700ad062e358858500b207fc2b8886f0bae230c071905d03161f7446588cf0e4212c47784057830e06342538de500ad06364498e831121062e071857110de230c3ee87230e421e4c3d587b5118a372434b86a31c8a232a0bfc3c1199d01666e2818b00b2376c1eb8a1519c60374759817f1cee0f5c37586bb0a222d5c67e86630afa418c19483b682ff01440a7815f09ea2dac5bd8b5b05a625240bf895880b3062c6e285850306068c82e8647030e06340bc8e8300b1068e2c28183031637140d181a58c8e06320d1cdc50316061c2528056831b38dc4be418b8fda1fbc0c58ddb07ae3f0404b418b9b8a23042b888c3077a0c740d28a371196063428f874f119223446cb8d6b0316233c4638fbf079223143b7878f0eca068c2aa8628834b16140c1905d0c8e025a0c6c8c111860c741de8571146e232c28f874f11a2185c326818b118a420c463418b918241dc34b8acb06e6308c31088ba830f14ac356857f0f5a33bc4b1418380060f1c0bec3c1000105e684a8970812b02544be40438736010c83140bf85f602fa085c48b021505be29084fc8153122c05441598b760eaa0a1c57903b1044608882c4827b0d045984139804e347209ac0271ae1048e6c18d16820703f41af40f386923112078cc1d17a503ae12485c881cb2b6c639406f81a201ba06bc6df0c8618fc5fa40c78a32414c37540bf819e0bba05ec48d11c502de0ba8f0e812f233c37988d0812b1bcc4bf408f90a21bcc42a4077932a1bcc4c94059894a25d201ac30d016e130c85d402d8a3e3b4a015c1a702c900a6107820d076e20ba013c077004e0ee42bd80291e3a00ac86a906f1b4a12ec82e8d6b079218240168059006a1f340be88ca806b00d445c4059805a18246b583c90d62355c04b87cd006b242c483890506122402016c8c7120605644c7402b8052417401383b900ee00a40158ddf006a35ac01683da806b00a429e86b104023c7430b83c51e9500b61dc802700ee00a40158ddf1ad60f2429e86b104023c746ab8f051e0224f434e87f909963b6c01a8f21027a03c40bc402b9a8614f435882011e3a185c6b5857b03f2376c6e290c303b641740af8057005612cc23987fb01d615a406184d913ea1fe41f388388057417402b860900560164056889110de224c016889a80b3038c82e84891ad60f240e0871f0e461c943b28d2b1b0e1dfc02c808f1c323662047c8c301e625e202cc94912d2062c75a402b913e233c4b789a1015a0dd401540578c12231c4b3898f12ea00b629289451a6236ea014c57b004e01dc1dc80291bbe40a401681230772009c03b857b005240a4047816f00b2377c01680571ef2025405e85d311221cc444940bd92ee1cc44b440958af63de41dc802700ee023c01480592052069c2bb8ddf0a7e413c0168057091239b477c81c70e4a1dfc230844d02722262047c0290a7e009c2bd9029077201dc6ef904f005a023c48284b30245023e01380291bbe0ee403b857b205214fc827802d1e42016424486df127101661dc802700ee00a46ef857b205214fc827802d00ae12244c98995112e259c4818731034e25d47368ef905fa253c06583d11efd015e26a853f209e12242bd90290d7a16c47bd8efd0792193420184770bd6132c76d8663085633dc1cc81a5029a015c2bb81c50e3e22ac695839519d6241202bc89712063cec4c6402d86c600b40d38db702dd00b64868f21012900a62bd802700ee0ee402b8da51f6a00b46b28a490a663a3425d81f506b61a5c047805101ca404402c8577005225c448688d1020625fa014c0bd0a62053c27888fd1216240401488fa817b230c46087311171023e35e8d570b623dec1e4864d011e15dc04b87cd11fa24047568904812f233c46188b9119222fc0d58550811f231c4ca89030a6201547d7402d8af636941b1815f0186023c09a88d3017a00b41f3809700a23d7c5be40978186355c34d8c291d2e012a016c02d1205023e2bd8da51f6a) (ReplayFast.packedGroup 6 0x65400142778b9e1a94785426f8d463adc2e7835a84d33b1c2b041838c92060a133c47504ce0a6c14c8a0884cf286414f8a0284c7098c154829b145d099657282a3188d098e51882a314c503ce0798bdf17d60ccc5f041c585420572006c00d0389060e006818284c3003472b40d7801a035a12ec00d0bc50956006870484a70034712406d801a01b2127c00d1841048e0068122849b00346c24249801a3c6a123c00d0ff109160068726847f0034734423d801a389a11dc00d1be90666006819881ab003406a4239801a184211bc00d1c6108be0068d34844f00346d54225801a33ea0cac00d19a1064e00685b8804300340104147853629320a0cb4b17e1031e323804d83261434371804d028e0cec0a080c7154901360c98519032a1bac37483c51c1a20741ce839f000601341638d75003609e418941a1991a092c62b41938342179455f8bd5032506ee1b9838112e1064e0c9815e8363351c1b9837f1181064e0c98bec80af015c0d8834719ad06c65de83531729015e02b8b46831703fc182417b82c6281c510833d1435058e0b18a051419058e197834914390076276801d02b505760ae8afd067a2baa0aec32f193100761a5833f0039056e5b3849282af1f645d1815e81e703cc62a832f189903ce1a4833d1895039615d825f1dd100663b986df003203cc1a58adc81c32fa41558ad8819b0cfc5de40bb883e03aa05bc26716bd024e5058568811f300460c8333181100767478c6a80373604566401981ca1cdc5fc400b801620ac00d88550032082410787f5005220140b6801d108a147c0aa8d6b07923fd419c8160803b006c82e88548017006c42a80190b0a082400e800b041e3c043f6852b0fea056c07180290ae220140fd8bb1167e2cf41dc832f09e1006e00c801b010700a43fa401b8d8200642c28805011e1fd441e818b034e355c323882b1046000c7e683c11bd50066425802700361f8c3fa8083003220142bd8597012620bc05d80b7105502ee1de81a7079a37dc398872b10aa1c8483f8d4b1089024e0d380271aae3eac41583c91bee208c3978da3017621446f0883c8107009c104801d0016083c0ad8bb1003207e200dc84b0126212c013820d041e006c04180cd07920ebc417401b83ee006a066c7f5077a083400e800b041e1fb40ad839301071fb43fa8083013a215205dc191097220f441c8e1d1081024e4028019803a002c00d81f302b61fd401381f503e61f8c3f6814f0412002c00c820f107a02ec0568a9b153a0cd455040838fea0074005815b0fda1fc468b8844803729240138209003a002c107816300361ce2031c13d16a1007e106820908c627b200dc5b50b4a350c353401585562f9a006c0e107be003478585ab00c614cc2bc80830126359425985c714920e6401383e30b5e007c1f0801b0b460054140802f1bba064c52c817b1e4606ec3258bdd0466121c37383af019a3a8413a83f110290386435800d0b66135c2db85a30afa19644f281570fe5022e1e485b1164502162bd8f78801b024c1f185b30b6e168c00680850f6e19643768f7b0792213c3fb8029105a20fc41d880702da2db2042c00d01073df4049400d907e168c2d580630b6e16cc2d788530116024c2bd8f790c461fdc42b883b0bf212840068363026a3e2434b90af0fc9003603183df001a007c0ae87ef09ea05441f38b8a80c70894031809309763c72031c063200e024a031c0e10fde1f94031814f100216bc2d985b70b56168c04580e11a86430c0fc4063802a00340708085010616bc2d985b70b56168c429881500c6089a042c0e10126003426b83e1002a08bc02e80850a8218840d884890966213c2b6852b0b121eb46c3818902ce05ac28d86b5105908be2d785b30b6e16ac2d18853095a089e04580e101260f7c006801f21823e1c0ae883b0ab22902070c0e11a86089604986b1179621aa070cf1503fa024c1f1801b002a038467083df1d6e1fdc11281a7100d08963f2883f108e100441d40b78d7a02da102c20511ad087e35e86e902f6085435e81751e1e135429c8efd043e102c32f85391d1a39742dc421f82f6085435e81751e1e42b46ab8fb11c4d086624e84971311085e1de897a842b14e426a86bf1dfa17ac374420b87820eec46f4205877a247202bc0571681080619e8b9483df18f42b441ed91e62a9c12341e387ce2df20dcc1b905120ed20ecc153035e35fc1a2879083af069c49a8e528397069c7d141c99fbe3f8c45388ad116904f675e813d06860cb45a641c798e21b3463d41a9834e15d4065881b03523dfa0e2c57d1edd0706291869b02aa39ea0d8c3e107be10fa0d2c6b30a823fba0d1c6ab0df1060e3208cd11b0a1832066c2b316e9017e066805e82f33ac47c040979c061caa04ac69b19d901de83086071019015e1a48b3c805300a403b80570cba2d5a02bc0770052015c1eb90431c1a38bc79183b11b2901de0148585031500a603b8057005202540da83d7012e135429c86ed1c1a3a340f78e4c812f025c1b181a500ae02542c29043012e272a04ac09700ee025204bcddb00ee025c82e8978812f01dc04b8b5512e9025e6ed805700ee20bc449818d0d9501de2c2809700ee05e4323808e82f301dc106820b041e015c0b885451e6a0c7482e86b10c2e2114665882302aa27bc5ac8b610a36088c16f8813162a)) (q (ReplayFast.packedGroup 6 0x61445b405b852a1744103829500b6001c01b82f301460a542e884d5053e349426c85110a0e11d410e86a7059a1b6210ec3030546277419389cc80b7298414a85d1041215942878511043a09b412f85f311460ecc039805b024a4222161c67d1069016e2b2856300b5028e14a82ad0586216202dc0a300b50c9e26f89e0864340bc41342f5a11a0a4214fc85d053e00c41628003053e42f426c84d50a22141c2c58843053e42f401884d50a22141c7a680810dae004c18182f513ee0d0c51042f5868a0d444f8429f8a0e143c22282090a221a3c374415b853e096a00ec01d09da056c17a829d18de0cc463a42f5803a0bd457e431f922e0a741548c5885eb0074249833115e10afe01882c4856b245c14d8ad2841f2b5c1078b04854b0a9415a829b160a19a458342b595b219a456b42a595ca199c573429f93a60a944e8425984b21b243668c1a805f00bc5fd429398b60dc463c40e1982a0384151829f158909f623a82a3139d051e03482a5028e293a09ecd13027909d617a889e84cb2ea45e0829f173109765cd8ab305562f0a02dc5130a1e136c02d40db81b6099201dc5d10076087200aca1f002a0a8c12e42738b9a0b3a132ca9515260a7c54c425d853e2b0a12bc6351ba61734649423f8b9a04d20e3c1c716221b2457d41c78d8e42da0dcc1c703720aa415182650d9a30fa0e3c1c70eee0a7474c8c5c837306e456f829b159d06e60dc86cd041f0a6c57241b98d9a2b5a00ac01515ad06d617980071ff106c636e80b482ef357c0bb823e80bf125c02f418b8cde062a09ec3b90279068673681b8822300dc0884199841e1a440c941978f2a1dfc3c78d2b07ce15cc67380ef1c69058e4c18065119105764a580cf12ed01a63d18a4e80cf03b4033405b80b60082033c06900cd048e01488d6820723b401489a680870f5c02140d792da00a446e409b913a00a4438408f90d20a040178333049a21a4013833b02be023c04d8d591bca014204dc869004e07fc19d815f049a00bc199808f036a1ae42be8a4b02c606d4735815d01ba0f4c028408f83f62e72017c24d04e6023c0179089023e2e4a017c10301ae023c139824d10d2009c19d81630036048c1cf8b9305b6026c01741238e8e048a0aec1990da5040e126808f02060cea091c2932025040e0cb8b9281af093404780d702562e4a06bc08f049a21a419d8b93004e0682047c08f10d2002c06b825c811f06c4139833b10d2023c163801b05b604da047c275049a06c40478a5115ea040412b827318060cec005908902ba006c31b810317fe3ce4091887282071164081827d10fd09d612681b1011e294457a810115ea19d444f41b184e621a40b1833b058e06c4566868704b909ce0018868849b21a400181c983920cec163886883930cbc1a4816310d2071462681b18c6e1b8c147415d82ba07220ccc5c500161894074824d0332064c36a8ba30bce3d540d8425d8bca05ec13982750b8a002c6f18d3f03260974319861684eb1b8c001800b0d820a247da8de3047203a431986ed07420a02139c273187a1b34364832f183509ce369825d8bca009c371800307720cec0a6817b016a0fbc14088ed1aae0edc4d38971121a0f442a6424b97822ac41558b98840322ac3d4872f1b463a5427b8dc683932ae41998ac68343065c0ff4157844e1ba20a4c98f1136129c24889c0800708c40014087804e072202bc4a1130d005e5de8201175d000e1538e6d0dc61b7c14382b5106e0afc005824f044e015c00181570ebe41745d1833b0a0e150419181491fd6005c8098f19148a0c7c1908675004e021c0718a1080071b7c41b80570006002c0138287054e089c1278e6d057e06847ca868f1a7e188c12e86630db63fac21e8272834308b40d040578016009c14382a7044e1bac12786df106e0afc6e2805704ea315c646824b06ce17b412e4275854e089c375824f064e065469f85ed04e90c9e2d484d90d2a16b41b3836904ea09cc311843d0db5015e0138bdb00ad0c860138740830715040c1431f9376404418f4149874a0524191431f863e2d4c60c834b18110c7e18f8b8f06922dfa18fc34706a632a202bc15700ad0c765e68b9906922ee218cc319113a12a44d24319894e129444f43178cca3cf424c898c862b009c0ac4313857e081c3744311804e2272117c6170cbe1984117875e861b147c3cf8db08617113431443098c760982165c8b706ea237214bcfcf11d101b62a2806c818f0b2c8314003818e000a0dcc1b9000507be14b81ee801b00340014307852e10520c1c183000500d601a800280870a5c0214005852e001212ec25d000502d614b80b4860b0a5c6ba42ff852e3d2a17ec2971cfd093e127800285e70a5c38e42ef852e1e2a175c2971d110ba614b873c85cf0a5c52b42e5852e1522147c297051d0b8e14b8c5285bb0a5c5d542db852e1f2a16bc2971a590b5614b8d9485a70a5c61742d1852e0f0a167c29709d5081e14b8206859b0a5c69042cb852e1c0a164c2970c790b1614b8d2885830a5c7ad42bd852e152a15dc2971e510ae614b8eec856f0a5c77042b3852e3bd2157c2971c590ab614b841885270a5c149428b852e0a2a153c64100050a5615e800285230ae4001421d852e0872146c29706210a2614b831281830a5c06042878c92000a142c64500050a0614b83c6832b) (ReplayFast.packedGroup 6 0x147c37583c90d2e0584476404d90aa26a411383290dd61ba433083c912b23fb44ce401d800600043588d6b0c2e32f4350869d0792002c11b88f1002e238c46d88e5003a013438c88d4803b000c00586170d3a1a8411b80010d6235ac1e48cbd11e2005c47588e511b6237c47388e30d2e012c1c7893b1aba01dc3d4814d146e23843a482130039013600180010d6235ac1e4800b0c2e1a743508237197a23c400b88eb11be0f6480888e511b6238c34b88e71276357418687a9029a28dc1c88749029601b400ec0bf10e1005e0148fc900963f2c00b83bd11f9005e7588f8e80230004001c01100060b0436f82c500122c6400b81b5003a3c8c0c286ea804f05a408b401992fe269c486899d12b20344198401780220a4414080110522013416682f500763a1c108800b004e0ee46ab8ce30582174473a86df053e1b4c279839d07420fbc00c81111bc603cc0668335026207ec0c98157088606043308017062a0d5c3668b8c809b0044148800b1cea20d2017c74f133d006e4cf8997091a263a00cc027055d005e4d4890d068225c4255898a8023000c1408011036a005c00c86df028a006a00bc6df05c60b1c40e824d067500460058e750502009c04780170dc61b7c1a2800b1aae00bc028804d00220e741d083d707de20d40bd81c91bc60cd403d808719e6150c18e82390262111a043c0271f6a09644d389a913162434255897080231b7c02686e300161bac14f850b0b8a173c0d68b3b2066021c03d8279033e0044739408f802e1b7c199808f05020e746b540178dbe005c36983050c2d005e00b883481e7009c6874017868a1b8c36f81b505d2071c0798a0717c207146ab8ce307420e7440e8017066a01ec1688c9304f2173c119908f00210716013827f07dd03ce15e802707de07146ab80f304ff09fc19c897f0de625ea079c1b518aa03cc1a98e4f16c507160da8311150e0b1c0e280f2838f0ba415e86e30dbe06d437686eb0c66198c18282070a161af42e78e8b1d4e0d2c1898b1d0542071c09288b0862706d401389a7135226544d1898b1f7e0f9c6528ca3062631441a98129157e0a8454f434b84b23cb460343458512002c73a4341804e269c19988cc8563034446d41b5836a000a0f7c4a5132906d614081b505021b841cf81ef0dd50abe8018d0e836b0abc0da82b0867f238c4768fdb11cd0abe19f83a306760e7c3768e6d0dd6142c7468c69055d0cfe1cf800b06121bb219ec6871ac90c1e299857b004e04e40058307211208f441a89f8867325f413f8956866b1b8c07443338d62151436f86d4866311bc40f43298d3e1a940c9432782922c9c1518b2a841f083c6aa8ae2864b0c9419382a905462e92193d08b17590c965548aaa819b03341928b4706622ed2192c33306962cfa02bc4a500ad03365d780cd16810c8645b80291199088e26a8fe080fb048c79b80290445012e03e81ab009501f603e88d4863f23ac37988e8863b145c28a850f08163f943744145828a0e74126cf230dd507be28881ee802f009c00b4087804e07f404384cf063900be476837711b9005e0fd8017005e09345ce4313994a0cf4645422391ba088c46d4311903a0c9419d43039da221ea12dc49104b500be1a48333005d07be1d381ee856b41ec46640df815a15dc6de876f07ce037a0b7cc891a7a05ba14ad0891ece04942ca427d9b3a324a10cc219133612bc4c141d190e2026c43b889103a20a5444d827d07720c4471f84d3029a053c43786df08e109f62be809b10ee22840b688710fc608f444f827d1c3e1cb439787a51b461b9434b8889056a14b42948895113a3de47c28896856b026c43b88a110e2227c2be816d034e1dd42fc89cb112a3de444c8f71112d0a7e37686eb0c66089a13ec09b04fa21da14ac09b10ee0744450889102da21c434d852302c209f61e8888883a322440728d6b113a0f2482e889b10e2026c0aa8877034e05b40e88e63112d026e14a809b10e203944508ddf04f90a5604d8533052a38ec4374295852a371444842958302026c2bc903306b221bc01388711126417c09a428b82d6352213ec86f11363f1443b809b10de04d434b84e50f1e22ac85188911aae371444488931e8221da027c86f0d82224c438889d013621dc0b4886f009e3a0212dc577015a29540ce814d0ef6206212ac31f056900c60188e2a83cf3be40f34209842a1a9a0f3c871015f02bc47141bb837624ac1bb891a8247048c4934185873a0a020adcbd1211204946fc4149952e2a6414d8a9480c7018c75e40e5801614f435886d908a6185c69f863304a9028e0ad825b05520aac501405b889a03442478e0a8077016c26a85630a1e1444283829514c2061433e868510521a1c23f86d901460394187803b205e004a072c4d5131e226c0a480af13bd028e0c286850a22143c33e85d10412136407280a2830b016c26a82090a22141c7c5868f0db204461b188e6814717cc122405b80b61744288831280b7061402d82950ba20a7c2b1850f02520444343820716ed016e02d81850ba2039414a85650a22144c42c828b06de20c4051908903ce0f6c59189fe814729840518320830b016c14a81850aba141c2c7820b000106160c282950d0e08760988834830b157402d82950a0e164c0008f1f04f9016e53080a3205e016c58c89cf13d2271c4fe89fb037e)))) (q (q (ReplayFast.packedGroup 6 0x1e143c6877d0e6611840e980b307920a1c14f4095889a0bd42b586ed049e0f24059867f1add0246062831f034e015c36082f50afa0d8c2ae801708160a0c4b6816d012e073a03ac08f052d00b64c886c106c6148c18c848f1332102c79281b312aa0314484802d119a0a0c04a896c805b069c686872b0e421814016907a80af0184008402d88b206fc6f340178022005c02b80751a1e0d8c01686f3012226244c99061184e127c3d581bf0efa117a016c075002e343c1b1805711e200b400889a9132a262c7df8589184e1eac0df877d191101d62be82f500ae005c008804d00c31bcc1b64057802e00444258d0f01c6015c1ae83c1049e19840ca40579e66267c7af80e31322005c6878577134a269c4c385f900ae212c00880610a0213fc204840702a606fc0de80b10166029c314844f049e269c4c3852d1bce1e644d285f9109a212442580110cbe198409f869719a601d419682870332325209fcd09032a33043468de30d321e8418d813e82a7261c4c880570d3636a2030c061037e05ba071c991002e343c2bb89a5134e261c2fc852d00ae2664226840501c63ccc3ce40e3930e26642028581098e005c68789a5134e17e4296899100ae212c00884d50afa3ed41de83c1145225ec1278d57067619344b689091c261aac0b681ea802f005c4c3905d133e26444d28d6b0792004447483bd02aa25ec20b8ddb133224241b887f10a8a233200bc01706ea3efc82e8f5f1ad60ddc071801d03c637140a941e382be07ec1a0415382be0f6c014832105962384473815303c5038e82e837702be002c1ba8fbf1bb607ec071834d06822d142ea869d048e131a1bbc6170a8a0dc47de90ad0c2d005e1ba8fbf20ba23c40168d6b07921ac400888e30052240c605860f118e05b42a2896706e2355c00b437586da00421b9c4c70236121a1b8c00b045d0dbe82e857d009a0bd21b6c00b11d6264c1de83c1005225f44858d57034e0db445587a9085a268482e835d13520654294824f0cc23a544cd436d92de3f344ab407780ee0d446134369939a0aac4f540238a260a3a001c00300450c96001832481b7000c06d40e180060382107c003041d01a60018068828f000c0a340a38006028a149c003052509560018254802b000c00a425d80060972125c003049506e600181b88173000c05c436780062aea12bc00304ad05060018140803f000c00f400d800600320bec00302f9010e001804286cb000c6e940f5800603d21afc0030ac10d760018bd486b7000c57440f1800603c21acc00318fd0d5e0018b68869b000c1a64355800622f21a9c00307150d2e00188f2847b000c11e43458006418a1a0c003178d0cee00186f08673000c7e9433580063eaa199c00309d1018e00180628663000c5604327800627e218ec00307690c560018ac88627000c5ec43118006276a186c00316090c1e0018b0885eb000c37242e780062c02171c00316650b460018c58858f000c63b42b580062efa157c00315090ab60018b06854b000c59c429180062af2140c003181d09fe0018a5284f3000c550427580062bb2139c00316f109a600189c884cf000c4f14265800632da12cc00318f509360018c9c8473000c63c423380062c0a109c003146908460018aae8413000c54041fd80062c920f7c003174107b60018a468393000c57041c7800629b20e2c003166d070e0018b20836b000c54c41b18006317a0d6c00318b5067e0018b288337000c56841898006313a0c2c00314c905fe0018af282f707ec0a54165805226620b0c00304c9052e00181ec81e703cc60641498a7e066a0a2c59d0b52082208bc09b022e19ec2cb41178fc6094a069c41d08b20f74807404980920bb4069400180061314000411189aa02d418340f7800604d405f81e721123f52079c1351b3609ca073c58f024e164a063c003018d023e8448003018e000c04781fd03ce0f04557408f800603cc29f8d37209e4224047867b0d0e007c129408f826a17340478003106a413c244857b026a173407280e7016a02141838fb503ce095c17f8363054a15a44c482691325039e00188351db6039c05a8149064e02ac13a888881e703cc07b81cd03f204d42cb8c0d0b9a0bfa07bc00301e603946ab8135018e1a5c0fc88b9121a23ec524837d02d6086c48340f3800607fc066804301ee242407984a7120503ce2b888b91b7e1eac39080f281ef033407b88cd0222129c463411181ee23342b881a7019a02ac6f688be81ef044408b814f01ed045e00185250a62267c65e89a681ef044406680ab01ee045c392870d1e7e255208bc0030222212c0d380cd01560ad44cf823d134a0db44aa40f7834e03dc6a6899081ef05a438f87231156361c68680f7031104460b481a7019a02ac2b8852b029e070c6b087c10e4603dc4a340f3829e05fa066cd5703a102fe00182ad017e27e405181b0817f1b7415682e700061d5c133408f81ca088a036c0031785013634b89a9134e013435289951346129485288ec809b000c42a80010206243402685a711da01b44d183c1001901b6081890d009a02fc047806c817f243447681a70c661af44b8816d1352269c37683c903de0592026c00310aa089c37489a7011e01b44d18bd5009a08dc27b858711da25644ce81a71f1d023e001800102da25c4043cd5711da0ef44bf406d934e) (q (ReplayFast.packedGroup 6 0x19947da81350b9a17e43fa802b181a2a2412786e90dda413c16e825719261454243863700e6083a015c09701ca23b43328fb511c6128409a86970bf21fd4326865f0cc20ca44738f5f101a0f9c3ca8cbf0f8e12ec4dc8676803300ac00b8077026a173401580e5003207d43618c0d0b5a1a9a00cc0e51bbe01dc009802b00ae025c04d8051003208642bd8ddf012e132c82785950a0e142c37586e903b619342b4802d08aa0c043ed40518fda1fd43e1883c803304d42e68ddf0af6371402882bd046e303437681db003101460728013026a17342bd8389049e08dc26c86910e8a057c02880c316c609cc1c68b7080ef04d42e6857b005629246b2835d001607d408880b28057025c01584571bbe04d434b8231022e039401781e700263c1c41e80e711c500ae015804d020500ae017802b002100be005823c805700bc0148097005601dc473402f9b8a015c425896d047a00bc47440a7818a331a02bc097014e026c02b88df005225ec07281f50d86371409a897f1dee29244bb89630d2e230c00980c912e9029e04b80a7016234dc0628016818f059447240c585aa08c2058c0ed0e22331a053c8df005225ec072857b1b8a04d44bf89630d2e377446180a71ca225f41c385f90fae3ae2053c8c301ca25fc7be89771b8a258c0ae84ee80af029c1eb8335018e0a1402b40a7868a285406e8d7c812f02c446280a7112a41ac04b40b1814e22544a6809711c202c44c28a491aca26040fa84c5097624044c4846b130502c604b80b111c2025c07181350d2e03dc4808385018903de05388951c46025a071c97311c206ac04b83bd01c626143e480e98d2e04d2071c8e1029e029c44a809704de29244c0898b03ea15dc298838309e22402053c0a7120203b404b88e1107203944c580e30af6371409a8ddf12ca1a5c462837d02d6086c4c281111aca003412786610995038e076809711c220e4071898501cf08c473a80f681c720e411e40c59aae2592053c097014e26142998579039a03b441c823d1a6604d408888030b9a1a7c059c24f046e132a053c097014e02c6072898a814f23840d381c11301025e00b88e102fa08c204ac011077e0226118801680eb063400b405980b2005c4908813047a2494493812311ea235c0d38911002208142168d571f9a246a033c15101bd016603a80951252039449580590c56019c04481430a6615e426a88131d1a413c699902901ce3ee409c84bb026209341538327040a0dac1304089923e2484250892507ce04d47af8697197e108c25d892280cf235c03a891f12420c0c43d8067124a04d434b8f0680cf235c18180e500ea0254315892b00b215e42998067043e33140dd8afa80cf14cc2bc88d710f60c0c0728075012a18ac495805900ce02246628a3a812b235c03a891f12423df4491848b01ca24ac04a818f098a22ec7dc8d65029e057c5bf409591ae204c11e82311cea03dc4924075812201d40c88928812314ec260904e80eb235c490857701ca0c0c43d84a90af604d404285cd1246088c226842708c223d43c08ddf06761c5c45d8dbb1239019611c81c7083a0b1a030c35b069e0d440a082a9153501360058187009a376c2a2853701ca002c74f81e2809b0394118820b002100b603281630152231a015c8e30052264200ec131029500667c586e901d2089a00bc017005a002c00c89a70a8208bc0168019134e23a44c889a50022266400e8ddb042d007624786b111d224240d3871912a9006600580170032343c2a083710032343c47588e3094a236c01580170b5a23940268ddb003a0b4c0c1404da0ba239c28f86b1094a153c46a40198032013400b854106e1013601585ad0032005c00883c1034a065200cc0290ae200ac326802d002e26a44ca804d07de2434252836f05ea0d8c2ae851f1be225c46ab897f00321efc205828311a100ae01686ed0c2e3dec1e48d0f135226540818971094a0dbc486816d00560d8a016c01100c20c7c0168909034e26444d2884b002e00444aa8075113a02444b6816d1f9a0f447b8872b133218141e08dd7013a267c466800d1a7e2f5a048c0111aae085a03aca2b1bc225ec6ab896c80af2d5c1eb8309068900b618f802d00220ef44bd86dd206500b618f86c105ea15f41b1856b0022015c4258991012223340a8802d139601d40ff80ad050e0a9c11386eb0792075c4848dc501ae175c4e2816b12f606ac5c4402d863e1b0417a857d06c6015c04888cd02a2004400b83650aba15ac4d2802d1322148c04a890903f6069c0b4895508d6266425b8f25179a03143648e43039d025618f86c105ea15f41b18057012223344c88dc501ae05ac3a540918022005c18f836505ea15742b5857d00ae269401689911096150c048890902e202544cc832b089a212c17a856b063e1b0400889cb015a11843bd8d2b00ea093c3268c49019e255204ac1b30db61adc35d80750329024602b8991134a0bd42ae8365063e1b0400b8091012a102c7928283139625b46f08954812b004400b831f06ca0bd42ae856b0afa015c4d2802d1322212c4cc8097014e025204bc01700ae264418f899900220d9417a855d0ad615f44d2802d1096193404b80a781a2255204bc44d034e025a048c31f034e004400b836505ea15742b5857d00ae26940168991109603140488999089a025432680979892) (ReplayFast.packedGroup 6 0x431b8011047e324a000c0a301360004058c13705661a2a057cda5002102ae0c880108147171431b809b05b604dc3418c928137010c07a809b05b60c9a04dc5d1008602ac04d8011211a04d417280e504f9026e051809b0d06083c00884bf012e349c03e841f01f60b9a055c04305b603d2051c213015602ba036c1ed00da107c15a407d838e01f412c409b8136028c11c80fd0391028e08080fb0465026e0e3820901fe084a04ac0e5001d021e0998a2d008501f620f82c68007110c001809680f301cc04b8121022a04bc0958e6104e209740bd824b0bf20b240ac800f090214241174077883e025a03ac327014602d2021c0430136165c0e88f7b026a17343f1808307921af4072800f10e221dc08b8223013a21bc29f8175028a3e6c856404f8bea17e479880968087033444e804310de026c43b8893009e003c6b5905d079200440ec889a80871f8c03a800f002e227404d887703a214a443881a70ae21af45e5889700862262038c53b012d0186039889e80a306440134043839a1af474a848d0f5234ac6ab86e9011605e2004c009003100a63c787cf001e14a42b8858500e61624014801b8cba00bc6eb801a8053003c26186e90d162a442fa8059005200d6415825280531ba4354837b0d9e1a5c129835f066500260398ca1006a0f5c00488df005225ea004c0731942002404a88e8801301cc0048ca100b2035c261832b06420de403e80291b2e031c11680bd18590026039803507ae2adc1878ca1005e173c2738d6d1a4608c46c78009002204f40304035806a01cc650884b049200d40398ca111d2212c026800f12da130c30a804307ee267c06a81f1119a05ac3d840438a6a0fcc221843f00e201e428b80d50226089201ac0730b0a00a446e8035009a07c4190816b001e00bc471874b002500d60f4858500e6014406a803500860cac01488dd0b0a237c190832304160d52039c01710a203942bd89a900e640a404183c900ed020e09a85cd053d01de467890b013a23aa039c62d003101a644f84a31325019e034814704fe0a640c2405f84c6107c12a405784c6084c0e3818503160aba028c083109500ae0fa8cff0031003e00788a100ae00ac486810309820062015c02b133a256406880570912003c45088ed00a2194c4d484c50986269c04b89950ae2149c81c8e3480a300ac4ce895901a223b40d380570912003c450805d134e13042628097135201bc725805080bb069c2b8846f039e13ec2808e3d0b11015e015899d001e22844ac88ed00ae15ec82785951b4a142c0fa8097004e243420289a9034e12547c74057805626744ac88ed134e040c48680d100ae25c47e682011329015e04380108057003c4508057097600ac476805d121a3854468805f0e56181407484e480bf23b44ac8fcd1e82014202bc057002d00ae02b8017001e22840158097096e35944d1402b9346017c02e890d001e22844ac88ed0056234445989a70a4e37c410f8970805714bc02f805d121a25644768067134e15c43df802a80cf003c45084bb1ac9017e033805f012e3df44d484a11329019e02f8097134e127c4ca405f80ae005c00780911141017600788a10d86040a02bc8550475003e00789a700ae129c4ca405792b2003c081890d11da269c02b80970a4e202c0154057932a23b40078103121a069c4d3857112b2032c38480570f5e02b44688f51020a26a417b84b500b1015e4ac800f0206243406589a711da267421489951bb2080416c8394805737c4028400f91da256400789a9005626745fb89948057003c4d4895911da00ac486899514563784028c97f1aae25c2015c02b01da01444768019132a02b46728019081612cc29d89591cf207840ee89df16161b6c35e897107961c444bf402b801e26a42548994801f014407688ed001e24340158802801f01440f988d1032223b44ca80ad01da256404b800f00ce268c6b284b9133a033c6dc8ede80a303b44ac88ed1492268c028899d03ca265404b800f015a2f2406f84b9029a05444d488d1003214fc69d890d1bc225c2028c99511da25645fb89a91a9e009a015c9950aee12e425f899d012e096c01589a2805b064404b4027805e3df40138019012e00b402e81f900ae014429f81170c12039403989a3131e017c8388a551fb225aa039c117005620f4073405d9efa009c0728019012e063c27a805d120601cc482405d831e039402e8073132a3f144634073831e030c245830a80bb3df4072899d1f8a2322016cd9b004e00640168057900a039c483402d9efa009c01680519082039c4cb402d822e009c30480e5012e00b44d1802b132900b604b8405004e045c0d3860900be042401690710d8a2954015805d02ce05340a488ca805b045c04b810f12cd00ae056819d07ce1dec673402781ca006404b88ed11aa00ac4758f7d11c6239401688e7004e014443881091dee22da028cf970216142c81a402791c600b447385731efa235407288ed00a2063c01388b680a3239446a88711e5e07e402f84250a7e237402e8197115e1dba016c8e31efa2394226848b080a235407288ed05e2063c4388f4900be1e3446e87331aae237c40d88da8057006446a80e511da1fd404b86650bf215ec09a86970b9a238c250802b11ca2d742268d65099640a409c88b7054e05a411382b11c1500ae04b80e511da))) (q (q (ReplayFast.packedGroup 6 0xa60178074804700240488003012e00240188001005213140588d270046083a014c03100063abc014820e806300240018007005e04b478e858f001e141c05a81b88053000404b8d271d5e017a011c0290836095200ecc8514e610746414015805e015a003c0f30011000e00a801d058a0b340018031043a000c67f8008800700742e8908d14c20b3458c82cf000e000c01a80970052131c2658131181900760038035005e002414a8331106a04c407940078eae3abc017801d00020b24179809f000e18dc41a8035004604c414786b9000240547938a3706d1008e179809f059200bc02280b4803b0b24179809f08ce18dc7608289106a0834097812b04d601fc03d859100f2008c0bb4003805e000c00e802f007a00ec01b82ee807b007441a8129024a00d40b0401d906a0a2401a803d04da007201ec835007a12ec004403d906a01cc1448035066209ac01e840b1caa002201ec03d012e17e40078f1d001100a6000803d00520a8c534403d84ca2c3c1518c66806b00240268097006a010c24b84a3095e01a47be898c806b00f40268097005e01cc024823f0069012601e8c930c6a081c24480730092128424a898d090611fc08c8f1680af3694004404d801212246c64049891200f4103807300fa386c01ac0971f7e12844c8402f8af60022014cb0d14722c3c2218076803712cc04b401783ee010a008c5850013005c0268017002219946ab800f0092002402b801b0052201412940299aae199401e802f006a1bb41e480290fea094a014c1a702da37dc5b688ab012e1ea4014402f907a094a00dc0170cca012402b85291aae002401789671206238c00d894e805f005c32e86650092015c2948d57001200bc02e88d5120a3814483405d802e197432680571aae01ac4a488dd12d20344246805c80d7005c32e80570a5201ac4728951003737c47e68d45003501ae294802f1d2a1ea43d588ab0c0a40ac46d8dd712a5015e00b8d570cca012400488e9132224244b6895507a2015c326865d133203440e5872b0e5e18146d1801b1891015e00b884b04a5012600b80a70086355c0178049011e08c2024c8e711d2238c46e88db101e2352008c01104160222023c07d06a501164ef82ab012500f650b801580a200441e087f51ce90016640841f1909000e7ae82f48003000c000815b0021000e00a803d008e01b40028045010e070c077808d00ae01ac00183310b8a026c18982cf01c2012411a80aa8137011c00a8087050200f402b806b0662107404b8003000202ec546406b810e011c02b8005007a01140e180ef008601ac0004087810e015e0368056810f0014150803d010e09440c44087800a00f4022804701b603bc02182a1002a0b442e187b30002034c198806b82620d2a022c0011d8200140368047106a04641a5400580da00540008005036a01145458003023a20d2022c001000a06d4760819b002a0b9c02382910b8600f418a804500060c3408e841f05860ab43338202808b011c148806d008a05fc1a48347065e0c1c13c827504520f5473e40458b8a0b3a002c06d000200140768834800b00040218087007a011c00a82e700da1ecc0008003046610742e2804506220a2405b8235062a01ac00286ff1daa0ab2043c131042101b600a806d0001011e00a8001008e01b634386850005011e00a80010136011c0578002808f011c01e801505ce02f4186841f0166025a023c047007a000403680a304da0a3405e8001002a00f4023806d014602e4136828d010e02ee2a0904f0021021e0438010817309b42e880c68147005400080030ba220d4076811d05c607140fe8ea105fe02ec0cf82e1054901b601e85d1008e005400080ef0086028c05c8003026201b417f81ef01820bb416f81b0818303bc075836680db0004021801500da000a05cc03d01de010c05c80bd8002174413680b3018d02e600080af84da02ae0088f1d0575028e2e88ea1000101b6098806c810f09b431585cb098214ec3dd40478002097c00a828905721a1c001403d808e021c05c8015000200f41218002808f021c05c801500020a341368046810f09a405e80b480af00040088f5d0269011e0018687106900f609881ec802b42342e780571926030405580a3010e01cc057803d07ea345c04b8047001e17e400a40af818202f40578dc0803b007419840c180ae026a055c5cf0002015c75040a38b9e0fe402b80bd015e026e41a800080af000402b80ab1ebd021e6c784d5007202f41774057867a0042000c00100ae00e46c78f2b0181015e02b801080fb0c5c4c8848f133101966d2809680af015c174806500fa000409380f280cb000c02b904f0a7614f468440578002015c01b8ea280af0004008807d098a02ac04b875700ca019c1a98057083a0a64140407da112000202bc2d1083a06b2000c001064e031469380c5012e000402b820f00fa033420f80a280af015c04d808701671304008408780ae000404d808702360c92043c00100ae1a0c19385d1010e011c64940878032021c02b868300020c9c2e8809b059e324c31a80e506e607ec19382c10455028e109829d0309015e051830500020a4c05980c5012e0194064823500ae1074066c2e7053a0b42064c00105ae0c9a063c2e90c4d031604d80af017b15ec00840b38002423419340a380020c9c84680028003) (ReplayFast.packedGroup 6 0x11439780050f8e005401e401b80360012011c023000900e60d783cf0081006601c8018808b016c00c4015802a0062009c0130031010e2a880188083041c00c403f8952006201ec6770033006400440038bd6000a014c389005100ee1c4804a8033014400c40398056007c0378005800a239201bc00511d100d600288dc806700144734031800a22da015c00511b5007e00288d48027001417d88da800b00b400480130016154c0078533000a00ac01980310042020c82783c9003e22fc47c852d013100ce00480130af214cc01984491e560882019c0ad005600140188025117e00240098553000a00cc3888fc88067003c1c1817e806300245248012805700ac009800b005f002413b835d046e0032015c009002615e400b8ddf00120014017825b11f1004e01680090026039409a80a50d2e0d8c01580ad006100ae00480e5001e002c006857b000a005c01580328063004c00c8009000a253c2548031012900ce45f8fc511f1005e00b8dac8063055429180d90381009e6ab8026805f00144a8402d929e0014471402b8af600842ca80232159009e01388de805314fc0418135001a198423b83db0ea63bf2013c0051295009607681f8804712ec021402183ea010a000c001054d00760008286803323ac0028956801b000412740058012007400c8023001a0064072800f000a00847be890b119e0f3c04e400d801a1af407281750a7e00940008135209e1ba414382231f35009600c801d004701444cd40158bf6005200cc665001a1af40728005000204d414382a70dd2008c0ba853f043e413c1b18019010a3e6c04b8fb509b2009200cc57b004640a400685b10cca0014010801d120a3b6c00c4025846e0834012883c8047039400780210af61e1c04b852d0cca3ed400686bd0dd2000415382870b620f2409a80050712002c1118745004e19841948363004a030c48180231df6231a012c0e5001e17e434b84a1004a42bc021402780420074464809d1209009633084bb0332325c132838d18cd0016010800d0af6004c0728d57001e23f44be8975011615bc02190290009008e02a88c680433714006401d803a002200fc0970982010a00ec0e5001e0074232800d0af6007c02c8dc50042194c24782f90bf619dc3e28d2b1d6a384c0328eda803f0074006801f004300041188dc500c2109c485401f80020394232800d0cca355c09a85b11b8a173415387ff0b5a198c69f85ed0d4e08546b28a4903f204b4098827a803b0144232800d132620f42bd8d57010637144ba890301a20064463878702d211b404b4019801a1af437490ad0bd604d434b8dc51aae022c072800f0af605d429f8ef7043e40a428d904f08220d8c021848904ce148c17d81a8801b0034009c05100110036004800d0032004c4c9842700c1004e00680131bbe242a00cc013001a006404b801d1336002425990410012003400e80130032025c4cd84b301ca003c4b780731216069c0d18059010220247c3861919ca3594710401d801200b400cc0090826003407280270032003c030896f12161aac06581a702da0f440ea872b0e5a1c846c48d0706c2264c6a683371b95004e004800d00260144467401380120144004800d00e625bc0098a4903f2007c00c4015809e0162006c01d00120054072800f000215ec09a85cd054e008c26a8533149235941ae800b010600341278227046e0f6c69f85ed0bd6028428d8ebb03420c740db80250f0e05cc0208020804b199404b84cb0bf240a408d8fe9165d008e072866506c6009404b800f0a4604d434b857b0026008c02190291172231c07c8fcc8047025c34b8053215e008a012c0e5001e04d434b857b010a369402180251bc22fdc48240258a46008e6768902803b002400a801d008600646ef8085003e004c4638bf71191007e29d8d33000213540058083001a077c2068002802705ac0c0813501ca1a5c00785ff002500760158008802b0054004857b12ce3694042804317ee25a200ac009002a010c00c88fb1056020c4b383c90add005600c88fb105600242bd808301ca40a41e4800f013a2302003c0010019001646f809d1185000e35d851a8003000415f800680030014001802900120b1401f82e50ba200040178c9305ea03946ce40018002001e001802f00ea001600290888003000400483c1000a06447be80e505fa025c02188e511c60cfc0f388e7032e0092002c003005e00142e28015003e007431f8683000e187c305809703260bd41ae8691017e04ec018800106ae0aa4011832d06862a72018c2b700c5001e00e80090322001c0fb800503ea0bc4341802f0c26168419c402395f22bdc20e8a32803b001401780091b4a03947da40159632000c0028007024e00547a38097023e00742f382e90c1601643ab835300ce03c41ac841d04822fca00ec005000e049c086801d060a1714241863519263df4004401d85d60054003811f000200142fa802f003a01cc17a824506ba1a5c1e08b5c803b001400a8007024e171400186651926342431b8f1d008d00160038023024e001401c8033005e0bba002c0070046047c00081270006110c04b8005053600743ab8a6908361084533401d8002000c002829b0886025c3ab8c6718ca107453540058886025c00e8031000a29c2018c41b084229ba00ec443003a025a011c0030046)) (q (ReplayFast.packedGroup 3 0x7c03880390152008a003c00314910016606800380021af43748003000200146e28019004d001600280010cc2001c6e28024800f00b4008803701ca003c00280310016008400f80071fa200ca002c00903e614fc00080030016009c82780290031000e01680010d7a00240138dc500e200ec00f904f0056010c00d4001805a002c01a80010012377c09a800300621a5c01985730515000e29984d5010634cc003800d03be000a000c009005a004c018800b003a000411380e5001e00d400f816d00560114002802f0e9600ca009c01f006a00b42bd8017007e000400e800b02ae193411380e5001e05b4015801311b2) (ReplayFast.packedGroup 0 0x240008027005a00ac002864d0006000400380331dee37146998df90062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26204 : (runProg 6 (evenMask 217) (s26204,get4 s26204 0) p26204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h32 h64 h78 h87 h90 h92 h96 h102 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26204 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4176 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z6298,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1782 u102 102),Z7438,(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2650⟩,⟨⟨Z187,Z4792,Z187,Z187⟩,⟨Z1056,Z6850,Z1056,Z1056⟩,⟨(R Z2044 u111 111),Z7667,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2876⟩,⟨⟨Z372,(R (R Z5268 u32 32) u96 96),Z372,Z372⟩,⟨(R Z1222 u32 32),Z7002,(R Z1222 u32 32),(R Z1222 u32 32)⟩,(R u43 Z2223 43),Z3357⟩,⟨⟨Z565,(R (R (R Z5753 u32 32) u96 96) u102 102),Z565,Z565⟩,⟨(R u26 Z1428 26),(R Z7252 u92 92),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3679⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4340 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z934 u90 90),(R Z6562 u92 92),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1856,Z7501,Z1856,Z1856⟩,Z2674⟩,⟨⟨(R u65 Z239 65),(R (R Z4865 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1101,Z6908,Z1101,Z1101⟩,⟨Z2061,(R Z7739 u92 92),Z2061,Z2061⟩,(R u126 Z2983 126)⟩,⟨⟨Z391,(R (R (R Z5374 u32 32) u96 96) u102 102),Z391,Z391⟩,⟨Z1299,Z7073,Z1299,Z1299⟩,(R u43 Z2244 43),Z3452⟩,⟨⟨(R Z616 u92 92),(R (R Z5775 u32 32) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1495,(R Z7311 u16 16),Z1495,Z1495⟩,(R u113 Z2508 113),Z3724⟩⟩,⟨⟨⟨Z87,(R (R Z4562 u32 32) u96 96),Z87,Z87⟩,⟨Z995,Z6757,Z995,Z995⟩,⟨Z1885,Z7569,Z1885,Z1885⟩,(R u126 (R u118 Z2769 118) 126)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4992 u32 32) u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u118 Z1137 118),Z6940,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2093,Z7825,Z2093,Z2093⟩,Z3052⟩,⟨⟨(R u65 Z434 65),(R (R Z5467 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1318 26),(R (R Z7178 u16 16) u92 92),(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u107 Z2276 107),Z3505⟩,⟨⟨(R Z692 u16 16),Z5838,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u26 Z1536 26),(R Z7364 u16 16),(R u26 Z1536 26),(R u26 Z1536 26)⟩,(R u49 Z2526 49),Z3823⟩⟩,⟨⟨⟨Z156,(R Z4624 u102 102),Z156,Z156⟩,⟨Z1018,Z6801,Z1018,Z1018⟩,⟨(R Z1967 u54 54),Z7603,(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u127 Z2830 127)⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5148 u32 32) u78 78) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1161,Z6973,Z1161,Z1161⟩,Z2176,(R u126 Z3203 126)⟩,⟨⟨(R Z509 u90 90),(R Z5577 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1383,Z7216,Z1383,Z1383⟩,(R u109 Z2317 109),Z3578⟩,⟨⟨Z758,Z6094,Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7413 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2602 113),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6314,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1793 43),(R Z7447 u92 92),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2659⟩,⟨⟨Z192,(R (R (R Z4816 u32 32) u87 87) u96 96),Z192,Z192⟩,⟨Z1076,Z6863,Z1076,Z1076⟩,⟨Z2049,(R Z7688 u92 92),Z2049,Z2049⟩,Z2885⟩,⟨⟨(R Z379 u16 16),(R (R Z5272 u32 32) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1227 u32 32),Z7007,(R Z1227 u32 32),(R Z1227 u32 32)⟩,(R u107 Z2228 107),Z3392⟩,⟨⟨(R Z587 u16 16),(R (R Z5757 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,Z7263,Z1466,Z1466⟩,(R Z2457 u16 16),Z3684⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4392 u87 87) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z6653,Z982,Z982⟩,⟨Z1863,Z7510,Z1863,Z1863⟩,Z2678⟩,⟨⟨Z258,Z4872,Z258,Z258⟩,⟨Z1109,(R Z6919 u16 16),Z1109,Z1109⟩,⟨Z2065,(R Z7757 u92 92),Z2065,Z2065⟩,Z2999⟩,⟨⟨Z395,(R (R Z5378 u32 32) u96 96),Z395,Z395⟩,⟨(R Z1305 u90 90),Z7098,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2248 43),Z3460⟩,⟨⟨(R u45 Z625 45),(R (R Z5783 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1503,(R Z7326 u16 16),Z1503,Z1503⟩,(R u113 Z2512 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4569 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z6773 u16 16),Z999,Z999⟩,⟨Z1889,Z7576,Z1889,Z1889⟩,(R u126 (R u118 Z2778 118) 126)⟩,⟨⟨Z307,(R (R Z5014 u32 32) u96 96),Z307,Z307⟩,⟨Z1142,Z6950,Z1142,Z1142⟩,(R Z2097 u102 102),(R u64 Z3065 64)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5522 u32 32) u87 87) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1322 26),Z7189,(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u45 Z2297 45),Z3536⟩,⟨⟨Z696,Z5994,Z696,Z696⟩,⟨Z1572,(R Z7377 u16 16),Z1572,Z1572⟩,(R u113 Z2551 113),Z3830⟩⟩,⟨⟨⟨Z161,Z4676,Z161,Z161⟩,⟨Z1025,Z6812,Z1025,Z1025⟩,⟨Z2017,Z7624,Z2017,Z2017⟩,Z2847⟩,⟨⟨(R Z351 u87 87),(R (R (R Z5152 u32 32) u78 78) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1165,Z6980,Z1165,Z1165⟩,Z2200,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u43 Z519 43),(R (R Z5665 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1398,Z7227,Z1398,Z1398⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3598⟩,⟨⟨(R Z773 u111 111),(R Z6170 u16 16),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1744,Z7420,Z1744,Z1744⟩,(R u113 Z2612 113),(R Z4020 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4258 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z6410 u92 92),Z883,Z883⟩,⟨Z1833,Z7455,Z1833,Z1833⟩,Z2664⟩,⟨⟨(R u65 Z221 65),(R (R Z4839 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1091 u87 87),(R Z6885 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2053,(R Z7695 u92 92),Z2053,Z2053⟩,(R u113 Z2928 113)⟩,⟨⟨Z383,(R (R (R Z5330 u32 32) u87 87) u96 96),Z383,Z383⟩,⟨(R (R Z1248 u87 87) u96 96),Z7029,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u107 Z2233 107),Z3410⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5763 u32 32) u96 96) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1475,(R Z7294 u16 16),Z1475,Z1475⟩,(R Z2483 u111 111),Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4516 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z6719,Z986,Z986⟩,⟨Z1873,Z7531,Z1873,Z1873⟩,(R u49 Z2694 49)⟩,⟨⟨Z265,(R Z4880 u102 102),Z265,Z265⟩,⟨Z1126,(R Z6926 u16 16),Z1126,Z1126⟩,⟨Z2069,Z7776,Z2069,Z2069⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z399,Z5404,Z399,Z399⟩,⟨(R u26 Z1310 26),Z7137,(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u43 Z2252 43),Z3465⟩,⟨⟨(R u109 Z657 109),Z5797,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u125 125),(R Z7344 u16 16),(R Z1515 u125 125),(R Z1515 u125 125)⟩,(R u113 Z2517 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4574 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,Z6782,Z1003,Z1003⟩,⟨(R u109 Z1930 109),(R Z7590 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2793⟩,⟨⟨Z320,(R (R Z5018 u32 32) u96 96),Z320,Z320⟩,⟨Z1152,Z6962,Z1152,Z1152⟩,(R u45 (R u43 Z2103 43) 45),(R Z3099 u128 128)⟩,⟨⟨Z472,(R (R (R Z5544 u32 32) u87 87) u96 96),Z472,Z472⟩,⟨(R u26 Z1326 26),Z7193,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u45 Z2306 45),Z3547⟩,⟨⟨(R Z747 u16 16),Z6042,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1589,(R Z7390 u16 16),Z1589,Z1589⟩,(R u118 (R u113 Z2555 113) 118),Z3859⟩⟩,⟨⟨⟨Z174,(R (R (R Z4758 u32 32) u78 78) u96 96),Z174,Z174⟩,⟨Z1034,Z6823,Z1034,Z1034⟩,⟨Z2022,(R Z7643 u92 92),Z2022,Z2022⟩,(R u64 Z2857 64)⟩,⟨⟨Z356,(R (R Z5166 u78 78) u102 102),Z356,Z356⟩,⟨Z1173,Z6990,Z1173,Z1173⟩,Z2204,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u107 Z545 107),(R (R Z5669 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1411 u92 92),(R Z7238 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2333 45),Z3641⟩,⟨⟨Z808,(R Z6194 u92 92),Z808,Z808⟩,⟨Z1754,Z7425,Z1754,Z1754⟩,(R u113 Z2617 113),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4329 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z930 u90 90),Z6458,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1847,Z7477,Z1847,Z1847⟩,Z2670⟩,⟨⟨(R u65 Z231 65),(R (R Z4861 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1096,Z6892,Z1096,Z1096⟩,⟨Z2057,Z7725,Z2057,Z2057⟩,Z2960⟩,⟨⟨Z387,(R Z5335 u87 87),Z387,Z387⟩,⟨(R Z1253 u96 96),(R Z7056 u16 16),(R Z1253 u96 96),(R Z1253 u96 96)⟩,(R u107 Z2240 107),Z3436⟩,⟨⟨(R Z612 u92 92),(R (R Z5769 u32 32) u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1488,(R Z7301 u16 16),Z1488,Z1488⟩,(R u49 Z2490 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4554 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z991,Z6725,Z991,Z991⟩,⟨Z1880,Z7536,Z1880,Z1880⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4927 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1132,Z6935,Z1132,Z1132⟩,⟨Z2083,Z7784,Z2083,Z2083⟩,(R u107 Z3041 107)⟩,⟨⟨Z403,(R (R Z5454 u32 32) u96 96),Z403,Z403⟩,⟨(R u26 Z1314 26),Z7142,(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u107 Z2272 107),Z3495⟩,⟨⟨(R u109 Z664 109),(R Z5818 u102 102),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1519,(R (R Z7356 u16 16) u92 92),Z1519,Z1519⟩,(R u113 Z2521 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4592 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1007,Z6788,Z1007,Z1007⟩,⟨Z1956,Z7598,Z1956,Z1956⟩,(R u127 Z2815 127)⟩,⟨⟨Z331,(R (R (R Z5092 u32 32) u78 78) u96 96),Z331,Z331⟩,⟨Z1157,Z6968,Z1157,Z1157⟩,(R u109 (R u107 Z2140 107) 109),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z500,(R (R (R Z5548 u32 32) u87 87) u96 96),Z500,Z500⟩,⟨Z1360,Z7204,Z1360,Z1360⟩,(R u45 Z2311 45),Z3570⟩,⟨⟨Z752,(R Z6062 u92 92),Z752,Z752⟩,⟨(R u127 Z1617 127),Z7402,(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2575,Z3866⟩⟩,⟨⟨⟨Z180,(R Z4785 u87 87),Z180,Z180⟩,⟨(R Z1039 u92 92),(R Z6842 u92 92),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2032,Z7654,Z2032,Z2032⟩,(R u118 Z2867 118)⟩,⟨⟨Z363,(R (R (R Z5225 u32 32) u87 87) u96 96),Z363,Z363⟩,⟨Z1208,(R Z6995 u92 92),Z1208,Z1208⟩,(R u43 Z2213 43),Z3325⟩,⟨⟨(R u107 Z556 107),(R (R Z5711 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,(R Z7248 u92 92),Z1421,Z1421⟩,(R u109 Z2356 109),Z3656⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R Z6253 u16 16) u92 92),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R Z1778 u102 102),Z7432,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2645,(R (R Z4160 u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4200 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6302,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z7442,Z1784,Z1784⟩,Z2651⟩,⟨⟨Z188,Z4794,Z188,Z188⟩,⟨Z1057,Z6851,Z1057,Z1057⟩,⟨(R Z2046 u111 111),Z7668,(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u118 Z2878 118)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z5269 u32 32) u96 96) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1223 u32 32),Z7003,(R Z1223 u32 32),(R Z1223 u32 32)⟩,(R u43 Z2224 43),Z3359⟩,⟨⟨Z573,(R (R Z5754 u32 32) u96 96),Z573,Z573⟩,⟨(R u26 Z1429 26),(R Z7255 u92 92),(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u45 (R u43 Z2395 43) 45),Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4382 u32 32) u87 87) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z6574,Z941,Z941⟩,⟨Z1858,(R Z7502 u92 92),Z1858,Z1858⟩,Z2675⟩,⟨⟨Z244,(R Z4868 u102 102),Z244,Z244⟩,⟨Z1103,Z6911,Z1103,Z1103⟩,⟨Z2062,(R Z7748 u92 92),Z2062,Z2062⟩,(R u126 Z2984 126)⟩,⟨⟨Z392,(R (R Z5375 u32 32) u96 96),Z392,Z392⟩,⟨(R Z1301 u90 90),(R Z7085 u92 92),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u43 Z2245 43),Z3454⟩,⟨⟨(R Z617 u92 92),(R (R Z5776 u32 32) u96 96),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1497,(R Z7314 u16 16),Z1497,Z1497⟩,(R u113 Z2509 113),Z3733⟩⟩,⟨⟨⟨Z88,(R (R Z4564 u32 32) u96 96),Z88,Z88⟩,⟨Z996,Z6758,Z996,Z996⟩,⟨Z1886,Z7571,Z1886,Z1886⟩,(R u126 (R u118 Z2771 118) 126)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5002 u32 32) u96 96),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u118 Z1139 118),Z6941,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2094,Z7834,Z2094,Z2094⟩,Z3056⟩,⟨⟨(R u65 Z437 65),(R (R Z5468 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1319 26),(R Z7179 u16 16),(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u107 Z2277 107),Z3506⟩,⟨⟨(R Z693 u16 16),Z5843,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1543 u32 32) u62 62),(R Z7365 u16 16),(R (R Z1543 u32 32) u62 62),(R (R Z1543 u32 32) u62 62)⟩,(R u49 Z2532 49),Z3825⟩⟩,⟨⟨⟨Z158,(R Z4628 u102 102),Z158,Z158⟩,⟨Z1019,Z6806,Z1019,Z1019⟩,⟨(R Z1969 u54 54),Z7612,(R Z1969 u54 54),(R Z1969 u54 54)⟩,(R Z2836 u87 87)⟩,⟨⟨Z348,(R (R (R (R Z5149 u32 32) u78 78) u96 96) u102 102),Z348,Z348⟩,⟨Z1162,Z6975,Z1162,Z1162⟩,Z2177,(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5653 u32 32) u96 96),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1385,(R Z7217 u92 92),Z1385,Z1385⟩,(R u109 Z2322 109),Z3581⟩,⟨⟨Z764,Z6134,Z764,Z764⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7414,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2603 113),(R (R Z4010 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4224 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6326,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),(R Z7448 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2661⟩,⟨⟨Z193,(R Z4821 u87 87),Z193,Z193⟩,⟨Z1077,Z6869,Z1077,Z1077⟩,⟨Z2050,(R Z7690 u92 92),Z2050,Z2050⟩,(R Z2891 u128 128)⟩,⟨⟨Z380,(R (R Z5273 u32 32) u96 96),Z380,Z380⟩,⟨Z1239,Z7010,Z1239,Z1239⟩,(R u107 Z2229 107),Z3393⟩,⟨⟨(R Z588 u16 16),(R (R Z5758 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1467,Z7273,Z1467,Z1467⟩,Z2476,Z3686⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4474 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z983 u87 87),Z6713,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1864,(R Z7522 u92 92),Z1864,Z1864⟩,Z2679⟩,⟨⟨Z261,(R Z4876 u102 102),Z261,Z261⟩,⟨Z1112,(R Z6920 u16 16),Z1112,Z1112⟩,⟨Z2066,Z7770,Z2066,Z2066⟩,(R u43 Z3009 43)⟩,⟨⟨Z396,(R (R Z5379 u32 32) u96 96),Z396,Z396⟩,⟨Z1306,Z7109,Z1306,Z1306⟩,(R u43 Z2249 43),Z3462⟩,⟨⟨(R u45 Z628 45),(R Z5789 u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1506,(R Z7327 u16 16),Z1506,Z1506⟩,(R u113 Z2513 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4570 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,Z6779,Z1000,Z1000⟩,⟨Z1890,(R Z7578 u92 92),Z1890,Z1890⟩,(R u118 (R Z2783 u102 102) 118)⟩,⟨⟨Z308,(R (R Z5015 u32 32) u96 96),Z308,Z308⟩,⟨Z1149,Z6959,Z1149,Z1149⟩,(R Z2098 u102 102),Z3067⟩,⟨⟨Z455,(R (R (R Z5532 u32 32) u87 87) u96 96),Z455,Z455⟩,⟨(R u26 Z1323 26),Z7190,(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u45 Z2299 45),Z3540⟩,⟨⟨(R Z697 u16 16),Z6006,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1583,(R Z7383 u16 16),Z1583,Z1583⟩,(R u113 Z2552 113),Z3854⟩⟩,⟨⟨⟨Z164,Z4680,Z164,Z164⟩,⟨Z1027,Z6813,Z1027,Z1027⟩,⟨Z2018,(R Z7633 u92 92),Z2018,Z2018⟩,(R u64 Z2848 64)⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5153 u32 32) u78 78) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1166,(R Z6982 u92 92),Z1166,Z1166⟩,Z2201,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u43 Z522 43),(R (R Z5666 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1403,(R Z7228 u92 92),Z1403,Z1403⟩,Z2329,Z3613⟩,⟨⟨(R Z774 u111 111),Z6174,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1745,Z7421,Z1745,Z1745⟩,(R u113 Z2613 113),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4274 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,Z6414,Z906,Z906⟩,⟨Z1837,Z7456,Z1837,Z1837⟩,Z2665⟩,⟨⟨(R u65 Z225 65),(R (R Z4849 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1093,Z6886,Z1093,Z1093⟩,⟨Z2054,Z7703,Z2054,Z2054⟩,(R u113 Z2934 113)⟩,⟨⟨Z384,(R (R Z5332 u87 87) u102 102),Z384,Z384⟩,⟨(R (R Z1249 u87 87) u96 96),Z7041,(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,(R u107 Z2234 107),Z3432⟩,⟨⟨Z592,(R (R (R Z5764 u32 32) u96 96) u102 102),Z592,Z592⟩,⟨Z1477,(R Z7296 u16 16),Z1477,Z1477⟩,(R (R Z2484 u111 111) u128 128),Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4520,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u87 87),(R Z6721 u92 92),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z7532,Z1875,Z1875⟩,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨Z267,Z4885,Z267,Z267⟩,⟨(R u118 Z1128 118),(R Z6927 u16 16),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2080,Z7777,Z2080,Z2080⟩,(R u107 Z3033 107)⟩,⟨⟨Z400,Z5408,Z400,Z400⟩,⟨(R u26 Z1311 26),Z7138,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u107 Z2269 107),Z3467⟩,⟨⟨(R u109 Z659 109),Z5798,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u125 125),(R Z7347 u16 16),(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R u113 Z2518 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4576 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,Z6784,Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R Z7592 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2797⟩,⟨⟨Z323,Z5023,Z323,Z323⟩,⟨Z1153,Z6964,Z1153,Z1153⟩,(R u45 (R u43 Z2115 43) 45),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u26 Z475 26),(R (R (R Z5545 u32 32) u87 87) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1327 26),Z7196,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2308 45),Z3550⟩,⟨⟨(R Z748 u16 16),Z6054,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,Z7398,Z1610,Z1610⟩,(R u113 Z2556 113),Z3860⟩⟩,⟨⟨⟨Z175,(R Z4765 u78 78),Z175,Z175⟩,⟨(R Z1036 u92 92),Z6824,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2025,(R Z7647 u92 92),Z2025,Z2025⟩,(R u64 Z2858 64)⟩,⟨⟨Z357,(R (R Z5169 u78 78) u102 102),Z357,Z357⟩,⟨Z1204,(R Z6992 u92 92),Z1204,Z1204⟩,Z2206,(R u64 Z3281 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z5708 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1415 26),Z7239,(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u45 Z2334 45),Z3652⟩,⟨⟨Z810,Z6198,Z810,Z810⟩,⟨Z1771,Z7427,Z1771,Z1771⟩,Z2626,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4330 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z931 u90 90),(R Z6494 u92 92),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1849,Z7481,Z1849,Z1849⟩,Z2671⟩,⟨⟨(R u65 Z232 65),(R (R Z4862 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1097,Z6902,Z1097,Z1097⟩,⟨Z2058,(R Z7735 u92 92),Z2058,Z2058⟩,(R u26 Z2962 26)⟩,⟨⟨Z388,(R (R Z5353 u32 32) u96 96),Z388,Z388⟩,⟨Z1254,(R Z7059 u16 16),Z1254,Z1254⟩,(R (R u107 Z2241 107) u111 111),Z3437⟩,⟨⟨Z613,(R (R Z5770 u32 32) u96 96),Z613,Z613⟩,⟨Z1489,(R Z7302 u16 16),Z1489,Z1489⟩,(R u49 Z2505 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4556 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,Z6726,Z992,Z992⟩,⟨Z1882,Z7537,Z1882,Z1882⟩,(R u113 Z2720 113)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4942 u32 32) u96 96),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1133,(R Z6936 u92 92),Z1133,Z1133⟩,⟨Z2084,Z7788,Z2084,Z2084⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z404,(R (R Z5464 u32 32) u96 96),Z404,Z404⟩,⟨(R u26 Z1315 26),Z7164,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u107 Z2273 107),Z3496⟩,⟨⟨(R Z665 u78 78),(R Z5819 u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u26 Z1524 26),(R (R Z7357 u16 16) u92 92),(R u26 Z1524 26),(R u26 Z1524 26)⟩,Z2522,Z3795⟩⟩,⟨⟨⟨Z139,Z4596,Z139,Z139⟩,⟨Z1008,Z6794,Z1008,Z1008⟩,⟨(R Z1964 u54 54),Z7599,(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u127 Z2818 127)⟩,⟨⟨Z333,(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),Z333,Z333⟩,⟨Z1158,Z6969,Z1158,Z1158⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5555 u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1367,(R Z7205 u92 92),Z1367,Z1367⟩,(R u45 Z2312 45),Z3572⟩,⟨⟨Z753,Z6066,Z753,Z753⟩,⟨(R (R Z1619 u87 87) u96 96),Z7406,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u49 Z2576 49),Z3868⟩⟩,⟨⟨⟨Z184,(R (R Z4789 u32 32) u96 96),Z184,Z184⟩,⟨(R Z1040 u92 92),(R Z6843 u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2038,Z7655,Z2038,Z2038⟩,(R u118 Z2869 118)⟩,⟨⟨Z365,(R (R Z5248 u32 32) u96 96),Z365,Z365⟩,⟨Z1211,(R Z6996 u92 92),Z1211,Z1211⟩,(R u43 Z2214 43),Z3337⟩,⟨⟨(R u107 Z557 107),(R (R Z5712 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1422,(R Z7249 u92 92),Z1422,Z1422⟩,(R u126 (R u109 Z2358 109) 126),Z3671⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z6254 u16 16) u92 92),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1779 u102 102),(R Z7434 u92 92),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2646,(R Z4166 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4214 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6306,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),(R Z7444 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2653⟩,⟨⟨Z189,Z4795,Z189,Z189⟩,⟨Z1063,Z6853,Z1063,Z1063⟩,⟨(R Z2047 u111 111),Z7673,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u118 Z2879 118)⟩,⟨⟨(R Z377 u16 16),(R (R Z5270 u32 32) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1224,Z7004,Z1224,Z1224⟩,(R u43 Z2225 43),Z3375⟩,⟨⟨Z579,(R (R Z5755 u32 32) u96 96),Z579,Z579⟩,⟨Z1433,Z7258,Z1433,Z1433⟩,Z2435,Z3682⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4384 u32 32) u87 87) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,Z6582,Z959,Z959⟩,⟨Z1859,Z7503,Z1859,Z1859⟩,Z2676⟩,⟨⟨Z247,Z4869,Z247,Z247⟩,⟨Z1106,Z6915,Z1106,Z1106⟩,⟨Z2063,(R Z7752 u92 92),Z2063,Z2063⟩,(R u126 Z2989 126)⟩,⟨⟨Z393,(R (R Z5376 u32 32) u96 96),Z393,Z393⟩,⟨(R Z1302 u90 90),Z7086,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u43 Z2246 43),Z3455⟩,⟨⟨Z618,(R (R Z5779 u32 32) u96 96),Z618,Z618⟩,⟨Z1498,(R Z7320 u16 16),Z1498,Z1498⟩,(R u113 Z2510 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4566 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R Z6767 u16 16),Z997,Z997⟩,⟨Z1887,Z7572,Z1887,Z1887⟩,(R u118 Z2773 118)⟩,⟨⟨Z300,(R (R Z5012 u32 32) u96 96),Z300,Z300⟩,⟨(R u118 Z1140 118),Z6943,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2095,(R u64 Z3059 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5469 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1320 26),(R Z7182 u16 16),(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R u107 Z2278 107),Z3517⟩,⟨⟨(R Z694 u16 16),Z5863,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 Z1554 126),(R Z7367 u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u118 (R u113 Z2549 113) 118),Z3826⟩⟩,⟨⟨⟨Z159,(R Z4634 u102 102),Z159,Z159⟩,⟨Z1021,Z6809,Z1021,Z1021⟩,⟨Z1996,Z7613,Z1996,Z1996⟩,Z2840⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5150 u32 32) u78 78) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1163,Z6977,Z1163,Z1163⟩,Z2178,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5663 u32 32) u96 96),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1386,Z7218,Z1386,Z1386⟩,(R u109 Z2324 109),Z3589⟩,⟨⟨Z767,Z6149,Z767,Z767⟩,⟨Z1731,Z7417,Z1731,Z1731⟩,(R u113 Z2604 113),(R (R Z4012 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z6342,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),(R Z7451 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2662⟩,⟨⟨(R u1 Z195 1),(R Z4822 u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1089 u87 87),Z6871,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2051,(R Z7691 u92 92),Z2051,Z2051⟩,Z2893⟩,⟨⟨Z381,(R (R Z5274 u32 32) u96 96),Z381,Z381⟩,⟨Z1243,Z7016,Z1243,Z1243⟩,(R u107 Z2230 107),Z3395⟩,⟨⟨Z589,(R (R (R Z5761 u32 32) u96 96) u102 102),Z589,Z589⟩,⟨Z1471,Z7278,Z1471,Z1471⟩,Z2479,Z3688⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4476 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u87 87),(R Z6715 u16 16),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1866,(R Z7525 u92 92),Z1866,Z1866⟩,Z2680⟩,⟨⟨Z262,(R Z4878 u102 102),Z262,Z262⟩,⟨Z1124,(R (R Z6922 u16 16) u92 92),Z1124,Z1124⟩,⟨Z2067,Z7771,Z2067,Z2067⟩,(R Z3021 u63 63)⟩,⟨⟨Z397,Z5386,Z397,Z397⟩,⟨(R u26 Z1308 26),(R Z7128 u92 92),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u43 Z2250 43),Z3463⟩,⟨⟨(R u45 Z631 45),(R Z5791 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1509,(R Z7334 u16 16),Z1509,Z1509⟩,(R u113 Z2515 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4571 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z6780,Z1001,Z1001⟩,⟨(R u45 Z1892 45),Z7586,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2787⟩,⟨⟨Z309,(R (R Z5016 u32 32) u96 96),Z309,Z309⟩,⟨Z1150,Z6960,Z1150,Z1150⟩,(R Z2099 u102 102),(R u64 Z3070 64)⟩,⟨⟨Z459,(R (R (R Z5542 u32 32) u87 87) u96 96),Z459,Z459⟩,⟨(R u26 Z1324 26),Z7191,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2300 45),Z3545⟩,⟨⟨Z724,Z6034,Z724,Z724⟩,⟨Z1584,(R Z7386 u16 16),Z1584,Z1584⟩,(R u118 (R u113 Z2553 113) 118),Z3855⟩⟩,⟨⟨⟨Z172,Z4696,Z172,Z172⟩,⟨Z1028,Z6820,Z1028,Z1028⟩,⟨Z2020,Z7634,Z2020,Z2020⟩,(R u64 Z2849 64)⟩,⟨⟨Z353,(R (R (R Z5154 u32 32) u78 78) u96 96),Z353,Z353⟩,⟨Z1167,Z6983,Z1167,Z1167⟩,Z2202,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u43 Z531 43),(R (R Z5667 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1404,Z7229,Z1404,Z1404⟩,(R u45 Z2330 45),Z3620⟩,⟨⟨(R Z775 u111 111),Z6182,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1746,Z7423,Z1746,Z1746⟩,(R u113 Z2614 113),(R (R Z4082 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4276 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z6429,Z921,Z921⟩,⟨Z1840,Z7458,Z1840,Z1840⟩,Z2666⟩,⟨⟨(R u65 Z226 65),(R (R Z4859 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1094 u87 87),Z6888,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2055,Z7713,Z2055,Z2055⟩,(R Z2942 u125 125)⟩,⟨⟨Z385,(R Z5333 u87 87),Z385,Z385⟩,⟨(R (R Z1251 u87 87) u96 96),Z7042,(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u107 Z2238 107),Z3433⟩,⟨⟨Z593,(R (R (R Z5765 u32 32) u96 96) u102 102),Z593,Z593⟩,⟨Z1479,(R (R Z7297 u16 16) u92 92),Z1479,Z1479⟩,(R (R Z2485 u111 111) u128 128),Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4524 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z6722,Z989,Z989⟩,⟨Z1876,Z7533,Z1876,Z1876⟩,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨Z270,Z4894,Z270,Z270⟩,⟨(R u118 Z1130 118),Z6933,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2081,Z7779,Z2081,Z2081⟩,(R u107 Z3035 107)⟩,⟨⟨Z401,(R (R (R Z5421 u32 32) u87 87) u96 96),Z401,Z401⟩,⟨(R u26 Z1312 26),Z7139,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u107 Z2270 107),Z3489⟩,⟨⟨(R u109 Z660 109),Z5803,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u125 125),(R Z7351 u16 16),(R Z1517 u125 125),(R Z1517 u125 125)⟩,(R u113 Z2519 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4578 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z6786,Z1005,Z1005⟩,⟨(R Z1939 u102 102),(R Z7595 u92 92),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2809 u63 63)⟩,⟨⟨Z328,(R (R (R Z5063 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1154,Z6965,Z1154,Z1154⟩,(R u109 (R u107 Z2129 107) 109),(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5546 u32 32) u87 87) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1330 26),Z7200,(R u26 Z1330 26),(R u26 Z1330 26)⟩,(R u45 Z2309 45),Z3564⟩,⟨⟨(R Z749 u16 16),Z6058,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u127 Z1611 127),Z7399,(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2557 113),Z3861⟩⟩,⟨⟨⟨Z178,Z4768,Z178,Z178⟩,⟨(R Z1037 u92 92),Z6833,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2026,(R Z7650 u92 92),Z2026,Z2026⟩,(R u64 Z2860 64)⟩,⟨⟨Z359,(R (R Z5198 u32 32) u96 96),Z359,Z359⟩,⟨Z1205,(R Z6993 u92 92),Z1205,Z1205⟩,(R u43 Z2211 43),Z3318⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5709 u32 32) u96 96) u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1416 26),Z7242,(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u45 Z2336 45),Z3653⟩,⟨⟨Z812,Z6206,Z812,Z812⟩,⟨Z1772,Z7428,Z1772,Z1772⟩,Z2628,(R (R (R Z4150 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4331 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z6526,Z932,Z932⟩,⟨Z1850,Z7489,Z1850,Z1850⟩,Z2672⟩,⟨⟨(R u65 Z233 65),(R (R Z4863 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1098,Z6906,Z1098,Z1098⟩,⟨Z2059,(R Z7736 u92 92),Z2059,Z2059⟩,(R u126 Z2973 126)⟩,⟨⟨Z389,(R (R Z5363 u32 32) u96 96),Z389,Z389⟩,⟨(R u26 Z1255 26),(R Z7062 u16 16),(R u26 Z1255 26),(R u26 Z1255 26)⟩,Z2242,Z3439⟩,⟨⟨(R Z614 u92 92),(R (R Z5771 u32 32) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1493,(R Z7305 u16 16),Z1493,Z1493⟩,(R u113 Z2506 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4558 u32 32) u96 96) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,(R Z6732 u16 16),Z993,Z993⟩,⟨Z1883,Z7567,Z1883,Z1883⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z296 u102 102),(R (R Z4956 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u118 Z1134 118),Z6937,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2085,Z7789,Z2085,Z2085⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z405,(R (R (R Z5465 u32 32) u96 96) u102 102),Z405,Z405⟩,⟨(R u26 Z1316 26),(R Z7173 u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u107 Z2274 107),Z3498⟩,⟨⟨Z679,(R Z5828 u102 102),Z679,Z679⟩,⟨(R u26 Z1525 26),(R (R Z7360 u16 16) u92 92),(R u26 Z1525 26),(R u26 Z1525 26)⟩,(R u49 Z2524 49),Z3799⟩⟩,⟨⟨⟨Z141,Z4600,Z141,Z141⟩,⟨Z1009,Z6797,Z1009,Z1009⟩,⟨Z1965,Z7600,Z1965,Z1965⟩,(R u127 Z2821 127)⟩,⟨⟨Z335,(R (R (R Z5128 u32 32) u78 78) u96 96),Z335,Z335⟩,⟨Z1159,Z6971,Z1159,Z1159⟩,Z2155,(R u126 (R u118 Z3201 118) 126)⟩,⟨⟨(R Z507 u78 78),(R (R Z5562 u87 87) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,Z7206,Z1381,Z1381⟩,(R u109 Z2314 109),Z3574⟩,⟨⟨Z755,Z6074,Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7411,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2579 49),Z3875⟩⟩,⟨⟨⟨Z185,Z4790,Z185,Z185⟩,⟨(R Z1041 u92 92),Z6848,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2041,Z7657,Z2041,Z2041⟩,(R u118 Z2870 118)⟩,⟨⟨Z366,(R (R Z5258 u32 32) u96 96),Z366,Z366⟩,⟨Z1217,(R Z6999 u92 92),Z1217,Z1217⟩,(R u43 Z2217 43),Z3339⟩,⟨⟨(R u107 Z558 107),(R (R Z5713 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1423,(R Z7250 u92 92),Z1423,Z1423⟩,(R u126 (R u109 Z2361 109) 126),Z3672⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z6258 u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R Z1780 u102 102),Z7435,(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2647,(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4216 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z6310 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1792 43),(R Z7446 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2654⟩,⟨⟨Z191,(R (R Z4803 u32 32) u96 96),Z191,Z191⟩,⟨Z1065,Z6857,Z1065,Z1065⟩,⟨(R Z2048 u111 111),Z7679,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u118 Z2882 118)⟩,⟨⟨(R Z378 u16 16),(R (R Z5271 u32 32) u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1226 u32 32),Z7006,(R Z1226 u32 32),(R Z1226 u32 32)⟩,(R u107 Z2226 107),Z3388⟩,⟨⟨(R Z586 u16 16),(R (R Z5756 u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1438 u32 32),Z7259,(R Z1438 u32 32),(R Z1438 u32 32)⟩,(R u64 Z2452 64),Z3683⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4388 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z6594,Z971,Z971⟩,⟨Z1862,Z7507,Z1862,Z1862⟩,Z2677⟩,⟨⟨Z256,Z4871,Z256,Z256⟩,⟨Z1107,(R Z6917 u16 16),Z1107,Z1107⟩,⟨Z2064,(R Z7754 u92 92),Z2064,Z2064⟩,(R Z2996 u90 90)⟩,⟨⟨Z394,(R (R Z5377 u32 32) u96 96),Z394,Z394⟩,⟨(R Z1304 u90 90),Z7095,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2247 43),Z3458⟩,⟨⟨(R u45 Z622 45),(R (R Z5780 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1500,(R Z7323 u16 16),Z1500,Z1500⟩,(R u113 Z2511 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4568 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,(R Z6770 u16 16),Z998,Z998⟩,⟨Z1888,Z7573,Z1888,Z1888⟩,(R u126 (R u118 Z2775 118) 126)⟩,⟨⟨Z304,(R (R (R Z5013 u32 32) u96 96) u102 102),Z304,Z304⟩,⟨(R u118 Z1141 118),Z6944,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z2096 u102 102),(R u64 Z3063 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5470 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1321 26),(R Z7186 u16 16),(R u26 Z1321 26),(R u26 Z1321 26)⟩,Z2294,Z3519⟩,⟨⟨(R Z695 u16 16),(R Z5966 u16 16),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R Z7368 u16 16),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,(R u113 Z2550 113),Z3829⟩⟩,⟨⟨⟨Z160,(R Z4636 u102 102),Z160,Z160⟩,⟨Z1022,Z6811,Z1022,Z1022⟩,⟨Z2006,Z7618,Z2006,Z2006⟩,(R u64 Z2845 64)⟩,⟨⟨(R Z350 u87 87),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1164,Z6979,Z1164,Z1164⟩,Z2179,(R u127 Z3255 127)⟩,⟨⟨Z512,(R (R (R Z5664 u32 32) u96 96) u102 102),Z512,Z512⟩,⟨Z1397,Z7225,Z1397,Z1397⟩,(R u109 Z2326 109),Z3591⟩,⟨⟨(R Z772 u111 111),Z6150,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1742,Z7418,Z1742,Z1742⟩,(R u113 Z2605 113),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4240,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6366,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z7454,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2663⟩,⟨⟨(R u1 Z200 1),(R Z4823 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1090 u87 87),Z6872,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2052,(R Z7692 u92 92),Z2052,Z2052⟩,(R u49 Z2904 49)⟩,⟨⟨Z382,(R (R Z5317 u32 32) u96 96),Z382,Z382⟩,⟨Z1246,Z7022,Z1246,Z1246⟩,(R u107 Z2232 107),Z3399⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5762 u32 32) u96 96) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1474,Z7281,Z1474,Z1474⟩,(R (R Z2482 u111 111) u128 128),Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4514 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z985 u87 87),Z6718,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,(R Z7526 u92 92),Z1869,Z1869⟩,Z2681⟩,⟨⟨Z263,(R Z4879 u102 102),Z263,Z263⟩,⟨(R u118 Z1125 118),(R Z6923 u16 16),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2068,Z7773,Z2068,Z2068⟩,(R u107 Z3028 107)⟩,⟨⟨Z398,(R Z5393 u102 102),Z398,Z398⟩,⟨(R u26 Z1309 26),(R Z7132 u92 92),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u43 Z2251 43),Z3464⟩,⟨⟨(R u45 Z634 45),(R Z5792 u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u125 125),(R (R Z7343 u16 16) u92 92),(R Z1514 u125 125),(R Z1514 u125 125)⟩,(R u113 Z2516 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4572 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z6781,Z1002,Z1002⟩,⟨(R u45 Z1898 45),(R Z7588 u92 92),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2790⟩,⟨⟨Z310,(R (R Z5017 u32 32) u96 96),Z310,Z310⟩,⟨Z1151,(R Z6961 u92 92),Z1151,Z1151⟩,(R Z2101 u102 102),Z3076⟩,⟨⟨(R u26 Z471 26),(R (R (R (R Z5543 u32 32) u87 87) u96 96) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1325 26),(R Z7192 u92 92),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u45 Z2301 45),Z3546⟩,⟨⟨(R Z746 u16 16),(R Z6038 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1586,(R Z7389 u16 16),Z1586,Z1586⟩,(R u118 (R u113 Z2554 113) 118),Z3858⟩⟩,⟨⟨⟨Z173,(R (R Z4741 u32 32) u96 96),Z173,Z173⟩,⟨Z1031,Z6822,Z1031,Z1031⟩,⟨Z2021,Z7641,Z2021,Z2021⟩,Z2850⟩,⟨⟨Z354,(R Z5158 u78 78),Z354,Z354⟩,⟨Z1172,Z6987,Z1172,Z1172⟩,Z2203,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u107 Z542 107),(R (R Z5668 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1410 u92 92),Z7236,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2331 45),Z3632⟩,⟨⟨(R Z776 u111 111),Z6190,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1753,(R Z7424 u92 92),Z1753,Z1753⟩,(R u113 Z2616 113),(R (R Z4084 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4300,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,Z6442,Z922,Z922⟩,⟨Z1841,Z7459,Z1841,Z1841⟩,Z2669⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4860 u32 32) u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1095,Z6889,Z1095,Z1095⟩,⟨Z2056,Z7718,Z2056,Z2056⟩,Z2946⟩,⟨⟨Z386,(R Z5334 u87 87),Z386,Z386⟩,⟨(R (R Z1252 u87 87) u96 96),(R Z7043 u92 92),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,(R u107 Z2239 107),Z3434⟩,⟨⟨Z602,(R (R Z5768 u32 32) u96 96),Z602,Z602⟩,⟨Z1487,(R Z7298 u16 16),Z1487,Z1487⟩,(R (R Z2486 u111 111) u128 128),Z3713⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,Z6724,Z990,Z990⟩,⟨Z1877,Z7534,Z1877,Z1877⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨Z285,(R (R (R Z4911 u32 32) u78 78) u96 96),Z285,Z285⟩,⟨(R u118 Z1131 118),Z6934,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2082,Z7782,Z2082,Z2082⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z402,(R (R Z5444 u32 32) u96 96),Z402,Z402⟩,⟨(R u26 Z1313 26),Z7140,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u107 Z2271 107),Z3491⟩,⟨⟨(R u109 Z663 109),Z5807,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1518 u125 125),(R (R Z7353 u16 16) u92 92),(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u113 Z2520 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4580 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1006,Z6787,Z1006,Z1006⟩,⟨Z1950,Z7597,Z1950,Z1950⟩,(R Z2813 u63 63)⟩,⟨⟨Z330,(R (R (R Z5078 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1155,Z6966,Z1155,Z1155⟩,(R u109 (R u107 Z2139 107) 109),(R Z3102 u92 92)⟩,⟨⟨Z489,(R (R (R Z5547 u32 32) u87 87) u96 96),Z489,Z489⟩,⟨(R u26 Z1333 26),Z7203,(R u26 Z1333 26),(R u26 Z1333 26)⟩,(R u45 Z2310 45),Z3569⟩,⟨⟨Z750,(R Z6061 u92 92),Z750,Z750⟩,⟨(R u127 Z1614 127),(R Z7401 u92 92),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2558 113),Z3864⟩⟩,⟨⟨⟨Z179,(R (R Z4774 u32 32) u96 96),Z179,Z179⟩,⟨Z1038,(R Z6839 u92 92),Z1038,Z1038⟩,⟨Z2028,Z7653,Z2028,Z2028⟩,(R Z2863 u54 54)⟩,⟨⟨Z360,(R (R Z5212 u32 32) u96 96),Z360,Z360⟩,⟨Z1207,(R Z6994 u92 92),Z1207,Z1207⟩,(R u43 Z2212 43),Z3322⟩,⟨⟨(R u107 Z551 107),(R (R Z5710 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1417 26),Z7246,(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u45 Z2338 45),Z3654⟩,⟨⟨Z821,Z6226,Z821,Z821⟩,⟨Z1773,Z7429,Z1773,Z1773⟩,Z2640,(R (R (R Z4152 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4332 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u90 90),(R Z6534 u92 92),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1853,Z7492,Z1853,Z1853⟩,Z2673⟩,⟨⟨(R u65 Z237 65),(R (R Z4864 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1100,(R Z6907 u92 92),Z1100,Z1100⟩,⟨Z2060,(R Z7738 u92 92),Z2060,Z2060⟩,(R u126 Z2978 126)⟩,⟨⟨Z390,(R (R Z5373 u32 32) u96 96),Z390,Z390⟩,⟨Z1296,(R Z7063 u16 16),Z1296,Z1296⟩,(R u43 Z2243 43),Z3451⟩,⟨⟨(R Z615 u92 92),(R (R Z5774 u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1494,(R Z7308 u16 16),Z1494,Z1494⟩,(R u113 Z2507 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4560 u32 32) u96 96) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z994,Z6739,Z994,Z994⟩,⟨Z1884,(R Z7568 u92 92),Z1884,Z1884⟩,(R u126 (R u118 Z2762 118) 126)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R Z4969 u32 32) u87 87) u96 96),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u118 Z1136 118),Z6939,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2092,Z7818,Z2092,Z2092⟩,(R u107 Z3045 107)⟩,⟨⟨Z429,(R (R Z5466 u32 32) u96 96),Z429,Z429⟩,⟨(R u26 Z1317 26),(R Z7177 u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u107 Z2275 107),Z3501⟩,⟨⟨Z688,(R Z5832 u102 102),Z688,Z688⟩,⟨Z1527,(R Z7363 u16 16),Z1527,Z1527⟩,(R u49 Z2525 49),Z3800⟩⟩,⟨⟨⟨Z150,Z4608,Z150,Z150⟩,⟨Z1016,Z6800,Z1016,Z1016⟩,⟨(R Z1966 u54 54),Z7602,(R Z1966 u54 54),(R Z1966 u54 54)⟩,(R u127 Z2827 127)⟩,⟨⟨Z344,(R (R (R Z5138 u32 32) u78 78) u96 96),Z344,Z344⟩,⟨Z1160,(R Z6972 u92 92),Z1160,Z1160⟩,Z2175,(R u126 (R u118 Z3202 118) 126)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5568 u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1382,Z7215,Z1382,Z1382⟩,(R u109 Z2315 109),Z3575⟩,⟨⟨Z756,Z6078,Z756,Z756⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7412,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2588 49),Z3881⟩⟩,⟨⟨⟨Z186,(R Z4791 u102 102),Z186,Z186⟩,⟨Z1044,Z6849,Z1044,Z1044⟩,⟨(R Z2043 u111 111),Z7658,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2872⟩,⟨⟨Z369,Z5265,Z369,Z369⟩,⟨Z1220,Z7001,Z1220,Z1220⟩,(R u43 Z2222 43),Z3351⟩,⟨⟨Z559,(R (R Z5714 u32 32) u96 96),Z559,Z559⟩,⟨(R u26 Z1427 26),(R Z7251 u92 92),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3675⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z6262 u16 16),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1781,Z7437,Z1781,Z1781⟩,Z2648,(R Z4172 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26204 ok26204)
