import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s32650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1153051258388316202) (lf 57349)) (node (lf 12550660251) (lf 9371630615761105649680) (lf 12550660251) (lf 12550660251)) (node (lf 1581215) (lf 139650057355316) (lf 1581215) (lf 1581215)) (node (lf 1728667) (lf 1099000917779185732) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143287027277828) (lf 3342661) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1035927981061849222) (lf 864774695634042904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 8265042163909842763828) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 6493992581253686394892) (lf 1597603) (lf 1597603))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071953479747289230) (lf 819741997224149020) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707800064226900869260) (lf 1004380791356112904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 1098966279941685268) (lf 15906726061) (lf 15906726061))) (node (node (lf 83418980840614172431630340) (lf 954870333990141982) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639155) (lf 1008919572671741980) (lf 12416639155) (lf 12416639155)) (node (lf 134704470204565) (lf 101165807951928) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825560) (lf 1062963872007028816) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1204363) (lf 3490079) (lf 1153055656971763762) (lf 1204363)) (node (lf 8191075032088930599054) (lf 7526983229984559317008) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 175926222979120) (lf 109964048269376) (lf 175926222979120) (lf 175926222979120)) (node (lf 1810645) (lf 7674512142180183867400) (lf 1810645) (lf 1810645))) (node (node (lf 2885804043) (lf 3375445) (lf 2885804043) (lf 2885804043)) (node (lf 3020251173) (lf 98966247473176) (lf 3020251173) (lf 3020251173)) (node (lf 128106595131529) (lf 7822284278442500816950) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 9002776796880513089548) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175837705) (lf 900827137522073616) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 14227767324) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712209) (lf 1004384090159480844) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 9002839851673342902292) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 13691543628) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 7822194193255813709854) (lf 4362543157) (lf 4362543157)) (node (lf 2023641) (lf 950357388916310052) (lf 2023641) (lf 2023641)) (node (lf 17249034477) (lf 1153014974101405732) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 1153051260938453072) (lf 4630814725)) (node (lf 1008911880453030032) (lf 6715425569931664982032) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663171) (lf 123159127523406) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 7674611221371986198536) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 7822230218754297856024) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 7600977394952135344186) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 9002947933666353479692) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697043081) (lf 1008913529116033048) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557187621) (lf 1144013269854748700) (lf 3557187621) (lf 3557187621)) (node (lf 5436448785) (lf 1099000914021089292) (lf 5436448785) (lf 5436448785)) (node (lf 8255348851) (lf 1071946882005975076) (lf 8255348851) (lf 8255348851))) (node (node (lf 6715326495144419672198) (lf 878304194132918326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8254873651) (lf 9371765731446508404766) (lf 8254873651) (lf 8254873651)) (node (lf 794713) (lf 1004399485335765034) (lf 794713) (lf 794713)) (node (lf 17249067247) (lf 9002839860469435924516) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 2617434119) (lf 3178813) (lf 2617434119) (lf 2617434119)) (node (lf 125906229502117) (lf 7379562399781945344016) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 1153051256106614792) (lf 876647) (lf 876647))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879669903) (lf 7379562404179991855128) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323595) (lf 8265069192104676802624) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 7231916388498450808846) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 123151745048604) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 900825483422728220) (lf 99517816152213) (lf 99517816152213)) (node (lf 941365585509941392) (lf 950349691261059092) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 828759099197292592) (lf 16443547829) (lf 16443547829))) (node (node (lf 119307280490633) (lf 1008913531800387648) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959791645) (lf 9371954882630858309662) (lf 3959791645) (lf 3959791645)) (node (lf 1007699) (lf 140751649718314) (lf 1007699) (lf 1007699)) (node (lf 3178761) (lf 6789194546121779052586) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3424537) (lf 1153022671488221232) (lf 155655)) (node (lf 1946329101) (lf 819734300642738192) (lf 1946329101) (lf 1946329101)) (node (lf 12550856863) (lf 112162400469046) (lf 12550856863) (lf 12550856863)) (node (lf 9224371956932425629850) (lf 140752455336016) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432581) (lf 3424585) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 1008889885857382424) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874309) (lf 9371873829932193398836) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 8707601870102859120652) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3408255) (lf 10671480967) (lf 10671480967)) (node (lf 4362477585) (lf 918821190502694940) (lf 4362477585) (lf 4362477585)) (node (lf 61028197523471) (lf 950352988990685192) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 6789140490831622602772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108257235091) (lf 12080930868) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639127) (lf 1144037459110920220) (lf 12416639127) (lf 12416639127)) (node (lf 9003002017000365523092) (lf 127557510103144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693417238545760312) (lf 1071986464424575084) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1597587) (lf 3227941) (lf 8781587028970692018232) (lf 1597587)) (node (lf 106113677910161) (lf 94567664025616) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953460897) (lf 123158187999296) (lf 12953460897) (lf 12953460897)) (node (lf 778319) (lf 936836692550746120) (lf 778319) (lf 778319))) (node (node (lf 10403029131) (lf 3539285) (lf 10403029131) (lf 10403029131)) (node (lf 7315234859) (lf 109961363914776) (lf 7315234859) (lf 7315234859)) (node (lf 8560226109437932765320) (lf 9371846809433940754486) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 7674638245168773726220) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605750796) (lf 734173610880778264) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602945179827) (lf 819749693805658140) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523155985) (lf 1004393985764278284) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449944145) (lf 1153035863748902932) (lf 7449944145) (lf 7449944145))) (node (node (lf 2080563219) (lf 15033983072) (lf 2080563219) (lf 2080563219)) (node (lf 106115288719541) (lf 7379508364282998194206) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728663) (lf 140752454975524) (lf 1728663) (lf 1728663)) (node (lf 1153058959936815324) (lf 8560081973902582349860) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 7600869285471334072336) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 7674647250169005228040) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017453136398098436) (lf 3260771) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 7379517368183718068248) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9371873833230728282170) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1153051256375050252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97317584773257) (lf 1597468) (lf 97317584773257) (lf 97317584773257)) (node (lf 3825639461) (lf 918834384642424860) (lf 3825639461) (lf 3825639461)) (node (lf 6510223377) (lf 950352989393338382) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 936839992696242214) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 1144014371850010678) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824091) (lf 7600896314765679738910) (lf 12550824091) (lf 12550824091)) (node (lf 729113) (lf 950367284923760682) (lf 729113) (lf 729113)) (node (lf 17248821441) (lf 9002947946860493013028) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (node (lf 1026915284114751620) (lf 7527172381168909221904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302198343) (lf 7527109350565335220276) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 43431850270731) (lf 3228021) (lf 43431850270731) (lf 43431850270731)) (node (lf 1450127) (lf 9371810764144247308312) (lf 1450127) (lf 1450127)) (node (lf 130305886871693) (lf 7822338331533634011208) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 8707691943194918322190) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 139651063988252) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1008911876090232860) (lf 134702591025317) (lf 134702591025317)) (node (lf 696403) (lf 950357387842568212) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 828760198708920370) (lf 2023543) (lf 2023543))) (node (node (lf 7969714099905612644488) (lf 1144026468625399884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557138461) (lf 105564659515436) (lf 3557138461) (lf 3557138461)) (node (lf 1007643) (lf 1004410480854859824) (lf 1007643) (lf 1007643)) (node (lf 3326217) (lf 8707655929791062081578) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1153049059767681072) (lf 1138821)) (node (lf 10551960965571011592206) (lf 918813493921284112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114292383) (lf 139650191573046) (lf 17114292383) (lf 17114292383)) (node (lf 6510321693) (lf 140753059438696) (lf 6510321693) (lf 6510321693))) (node (node (lf 900799099506311300) (lf 3440973) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431499) (lf 6862900447727854010392) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877828) (lf 7379535399074901999670) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693605) (lf 1153012773467504652) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600770206283894702214) (lf 3539327) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 11543085084) (lf 12953460881) (lf 12953460881)) (node (lf 100949364644900102929432590) (lf 936823495659749384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 1153012774004375572) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136316053) (lf 13087719478) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577388723) (lf 102265185058846) (lf 16577388723) (lf 16577388723)) (node (lf 680007) (lf 130856850292846) (lf 680007) (lf 680007)) (node (lf 8523833403) (lf 140753864228980) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 8781713129760258621496) (lf 1409359877)) (node (lf 123705863905425) (lf 105562780467216) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695665) (lf 116561655005256) (lf 141300197695665) (lf 141300197695665)) (node (lf 1827023) (lf 6272631650169745866760) (lf 1827023) (lf 1827023))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 3288702989) (lf 123155503644696) (lf 3288702989) (lf 3288702989)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 1153018271025725452) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015053) (lf 837753097467224088) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619585683) (lf 819754091852234780) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223439) (lf 1004399483322499084) (lf 6510223439) (lf 6510223439)) (node (lf 7315726385) (lf 765702107344224292) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671562903) (lf 864790088797028387) (lf 10671562903) (lf 10671562903)) (node (lf 105565532897460) (lf 8264952079822667284510) (lf 105565532897460) (lf 105565532897460)) (node (lf 1630359) (lf 1004403883113906214) (lf 1630359) (lf 1630359)) (node (lf 137455329968348) (lf 6789203550022498926628) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 8264961079325340647440) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 9371765739143089799212) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 1153022668803866632) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 95117487743109) (lf 3244397) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 8264961083723387158552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 7527172407557188288576) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638249700) (lf 936836692953399310) (lf 15638249700) (lf 15638249700))) (node (node (lf 6493974569610265067656) (lf 107214597963804) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64325255864357) (lf 1144014369366392860) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573321) (lf 1004410478573158414) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 828755800662409258) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 1008908582051905594) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 102816351084699) (lf 7379562407478526738462) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 1044951123436044330) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 1153052357497307172) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1324087979878400006) (lf 9371864802941729341456) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 13893181639) (lf 7379562419573154644020) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 792721504743063564) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794823) (lf 3375481) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040419495) (lf 9371846792941266337816) (lf 16040419495) (lf 16040419495)) (node (lf 121510062301325) (lf 9371900862525073948744) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 1153051256509267982) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 819744752982736926) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296319140) (lf 954873077803057180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728659) (lf 140752454844436) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 1098979474886524984) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822190145161560200) (lf 83572547584016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1423172670111186972) (lf 139649520484396) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1810635) (lf 1099000916437008432) (lf 1810635) (lf 1810635)) (node (lf 3293453) (lf 8707691958588081111082) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 8781478939281100046386) (lf 1138823)) (node (lf 88521357615247) (lf 86871082516496) (lf 88521357615247) (lf 88521357615247)) (node (lf 2089119) (lf 113262180548666) (lf 2089119) (lf 2089119)) (node (lf 15101305045) (lf 140753864745076) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3440975) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 7822131139562495524888) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 8264979114614571089974) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 7674611223571009454092) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 9664225296) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284441139) (lf 12885426204) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 1071979315988381704) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 6789203541226405904404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087250813074) (lf 12886237248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655861) (lf 113260301500446) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038938879508502) (lf 950352990869733412) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056379) (lf 7674611236765148987428) (lf 2056379) (lf 2056379)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 1153049061109858372) (lf 2483134469)) (node (lf 1008894837821472912) (lf 116557896908816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 565315) (lf 116561923440716) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1153011673687425032) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559941) (lf 3375457) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315234853) (lf 6862999526919656341528) (lf 7315234853) (lf 7315234853)) (node (lf 13893214411) (lf 7600959380553625829434) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 8560172032700990390284) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059465) (lf 900827138058944536) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 918833285130780700) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448841) (lf 1004417075508805644) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 882795697656070180) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12282159251) (lf 1144013272338382900) (lf 12282159251) (lf 12282159251)) (node (lf 105565532881048) (lf 7527091324072197799966) (lf 105565532881048) (lf 105565532881048)) (node (lf 5973385289) (lf 1062972118746890278) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884832075870) (lf 1153019372147982372) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 7527109330774125920272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 9371954890327439704108) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877))) (node (node (lf 774698310208405636) (lf 3375473) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 7600896311467144855576) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 7822338327135587500096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 140748226936846) (lf 1925227) (lf 1925227))) (node (node (lf 7674638256168252833928) (lf 109964249595932) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987297813) (lf 927843783054671900) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 1071979316391034894) (lf 114912724066449) (lf 114912724066449)) (node (lf 13724904574675183108148) (lf 1062942981286101034) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715631349911) (lf 918841539252813888) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362559533) (lf 9371846796239801221150) (lf 4362559533) (lf 4362559533)) (node (lf 761931) (lf 1071972721200316458) (lf 761931) (lf 761931)) (node (lf 3318163) (lf 1153022670817132582) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 10200776728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 8265006135112823734324) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 1062937482385784844) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (node (lf 1368207) (lf 9371900836136794882072) (lf 1368207) (lf 1368207)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 828750302298963988) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 900809546275553310) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 954875276826345500) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 116009886548010) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1062957274937262148) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959676955) (lf 7379382255796850196496) (lf 3959676955) (lf 3959676955)) (node (lf 17114341563) (lf 109963242962996) (lf 17114341563) (lf 17114341563)) (node (lf 2056415) (lf 140752455090226) (lf 2056415) (lf 2056415)) (node (lf 3490065) (lf 1153035865225297962) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 1153052357899960362) (lf 90117)) (node (lf 12550627475) (lf 711647907975233552) (lf 12550627475) (lf 12550627475)) (node (lf 2089153) (lf 102266795671606) (lf 2089153) (lf 2089153)) (node (lf 2056395) (lf 140752455237700) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432583) (lf 3293511) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520700901422022666) (lf 900803493189877784) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259987013) (lf 9371846808334429126708) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 6789140486433576091660) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 1450033) (lf 837756396002066460) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 1004384089891045384) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 140748226986004) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840616371454885892) (lf 1008913529518686238) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 1144027563506122780) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 122607895838776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693418338862825528) (lf 1062977066146562152) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335435) (lf 3522847) (lf 1153029269094957112) (lf 1335435)) (node (lf 88521357598865) (lf 7600770206279531741200) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953526449) (lf 112163071557696) (lf 12953526449) (lf 12953526449)) (node (lf 1810637) (lf 1153002877594271752) (lf 1810637) (lf 1810637))) (node (node (lf 2885902347) (lf 3391829) (lf 2885902347) (lf 2885902347)) (node (lf 24741897609229) (lf 100065759117336) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 8265006136212335362102) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 1153014972490792972) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361882121) (lf 918841536031588368) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 15033171996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523156041) (lf 122606285062156) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976937) (lf 1153022669609173012) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080579607) (lf 13825761358) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 6715425577628246376478) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 1004403882979688484) (lf 1777815) (lf 1777815)) (node (lf 16846332141) (lf 6789194542823244169252) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 1153052360450097232) (lf 9463472261)) (node (lf 303139) (lf 6862999522521609830416) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 139651802185806) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 7674638242969750470664) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 8264952076524132401176) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 9371864826031473524794) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1153035863212032012) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773261) (lf 1144021517937393688) (lf 97317584773261) (lf 97317584773261)) (node (lf 3557187605) (lf 837769590141796380) (lf 3557187605) (lf 3557187605)) (node (lf 6510223433) (lf 140752454778892) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 1098968479770247204) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 878307492667850806) (lf 1253401) (lf 1253401)) (node (lf 3959775259) (lf 7084387480700872769566) (lf 3959775259) (lf 3959775259)) (node (lf 6510288921) (lf 950357389318963242) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 1153022670682914852) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3244349) (lf 4765048839) (lf 4765048839)) (node (lf 125906229436549) (lf 7527136352371890192400) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670170696942895236) (lf 9371765743541136310324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 720654015100207116) (lf 942183) (lf 942183))) (node (node (lf 918828891648401540) (lf 3506545) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468651) (lf 7527136356769936703512) (lf 16040468651) (lf 16040468651)) (node (lf 114912724082829) (lf 8265096213702441074752) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 8707655914397899292686) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 123156241842204) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 918839882200645660) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229322190992) (lf 950352989795991572) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16443416757) (lf 1044931881311469616) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349897) (lf 1144021520621748288) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362510381) (lf 98967589650476) (lf 4362510381) (lf 4362510381)) (node (lf 679963) (lf 140752455024682) (lf 679963) (lf 679963)) (node (lf 3211529) (lf 7231916403891613597738) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 8707746005082144538672) (lf 155659)) (node (lf 6241361933) (lf 837748699420655632) (lf 6241361933) (lf 6241361933)) (node (lf 17114292407) (lf 113261912113206) (lf 17114292407) (lf 17114292407)) (node (lf 1810525) (lf 1062977070374420584) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3457353) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550774955) (lf 1143997876691763224) (lf 12550774955) (lf 12550774955)) (node (lf 44535120437257) (lf 8265096207105371308084) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 8781388846397831544844) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955783) (lf 3441023) (lf 113810124955783) (lf 113810124955783)) (node (lf 1369129474381414416) (lf 954849988058529820) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100949364644900102929465414) (lf 1004396184519131144) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 7674584206371291693076) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 12214255651) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577405111) (lf 94568603549726) (lf 16577405111) (lf 16577405111)) (node (lf 729159) (lf 127558315409512) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 1099008062188847212) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8707908139066776682552) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 98965710602256) (lf 123705863954577) (lf 123705863954577)) (node (lf 17248559281) (lf 139650862661696) (lf 17248559281) (lf 17248559281)) (node (lf 1040479) (lf 1044923083607834632) (lf 1040479) (lf 1040479))) (node (node (lf 11476770955) (lf 3359063) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 112160387203096) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 9371864823832450269238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 8560081960708442816524) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605734408) (lf 878288798956634136) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816485367955) (lf 900814488306286620) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412361) (lf 950352989259120652) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449944113) (lf 1153049057888632852) (lf 7449944113) (lf 7449944113))) (node (node (lf 2080563207) (lf 17047249022) (lf 2080563207) (lf 2080563207)) (node (lf 101717107974297) (lf 7527082316872943042590) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827015) (lf 950352991003951142) (lf 1827015) (lf 1827015)) (node (lf 140754267570412) (lf 8707655926492527198244) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 8264952072126085890064) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345441441) (lf 7674674271766769500168) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 95117487743115) (lf 3309923) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 7527091320773662916632) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 8265096210403906191418) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1153052355886694412) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817673) (lf 98966985670684) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825639445) (lf 927841584031383580) (lf 3825639445) (lf 3825639445)) (node (lf 114912858317001) (lf 1004396184921784334) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 1062940782262845478) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 1144021519950659638) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16845856947) (lf 7822257243650597011486) (lf 16845856947) (lf 16845856947)) (node (lf 15101272277) (lf 1004410480452206634) (lf 15101272277) (lf 15101272277)) (node (lf 141304291655872) (lf 1153035864822644772) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682161262724) (lf 7600959357463881646096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912811079) (lf 7600896326860307644468) (lf 6912811079) (lf 6912811079)) (node (lf 1925349) (lf 8707529812508821061644) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204103) (lf 3277173) (lf 17043571204103) (lf 17043571204103)) (node (lf 1958065) (lf 7600959361861928157208) (lf 1958065) (lf 1958065)) (node (lf 130306155323589) (lf 8265060189303468556360) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 8781478919489890746382) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 13087522846) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 1144019866924613660) (lf 134702591025301) (lf 134702591025301)) (node (lf 1745107) (lf 1004410478975811604) (lf 1745107) (lf 1745107)) (node (lf 1040503) (lf 1098976176351641650) (lf 1040503) (lf 1040503))) (node (node (lf 7969822190145161576596) (lf 1144030866671910996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11658630516849915559964) (lf 109962706092076) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 104576584825608356753915930) (lf 1004417077924724784) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178765) (lf 9002803834970951778346) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 9003074054247129382960) (lf 1204357)) (node (lf 1288081172555055126) (lf 927820693310242832) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1499295) (lf 105565599039546) (lf 1499295) (lf 1499295)) (node (lf 6241820749) (lf 1071986468652433516) (lf 6241820749) (lf 6241820749))) (node (node (lf 900803497552822404) (lf 3457357) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550758539) (lf 7379409281792660979736) (lf 12550758539) (lf 12550758539)) (node (lf 99135164195684672269221896) (lf 7527109351664846848054) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 6494019602851450667020) (lf 7852564549) (lf 7852564549))) (node (node (lf 1187857) (lf 79169333723152) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 12080021532) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644899552838074382) (lf 1004417075240370184) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485263) (lf 6494019607249497178132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283269) (lf 12483584058) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 134155385176180) (lf 974919) (lf 974919)) (node (lf 2089211) (lf 6272640672762163413028) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1153055657374416952) (lf 2483101701)) (node (lf 123708011454617) (lf 109960827043856) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 123158724870216) (lf 141300197695649) (lf 141300197695649)) (node (lf 2089183) (lf 6493992579054663139336) (lf 2089183) (lf 2089183))) (node (node (lf 13624500363) (lf 3391835) (lf 13624500363) (lf 13624500363)) (node (lf 7315267629) (lf 139648178307096) (lf 7315267629) (lf 7315267629)) (node (lf 5302231115) (lf 9371954895824997842998) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059469) (lf 837753098071392280) (lf 114908697059469) (lf 114908697059469)) (node (lf 6863008549520194945170) (lf 837768490630152220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412305) (lf 1004400582834143244) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315529777) (lf 792723705108496420) (lf 7315529777) (lf 7315529777))) (node (node (lf 10268893319) (lf 878307492533633076) (lf 10268893319) (lf 10268893319)) (node (lf 864792845495992472) (lf 9371756724247253647390) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002143725928598) (lf 1004410480183771174) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140753864851676) (lf 7674647265562168016932) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 9371765723749927010320) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 8264979109117012951084) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 7674728314962298044424) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112709673787525) (lf 3309933) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907620) (lf 9371765728147973521432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51132458639373) (lf 7822320312737077985344) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108541542600) (lf 1044923084010487822) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7674566190327676371080) (lf 107214866432028) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3557072917) (lf 864793387331960860) (lf 3557072917) (lf 3557072917)) (node (lf 114912858284177) (lf 1004417075643023374) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679253) (lf 882798996190953514) (lf 7852679253) (lf 7852679253))) (node (node (lf 88520954929301) (lf 1008913531397734458) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001260109995) (lf 7600923336363444011038) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 1044957720505810986) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 1153055656032239652) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 1324114369164140578) (lf 8265069165716397735952) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 15503794375) (lf 7527136372163099492404) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 828750301762093068) (lf 1925351) (lf 1925351))) (node (node (lf 9961593089371192508422) (lf 3408249) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1400975) (lf 9371864807339775852568) (lf 1400975) (lf 1400975)) (node (lf 130306155323533) (lf 9371954905720602493000) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 738678309751390228) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190509587) (lf 878301993499017246) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319124) (lf 1008916274136809500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1744981) (lf 116009483894820) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 140749837697080) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 6641512492847125954576) (lf 1269787) (lf 1269787)) (node (lf 12953542839) (lf 100067638165556) (lf 12953542839) (lf 12953542839)) (node (lf 2056413) (lf 140752455073840) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 8781478934883053535274) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 9002839868166017318962) (lf 1204359)) (node (lf 10805829787) (lf 6641539514444890226704) (lf 10805829787) (lf 10805829787)) (node (lf 1144019870952112286) (lf 116560715481146) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 8264852997332330070040) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 9371783759039157452854) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 8560054939110678544396) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 878301992559493136) (lf 26939175854089) (lf 26939175854089)) (node (lf 63225878470707) (lf 13422362652) (lf 63225878470707) (lf 63225878470707)) (node (lf 8781650092566125297806) (lf 1099000913752653832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 7674647256766074994708) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230218758660702340) (lf 12885450816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 116558836432926) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777875) (lf 1004396186398179364) (lf 1777875) (lf 1777875)) (node (lf 16846315707) (lf 8560054952304818077732) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 1153051260133146692) (lf 4630618117)) (node (lf 1008911880453079192) (lf 123154966773776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957921293) (lf 3408225) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 7084360455804573614104) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 7822320309438543102010) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 8707745985290935238668) (lf 16577798375) (lf 16577798375))) (node (node (lf 97317584773263) (lf 918823944382414872) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061901273685835922) (lf 927840484519739420) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 1044957718492545036) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657385142991847472) (lf 936838893184614436) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10671546503) (lf 1144021519816441908) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 7600878300367170224158) (lf 1531963) (lf 1531963)) (node (lf 729173) (lf 1071979318001647654) (lf 729173) (lf 729173)) (node (lf 1720444884563640414) (lf 7674674287159932289060) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 7600896307069098344464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182341) (lf 6863008549512073887796) (lf 125908377182341) (lf 125908377182341)) (node (lf 876645) (lf 9002947931467330224136) (lf 876645) (lf 876645))) (node (node (lf 918813498284261508) (lf 3408241) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693858444) (lf 7822257240352062128152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947084) (lf 8265060184905422045248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 6493992582353198022670) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 112163272884252) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 954865381221548060) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 140752454795278) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 1098971778305130538) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520954912905) (lf 927847081589628992) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362559517) (lf 9371864810638310735902) (lf 4362559517) (lf 4362559517)) (node (lf 1007709) (lf 1071979318270083114) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 1153029267886997542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3227973) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 810731499300290584) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 9371810779537410097204) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 1098966279404814348) (lf 1990891) (lf 1990891))) (node (node (lf 9731956871) (lf 3506553) (lf 9731956871) (lf 9731956871)) (node (lf 1958055) (lf 9371954879332323426328) (lf 1958055) (lf 1958055)) (node (lf 130306960629901) (lf 9371954912317672259668) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 1044923084413141012) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190509573) (lf 900827138461597726) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772796967) (lf 1008918473160097820) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 122606956314666) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050111280365750) (lf 1071964474192019524) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3959644179) (lf 7526956208386795044880) (lf 3959644179) (lf 3959644179)) (node (lf 1581239) (lf 112162266251316) (lf 1581239) (lf 1581239)) (node (lf 1826971) (lf 1071979319209607224) (lf 1826971) (lf 1826971)) (node (lf 3522833) (lf 8707908131370195288106) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3375385) (lf 7674674293757002055728) (lf 155653)) (node (lf 12550627467) (lf 9663905808) (lf 12550627467) (lf 12550627467)) (node (lf 17114341535) (lf 105565330604086) (lf 17114341535) (lf 17114341535)) (node (lf 1663131) (lf 1062972121565462608) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499207) (lf 3375433) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736881380184383522) (lf 918817891967795224) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 40136939708425) (lf 9371864822732938641460) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 7674584201973245181964) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3359103) (lf 10671480971) (lf 10671480971)) (node (lf 4362477613) (lf 864777994168942620) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 122606285029384) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 6493992585651732906004) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840616371656237060) (lf 1144003926154002462) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107957911) (lf 1008922871206674460) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 122608701145156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862694456) (lf 1071984265401319528) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1597579) (lf 3178789) (lf 8560226100085774745656) (lf 1597579)) (node (lf 106113677910169) (lf 8264852992934283558928) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526433) (lf 113262583201856) (lf 12953526433) (lf 12953526433)) (node (lf 1826911) (lf 738678308946083848) (lf 1826911) (lf 1826911))) (node (node (lf 5033517067) (lf 3424597) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 102264782405656) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 9371810780636921724982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 6789194529629104635916) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398541) (lf 1144021517400522768) (lf 44533509398541) (lf 44533509398541)) (node (lf 102816619602099) (lf 17046683676) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 950349690724188172) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976913) (lf 1153029266679037972) (lf 7449976913) (lf 7449976913))) (node (node (lf 1677910023) (lf 13826023502) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 6862999530218191224862) (lf 4362543129) (lf 4362543129)) (node (lf 1728711) (lf 1062972118612672548) (lf 1728711) (lf 1728711)) (node (lf 17248985325) (lf 7231916400593078714404) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 1153052362060709992) (lf 10000343173)) (node (lf 319523) (lf 7084360451406527102992) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474209) (lf 8707655911099364409352) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 9371756720948718764056) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 7822347331036307374138) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 1153049057351761932) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817677) (lf 107212987154460) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852171315) (lf 864791188308672540) (lf 7852171315) (lf 7852171315)) (node (lf 53331750363153) (lf 122606285078542) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255332403) (lf 140748495519780) (lf 8255332403) (lf 8255332403))) (node (node (lf 31337759301641) (lf 918841538581725238) (lf 31337759301641) (lf 31337759301641)) (node (lf 8254873643) (lf 7379535385880762466334) (lf 8254873643) (lf 8254873643)) (node (lf 729161) (lf 950360687853895722) (lf 729161) (lf 729161)) (node (lf 17249067233) (lf 1153029267752779812) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 9597689991) (lf 9597689991)) (node (lf 810742502000967812) (lf 7600923328666862616592) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 7084387492795500675124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942187) (lf 720657313635139596) (lf 942187) (lf 942187))) (node (node (lf 1171471) (lf 3539313) (lf 1171471) (lf 1171471)) (node (lf 1450151) (lf 7600923333064909127704) (lf 1450151) (lf 1450151)) (node (lf 130305886871749) (lf 9371900858127027437632) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9002803819577788989454) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403094675) (lf 123151745310748) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 927847081589604380) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229322158224) (lf 1004396185324437524) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 134705544077493) (lf 1062946279820984368) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428072601) (lf 918844288233209928) (lf 119309428072601) (lf 119309428072601)) (node (lf 4362510365) (lf 100067101294636) (lf 4362510365) (lf 4362510365)) (node (lf 1007691) (lf 1004400585250062384) (lf 1007691) (lf 1007691)) (node (lf 3260681) (lf 7674638261661448142890) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 8560226095687728234544) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 864770297587531792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1532063) (lf 116560447045686) (lf 1532063) (lf 1532063)) (node (lf 6510321749) (lf 1071984269629177960) (lf 6510321749) (lf 6510321749))) (node (node (lf 684626317392527492) (lf 3375437) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234443) (lf 86871619387416) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 9371900851529957670964) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 9002749775282748817420) (lf 7852630117) (lf 7852630117))) (node (node (lf 13892706439) (lf 3473791) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 1008893184392282140) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 936823494854443016) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735147) (lf 9002749779680795328532) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388647) (lf 98966650126366) (lf 12282388647) (lf 12282388647)) (node (lf 974937) (lf 129756533358700) (lf 974937) (lf 974937)) (node (lf 8523833459) (lf 140753327358060) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1089541) (lf 3309861) (lf 8781695115361749106744) (lf 1089541)) (node (lf 123708011454623) (lf 100065222246416) (lf 123708011454623) (lf 123708011454623)) (node (lf 17248559265) (lf 112163608428616) (lf 17248559265) (lf 17248559265)) (node (lf 778271) (lf 1062937482117349384) (lf 778271) (lf 778271))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 3288703013) (lf 113259898847256) (lf 3288703013) (lf 3288703013)) (node (lf 8560262142083443769480) (lf 9371873831031705026614) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 8707655913298387664908) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 10939990040) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 954857684640038940) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 1004396184787566604) (lf 5436465225) (lf 5436465225)) (node (lf 7449747505) (lf 1153051256911921172) (lf 7449747505) (lf 7449747505))) (node (node (lf 3691241495) (lf 878301994975412276) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719513) (lf 7600869293167915466782) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023647) (lf 1004396186532397094) (lf 2023647) (lf 2023647)) (node (lf 140754267570396) (lf 9002803831672416895012) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 9371756716550672252944) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 6863008545114027376684) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345375905) (lf 8707691939896383438856) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112709673787531) (lf 3342691) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577741) (lf 7600878297068635340824) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 9371900854828492554298) (lf 44535388872717) (lf 44535388872717)) (node (lf 860233) (lf 1153055654421626892) (lf 860233) (lf 860233))) (node (node (lf 114910844559497) (lf 107214463729692) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852204085) (lf 954863182198259740) (lf 7852204085) (lf 7852204085)) (node (lf 123709085573325) (lf 1004399483456716814) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846315699) (lf 792727003643379754) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988180) (lf 878307492936286266) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12550758555) (lf 8264979101420431556638) (lf 12550758555) (lf 12550758555)) (node (lf 14564368585) (lf 950373881993625642) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 1153049058962374692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 7600977371862391160848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528711) (lf 8264979113515059462196) (lf 4899528711) (lf 4899528711)) (node (lf 1990885) (lf 738678309214519308) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3309941) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040468623) (lf 7822320290746845429784) (lf 16040468623) (lf 16040468623)) (node (lf 114912724033677) (lf 9371864833728054919240) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 8560226076996030562318) (lf 16846282987) (lf 16846282987))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 918844280247222300) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 1044957719029415956) (lf 1728707) (lf 1728707)) (node (lf 974903) (lf 140749435043890) (lf 974903) (lf 974903))) (node (node (lf 7969822186296669536392) (lf 1144037463741677664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1423172670513905708) (lf 116559775957036) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1827037) (lf 1062972119417978928) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 1153018273038991402) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1153051258790969392) (lf 1335429)) (node (lf 1288081172555055118) (lf 1008885487810871312) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 2089143) (lf 109963645616186) (lf 2089143) (lf 2089143)) (node (lf 6241820701) (lf 1099008066416705644) (lf 6241820701) (lf 6241820701))) (node (node (lf 900803498022609030) (lf 3490125) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772115115) (lf 7526983234382605828120) (lf 15772115115) (lf 15772115115)) (node (lf 99135754527527676485877768) (lf 7600896327959819272246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564517) (lf 6789167508031340363788) (lf 7852564517) (lf 7852564517))) (node (node (lf 9346855575561) (lf 107212047613968) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995944592) (lf 12214255644) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405666967695) (lf 1044957718224109576) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 1153014973027663892) (lf 17114718443) (lf 17114718443))) (node (node (lf 810731505810817156) (lf 13087752250) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 581655) (lf 17181179987) (lf 581655) (lf 581655)) (node (lf 2056435) (lf 6494019616045590200356) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 123708011454609) (lf 112159850332176) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197630113) (lf 139651399532616) (lf 141300197630113) (lf 141300197630113)) (node (lf 1826975) (lf 6789140484234552836104) (lf 1826975) (lf 1826975))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 7379472332187444281368) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181279307) (lf 7822284280641524072506) (lf 7181279307) (lf 7181279307)) (node (lf 7449927719) (lf 8707691942095406694412) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417992841) (lf 878304192119652376) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061901273753084066) (lf 864790088797028380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436465169) (lf 1004403881369075724) (lf 5436465169) (lf 5436465169)) (node (lf 7047094321) (lf 801730904363253796) (lf 7047094321) (lf 7047094321))) (node (node (lf 12282175639) (lf 1008905283517022260) (lf 12282175639) (lf 12282175639)) (node (lf 101717040857240) (lf 6863008537417445982238) (lf 101717040857240) (lf 101717040857240)) (node (lf 1777753) (lf 1004417077253636134) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8781451909986754379812) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 7084387473004291375120) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 7822320301741961707564) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 8560226073697495678984) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 7379535382582227583000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 8265042170506912530496) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638249672) (lf 1062937482520002574) (lf 15638249672) (lf 15638249672))) (node (node (lf 7674638247921714299016) (lf 107215269134364) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852171301) (lf 900822184887795740) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573265) (lf 1044957718626762766) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564565) (lf 936842191719497770) (lf 7852564565) (lf 7852564565))) (node (node (lf 84122774184073) (lf 1144016570873266234) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126002723126591642) (lf 9371810767442782191646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 1062965521945559082) (lf 14564270233) (lf 14564270233)) (node (lf 3285391) (lf 7674674288259443916838) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 1324114368157466630) (lf 9371954874934276915216) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13490512007) (lf 7600923348458071916596) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 882793497290637324) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3424633) (lf 87420906365067) (lf 87420906365067)) (node (lf 1958059) (lf 9371873814539030609944) (lf 1958059) (lf 1958059)) (node (lf 130306960629957) (lf 8265069198701746569292) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 765699907515662356) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004497941) (lf 837759151492251678) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 1144024264971190300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51132995510293) (lf 122606553661476) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783975) (lf 936856485370658884) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080612379) (lf 6715299469142098378768) (lf 2080612379) (lf 2080612379)) (node (lf 1581243) (lf 102266661453876) (lf 1581243) (lf 1581243)) (node (lf 1810587) (lf 1004410480989077554) (lf 1810587) (lf 1810587)) (node (lf 3375377) (lf 1153022671085568042) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1153022671622438962) (lf 1335431)) (node (lf 10805829783) (lf 6715326490739862650896) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 123157785346106) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 1152998479547695112) (lf 1843421) (lf 1843421))) (node (node (lf 2885787659) (lf 3490127) (lf 2885787659) (lf 2885787659)) (node (lf 3288703019) (lf 9371657641756916432920) (lf 3288703019) (lf 3288703019)) (node (lf 114912455598217) (lf 7379562420672666271798) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 8707628891700623392780) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 837759150552727568) (lf 44531361898505) (lf 44531361898505)) (node (lf 92484965266054652776169490) (lf 13690830876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092566125265038) (lf 140752454746120) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 9002812830075578630164) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087049461892) (lf 13087801408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543159) (lf 123155906297886) (lf 4362543159) (lf 4362543159)) (node (lf 1827033) (lf 950356289404665892) (lf 1827033) (lf 1827033)) (node (lf 16846250171) (lf 8707628904894762926116) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 8781695128555888640080) (lf 2483200005)) (node (lf 1008911880453079184) (lf 139647641436176) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1614019) (lf 139651667968076) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 6494019600652427411464) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 7379508360984463310872) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 8265042167208377647162) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 1153029266142167052) (lf 15638257863) (lf 15638257863))) (node (node (lf 88520417976457) (lf 918841536568459288) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 954862082686615580) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 1062972117002059788) (lf 6510223437) (lf 6510223437)) (node (lf 1657384043480219696) (lf 1044925284241702948) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12282224791) (lf 837769590141796387) (lf 12282224791) (lf 12282224791)) (node (lf 3959840811) (lf 7822239229252087496734) (lf 3959840811) (lf 3959840811)) (node (lf 5973385241) (lf 140752454991910) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902529118) (lf 8707691955289546227748) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 8264979093723850162192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 7084369478396991160372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 1153035862943596552) (lf 942181) (lf 942181))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879669927) (lf 8264979098121896673304) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939107644646129676) (lf 9371864829330008408128) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742763) (lf 1153011674090078222) (lf 7315742763) (lf 7315742763))) (node (node (lf 1543675923) (lf 116559171977244) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1008908577555300380) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085524113) (lf 116009215361044) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662517) (lf 140748898172970) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715631349909) (lf 954870336271843392) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959857197) (lf 7822347315643144585246) (lf 3959857197) (lf 3959857197)) (node (lf 761883) (lf 1098994318964588586) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 1153035864956862502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 3260741) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 819738698689249304) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 7527172400960118521908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 140748226920460) (lf 1925315) (lf 1925315))) (node (node (lf 113809185431687) (lf 3539321) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040386703) (lf 10603446300) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132676) (lf 116009886015530) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 1062937482922655764) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512781245968695318) (lf 1144026463994478620) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 102762089264516544363790356) (lf 122607358967856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913337) (lf 140750643003460) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671579283) (lf 7600743184681767469072) (lf 10671579283) (lf 10671579283)) (node (lf 12953510047) (lf 113261777895476) (lf 12953510047) (lf 12953510047)) (node (lf 1728715) (lf 140752455139384) (lf 1728715) (lf 1728715)) (node (lf 3178773) (lf 1153049059365027882) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3408153) (lf 8707691961886615994416) (lf 90119)) (node (lf 837756402512576650) (lf 810727101253779472) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1532087) (lf 109963377180726) (lf 1532087) (lf 1532087)) (node (lf 2056347) (lf 1071979320820219984) (lf 2056347) (lf 2056347))) (node (node (lf 110511187370119) (lf 3408201) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 954846689523630104) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729259986953) (lf 8265069185507607035956) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 8560027917512914272268) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 3288702993) (lf 900806791724777500) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 1004393985495842824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 6567779561946705330196) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516071190675) (lf 1144021518340046878) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 1144030862041055260) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 122609506451536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338057388088) (lf 140753058922600) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1335443) (lf 3195173) (lf 8707800052675719594040) (lf 1335443)) (node (lf 123705863954585) (lf 9371657637358869921808) (lf 123705863954585) (lf 123705863954585)) (node (lf 17248559289) (lf 116561118134336) (lf 17248559289) (lf 17248559289)) (node (lf 794719) (lf 765699906710355976) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3473749) (lf 9597722763) (lf 9597722763)) (node (lf 3020251149) (lf 105563317338136) (lf 3020251149) (lf 3020251149)) (node (lf 7969930299079227113608) (lf 8265042165009354391606) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 7231916387398939181068) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 107212584484888) (lf 44533509398537) (lf 44533509398537)) (node (lf 100617462112403) (lf 810742494416699420) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465229) (lf 1004392886252634124) (lf 5436465229) (lf 5436465229)) (node (lf 7449976881) (lf 8560226080294565445652) (lf 7449976881) (lf 7449976881))) (node (node (lf 3691192343) (lf 15033720928) (lf 3691192343) (lf 3691192343)) (node (lf 11511056563710617616408) (lf 7084360459103108497438) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2023635) (lf 140751649669156) (lf 2023635) (lf 2023635)) (node (lf 17248919773) (lf 7674638258362913259556) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 1153052362329145452) (lf 11074084997)) (node (lf 352291) (lf 7379508356586416799760) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 6789203534629336137736) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125901) (lf 6863008534118911098904) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 8265069188806141919290) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 9003074034455920082956) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559501) (lf 1335324) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412501) (lf 900819985864507420) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 1004393985898496014) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 765703206855852070) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 1008913531129298998) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824107) (lf 7527109338470707314718) (lf 12550824107) (lf 12550824107)) (node (lf 5973286937) (lf 1004403883382341674) (lf 5973286937) (lf 5973286937)) (node (lf 17249067201) (lf 8707800041680603316260) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682631049378) (lf 8265006115321614434320) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 7379535397975390371892) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204107) (lf 3178869) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879637135) (lf 7822284261949826400280) (lf 11879637135) (lf 11879637135)) (node (lf 112713566560397) (lf 7600977402648716738632) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 7674674275065304383502) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013707411) (lf 123158389325852) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 954868679756480540) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 1004399483859370004) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1103514964915290292) (lf 1071953479075741744) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6789122479188201341064) (lf 1144024269602144328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362444829) (lf 102266124582956) (lf 4362444829) (lf 4362444829)) (node (lf 614427) (lf 950367285326413872) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 8560081977201117233194) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 8707800048277673082928) (lf 1106053)) (node (lf 1302559) (lf 900799095143366672) (lf 1302559) (lf 1302559)) (node (lf 2089147) (lf 123157516910646) (lf 2089147) (lf 2089147)) (node (lf 6510321741) (lf 1099005867393450088) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379382255801213173892) (lf 3391821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 6641539518842936737816) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9371954894725486215220) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1153011673955860492) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892837519) (lf 3506559) (lf 13892837519) (lf 13892837519)) (node (lf 11879686289) (lf 1144001175226662940) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 950373879711924232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735143) (lf 1153011674492731412) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108257235077) (lf 12214362166) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388631) (lf 100066161770526) (lf 12282388631) (lf 12282388631)) (node (lf 729111) (lf 129757338665068) (lf 729111) (lf 729111)) (node (lf 8523833451) (lf 140753461575790) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 872488965) (lf 3326245) (lf 1153049060304551992) (lf 872488965)) (node (lf 106113677861009) (lf 102264245534736) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 113263120072776) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843423) (lf 140748226887688) (lf 1843423) (lf 1843423))) (node (node (lf 10403045515) (lf 3539287) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 116558433779736) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443753096) (lf 8265096208204882935862) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 9002803818478277361676) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992845) (lf 878301993096364056) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602810945683) (lf 1008900880973791260) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523123217) (lf 950356287794053132) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315726417) (lf 1153052356423565332) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268893331) (lf 837768497676632116) (lf 10268893331) (lf 10268893331)) (node (lf 106115288703129) (lf 7822230222052832739358) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826967) (lf 1004399485067329574) (lf 1826967) (lf 1826967)) (node (lf 140754267504860) (lf 1153018272636338212) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 6863008529720864587792) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 7822239236948668891180) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 8781478916191355863048) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112711552835723) (lf 3178861) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 7822239225953552613400) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625501773) (lf 9371954898024021098554) (lf 59929625501773) (lf 59929625501773)) (node (lf 128108541542600) (lf 6493920524759159963662) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844690577) (lf 100066497314844) (lf 114910844690577) (lf 114910844690577)) (node (lf 31339638464533) (lf 1008906378532012060) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 1004403881503293454) (lf 114912858316945) (lf 114912858316945)) (node (lf 9224480056519836713138) (lf 801734202898137130) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 927843788759089210) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16845856939) (lf 9371783745845017919518) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 1004417077522071594) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 1153051257985663012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 8265060158517142978576) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9371783757939645825076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 765699906978791436) (lf 1876163) (lf 1876163))) (node (node (lf 43432789794827) (lf 3252619) (lf 43432789794827) (lf 43432789794827)) (node (lf 1400999) (lf 8265042148516679974936) (lf 1400999) (lf 1400999)) (node (lf 130306960662733) (lf 8265096218100487585864) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 1153049057485979662) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 878300893987373086) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 927851479636181020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990867) (lf 1062972117538930708) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 1044936279357980728) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576584) (lf 5829855753602429288464) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1423169371576303644) (lf 123156845821996) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1810643) (lf 1071979318672736304) (lf 1810643) (lf 1810643)) (node (lf 3260685) (lf 7674674290458467172394) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 8707691962986127622194) (lf 1597573)) (node (lf 1288081172555022350) (lf 1143993478645252112) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114259615) (lf 112162668904506) (lf 17114259615) (lf 17114259615)) (node (lf 6241755165) (lf 140753462091886) (lf 6241755165) (lf 6241755165))) (node (node (lf 900803498022609028) (lf 3359055) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8633913990596238000266) (lf 7600770210677578252312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485861384) (lf 7822257256844736544822) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6778560549) (lf 7231889365801174908940) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 9663963152) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 12482723868) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 1062972116733624328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 8707655917696434176020) (lf 16040943823) (lf 16040943823))) (node (node (lf 954846693886673028) (lf 12885426211) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 112160789856286) (lf 31339772813337) (lf 31339772813337)) (node (lf 974871) (lf 17181696160) (lf 974871) (lf 974871)) (node (lf 2056427) (lf 6789167521225479897124) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 1153035866970128452) (lf 1409392645)) (node (lf 864779649745617040) (lf 113259361976336) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1153027619828400288) (lf 113263388508236) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 3020201997) (lf 6715425574329711493144) (lf 3020201997) (lf 3020201997)) (node (lf 5167996939) (lf 8265006138411358617658) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 1153022669072302092) (lf 6912794663) (lf 6912794663))) (node (node (lf 97316511015049) (lf 878307490654584856) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929043885775664726162) (lf 900818886352863260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 1004410478438940684) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479568) (lf 828752502127525924) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 105565532897432) (lf 7379517371482252951582) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510288981) (lf 1044957720237375526) (lf 6510288981) (lf 6510288981)) (node (lf 1720444884832141406) (lf 9002812838871671652388) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599370608674) (lf 7379535378184181071888) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397715736690848) (lf 8707800026287440527368) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 7527109335172172431384) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947140) (lf 7600977398250670227520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638233288) (lf 1071944681774759950) (lf 15638233288) (lf 15638233288))) (node (node (lf 7674638256168252850312) (lf 109962102112284) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7852171285) (lf 918836583665713180) (lf 7852171285) (lf 7852171285)) (node (lf 123709085556937) (lf 1062972117136277518) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 1044928582776586282) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954929289) (lf 900827140743299136) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362559541) (lf 7822320294045380313118) (lf 4362559541) (lf 4362559541)) (node (lf 761939) (lf 1062972119015325738) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 8781478932684030279718) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9739988966106397196292) (lf 3178821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 711652306021744664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 7822284277342989189172) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 1044923083876270092) (lf 1892547) (lf 1892547))) (node (node (lf 9731956875) (lf 3449251) (lf 9731956875) (lf 9731956875)) (node (lf 16040419471) (lf 8265096191712208519192) (lf 16040419471) (lf 16040419471)) (node (lf 121509793800333) (lf 9371900864724097204300) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 801728704534691860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 878307491057238046) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 927853678659469340) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327672045589) (lf 122606687879206) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114783927) (lf 1044942876427747396) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959660571) (lf 6862873421732043227152) (lf 3959660571) (lf 3959660571)) (node (lf 12953542815) (lf 105565196386356) (lf 12953542815) (lf 12953542815)) (node (lf 1827019) (lf 1071979318806954034) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 1153029268155433002) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 1153049059901898802) (lf 1597575)) (node (lf 10805829775) (lf 6862900443329807499280) (lf 10805829775) (lf 10805829775)) (node (lf 4362543153) (lf 139650460008506) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 7674485120582419595272) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033271307) (lf 3539279) (lf 5033271307) (lf 5033271307)) (node (lf 26941055131661) (lf 94568200896536) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 7527136373262611120182) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 8781415867995595816972) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 878307490117713936) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319406406334308386) (lf 13825064988) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092016033906830) (lf 1004380791624548364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 1153019371074240532) (lf 17114718415) (lf 17114718415))) (node (node (lf 954862087250813060) (lf 13423370312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655833) (lf 139648580960286) (lf 3825655833) (lf 3825655833)) (node (lf 1777863) (lf 1004399484933111844) (lf 1777863) (lf 1777863)) (node (lf 17249034485) (lf 8781415881189735350308) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 1153049061915164752) (lf 4630683653)) (node (lf 8265006124671624741008) (lf 7527046280379342618640) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630403) (lf 116562057658446) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 6789167505832317108232) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217707533) (lf 3473761) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292621) (lf 7600869289869380583448) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 9371846811632964010042) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 8560226075896518934540) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316510998665) (lf 954870333587488792) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639475) (lf 1008905279020367900) (lf 3825639475) (lf 3825639475)) (node (lf 53331750395921) (lf 1071979316256817164) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1062939682751217700) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 3959840795) (lf 8264961087021922041886) (lf 3959840795) (lf 3959840795)) (node (lf 6510288969) (lf 950356289807319082) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953199) (lf 8781478931584518651940) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 9371783738148436525072) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 7822239241346715402292) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827427) (lf 1153049057083326472) (lf 827427) (lf 827427))) (node (node (lf 918828891648401546) (lf 3457393) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450155) (lf 9371783742546483036184) (lf 1450155) (lf 1450155)) (node (lf 100344827939109294114897932) (lf 7822347334334842257472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255299691) (lf 1153012773601722382) (lf 8255299691) (lf 8255299691))) (node (node (lf 1812111379) (lf 116561319460892) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025331) (lf 1144016568389681180) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008921229322191048) (lf 122606285127700) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547861) (lf 801737501433020464) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 1008911880586788928) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857181) (lf 9371900839435329765406) (lf 3959857181) (lf 3959857181)) (node (lf 680011) (lf 1099000916034355242) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 1153049059096592422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 3293509) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503515783) (lf 837753097467166744) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 6272631652368769122316) (lf 1990851) (lf 1990851))) (node (node (lf 10671497359) (lf 3187075) (lf 10671497359) (lf 10671497359)) (node (lf 1958031) (lf 810734797835190300) (lf 1958031) (lf 1958031)) (node (lf 8117504253868195217548) (lf 1004379691844468744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 1071944682177413140) (lf 15906726093) (lf 15906726093))) (node (node (lf 83417800140907063963435012) (lf 927831144039825438) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512781245968597014) (lf 954876376337989660) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 102762974726248130400632852) (lf 122607493185586) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 1044949473497514064) (lf 7852597305) (lf 7852597305))) (node (node (lf 10671579275) (lf 8264825971336519286800) (lf 10671579275) (lf 10671579275)) (node (lf 17114341559) (lf 123157382692916) (lf 17114341559) (lf 17114341559)) (node (lf 2056403) (lf 1062972120760156228) (lf 2056403) (lf 2056403)) (node (lf 3227925) (lf 9003074050948594499626) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p32650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c287bce4b07760cf41c0833506661d240b38e5b21db0d5c71050eb9cb2235617f8e1e8fb71f6c46a50d591fe20c2857c2471c820cf412582b50d4a0b1413342b5a1d243c48758e5a84cb0cf41318e43049642bc14c826704ca1a940268e57056a386a857c33d049642bc352826b00a238841ab90d4a15f0cf48798e530872092c72b90e91cb61a3487690f121d6390487a826b005a01340288e1b1c42027426a90af218a0a2287ace5704c643bc72150f384960154355826aa1e3395c19e82631c86092c13390ef8d3e1cc472a50eda1d2396c72b833d04c6390c12586db0dba396472090eb21760994729804d1c36140417b8a3f89aa28fa875c33d04960d141ab8e491c4201440b3826b0cda0a2c19c50e984c61aa4873ce5721cb390c39890551caa438e35c86d0a1c309d402f8e1e906b1f4c41a48cd8cce1f6c46650df809a0ac470d4c4b8dba0a12373c6e70dd21822155c29904c60aac7214877906223fc42242ab853e0a1470d86dd059e395a14fc09d053e0a0a131c2ab04c6392c43b8e210696312a86ec83321b3240441e4c4b85ca312a429c7d510a5435e12590d8a1a7082404e82a707d60a0c858d0c510c1312e71d824510ee388415582631c96435c72b82df1c820aa4869802d009a015470d8e530a02082404e868f09aa312c85880c71c921fac0b0837b077a1f3c426831ca1a7434c72d86a90556436e1258268a1b3013413450d7a1a6435672d87a51cb9434e71d824510ee3884155824b21a6395434f8269005a013470d82091cba10ac18a811305be0bac7208e590dc20a9c04e80c3050e43143f550d38556098c3bf8e4aa1a310f402a86ab08c1433e1748e1ea19b1f043e550cb887a015435584629007091413947d98fb2200a864c709218f19cc36850c591fe20ea861c6eb0e114306224877f08fe1b5472a484f90662404427487780a20aac1318e4b049621dc1b68e5b04d21a7c3bf8e5490ef014415587fd84960992283c1431c51140628385f10a010aae12582cb05920af472b8e1b1c820aac43b8e530d561ff413550bd8baa12b23fec8771ca61aac1658e570592386c15e8e410556027436e8299067a42f471087fd1c920d8c72d868d1c4200dc104809d0dba0a6468790c10dfa031c46987f1916e1fc2860c43d098e118423290bf8b9a18842c347fd806e082421e809d048e0ef40b0828910761f3c3f587fd018e060c263857308c942f619e86dd048e0d9c1b0836d1c96392472d83bd0e860a2441d883f0f9e1f4c430885107da0e7418f48778592386c15e8e41013a0b2c72b86dd048e0a6434784d510ee42c472483bd051220ec3e788cf0df942c601d843906c20d8c7108e5b041215e4063844b0fda231e477887a90ef0b2470d803b0596395c26a868f08720af472082ab013a1b741238299049609ac33686a91cb61bf446788d10f9e1f4c41d887b0512112c1dd83bd0af239248588e208557027436e82470532092c009802d00aa097c0288e531c4210e434784d50412031c3f587ed0f9e1f4c41d887b0512112c1dd83bd0af2392472d82798e920ce2131c24b2176394c85f802d009a014470d8e2104c6099c19e835b06d2392472d824902c21d0c2bc8209030642f43fe426380a238840268e1b005a004c21c824b0cda1a1434f86a50d52098c72a8e571cb613542bc844b10ee21ec3e787d31062231c3f682791c8202741558209018d09e617182e105ba396470f8e3b0db61ac402f82450cce09e43a18379066e392285fd0bb1ca6092c1328269067a0d9c1ad83690d0a38847248e5b02c215e412487430eb2239c85ec7cf109a0c8c1de82df1c8142ee12580550d5609a285cc8d1216f23bc41450b58d2200f412e50b38dea02cc14b50b182ce0ce2857c7eb10ee031c0be844a947f386c1818e1f02aa045c51f50ad8c32172c32850ab848e017c13a50a98fea429e4838818a14b1a7436750a38b32207447b88aca1431d241b18766a13f0d7c1c083b294d738dc1a98e2094d329ac2a3853914d129ae84f8a690a4e29aa84fc5410a6a339a84ec39d074a2a8a534ca6d0a5a29a284dc05d0d6609d284cc76b0f0e425e21088f511ee21b284ac6cd1729424e470888aa12318bc2e8855d0ca11b5e3668ba88dab1b5c33486d49f2718bc2b585cb0b6537a6317854d097214626f3c63120e91e761228243048e3e4a24fc0ab057e036224cc49f093216ca3cdcde91bce16ca376c6ed0e4112be3ce879b0d0512a6257859f0951423e21e85810d4e1192376c6ef0dda1822846c5d503d9422e2ea81eea11322ec843c9031145421630a857d21070834452908191ee205283fc611041a18ec83ec813120622ea44ec4c10a3d1f763ee889ca0f7103420c8c1ea0f318c423884b90a96146283bc62f0aa241d6238851ca0e711c431785510a3141c631785570c36193a837c7990f6141b640c8907100941ae31681f90f220854834c7b703e32084461890e83cf07c42d181e6a0cf1a6c3674c538dfe1c0c3414b2f98a62d741ec8b2e98a70f6c1f38c52a0cb0c242a080bd0251418e31681f520ad418638087050d05417e18c837ca0bb17241cf8784a0b70ec40f550598c4e16dc306863ca0af06b410950559cb2395c3938e42a0a7189c2a485c30c8141462e18638a09f02a40568608a09b059c19b504b84860962824c04b01b5) (ReplayFast.packedGroup 6 0x1b8417d8e588707390c1c188ff104a05a60ae8e3704860ab41c28e5b06be05a472b869104ae0964535802d0082059c45a8e5282d309443a4816906be057471b82431a1e344c35082ab04aa096453586970d1641347298e55070e10f402985810932118a155c6a102ba38dc0168041007a00e47298e211c3610f42c082aa870b090c34a835504ad0e0e71d8e43072a0c5c128815d1c6e090c418883b07060e1419e835d06be388472d82ad211e139472087d5078a0f0c03087de8aef3964139c6b50dc2203a030c15d1c6e090c01e82551056235c47586951a22343433182870cc21994371827304ea1d64030876d0aee0df42f58857120622ca331c15d1c6e1a541218007013a09d470d86630d661d6472a85790d32394c860c04f07e11f7e0ae8e371c860ab41218e570dba1f7c82a44e589ca1bc4375905489cb057471b82431c860ab401e8255105223bc3f690d31c36082486084e4a1a702ac14b82c705ea4152860c09b022e030a847c15d1c6e090c72182ad1c760eec8474383907620c40ae8e3704860de41c182710cc21ad4003805f1cb2387c86982872181434e0ae8e370536430617b8e40870b38ec721825102ba38dc1c28333055a057471b83bb0486423e84787d5907620c414282830cc2001c13a4385907638ec721825102ba38dc1218021002600a40ad816b02ce388401e838521820cd4336867b0e7e1d343a48e5b0d2a0d6412d8829105623bc46b88d1100223ac86990df052e057471b83590d2a43b472b87d50df943b60ae8e3706b200f46878d13058e386c10481830ae615e4874ce5321cf098c23250df82ba38dc121883b1c82203c14386b5014243aa869c15d1c6e0a6414d82971c8143060ae8e37055a0eec0ae8e3704860a14847438582ba38dc4188e3b0486198413a805f070a387a847c3c71c8128fe121829b05050e161798e410dc20bfc72c438382ba38dc1218379070609cc71d416986be0e140b4833691d317342d948e78d321b4246ac053116b16040ce487b8d16412a426c053211d081610282030055203e1238831107609d400382868fbf0a1c05088d48fa7241c47847d1907e20d485547cf8dc239623e6c7cd00191ece08b830a89a7017c26982748f571f4400647418e92396a1f5c17f07d6070c20e83b289eb091413a805f09cb0bcc70f44d38d6a1eca1f8c5730af2394c15ac43d055713e423242658b9a161a131c4f509ca18220aec2631c86092c0ae82990f56437c134415d856a396c1f882ab002600b4026805500a2386c729815d1c41061647f884c82bf0e041d8415d8af21a4c1048e4b04ca092c6888d0d02ba0fbc1dd815f11da0584724835b07020cca0afc24b0e7e1d0c724835b07020cda0aec5790d2610e443187d30ffe21ec4748183030a1124225875902ba057c2e384d309921d042f588b5039e1a363ef880e85570ad472d82ab1cae0fc472582631c86092c34687430f9d1a361558e5707e2392c1318e4304961a343e7ce4906b643bc135468d8556395c1318e4321de1a323d9c2f51cb11a3613287b31c42058412488e70f9e213419183bd1c820ad472d82ab1cae1a3412582690586386c104803711da15cc2bc8e53087a119431187b10c06140a476c75903061f663ec88ec91cf0ad472d82ab1cae1a343d98e2104ca239c3ac85791ca61aac86942ab8f6638841f88e4b056a396c132824b0d4a09a413582c506b639047248247077a1d0c0b0832305562144477883e8fab1d642638a3e8f670fc4725824b06ce09ac3d5c69f0d4a395472b82630e62390a32fc7ab0be61eca1f8c2b51cb609941318e43083e43b470d90e90d4a1f5432d865d0cbe1a1c3498e551ca642ec87982c51c820274143883b107e1f3c3e9886110a20fc471083611c920ef418f837b21cd0fc670d826504120fc251fc5730af2119472947d5a1d21a948768e1b04c6390c20f82b51cb6099412590f1218228fc13582c506c239047108247013a082401b83f110c2218c43287cf0fa61f5441d88e90fde0a1c0638665098e1d642b985791ca643e621e8464a18343b470d82631c86107c15a8e5b04ca00b402a80511ca6388421c82090af20fc443187d310f64302878d0e90d4a0e5415a824b1c9243c451f826700a20dca878c24921d2098c721841f04ca0b148788e4080df01bc2d950f78c46140a87ac8d711d543c61de82ab216342c41f650ed809a28fc16790e9a1ea434a873ce3b21cb1afc36850d39cae098c87250af898e036a51fc2631c86092c134869f0d4a39543988e56856b0ad43548263147e0b148734a3f856a1aa41318e43049642ec133826906d200440268e4b083e42bc70d8e5304c6390c12583bb052e1bac1798e570a0228fa857cbe707ea2fa215ac6a904ca098c721824b1c82091c15a826704d20db41b48363009a38847258e491c36107c1de90d2856b1aa413190e71c821aa412582b507760ef4724836304f2004c13542b5859e386c720824704ca098c72182b506da0da47108e4b083e434a15ac2cf1c36390412386a904ca098c721824b04d6014471090d3083a107c5fa8e4b080e0ec2132c24b067a42bc13283bb21e20ad4135801321da396c8748279058a39241de8e40a1db0cf412582b504d6014487642b5a15e099412586a50d520ad472d8e41077a0d3487b8e48a1e30cf412582670d4a)) (q (ReplayFast.packedGroup 6 0x37c00880e288eb057423a8e3686a30184725815d1c6e0d3c1a88e211cb605a612881688987396470f84658dc2056a155c15d1c6e090c15542bf80be090c15f82750cb2198412b83f102b50afe1218831106623fc4808825107a095c32d815a8557095c1c282550d22396c1558e568513235c432416982ce0d9413c415b81420a1a063c6190b0d01861c0815d1c6e031c72b82b902ba38dc0b48e1b0072056c3328e5b0d2a01841dd82510486198c12e8829105623bc46b886311d60fbc10484c31c4215cc1ae904d0e7e1d620b4c0c71cae057471b815b0cca396c34a8061077605a41218465057e39043318507018e395c0b48465057e390436e815b0cc6057471b80610776090c001803d0512388441d835d11fe21841f6841d07611196063815b0cca09440ae8e370e8200b4020803d1ca6388421e835d209a19b43a687b10c461884232487f8c12413c43f474182b6198c3a0487f89ce03823a0c15d1c6e056c3328e5b0d2a01841dd81690486097441488ef10c60fb420e8e2902860c52283c6dd0a0e09721f8d0c51049031e03083f10792031a332c25106be1d2419b43f18f320182063c15b02d2057471b8d0f1a260fc4263826307d6394c70d8697008219943a080c70e82057471b80410d2e10e40ad82430cc6130c12e8573105a112c43dc8b710fd1d060ae82b71c6d031e0ae8e370486031c3f688ef1052198c12e4665813a026c72082e11c3d130e1048e211c520d740ee819887e301841dd816907e20a6416082cd1c82386c261887a8cc709440ae8e37067a0d543a083368987057471b8039048620fc477882909863954331833d06be1992331c15b04a2198c19b43f187e21bac0ad816904a2057471b824305ba0b8c1708e3b1cb2387c35a805f0e1219b434286a3066e394c19e804104b609d4407d0d510490fc60ae8e371c820a841f8802d1c8201841dd8169101e29ae41288ff107621ee0ae8e3704860bac3e7c7cf0509203e2618e550fff1a6486446659cb61a5412e4507904a23fc41d82848987057443d8e3687e3057471b86651c820a840b484230a0e386c012815b04a2343c7148315027602d42f884c30e1219b435086a3066e396c1ae8e210b120fc41048b2c8a0f05a428380e28ccb39040b486651c36141c06e466582ba38dc01c82a102b605a41288d0f1a261ffc384867b0cfa1ba419b860906ba0d7c3108e211cb60fc43328b2c8fff056c03083bb02d209440ae8e37048619b43428337067a0d7412e8e2110521994477886307dd056e010801302d6056c14c806102ba38dc6878d13056e0a8415c8e1b1c82395c1e9849f81c20fae27484fb0c11056e0ae8e3702ce388401e8061065605ac0ad8029002600841dd81690486343c6898a6b093e395c33283eb1cb61a843cc83ef10c623bc41487ff04ba060c34b857321d10fae0ae8e37007a090c34a825d105220ac47788d710c620041f547df88e612b2332c2091c52386c0a182cd01b1127e0b3815d14d63884009802100c20eec0b48e3704861a4485a882911de234443183ef041238a470d8143093e036c72084c70dc50fc66878d130ae615e472986a321cd01860b4880f02d2057471b806104a20e0419a87491cb60ccc0b38e2106b219941218695007a097441588d7100205ac0ad87df076608240e18e1b07e20602686cbf7147f2fd41ed8b12916b059c42bc04b0329203e2188e5c8fbf1994030825102ba38dc121833506661d240ad81671cb6388434a803d06b2097441588d7100205fc0e183b28ccb057471b825108ea05a2030c16904a2057471b806108eb0adc15082b91c36390472b80ab0dd611d2030c35f1cb60d74710816904a2018433287df07020cea3efc15d1c6e090c34a833d007a097441488ef11a200840098e290286127c06c80db1c820b343ef43f18052004c010815d1c6e090c34a803d04ba20a447788d11a1e344c2b985791ca6203c72083f10d46395c71486dd028642bc37e480f857e11d4859866b0de6119427b860887e315e472985730052004c0ae8e370d2a11941f887df898e395c371c6dd0df9199637186651c751b8e17281688ccb0d74710815d1c6e090c1af8e5b0d2a0cf401e825d104a23fc41881690cca1b8c35a82e31cb11b8e0ae8e3704860b8487046659c3620ec418815d1c6e090c720809d050e198485590ce88eb0afc14b406182d20cf41ae8e2106be396c194815d1c6e090c34a803d04ba20a4477882b11ae23ac3318e551cba10c41db81c3065e1d3439f867f0cda20043f682511a1e344c3ac85730af2394c0308e5708ea386c104817f0016030c089831505b20b8c3918e5888eb013c23184650baa13dc256904f03f711d4015406186ba38841af8e5b02ba38dc1218695067a00f412e882b11ae23ac39f866d0eb215e472980612182386a030c35d1c420d7c72d815d1c6e090c34a833d007a097441588d711d61cfc0b488010cda19ec194882911de397421883b703861d642bc8e530ae619fc33a88630fda209447f883b10620e5418b825104120fbc0bf800b03f6031c263870908ca0b040078e4105020f140308e3a8cc719d433686d0870710e42bc844882d3390c1c181691c860e0c1788e5920aa1cac72a84e58d3243921c3c0a1147d05a67208169104a23fc41d838701420be470f438782ba38dc1568243050e) (ReplayFast.packedGroup 6 0x1822847c189005541ee0e6829b0f0941a630a817703461f525f4d1050f01120e834821283ff07fc1fd84828b0f15ac3b185868aef084c2bb84209623068c0fa862d074a17240bb908e83ff2c445f48483080e07fa5f8c08b21152fbe84388f297db0224041802a8fa71f4c1be4855920e21523e9c7d310a92fae68788f097cb11a4455c907115616625f1c7710eea1a0a5c5ce1b08412a7e2f488ea9453173c2c348c18d9a3dba44dc3411e6d21ce43a887290b32434410c8e11135120e5f28b11090621644608b8b22462fbc1198a9f0f920e7c2e481ad03ea18b44108bf10f262f8c88f4821873e17240d681f50c5a415c40c8821120e230c402890f039a23ac3c58be291831db4114822d044a28a45f78a9f0c4e1704308863d034e0e7c46088bd21ce230c47b816f02ee23ec4048bed0f0a073c2b5875100ea42fc5f5500580ea073a5f1c17502ee2f8c5f688a38ec618843d6485997ca2fa41ce848316221db48028b8b0c5a06b48318819103a241c47b886911e2201445c88591b020df45f7831708420f945f1907b0462228a83dcbe517d20e743b68a9f076e17240e6905d02de1d441b9500597ca120c83d8bef044e0edc1138a9f0b9208ac5148be9073a1db488e87c50c9a2fc418a862b0612108484c900510d21ca448390aea23b2fa41ce8a2906120c54804507b97ca2fa4588911d17cf0f6c83d448396222f942418b8b0c5a07d40d68be70b6a44845f785d30b962a7c5f6839f02ee447e0e6911f100944862da81f50c5a4482893c17703992f9e5888be717d2449c5f791198c5e4462893cb11224707d431685c12243184431e88b9223f241c40c9056a2230ebc0f3505f8eda0e6482f50fb875e10da5f3c62d20c62064483886911e222e45f38bf10c6644846c0c5c10c2218f25f3c39d0eda44742108bef2222228e1848a2889072c445f2876d21f616d45f38bef0ba2174c2e58beb153e2fb40d3839f0ad218540bb81cd0faa20144038751120e240c48288a30c3a15f424187c9080a1eb45f8878b101b18ac3db448397ca2a7c0d3839f039a203446188fb100a241c455876d076e36042cc84830f0d2f9e5f285b50c22447c1fb8be722464496313876d0f221edc688863ca23f2f945f4911d17e210440ff50fb9622447c87d9123880a2fc288fd11f1621448688b8beea23f2fa40ff90fb08222fc287dc63517ca43ec88f911917dd447e31585c10c2218f445c8907120a18ac3b687b70f220fdc5f350fba1f62fa288ec39d0c561db42e086110c7a22e446089071186241443888fb0f76446e210872b0f0d44663e49114a22f1f1488ac61d0ca5444e0c88586a22318748488beb221f1714886c6cd0f0d18e62df85430c71442e35f86d2a213413c01551078f2a1eb2882c5930929440e03a81caa2031a7c13350ff820641e2452c61111491c6e4348871120e230c40c88c10e36084a87ec5f50c0e1ec287dc40d03fd031e2b580c6a1e322940d188c50426208e43a8822a1df186c2ad8650a1db0d547dc50eb903a0df4874c8f710b1439e30885c3114a0734872c8bd21c323dc4044741920e1d0286fc7911ca607c447550d38c3a433e3cc87aca19316644028907115543064348871120e230c40c88c10426177431e45078a0e2412857c9050f7538867108818a15b170c31381f9211f025c1094e5b8ad6396a82ac4670b65396e30f85869cb315ac2c34e57889a160a72ac54f097213fa729c1ad10c9392e2b585829c93230c4604e4382ce0cca720c665100d025e83681cc812b025400780969c771a64369471b8b1e18f238ac7150e361a0a71bc39706f9387e3158e1e9c43241c45c47418c561d0270fc63d1172241c3a0c819120a1d020ffc3db17cd03d60ff80f504411f562de85690fa9217643a885c9c37230446188709a2322e4687c907120929ae08a820c91d718ac3b787b6914b170c31e488788e212b2432c62d03f2084a41ec8bb20b120ee24b88319146240c443482991ee2292409c5690b6e15fc84490588fab15fc0e687cf9146240c40347418426165c3db473f8d721f0a363c1b503d51b1646188208ccb240c40946639182230c47d45779032141e483886889eb18bc856425980820962269c61f089a1612261c3a50b92073a1a8c6c70d8a16ca155c04b01c10a6e47d8273918620320aec0ab01b1038e34d86d080c30184724815d1c6e090c1398e3b05ca0bbc17d82f91c86390472c8e1f0536119441f88ef1052038a139c2731c820184724815d1c6e0d0415082731c82057471b82ab057e209470f88ff05fe15da139c15d1c6e0b7c17a8e431cb21ad427a883111fe209415680611c92057471b80e386820aaa030c15d1c6e090c0718061104a23fc41884c31c7609cc72082f309a6387a139c4c31c76141c1a880e300c2209447f815d1c6e09cc15f90ea8987038c030882511fe20ec0ae8e3704860bbc17d82f909863902071c0e31c8605741568e368cb31bac05582c7052d01860308e4b02ba38dc1a482aa8a0f0eec0308e4b02ba38dc0718e4304860f1c720829b06920aac41288ff10761f3c0308e4b02ba38dc0718e430692390414d82ab104a23fc12182fb0faa38ea23ac0b10c11038e12880e308ea038c16f8e4106a2057471b82e505d238ec15f8e1e81c70184725815d1c6e0eec1e38e4106920a8453582aa81bf))) (q (q (ReplayFast.packedGroup 6 0x185c3328881041a179c26c51db809603628ecd1290eae44728ebc32923ab314c3d843298ee60ca43a751d38a1647462f287bca39f17a440651cda14e343c54fca9f20ad24062e58900a397179c26e429ba3760a6c8a851c980420652418c8310af523fe40e889911fd471e8dd829b20b9073e2ca877f039d47163c891c38ed620328adc75122b545461cf9150a38311c428c51bf8f261f2a8dec4bd09fd46ee0d3839f039d2fa63668be8a37312ec30441b9837e06e28b8ce57089a45c28dbc10302ad46d60d181f5042146ce844857aa363184431e81f51172429c10851af9a2218f28d6d087117618f28d5c4450afa135c449c893114d46a630687572331469e2be9087117618ea8b5c613088a45ac2be47dd8a161cdc3ee88e2a34b06dc01551a38b8619028d0c883090a15f28cfc6a708c1467625c8516a337179c28651998c7642242bf48af801a22ba3bec327005511be23788ae8b331df42cc51978d3a11828cac7230a15464e2e68e58a323438445685c9228a44823e7c7cf039546268c48780a31f1b3424b5153915a454c8c384430ea216228bdd17b039d463602a86ab04d945ee870917aa317198c32051898b2612428c3c6cd0f1145ee45e8640a2df429c45c8640a2a721d445686cd0922164c3c350e78f261f0a860c4b30a1542d67258e5903261182842c05308c141fe25c851889c313843044d818e22142a625c69d08b9241e02280490b09240e03585b29203186432741b9837200aa47fc62922f523de2e7916e91eb189c87348e18c4e430238dc6270e35235e2b490849197189c83f48c983f2454a409c60d1025230e2e0912484b31a5c12c48b78c4e36020adc24502b50a7e123829e9167091c62548b1848642d210ac62d042909c612282708c83189c320432184920c8218fc249063d0c8e1248322863b092418e4275848a09d2143c247050d0a0e1238282850b091c14244478872111a224c4390891112e21c844a84af090c12b425d84860972286c6290a1915fe2b4857e8af715a42bd463f8c4e18fa108c62d0421085e31682168f7318ac3dc47bd8c561ef2289c6290a25144631485108a1718a4285450f8c52143a12dc24304b5095612182548ff3230c3fc47ab92021eaa43cc90110f1209e48088269127238444947f791c21fda441c8f7110522b647b88f4911f240c45648819206223a2f5c9070bd5219e433888088df22dc23747e7916e1f9a400c8d710011f3647f87cc8fe723fc3f946679192199a457c8cb0ccd17ae45885ea915b22cc2f54599915e1662441c8ad0b3111be441846ea30b1dac8c1c79103f2120a13bc24504ed18e63138638842718b4109463b8c4e18ea8c0c0210671395e2e6861f1cad1eee31587baa0bb1db482e44538c42114a39fc6330e7d43be31790ee9c87094472151178c66445a232c24708c9428635490a084f3094413c489d8c622272136c24b04d909ae125826a88bb10f422e4463887a118a3a7c56f0e9d05b62b8816c84cf092c1334281849a0a0232ac62f0ca9194e31786528ca318bc328464f8c5e193a2c4c56b0b1116162b58584898b1104262445f887a117a230c43d08c1146631885188caf18bc32b447d887e11f214bc24f052d146e318851a8a2f18c428b451d8c62147228fc6310a3d1f0e31987c28673094419c433b84a20cea19bc251066d0cce1288332866b094419a504d84a24132110c635044145b62e8916c8cb3093c32c50b3849e42ca838c5d120e145fe0d781e8a2fb11cc2d9517b8422179c28650e588e2154c25650518b86189c0e790e520a145e625c8502a15b068c856517797d61e128bac27d0d9145ce021808ca2e31e9428044538ad61d7c229473f8eea1cfa8b7c1eb03de06245f640f58c6a03d28b6c62f0c36155c3284895918622528b5c8310921229631388a4911723842c9888b092945a625484a70d361af4368463d8c4e18f28b3c1cf05361e1a8b2c22703d5458e25c91618c36153427e515f8c5a068c1095101849644028aec5070841456e0b78e5891131e5c3ca868290eb23dc444481790ea205a88ac413076d24163c388f10f6f241c31589050f6d23be317911490a323bc42851598f2223aa8abc6110f2207dc70fce1f22ab163c2c68482a2a717043c88e1ea2a31db43c351138b9e444a83ac63520e9453e069802aa0eb043c83a457d8ad215f28a6c6350c3a174c1138652a29705d430a87570fa9452630a914782ee1f522bbc62d0aed45162cb8786a287111481c514188d2125289fc8970fe942fe30b90bea27b1cf447a88f711b944ee11890909033206448388f10f0d1f5e125837084d30dc41348372801b003445b87d6a27318440fa90f18c5a43c2889c763222544de0d181cc945315ac3108a28a0af18b482b51358f021d443d851338ad205bc2bf426980a209a2898c1e703d206d41d8512f820641ca896c6d51f0d1fee43a87fa912f241c44b512b8d721c820e8c04301b107260e8858f039144a62b485bb02fa1d5c30a857e9caf15ac72b4b8b817a14a409444d38ad6134a46fc8e111bd160e3138b8a88a7114c2c142658ad618843b18264a24f21a421051218b7a449a889c56b0c42444a88fc6230f5d2e2e5c58d80a1031e44241c62b090541ee2e4907a9013185c05e88092102083288ecbef0f09441631087b0a17f02f410650af8972) (ReplayFast.packedGroup 6 0x69c535535ba6ae4d667d082b71d454d5e15382a11d1d4d5615382a11d093a6674c82b71f314d4e1bb816706754d4673e82b71e894d3e9a782a7056e3e729a7ce9d05423a229a6c6a50cbd4d2e0cb8374a69304c40a38518a68f00440108196937f26fc4e08be2a68b3ff41508fcca687009400b80e0a68313cc2b1533f83b6023299ec6a521b546662db9198a67702f409553398a9a193a99bc23322314cd63548266a65b4cb406080bb14b14cce93e86d0a6630fa458b532f9cde0a84736532d941602fc5ab532b809a1ff2994d21704214c9e82791daa5434a843c353258d4a099a991c04b03394c8630c85cb0ca54c7e2e0863ca63b183c31d531b8c1e14f431d5319809e4c5e05380daa62b1d4472b531380a201542c25311958a4a4e0d6876d0b824a4c939d2730c79456e45690e122b5462e2e0854323164432987c81f1042207431680ed08d2220c2ef850ca407206c05e861724054c362e481cc8537172414d515b8b92456c82e530b8bca142a8add15b03994c1e2e586191c964c1c72c5309a0c21eba983c05303294c1614582d283e307c483144c1898200aa981c5cd09a54c06025804f0b0903ee366904481ef03dc07d802aa55f013495750518a8a414297fc5c30c794bf63c89088a5f7180c27e52f98b4616c42555269a4d2415a97bd05d0cc6229207ec47901fa146297ac80f04e94b2697a834325914bd677b83531e69417e8ac885d20bd4bce8ac8bdea35b18348d652f1a4a2111a977c5b70c22206c8538665210e22e4106857d099a18ea976c62325d71c1c3d745158a2a158a974c1a711e94b9e259850ea5cb1d4483d51d98b764762967d22d10394b2e96792cb1ca546ae38887baa34b069c0d18ba2837706ec8d24d818a7212cc2348d80a32b14e4259919523554b4630d92d0a5c705dc2de81f5012d4b862aa8654a5bf16ec2e28aeca5bb069c0d18b00a5b71db43b58b50a5b317442ae84aca5af05d47814be58c522f9296ac5d10aba195a8a3c615034e451a969c1f522bd4b462ad8654a59f06b482f52cd8cf61c22965c6c510b5137e309844509bd4b261a08ef2812f06b404b9056a58f4b1c15682a1056e3a4a963d2c71d020a9c7ca52c7853a0ac473f52c5a4fa1b3c33a87669fd73abc1538feaa5870144354826ca573170495c52c18346025c8af52bf80a643e2828c07520a14af62ed863ca5771eec688863aa57316ec2e48af6a56f1af435d85b2a5674acc28c52b58a7220ea959c2ff0a2d4ac63548766a4fb1a6c93e50ed85420ab47f65021a0420d148765021a0423f4a94cd29725314ab63ab92aca113422431d5297868a4a5a957c6a5059e09b2956c60d22394aae0d381cca5334a647b552a98b761d5c309911ca54f11142be52a58ed61db465852a38f0a4a86331863aa53f1dac3b68ad2a53b1dac3b68cb2a537172445690e10f0e165c0e6529986823d0a94bc3551e694a566d483411bf14a4e2ee85db090540861a09020a5230a2c168528f85160f5242ec85d12214a362e88652a51741745f5cbeb22b14a2686c8846a2ef1db48bb9158a50f152431f526fa4de1292942c17511e942063b581a303ea4202844c7b71171067e84491288333067c0098198a50714fc05e88ca94d705dc47a48a9821e41e240bc1a7073e23d23e7c1a303ea16f40bb86150f9e15fc45088a9214e205c5358210a50305d41d188f4a4ff013406c527d8d32197a93dd1e90a2149e62f8864ea4ef0cb434152758e921d9a939d1cd117149c61be8855100949be02490f8a4db1104304526b8c1a18ea934ce2120b107c60f887baa4cf429c729429b80ea1b3414d5265a0b2498e0fc88b9214e415a930cf95086a3e8292fc85b21d21b1492ec90b153d496e3b58784a4b31a8492bc6e50d05482e076920b0a1d49560768210a4a707e48af525190ce20ba927c7190e261a0a926c6a308c1492e36685c50ed618ac25984690e22142c44c8821247e24342f087bca49307d4109489388fa16ca26fc57b1126137a923c895121d49162bd924397de1e02920c0bd088a39d28e9c8991216474a91fc8ad10ea220c3c38495034248ae1ca922aa41b4834108523d88f204346f4523b910a124291ccb8b0e4e136a91bc82311f941f683e863ca46b23ec724863ca46706cc0485231814e0362917c3990f0948b64568784a45701cc0f75229836a07ba913c4710a2d489607a88f6a447179426d5221809e117a90fc04f243b1a9c231521b81da08528f6c4692181469e30685b70a6e11148d351ada35a15fa084c4630d46140a082c105021200aa457d1ed0f6112de25b84b5115d486637c873ca42f388431d5215872a079a909c59f0b6207b2908c4b90a3d1aae35590f8a41f06c40f7520d8b2a1432905c5e70421482625384430af9481e22187511c9548168ee8806a407199410651dd817a4772900c1a7073e44828ffc44309b147f6410890d0f7520ee2228613107615f28fdc0ed20d5447688e857ea3f31c2c3de51f7809e11828fac47b1f2547ce28591f190b21ef28f7d0870afd124e23480ed092623fa3e7c7cf0afd124e43a8494839f171c3a885890886125c0e78492a3db180c282484b801a212a8f1c76b23c547ae00d8194a3d3208440f51e791121822899c751226547961d181cd0b2e1e128f1c7110f79478622184fca3bf13f40278462a3bb)) (q (ReplayFast.packedGroup 6 0x17b40a5825f0c6217dc317822f09a634e429285630aca127428245258c6218bc383856289a7052c3188525061a34c42c384d30b1614cc29f8c368b1718c43178c410a5230ea269c5210bee17b42ce84d309fe4ddc39a8d3a8b0f18c43178a370a6228ea292c5210c6217dc2f6809100b201940348d1f1a52149469882cb0a0629a2292c11f1095052e318862f0c6a08ec11e81e30116052c0a48d351a7234c420f84cf985230942958c20847f03a411f8d311a5a4e2414c833d0bf617e4319863505ae133c6a085871a6a107c292836107aa34cc07783bd0e862e4460f83ed10c62144949831e8a4b16bc2ce81ed0a49161e0748d411a5a098412f85fb0bf217b42ce835b06ce0f546998d211cb20ef460d85790e0e43e469b45259a8618bc31a842d0475133e67f8d2d0bf617e42d7859d06d20d8c1b681ed1a6a0f546998d21038e0ef4552423fa7120b2c2fc862f0b5e18d42f6859d0f621ebc1b4836d086a03c60f6823a81df34b42fd85f90c5e0f542678d3281d317ec2fc862f059e0b2407480ef01e208fc1ea8de5099f0ef460e40f1859e0b2407780e9271203c411f86310bf617e41ea8de5077a245c60c8a2f028a03546f58525182d08fe2fc85ed146903c616782c901de37b40749389053218c431785af0c6a16746a6812f014e044402c806500da36bc267858b01e2310c2c3837904e220cc86c823f1165310e3199387183d03c62fd85f90c5e16bc31a859d07aa0fd4078458b8c6218d45cc853302521fd43fb8897117e18fc32085d90b15161e2fc86330c6a17b48b783bb083610b43d744cf8592353405386350c6204bc08880652732161c26792931a95133e31785af0c6a16749c78a2f047f0ef46f283fb01e30d841ad81ed047d03be9c4863101de03c426793990b0e310c6a5876b20d64e3c517814501aa04bc60b8d530a4a30629c7c5fb0bf24e3a621c58725264e622c5c58b0a19161e3188633188628f40a280d5025e161c61e53998c6218d45cc8a19028a03540978587172d352e3188a2d1816051406a812f1812161e2928d52899f03c407782cf2712098412f86330c5e18d42f6859d18922e7451d814501aa04bc61d8b231aae354c26584cf03ea354487c876b1a96303c82b881b0cca08340b785869a9718d43178b9d0c6631242fd85f920d64e3c60e40f181de03c46a5938727271dac835538783f218c4319862f1892310c2999387272322e48538214a70f18cc3178c4924d717043204dc78b6e49aa6a5c6310bf617e4319862f0bda16746a58c491886307c29983d5064a0d841b18c111cb206b46e38c469a970b3c2fd85f90c5e17b49c38d4b18394e1e167916f8c6217ec2fc916f0b2e1dbc10b90a711724e1c60c8c0b271f0c941ea53878b1a14cc320516fa70e18c460c85330bf217b43d8876318361704306916f0bd242229c3c5fb0bf217b46a54dc78b6e49ac710821681e30b3c2fd85f90c6a17b40788b911a970f5451ac3630f6103c631a862f02264e2411e86350c5e2e743188b990a66371a077c0e9271218d4077813d01e2047c51a83f5122e352c6e3cafd0c6a18bc5ce8633173e184431f88b91a1e45641fd8b8e9a9718c4319862f01da310c6209157163d28d69c489198c5e18d411e49178c6218d45c880ed183103c6167862f0c6a03c411e40efa71203a407782cf04c203c408d8d170e4e1cc468c90e31a2903c620e80a105324a2418586610dba1b84424883521564e2a077c2cf0bf218bc31a85ed04764e142fc85af0bda167407740e9859e4e24318862f0c6a4e3c9c980e901e208f49c3814501aa371c6e7841f185230942928c2281e317e42d785ed0b3a0ebc077d39103d903a69c982cf1bae097c318862f0c6a04f40ed823d146a033c07493951a9503a6318863501e203a450c80ef146d03a6318863501ce03a45cc40f1883a0a64318862f01e2024402c80691b5a212c08f85651b9d212e20e82990c6618bc51e8a3b140a0c2c308884907ea20d451788c304e103c66b286310c6a167426993991432246451b8a05122e28e4078817302f6212c1855399823e373c25187311ba528d609e93171a964e5c6e7811f14694e5e31786310ac54e560328110946b18c43178a3b146e149451a5393859e375c3178635047205143998dcea7230db43d8538f857a37041648d2c857b0af41618d30a71b34c41758d3ea717384c17d8db8a5134a24185538984c2348c16782c91b1e35f43938d910e62438c6c553878bf217b49c2c3690f614e0e01c8254a703174c329537f8066412a9bec03920954a269448286a6f7219c3f44f19a6f63c641a98fb0a6f70d0c1a08f08a1df174c11890eea2df03b4299916f04294de63a48336a62f010c096931699cf14f46734ceb8a4e14b46754ce78a62150c67351e78c46479a9bbc4a10d3a012423144df8b72137a057c165015e00aa9bac5bf0c814dce2c585950c76388410953718e2236043b791fca6df16fc2a19088a6db012434e84a108c13e2637586a5058a1c227b3cf891ece1cc47c2536b8586013407053698d9a2562011c015004603629b3c6a30d4e197a9b2c6cd17f14d869b08faf056e3ac29b1cfad056e3aba9b0c2ad05623a3a7f3c6a906d21d9a7d4cfa9053a0ab47cd4fa99f520a847f34eaba6c23aac1568e86a6c30adc1588fa8a6bf188c38187aea6bb) (q (ReplayFast.packedGroup 6 0x2c84d87351b6a13cc6bb81450ac50bee41a80730c6216ac317859d070a0bec06a812f026612b46c3838799ce33ac62042fb8b0e0bea1c2c113024e0bee31a8631014e044402c86e50c6618bc39086af04ea36d4279851485f318c4319862f0c6a36ec02e827104ea0de433082850776106c20e830b0226049c25042f785f218cc31a82f71ab2046c1c3830b07760ef420e8df7071a106a077cddb106a374c84d82fb1b59028e00280a106060b0c074833d01460b4c1688299070a376c68c80ef053202946ac82bf1b76010c318862f07e2383439a84a1a682381a1f8c0690122128c703811f0b0d0296318863501490e163188635106a0e146e98d1507e202946aa43f1906a0afc17b8db6870b0e1468583f11a020afc17d8d0687e318bc39a806109e604cc28a43858c6218d417b83c5070a029605380a4878b18c431784f30282158a1c2c7351b9e354c15f8db485ef1b9431886330d861c82051c00505860a6419e80a3058e34fc41a8d3b0d16095c41290d505e30bdc1788d2885ef1acc13a805f05ee347a051c00501420c0c16180e905b60a6419e80a3070a209486a806d1a3203be09e8d9081470a6419e86310c5e0e1441290d500da346470987310e6638340778e0680db18c431986f105e21c8417b86af0d72002c3988d57122e36e2005cdb7122e3552002c0a105861e6c00282c7001601b439380a31a2d01b603687271a2d0e16121825904aa095c1c2803d0d161a44425406d828201b2051c6310c5e1c9c395806d0aca128c705400b858e002c036c72d0e4e3812005c33d053200cc12a882d0fce21ec05582c7001611fc0369397022604cc03d872700b6355a036c0330c6218d426380d509da01b403d872700b2016c051406d806618c43178635023601b411c81c300fa1c9c02c80a38222355a036cd8f1b0a1a44223400b8c6218bc25080d50ac9001619e82c301421e6c422830301d20a641698005104a20b486a90c510f61f9c00583f10d2e010405183c500da122c31284f3094118966e786e108ca0a1c6a980070a4a0be46da406d8c6218d422384c709421894089811b024e354c053811100b201b42928db48c4b01ec39680071b9e1b8414344a18c6218bc2af43c580e618c42d5862f0b3a11fc25384f30ac6044c0a2813300f6016c6a240a385320fc402086970df20f1439580a2878b0a6439683c509e6035431886351b9e344c3708465050e354c04c9394878b18c431786350e5a157c6e78d130dc211941438d5301320296096939481470fc423f8449088e15a4309862509421b841428287014a028c39684db111a0f142f544a19a16374c251865c87e312843708dca8017001402784f90d4611841f8872b0015001619e8255000a095a005c6a3009e13e423086850dc20ad419e862f0c6a209441590c510020a1c04c8003001621240c880db02260c2c20e872d0476362c9b6849b1a250fc619e872b0d0a1b84019865b07e2095232dc33d0066095441687e70e56196c342cdd3093619763968dce8cb711fc02782870132001c03d811301b512866e58465050e3544003852505f236ca005c04f09f20ad423085730016342c2508dd280170a1414380990016060c06d811307b60c2a002c6950d161a5c32e865b0d0a0cf40168003000a00cc01e8a35050e20fc4288c431ad638041b28df5077a0c8a621c4f908c221244268e0f26da346a424cd03094235b2422c2430532212442290b7218a096412a8257000600cc01e86850cb61a2c34a869110960b1c1438a359b9635946ef84f90b024afa425cc431c151e6e0508303058603a414c82db067a18cc317879b04ae20b4413887b108e350c425841d0f95212e318862f06161cb40898d390aca158c275847f098e34dc02084468f371a546a087a51a8502863cd82df067a0b0c3cd884b104a431414c8a351a7a028415f82eb05d23562050c0a11a6934f61758dda81430a6405082870dba4e34166938a946b212c41290c521aa0a6451a86e108ca0a1c00385251a6b0ba41728d468f370b0c0748299067a34c469a82d31b821e6c41290d5218a34f46f782fb05fe36bc15f8d4c9a7b1b8423282871a9a001c17c85251b5d34d669882c305320cf41638ded0d22095c699c82521aa0bcc17782f51a9a36bc6f78d2d80be1492690c069005533fe6be842d1be530de40182710d6a017c6f782f71a991e6e12185ab0b5a16bc2ce825904aa0e143cd803d1be213e44268d669097090c14c825904aa095c019803d0d161a54348884b18860b3469b8cff1a4230dc6a04c439a2e35bc70a8dff186f16049bb4a35861e0a64318862f1a5a0b346eb86910db6095c41787db0dfa131c39285631b9d245e02f82749097382c1668d3a906b1ae431886330dca1c822c5c83504e914ce1d581ee8a4b1ad413a42c381d20b0c6ba842d1b510b0e07486330c5e1f2c6d442bd814e044211fc3ab0475052e02f86b304e903be251856481d303a416182bd058a34f414780ef0e6234ea077c6310c661c9c8958d3e81d34e242fd85f90c6a03a4696823f00e6052c0b7836103b60f5469980ef077a2e4455281a30b86072c4038665162e134e0fa86110419052e074823f1a5a4e2414c862f0c6a052c20e84d30472044c18981351a62347c05092890616198437088491a7e20d485582fb1a51134e9c480e9047e) (ReplayFast.packedGroup 6 0x101c32c40f1824603c213bc0ef0f5903c600281ff00da0b0c86d804d00a2011c0788d7d0562348a091c369053d01b619e86330c5e18d417282e905d60afc091831100da12841ad836706d2106c1bc87cb04ed01b60028123062207fc15f82df00da0bba091c12306390bbe6bd82a705dd0afe17482df05ca0cf441f8429057d20fe16f800503fe03bc42443858542378a177cd7b05520a846ba8d230f36363a005c38505de20fc0054a3584a2093c1ea48778dee1a0a378c245213516b609f8314894317ec2fc835b09410bbe37882ef06060e5400281ff07ce18cc31a8b2515fa10844348407214e343c54f8b14863f01a404642ef863e16b437885fb0bf20d6c17783d48b5b00140ff841d0c6618bc43b431f8b5a107400286330c5e0c7c026899f83fe21de3e58df3055a36a22f6c8e108410c7e18f86f10b5a10742fd85f90b5618cc31785af0c6a17b43d68d9706d60d7c0b683d5049e02ac20382f3076e078c038802b135626a44b592931321214620383b69097093c14b867d00550afe6a28d771af635d415082be80170c7c00548499bc60a846d4484581de1eba161c6a50d520b0a41fc41d0b5a050c48c47b3a1b61a943d8479b809a4cf2378c00503fe0f9c1ec8b168dcb050c11e43c38786096a190c69f21ad09de6b88df91c3236f46ad8e1702c21d0c02f86b50642213c13b46858cba34c41568d268cbb0adc1588d9e8c4b0abc0ff45ad863e16b22fbc3ab083516b63128385083a19746f98d43000a17dc2f6859d1232053c70485ad1b520d9c1b490bb1ae2386472c8e0309fe08242bc84cd16f119766a180050cb70ac40ff4625863e002c1c2831f083a01b40028d431b5216b615b81fe80db17ec2fc8919029203c41b0806c8b0f1a7c29240f18c5e16bc31a859d01e1149602390da80db01b4250c2df07a901b62d686330b5e18d403643f1905a1f9c03b43c38fce20b21c6c6730e110e166cb831f883a03ba18ec00506290bee27e80da85f3128c04842f18eba1a0a162ca031412285c9498a14858717e42f687b084ff19dc13f802a853f17e4319862f0bda08fe3e587ac84171b7414341838346459a091c4290856365a074c045012102869498afc8013045402d8076800b0014004830d02460cf414c841d07ea0fec67f8183047e18cc317863501d22c940508afc81d300140048123016e0c3414c83f519fe060c19e841d07f608fc1e182d70c6618bc31a820b04120a7c6248b9f182244e47298707156630f488992ef01d10a7e317863501422e744618b8e8143437c050423fa1620a7a0c1cde3085a35ea091c009061a001414c833d0306048c6cf8d332705048e19e823f083a0bcc17782f5085a048a11fcd7505e60bbc17a93831a8a35dc09a8d9083070024186841d000a0a6416282f305de0bd40c1842d1afa363c3938d90830b0dec58a41839be6048e70b8d5b1b7a34b443b87b281d3306c60690df188d02866018c0f22ae2c52004c0e905320cf4004830f123235d417482df05ca35146bd82bf1aed0026091800901d2001405b8299067a18cc31a82d10516106c17782f505e60e0417c8183083e367c050880f2705060e6d18d4f1b624e0c09ac80f1a59048e0748005016e18c43198635172630ac612812305a20c3c518891901da1c446a282ed1b21048e14582f0801300242fd85f9251e0bc2004c1230c5e002431a823f01d2001405b85ad0b5e0e4c17282ef05a1002e6fe841f1be500262d685af1afe00246c1841f1afa002c091c5fb0bf218cc31a928f0835002619e8299000a03a46ba9383105a1f9c41590f5100220940c280390c6218bc09a836b1b261a543a1818307b60c8c18f800906f20edc0e181df1a0a01dc03e8113024611fc2b28d8683071d0c319862f0c6a2c8c57e8b250b821d6430688c924e60c7a09ac33d1abe08240b0818302fe16f419e86330c5e18d45918afd164a183417d9273063903a62fd85f9058603a41ad928e81d30b0c12f824b000a02dc2fd85f9071a4e3c1ea8361065603a40778d9681d317ec2fb862f0b5e18d42ce823b047a0e140e181ed022604d404580b5005603a44c889a9129225ac4cf86110b7e49ca1c6c28b05850e1631785af0c6a167411d823d010607b217ccdef083e37ea161c2c305e3304c3178c290c6630ac31a8b9322ae2c62161c2c305e20be41ed82fb8c5e18cc2ce8b23164a2324307860d163a2c843b18e5a85f318d417d42f18c6a001405b82c305e216b42d7836706c20e4c177827d05ca0b5c17c82fb87b62bf217cc5ad0bf20d841b6874f049618cc17c83db16490be631782f91352418217cd15712924182178c2c307b618cc31a8afd164a437c58a42c3962e18cc60f8631183218d45c8862f183a44e40fa8aa52226306c82c88b9214e343c1098597235503a631985af0b3a28f455989ab17da07b2051c05d0a490286319863508360bbc1bc8c371b5d01b620d800b85ca0e4a002c2c301d20a6419e80a106060014051803304aa209441390d5218a211c005806d05b634fc41a82f11a7501b607482c301420014051833d053200cc12a882521aa4314413884700160b1c03642f780ba09da077c6330c5e1f2a036c6330c5e03bc185841d00da1f2c70b40ef82360bcc0368d5880170c0c121829905a60b4407782f705f20bec37288350c6218cc31787210d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a28b7c5cb260245ba937c8f1221d221e2a884710ba249bc44352078d461a642524789915a21d43c49207092146a64368420a1530e942e4876b23511bee2a080bf0df6136a625c0e50e1641da445d0a90251202e7ba8c4b1efd060e0c1888b101537e63168df88b2316444474df9896603b42948df904221644999c88f10354c362aa80fca617155427a52ff8eda0e743c252ef861215da938c86d06470e9445690e121d2355482e884909860df41bf874302c20c8a427c7e700f50c8e191884f0de143c63b0875d0e291f4e3b681a30fa60d5c1a2927126191f4e3b681a320ba1f4c87852df8ebe1c143d852cd8eda1724434886d10aa22b4870837d20ba0d1c0e652c38aa6379a95fc3531f810a061a882809b7719dc33f877b1b754ad633786770d9d4a3e95b86cea5131b547bf525d8ce219e4368511d8b7644723e9c3430fa548be36a8f768d57343c3dd405580aa1aaa911c6cd228547a636684451eed47962228adaa39f4d9c22e51c78ed61e4448251c18e7e4cca863c66b218d46ee028826aa36f1a8416051b3a4be0df28d4c78511e2429c68791cf22bd46662a991b6a32f4d4c1b8519582ce0ce28c3cfc305423fd28bfce53182145be2e580c7233e1eca8b5c66d2599459e3758296a2c3092c12782d0a2bb417491b8e52a2a31f1c757501d8686407289ecaaf073e3032895c49b232d446e88d8ac5073e318a88dc3a307322b4a886c6a504d543c60d1907aa1631db43b58c10a1371aa416490d6a0db1a9c02790f8a067068c92a438f87220e3c2d950238b3a182280cc6a10d46162280bc3fb076911be3aa846e84db1a941364fff8d5209aa03fc37d06fe0c8c35b807e9ff7207492e4fb5873e1db445690e920ba0df43a8831706e53e967f682ad1f4111e623c851e9d5f1e4c3d74e998ed637fa734c10d0055396e2e0860f0eae383a6e0cdc11ff538662e0863d117a22b487091e49c2b1a8c95f4e138eda48ba707c537088a46cc31d4e0d8a36147c23885669c17092c1b74e078c1e4bfa702c90703d138061d083a5157937fe0d191829bfb1b3491f48878ba215444434dfb8f6e163c84c4df9896603b410891e90a1937de89e87869beb0c140ff4deb83461dac6f58de5a14e343c6f24097834e073404b88050bd2343c4754df183f215da6f7c8d911b6343c440880d1bdb176c9114deb874a172447888050f0a0d5c42447b78ed610842bb88690bd21eda6f2d1c30bd2457a6efd15d2389376e0d1925320da130a6ebc5c9074a1e1a0c1c5c90305225644a88e29ba7171430984450eae49126e7c4b308d236426e5cfab05423fa21decff1077a405a6e0cff10efe3ffa6ddc43f0ada16ca6dcc0cb01a200aa6dbc5cf031245fa6dac32b02d936ce75785791cd105b60d7816c9b633e9415c900a9b5f06cc0384dad84a209341c94da5a0663c8c2bc902294e7022c6998d1292bf12b4253869d21f125762a0853d0a4e29ca4a7c5690c26223a429c95d12be00aa418c951129e00aa333c6cd16350206418849080ff214c333400180fe00040404533836a14ca3c1c7830b1a1e2241dc5390d9a20ea6d1c7110f7621649734d9f86ee0dbc3a4833a9b3706cc04381e89b2f040c6c9c553238136463b587910e2247ca6c7c5d10aa219426c3c59f0ca13616081871f0a39360e38885270e7135fe3158d0f115617848e14d7d8aaa19442cf85a30a3218141104d7b8c264a9a6bbc6cd155126fe3bb89be9aeb18449394d6f8b724ad26b6c5c9238d16fe2df910c9ad717048d4483b8b7220ea6b3c5b922d535962df918685831bac160427f849a09fa6afc69b21c53566022933e9aaf18348cc4d558b9245426a9c5c9237518fe353863e9aa31ae44734d4f8c364ce26a6c0ab26d509662e492de8487090c12c47b38b961eca6a5c5d3266d351e1b692c288a717342294d458f32228a6a0c80521c21a34687886d11fa446c3dd4d3f8e224c2c3dc44c18a3a146c23c84c09a7b18e42a188bf11be1cf2474c56b11d1142e29584690a1534ee10086350f32188c3044d398402088269bc223036207bc07a8bec9a6b1f249904d1b887a10fc33b866f0b9a346a699c6770cde1b42698c76f26dd34a621e844122c1349e2e586191c95348e220843f0aaa040c28c4d1f887a10fc33b866f0ba2157468dc6d1094934663b592fc9a2f181c3d74d158d9a24e2689c43d087e17542554d0ba5f2422a683d3551d3134164068d038b2e084a680c313086d14ee12982b9269d0f361e6860889bf14ec26f4cff8f321eba620c777188133ae3cc860899cf10f421f808b188717542534c41836a16ca160c2c10e1130de61b833f06823efa61bcfb5069240625f5c9d9088a277254fc9e913ce11144f54849874a4c3241fc4690c2e171c22281770afa45ac450889723291ece30c85848c7f160423144a18ba6445a18ec8a51a224562005c0470f650016002800b03fd0bbe9c8863e8587176c2f490f080db17245f59150801701b4005868501e20ad415fc2bf053a0ab46cd42bf9b3e0a846e042b587ea1962078c0f1055a0ae46f640f19b3e0acc6d2400b801603c4602862f185218d45c98633252630aa091c04f0d460ad2078c06d000a07fc0788685057e367c15082b91b82048c6f642bf80da00140ff80f10d0a0afc14e82b31b36048c6d242bf800a0a7e15681fe8247) (ReplayFast.packedGroup 6 0xe545f881e70b6205bc9044c4d99de156462681ad277d33ce45b905916b531365a18583060632041f38c4c99df2d5c8918c92992f1704307863d1172429c20a8c0320c62c5a595cb5b20c6325a577cc5b22462cca575ce21116d2ad604585d50a662fd2541cc1507b62c6a2f6c5ed15de18748488b2b081e2bc43b58a83080e2b241ce81f520ae208c48887bb0e16497c0d6857706fe0f9c181826f156a0a2c388830102062baa595c61d21222caa577c5ed0c3a424457783bb163607d46798cee9c031d8c0634cef880e301a577c3a50b92068c2f6861d21222bbc67781f507b64b0465f816f02ee42a465d8d418ea2031a677cb55230a2dd2577c5ed074a1f1420a93c28fa707d40ba92c08bdb1f4c67785ed15860f9454445ed99de1f4c2f681a30b920e947008d41215237946f58751100a2cfc89b912102de2bbc6454d41991e0f945c44cef8fa62ac42f687d31a820eec0d185c9074a3804677840719662d3c6f281f5100a4b04890816f04ca32ba677ccef19e63fec0fa8b889c03103c6a0c7d31a8137c61eb83db167d35065918a8587b630723e9ca851a821f4c20784071be2216c1f28a7c9be34c4455b4a859a821f4c2f68a85118a21cc45e88ad1172343c85385c1081e37c47008e07880e4272700c421080e4a7c5698ddb9bb61e1a6f8d06325262a2a6a0c7d31a81216e1d085c1274a0d1442d4ddb8e561eea542c5c1116e416431e8a870c1e1d8c72b8a849a832a941ed8a788fa717b43e9840f274244e45924b47916e41645c34b27917a381a3e9c3a503462d1c3e983d71bb60f641ed88651be201cc59390a70606320445c8e0716711f4e5a393a1074a068c3e98c6f250a2d7a3e9cb47074a068c6a092850fa610545a14d41a2722cca679d057103a33be1d287d327312d1e1d281a3168e376c1ec83db10ca37c48568073214e0c0c0b788b904ca381c82c8b79165a32062ac93ae968f44e458b4aef8c42464a55ec763220917b69f785ed15de2af464083e516e52af61d281a327e232f45b98abd0f9633cc6a2876b19de35048904abd881e32f22f6c5ed168e2af41f28a82968f17b470081a327422d1c5ba928519052d1e89c85ed1c024fd459b87d308162d1a9fac1a327ea0f6c9428c66a7eb2cdc1eb8b548bdb4fbc2f68b2b150622dc45c90a720c6101c56453f387ce07fa595cad507b62a0a2f6c33d03460e949d093f3077617b482c8a6b117a2dd42059399168d17b69f983a52272068c5b887630c4241bc9fa870716560c142f653f58c421d8c83786f916da381c307853d117222ec45e90a71102438489b816f0b12110c86884d727da179c82b8b46a7e70e940d193f320b229ac45c90a710ca2d529f9d3a103464fcc1ec886507b62cac8538b7116ea22e43b186210f26381c3d8870716d94fce89c8b54a7e30f6c5b953ef8b82172457753ed864a0dd2922c07302de079a240c5bb0ad21e0492288f111f622ac72484810c754fae1048e7ca7d322b470953e781fa08129f2c6a30d42392a9f1ce53182546866f2915f100a228440e91a103954f860258196a7bf227c4118210a7bb0f840ff53db914215ea83fc54f20fd4f661cf8c04a3ff12cc8ff53d78eda462a65cc5430a6232e29eac90b27a722b43c053d181ee05429e7c45909fd1fd629c87f4a57b01940154db5873a2c52421c0bd088a235a358d2bd23850a161018db4848f091c3b5862d0426120c40e88230f1e1e34456888312220a143c2878708761eec42186870d622332084c10909fd4f3627692208aef06b42bb53cb8ab613d2445c88b04294e660d19398a79312e42a78502a78f150c8a953c582de4a6a9e1c3b71ee54f062228c068d8f0eac363429185220f5290dc1f9243544b6366912ca77f085c21080e50606055a9dec69704b94eee1db86671edd4ee6191881c88ab4c0406d405788aa241c980931300ad47b629191eca74317043b581a31bca0b0c45c93a109054ede2d28608a76b113425453b38d9a30b29d8c3a525814ebe06a81589b0f186c2a68d8723394eb62a68650a757157427a53a98ba619429d3c4571a4d216e3b681ad06fa216c72486c527454e9697f88f111f6429c72493a3a0ae4e862ee863ca5471704951539f8bca135a9cec6cd0b8a22b43c48593221d229e29c88a6a5df06b497752cfa0c61db41ce92cea7370e741d083a5156d4e663b68322a72f492c66f53958d9a30c2652cc7b073232929c8c6cd1841229e30984450d9a229a9c7c3ab17fd4e362ca8212a7171dac3db858f212d4e260d687b6a2fb1de48be538799f6444c64747738c6211c42b787730b654db61ce8c0ea6d7241c0f653558d461172453c5c5114d257e238855312bd4d4e37c84da85e31d8417852078b8a184c222857b0efe1242443c76b23f51a9e23885510ba2221c25286a7240e1ec29a0c76b0c5a07e43c8906b2386039448490730962223a922c5bb24894cfe3b58791238e470c48588ad069a1e02405c80b15cd4a9e2e885510c9d48b63b591c52306242c2c7922ca31343449538460914f15ec4539087212623cc8c45097a12e1e1237ac6f509894cf607587cc901711144054d558d9a3552063c5cb018d4ce62e884710aa2129a0fdc43f03f54cde1918ffa890f121c44152a78d460b4a6b6c75100ea35b23fac6130d9a4a9c6b390870b2623cc88741298fea)) (q (ReplayFast.packedGroup 6 0x156c27a86232122308461381770c2a30ac3b585690b92068c31691a095c305dc2bf47dd83461f72405c3e1196d1f761d1914a8f87005401381948b3305348c9861d212216645718ae10a721b343e18ae90fba2b942aa84f510151f763b585c50d9a14e425984690e2236043ee91f311321be43c588ad22691f0e30e909115c21b3429c87930f8a445c99086550b422b9c2aa87c3114e2b943858751096611a43d486f90fb916660a68c23029a33cc8c9861d2122166461081a30c5a172436a8cd30a721b342aa8f7e99a730ac612876b1c4133460a68c20993b0fa40ff45998b92068c30e909103ea053431687930f8a445c99086551b2a16842aa87c322be1c2c40d881d103e208c84390e1104232746688cd919ae18540bb912108d216642bf4c9d8b9232748f68cdf02ee35ea64eccd32402105464e51e58f9635128cfc14d154d464e0a69067154d45163e587aea20b413c07050ad82de0992833c14d19e644e46144e218a72360438884b308d222648f985e11105386672c85890b9a43420bcc60d02f21d5c70c4e078a8614f46684df18d4643e2679c14d163133be55383a317ed325e7ae82a91f1930b63b6839d18592cae028819c825b04b4168473f8e7e38ec83387a8965303540a8463f80a618fa482c47b00e1130e2a18640896b167c28c431b91e212d447d4247a52629f20a6c24708fe2ca436a814d0d9a0f9c20f84c2829b091c3668905029a42c4123847f0daa2ca418d85c51f0e1e1c3e588f10c3a43bc2e98651214e14842aa9063181630449258c08829b101c0a64905920a091c23f86d516520c6c25086cd1ede2cac607876d185b418c91b910e965712841f2938e829b091c594831b041e2cac6168c970d9a05340da841a829b0e5423f86d51f0e1f2c30e85d30ca207bc0a6841f1ec5325e250841526d930b623f86d5041e2a142508c2d0d9a17dc7b74c2d87ca3432595cb29116e22e48539063165630b41234c4d87b62fd2616c637167b11fc36a86cd1679241659488b7048e07d42e286cd12092dee2c2919f1cb12d1e29b920696570f6c6014b29848e11fc36a831b16522d1c31b8b2b16f636d2595cb2b0c6e11fc36a8b7b8cce3e1c20587ca96530c6c1238b29168f2c8c30e90ef0ba612843288b250a42155458e924b163d2ca65948db5048e11fc36a86370cce2cf67c38b2d882a1f2a594c31b1652091a595d3d716292ca62e2847f16522c8c2508b250cce471c58b4b298b8a11fc3338b170a8607e49ba8905917222f485388ad228a084a47ac76b11821e1c2ed923491831dac48248658c46035438393c88637091c23f86d5063635dc53c83db154a381c460431b848e11fc36a831b074a21940fa83db090e307c36688c190a23dba432c3a50636091c592876b1bca49ba261cab51ec5121e1d281a30b8a18b43b58de5090623c4402915f0bc21e1c261848710391ac623f87cb22590c6e123847f06361f14896431b8636381c18d8247080e11fc36a83b711810c6e18d841521390c6e18d8247150a17141ed88b7117a2a9436681a3232223d460d816f0c424f1a18dc31b048e11fc36a8415277517b68f28ad688df0e841d28aa086370e9453c4247848e18742f685d30ca215542909091094243bc58d81f5186a30bc616876b0e221eec486890f10421b149c690c0848f17b418d846f0d62219412389611645091e04585d50a664db488983bb164607d43e58d9507ce07fc1458f5d181e06b46248c450b76091a142c187050925861f28bfe8d6311bc18d85ed10ca1ac445b88b9214e25840fa85c10baa022c2c1821504260c0c07281a102ae05440f48521016e05bc4654ab5861e07fa358c5c101162ad42038b2b0ed64a4c3588b310742108418183e3165232045a4860f0c7a22e445e8d0f115a376a595cb4110b62d42358c5c10d612bbe2e08b4716822e1c45d860d0eae47ba55ac08b0baa14cc58a929316492a0e831896587ca2fca4b0c8b71172429c0fa839517e2223e0d0821290e30e741d08b3090cb103c18d40578baa063c02b471b83fe1ade187929088df11bc61946b190d221c425acd0f1c921ac2237c46f080e0c6a237cb1b116e22e48539063180d0c6e2f68a830e36307443283db03f2022c316896112ca2d3c0d6876d073a394c96585771036207459f8303165e22b4874911319020df41bf8b8516f60f0418d85690b76184c447888325fe12d425986b700c611ba432cc1d0baa022c2998df08e3717b45418865156a0f6c57785c101162cf4306860f0e36444c59683a116551c6e38d839d16992cf631e88c91172499c5a84aef8baa022c0da853317e20e541ed8aef0c1a183c595c3d716822cf459c931524592bbe46483d716812ad655a820f08352ad655a83e5162d21962f68aef165621941eb8b2d8b822cb430686110c1e2cf45988b39262a4e92596c63d1172429c72983db166121960459113189a1c6c1ca839d17e2068443290a7117222dc82c8b4c8e3707e41ed8c970e36394c2bb83d9214e0c0c45c8c8120b22cb238dc1f9169a183438d842107b20c0c6408b28992f2d249328b78989b1704307863d1172429c72983db16292cae57785ed0baa022c29983db07ae2c4a577c41515de216c1f28b4295df17b420a85c10baa022c5779113192e33bc2ac8cf3117222ec46290a7210e21cc595860d189a) (ReplayFast.packedGroup 6 0xb5c88682d0a26b28e403a8c30a2630a2c18782d6a183110421e8504a15f15c42b78336a11b1c7c431507d8f76164c69f5067a0f20bb43bb4479897211e22eed07918e90b0e2e181a30ede49cc16185dd090541563b784829edf225c85380ed042e08542ca919a8637170418d4e6987420e945624e0b888a463a42dc5d525f207b2182c85b060937f61ce84209b170e942614d89a3ae1d74341876123ad35be2b6926c9acb152432046ab8d5622e269ec5430a922982679c56f0ecd3376198816c99b3094470548e1810e4232431c10310ab153c28dc4b90a35206638387b08b171d5c7094305873a17040d688e108421db4182858b0c7a19042ee87351032415a2c5c76d035a22e445e90a710aa22b4729821706fe1e1c1f7805f0d66162c43148498346212266bc3a5158d334e2b8856f0675334625c93b70a3d328631890ae88b311642c24c9f8a8a01d48bd4befa606395c0b792e48987170436684c30a8622f49e2915297d313cc2748516820f041c7344ae781da2b9a59ec07517d12b9e90585950a211e26183873c8eef12e42a5922688c312cc076920c83c3113c27e414d829a16640f090ef08c230a232dc75722522fbc3c144618cb61182358c3e917ed11862cc81e121de053461484d308c211fc0a686d50d9a1ac458c83b10b8a184431e8f6f117a22b45fb834d193d1ac60a684610d9a11fc36a84d30b8a0784311859921de06d459e852115ce184431d86b11b16362445e8777194217142e790550f112b9e0f08b3d0a9e148426984610c4616640a68ae71943309c5fb87571b8e35ac45e816f115a079c1ca8d6495cf06d42e781ef072a2d949ce8899117a18e42ec8ae70a152cf623086cd08fe1b5466944d38b320784877814d1852134c32dc07303c211842e2847f029a33cc36a86cd0c2218f445e88750a863dfc8a0854f1849134e2cc81e121de05346148b3d0b32444c23085c503c243bc0a68cf30c2218f445d88bd0cca22b443a8ca102de134c30885c50c7a22ec84386230d621e4c613857f0ea21ec437c87070cb63342669c5431efd32862e2847f03ce1b541ca86cd0f0e1e0c2c9876d1942150c8c98490967b11842cc81e121de2cf2668c6cd1a792d8e072821495d3184483e84d295cf1c4420a8b6a8e37490c2bf44618b320784877814d18521c6c230814d1632309c0cf8bf68e3707842cc90ef15cd1b1e38393dc88c307840a684610ab23082230c5990b9e0784668808b1cae11348b441e18b320534316846116c61c6c2e281e119b6336430e85d3094219442b48cdd0a4215543b58cd708d21c446fe91d283c316640f085d30e36128430e86510aaa0534669871b16c616640a681e10c3a174c25086510a4215543638ae9272e3392363cc2b0d9a492c63a8cdf0a6714cc363807302de35ba72dc16f1acd078638d8b6308c205340f08c7919c62ba63ab88a68e37053438d861d15d10c062d481b3221109be137870b0601334e2e2862d180a06b46694b63829a2d8c6114ca5861e4c125b1c14d0b3211842e78b63185213d42aa8521194a492c6124ca5994a05346154e0788ee16ca652c599029a11842508c2896c70534310871b15d34244610446188c218dc0f0814d17ee2ba466c8b63033f067c82c4ae9829a18dc0f0871b08c22fdc72d8c2688c318dc38d81e10b8216640a6862115d232945b1861108c218f2652cae90b32188431b871b03c217040a685370c1e18ec230c8bd115a173c23f85c117ee327c3a88e4b1cb243cc02984610cda413494c4c9f9c263012574c14d0b3218dc38d86b10c42173c0da856b0b8218cc3bb85b308ce1b345748b630c2218f445e85430f112ba62e085370c1e18ec45e878990ea173c3c4922b0929232e38891fd21811c6e0a68c290e3605342e08cd11196327c57448cb919616642ea808b0b8207840a681b517e207a41ca816f193e33746398cd90ed64ab264fc5991196022c2e081e1029a183c703863d17ee22ec8439129184d2ba664f8cdc9197078446587cb0b8205341d88b191ee632946ba8c04919705346118599036a2fc41ca845303c2188402b826b0b82053430787cb0c7a3d1445e88ad17ee0d543c2876b18551c6e833814d0b321c6c0458c208e371c6c0a68c228e37078430785c10b32053420a83b103ce05bc8988c2117e206bc58c81f515d2067402580510a7a1c6c46551318b32078420a83b103ce05bc30785c1029a063c610845304d62ba458c863d1176199426980b70e352ba62e0814d15d11c6e060871a9c0f078429e85990baa44c40b7814d1c0e35ac59a4e07829a2d9a0f0c1e10d622b9a64fcc9f1aea2d8a0f0c14d03c230a2240c6cd245d0786573847f0b32444c0a681e10eda1204044845f1846309c36a91e889031664889814d1846309c8d3918b02de48520f0c14d180a33cc3088ae70b8a18f445e887503ea18cc23f85992226053431681b50eee44d403986d5229633649d98e07092a125c6c484670b2a164c2d9848103c2464e2bc8efaa297171429b86cd26e6125289ac59907560534611859903ce05bc889814d234e309a573ccf3029a334461481f50b82184431e88b9214e415c2cc808b0baa14cc5735067829a30a26c0c1af030e07a2574c63d1172429c9f18ae7829a3012572c71116c92b8e38381fe8b33467c679814d03ea419c2cc92d10f8a))) (q (q (ReplayFast.packedGroup 6 0x43848d44db78c0a17d42ac845101a613fa457c6230e0e22ba5c5c6a923751a263448f208cc31ad43708db682b7435486290ab0cc2056a286c4b317161432988c76b0f754c3e96382d103fd4c1685986eb08ea0a5a97cc7630c421f244808d270cbe1eb435184eb0f2e1c22973c16f018d4b960fa857681d301a407452bf83620882956c76d035a171407681f9042346841084df59bea07fc1838a30a55726cc1cc89c280f3219c3f48078988318cc6204301835e0c02954c76b27aa47128e0c79323813c267848357257d3ec61aa8fb0a5330d147e0504d82ce41341f98338901f188c383906e85ef00cc17b880f20954a5e3b58662a523186c9d65239a1ca0f52919c39f221d48be1868436a37346e434151b38ea244fa8d7c54d0a3545562e091af2389021e0d98087211507360d3839f039944d68aa8d05117144465f190e6a1f3033c06b802aa1cb0fd414b47d18fa2056a80cd0190b12396427c85cd23ed21de2b6856f0bfa17fc43b4f01a1ca3be41a68f00a1cb0d2c1ab8f70a16344d455750058d3a118a7dbc4cb0916111a32bc5d30cad3c7614c870891630ae44584135826a096a36ec2a50db93c3e00c801101213a26744835306aa0d0478e4e899d120d0c1ab8fb69d133c1c1a28f0c8dbb1a4412e8825218a1b740ad4e7fa69e0aec1548e7e8e971d1c3a583749b6f09d400382869b474c6498b84a69b370e6c9554d7f8aba17443274d7d84624e0269bc5c72009342e2ea81fb0056021c2534c81836207bc69b8139827207f60fe822095cf03b4573812897e308cc9c04b79912e429c0fa846096ef15546be4b638116175430f844d2606156402b84a7031207ec06691bc969707ac91981e696931dbc8d94aef8a4e368a3ecc2a50dc506060b085790e8606043ec8758934f0e04199417f82c205fa4d0c9a11e1e0d0c7dc49a186a60d0478f498d88e612aa4c4c3652099142625f851e82b30fd428481591311232e29388ca93130ebc6a58b2312bf2ffc1ef8c1c909b0f7c66746d182ca081a284c6d1045e022c189908b03ce06bc0d98a731b72054407b818d1d1105662e0822f01160c4c640884d0da229cc28481b3035e36e44c481590aa614840a880e5036a06c40d0863b117222ec8538897210e257c4c6930f225226845c6498d95fa03944c649a181ee0634888498d931a2d2c5a492e70e22100c5a8498d8eda48e495683f9162d257e5cd93051641142604585d5045e07a42848051062603440a88313245d14264d3822f01160c4c64085d5109a257c0f4816f17e20eb41d78401072a0c4c6408aef0f6a26344d085091629263629e898c8a1314245bc8d6b167114260d6876b0b821ed498e88b91a1e35fc58f92ad0a121eea577c40315dd269e2008403045e2fc41d683af011617540f4884d0c220c4c640816f072a17044d081f515d218f405b88b902a2429c5b149a1a1622e6c5cb92a9171926362988b76931318343078c388da32134117808b062632042ea86710cf2005401390f913120ebc368819d03d11b4604586d125f1262604586d11a1521366cd822f2756269c6cd824b0cf219c4128822f01160c4c64085d5109a0e541d783ad0da243944d18989131a2684293876d0c1e4a5c951484d849619e433882512116079c0c886d125f2213494c89889b3729cc117808b1b6e0c4c64092e501a2032c6dc81fb1b36114c3109291109a022c1178db903662fc406880cb03f603dc6d7827f1112109c3d652a18b824a82987c1f50b82184499453058b8246c2177c1f505dd4b96045822f062605446db862100ae03da956c5c1035a4ab48d88b24a55b17046ba8b1f1b462c72948c08b0baa129c25581330da21afc6d75111845e022c888528584564242937c689091a00049bd8446a21b443416b87fca4db1dac3b68c628cc7170436686390cc61e02057c1ef03d6019402280aea4cf011c925c69f04d5490e2b8856b033938162e7818f1c0948fe3a48334a47307e40d68210a3770db48dd523780b600bc08a807a90f31a24378844710f220ca91ac1e301193a26744922f85e60b42744c051221a0bcc16b4e819d123a02916c58f0b2a125280dc5c70b2a071424a46f38de60a5a7e0cfc11f6e0d2480d4fc1867e0d047e04d119a224712915c5c9074a1e126a0c16f1a81030e01b8209018548561b48ffe9d130ab415c82b71d593a0674482b305763a02744cfab05623a22906cf431de615e479c520b86a2224a89fc7930c3a1f143d6437f8ede0dfa5c5d13f17151ea631087930f5147c620e814c8a1f1444287859323a135f60808d7d045617c42fa85190b6208822f3c3ad17e1144e0d38322842f085c10a85950b2e179c2f491f10a2545ee259852901da185c05e81f5042245ec40d881f11021fdc91c4f21891a111a66ac1131a7a151c66a4f099e420d54784520983fa34da903c177258147f60d19280a3f3184446151ef8c2218f28f4c1f9042904360868478a2ab07e43c891550c812b9e44b90a715cd35f61158d7c99bb080c66e4d7b8b7235ea6cdc5d51b35475e2e2923ea2b70e7c8ad51d38a4e492a8d0c52f261d20fe293883ea33f12ec37b519b88ce164c8fc851ea327039c99e4d0583f2343c85387911a09463e3888d02a0ab06b482a517b81da4f7c28745458a8a4dd2681d0a71a1e1ee43dd85e91a05454e3858862a297) (ReplayFast.packedGroup 6 0x10fc69984a4927b18cca004575935226944ce85751a9624f433e8677127e1c8468a89eb0f921dac3888dff1f1e08b44c04d15933a25f66a593f0927f26741dd93c4927b4fc449f4575a80a26744d28df903ee005c2b98029280a065c4ce83bb134a19f433b87c9278a1c842ba8d150ba241c40e7893d1fca25f268ad2b5277605dc4a18d1527e94eee7958f2f0d9a1c444f3457587764f1400b85730052065c2ba84b30a4e16449df93bb12854f1630e862f28014efe30e862f077617440e78fb727ae1e2c3c993bf128537e600b85730052065c2ba862f0776249c30e87c927c6256ca0385d11a3e073c48a93c5128a3edc3c58df8a80f10f495a895926d2450a9f1c927002e007c83892b512b24da4296903f0ab64f8c48a4575887a184c30a895b0f9241c495a93691e5615d481c54059a962672a01c0b72651164631487910b214f5e9eb8986a80310149eb53ff8b9a4fde310843d002e00a49fb85849fcb256c84089e89f333f941568f98a7fb1f2c9d653fb861210829fcc76d073a425a269c9ed1cfe134a4cec99d07b62522620c5d518814fde9f78e4a929b0f5c4a64eed81da3bb29fac71120894fc621e801700521ecc69393ef8ec606529f1c08f00ea397a6ddc1b11b753e167c28ed30e224f7e0768924a7af1e4c7db53d58ada10fc2e78c40a793174c11888eea78f08ac9e54fc18f66351c6934e7f887a005c22080250c36155c27f84fd0e0e0362707c5b71c1d14ee29d8e7e9f633f047d8834d1f81485e90b9248a78b07e40fb8944a7870f7c4d94e6381da398a9dfc4b303f218a44a7881b24a54eee4b489eb107e279a6fcc1a31bf14ede3c891e29adf1e646b753a58b9e16126b7c635040235ba938d2712749480e0fa920324914ece2ff85f90b65345e2fa8d16a763188472553af8c36193a249c1a30925225630e864e89b7225426d4f259e4a082475e53ad8e223e3a466c369269a436a134c7d704d1091612286b51199407e80f902f06f63f7a9d5c623194121763b7885d22b14e5e36688c0a66f0c2490552e18eda06b46f590df266d3abe3e28eaea24f0c2483e91268e1f0e7c0d3876d1bbe1c3a39fc7930e7d114625684a908a207ea93dc4690a5a34fa849c0750d9a151c88788f911f6424c139939686531d741944e378c0a13f242ec85d034e0c6471b5229875a48a2905c39d25c90dfe0d6925f06fd085e29a8216a0fb343c44b87110a6a41f2286c0ed061245ec2ca850c9b23223426d45918e2216443dc4cf7836203fc11045919b22164448442178e22143c07682168e1f33dc210470d8e1e1c343e85207834645ea108c0ed04214686234871101da49ec92a5103a342220c2f19254a15707d485590be8b8f171c8814bf18c362fc2731c0bd1cc5124e2e38075092501be037920a810316e4222852308d202024c4c7491311226e44d8f689c8339048904689806a1a223d4c7630f5143d60fa85bd240d3ede0128029040e35ba7abd325266a197a7a7c23525c1195e11886569a6f07d4960487f8b8a4682369c49b0da5219e276912a8eb3013c43f407980b600d4347848b1f6e047403c41818d1e06023a1c5cf1c9500fe15488670df20a64798875908fe3d3c7a987431ea233e402682b31e9a00fc3fe83671de91d0e37c88671e6243d47ad829919f20c8469b403f86423d5c01f8742a1eb0a6435490db009a33e21c1c03f07053d3e4338f3110fb0a6485d475990ce3cc437c82990eb23d5c1908cf88eb3219c79882990eb201446a387fd1eb60d9c3bf8f508eb34eac71388671e620a6485d8f53091a00d49d686f91dea33e43a1d0bb1ea61a3c026909b0ffa3d6c19e8579070621f487a87590efe1d0c7a8835b1e9d4eae9d593ad85663d329d5c8671e620a6402386f919f204fc78780d890cf1be493847e990ce1fa403e4cf999f239bc1548e78a74b3cc41548f3e9efb15e47be538f8af23de2966c2eb21cd49c615c82a11eb1456e15382b71e6134de3bf8f5699f30aec1538f5891db0a6406f43478af200fc0b08743068e23b20c1c1a30b920e94366854700ea060c69b4cf7a59a49c2676cb7d09a74e3c5ed84d319f222dc45c90a720c633b2269c4d3073a33b2538c0bb1d6d134e20e938f17b6134c5798c9f14e20c249728ced99560f6c2038cc2993f08c40a644d3a71e2f6c0fa85c9276233dc676938f17b6068c2e483a5038610740ba915b190a33e411d8c9f09a629c267bd3a502de05d40bb8cf6a74b17249c78bdb03ea4ec28adc17722b54e6603a83a50a8e1b34210886d10ea43849cbd22d1a6d4b360d392cca71f2df41ed840d198533de642826519ed456e67b816f02ea3804642481f834e456a287c8231222207c41080ed0e22143a93cc5d10aa249e491352e38d2e1124928d251048547461cd92e2842306b43b782108a2311a429785108bb317043b585e50bb24222194c7950651142e8e8850aa71b188c3838cfea6f705dc2be459984761662355c6ab11494dd60d18882834b016c0d281caa6e708043044ae18c2a2b829a7c043011e006406d533d8c36153427f53298c2a05dc106531d8f9219520e7c22d223107260e7816f0392072c3bf901aa63318843045317a14e49228ddc1b1044634e28d4c62319a111862948460827306c411180f502722fb2855cb7910211bbe0d183a50f6d131637784c49e43)) (q (ReplayFast.packedGroup 6 0x35e209aceed05fe0dec6e1856f06f215c419d83bb10560a2409a8dbf083e0ab41f641359dda00246e480411a9204d41758dd885ff3bb441290d505fd3a4e6848dc90b4a166c6e684a70916049c5194d2d822604cc03d848b1b990bfe40182710d6a017c6ec82ff1a91219e776882521aa094c05b82b703fe34b4168434f83b635e2004c82d0fce15ac2b888671a5600e40048e93069e3422749c56b26ee37447498dcd0e5e1dfc6f08dd50f4a3772749c5ff0ad617bc24e845f243a13ac3d8434f80ba24841a780771ac6070c0cb4921822a2482004c04900a634246b1805d038e0d3c0048921824235241748dbe90cf20b43f3856b009e219c6e68f0d1ba24ddc8028d0908fe00cc02e807d1242070c7498d6290cf013c2b5886709da37448368f638efe3772786c56b02461cbc6ea4f098efe48746ee4eed9dda15ac34b86911b9237540918d2b056e4e0a776c25b005a00cc01e8d091ac63b667538d789a5b0ba41758d491a5a3762765c0430ada15c405392bc9d5b15845348dcc9d4f15ac2b881db032d3a7615c82a11ba93a4e2b5857127c10fc62cd9022869f00cc1a781c707e2096a73fd3171171398e7318e7f05660a7474e4e7f8562398e73182bb05523a4a731cead054e3fa2710d0d11716392a707c26106e1382e1ce8b8e89a3382c75e903709a240ea705ce0b208213347644e0b8996135476145078842141c3dc415f867a3a240af8d329b9f044411e4db3a5323ec26c4c69b0ecd34ce784834b06920d3478647db8fb61bf21e7c6e10146437414343cd879e0f32694c167032d348e6d98ea690f300d443c49a5806a49ba47bc539134923d62e088f4805f010447b4009805e002268fc5b71a6507362e481cc927b0fe449e43478d260d1a040c613010133be02092e299d716f49bd4cd1829248d23ecc6910fb10abe157937c9693183c707444b8d2e112a570c5bd15c122c61a988b087071a4c1c1479b9a4603ea37ac04724290b3e167879a816702cc37a4b3d9a5203ea03fc59500fd2a7e3118d8893d7171459e49e9834e3ed24d5c62b1c411a9e30e86a6934b16ec705471b8b761c6a3fac5bb0fe926462938dce92d718c46684939835a2d222c5c5bb0b1521662e1913688df11bc67747bd8c3245ba225c041089514463de88590a21249630892169243071c03e48d390f6234c37e48f78d2e4bc412148cb80a20d9c3fe420b919e234486290b70416000c12e44598c3e116243fc2670ffa19ac00882968c831a449bf45759ece15d4393872b1f0515d67b287231ec50bbe30882ee89a7067401581b311ed02e630a80b902f60832088c61d0caa22542e9823681f715d420784d301f625ac10789a50cfa009433b801f0e42190420e87cb029a044476c93ad27bd190633e86770e42134c07d89a5235a4ff44f144d381f615d44d2867d0cee33ac0f986410e42134c43f895512d21f249d6487f8aea25ac10789a5004a007c43f8d4b13c61c440a68111123e03b476b487f802e00a49f8819710fe278c49b89dd0e2205dc77f487fa7e218743e490cf07e61d449d689cb128627ac1cf906889a725ac4d2887f09a61db482b839d214e208c4348911083a05348d593fb124921fe20e8969029a085c48a44d392d6107433e86770e4218dc2ba820f134a005c012801f029a044443f8e7f01b6232c4928e6309a5232e10b8407123521fe20e814d256a3e1436689e7042e2482320c40f0ae918a62d090e681f715d4207867d0cee1c843148641235a15d44b589a501f61c444f6896910fe148432688cb20e2347c4f4850d1249232e4b5820f134a10f4012801f256a279c36690391196044449280ed1ddd232e64f855b27e22a7a43fc9a512d615d48d686410c5219f433b872101f61c444f68969041e005c01489ab256a279c29686cd10fe327c9f88943032e27ac0bb8f2690ff25ac10789a5004a007c0888eed124903ee107887f13da25a407d864d132226ac4f340fb841e03ec8388d1f135627a449285210a1903ee95a80fb13cd21fe3b5918f042e46ac47888d9121e1b1443f88cb12ce418c20389c691971e64107861d19d607cc109915f0f5a1ebc2c787510df21e143c0841f0d9a1ce429088951356174c49c487f8ed6083c3e5864d19d626440f9821322be165446589ab1272248487789e48c5319048d6857512d6083c4d2867d0cee278431489e30e421c4443f864d1322275c4d5cd1f127e08da4c8c47f0a5a1b3495a903c90ff21fc4eb92b501f521fe4aa8017004a41c468f89d901b6247c05e8eca8c53255467581f30c521f1420589c30eda06b443f891f2792347c9f8893713ae277412c84690ad24324900487fa4aa45ec4ec907110fe275a320d3bb12d615d44d289ab0816170429886411172429c4a4906313214eee4b585c1134a14c4320918f117146b61fa8574a26346cc8a348999132242c93d4fe58f4a0dda7c7ce4b06da16126fcce8103fd34ce0bb91ac847f17d4303823e92d725ac20685758aea265268ac23525a933ae31784410ada187467549a983ea0852287c5350a1d267601f8f648a171c44285498182ee366a418c0d50e0e44c22bac99d134a15d44c08531106222e49354831802e00a4012801f214e343c9db8969080a0ffc4a28e53106126064ce8403134a15d430885c10a6218ec45c8d0f276e26aa49fc5d5087a) (q (ReplayFast.packedGroup 6 0x3742017c0091b3200e45c5802e8073002c6e280091b32011c12586010bfa15b42b885a70b52358c01c82c9059634ac05a8209005601a46d5807b1ffe0d8c1c981851b8500e60058dc50012366429285870d520bfa005c0091b32011c2ff85ef242a002c0048d99008e4854017c5ff0bde0b2c3d84009801202646b140099af200bc6a4803d0126374400482e51b561acc02f92f5026900260048dc500ba078c0178d49007a024c6e8803904a60b44021813d026a209486a814b063e36aa017c09300ba00e40048dc504a601940248d7903c600bc04682d0805f00246e2805d03c6372412980390232019404982990ade15b42d285a719a20254046801508fe34ac17682e70d9200bc26a90611ba901260048dc500ba019401e80490616024c6e88dbf026a028c1ac8daa823304dc09640a381263744359805d0092209486a803904a615ac6df89171a92028c231849d0e6a3732051c6710d463b2c16a40938132024c6b1409980ba011476c4093812601740048dc501323734251811f0129026601c8253013236fc1698d51026502662908039053201742b593771b92010434b835304ba20b443d87f1012617f42f78099014634ac27f8209099a28442a38446814717f42f78043059a029c17d40998a42372414c85fd0b4a17bc6a48519013234ac1668dd509fa132c223847f1d59026608c809b0185024e0498d7904a600e402e814905a1024e786805c80f717fc2f787b080bb01ec02e8dcd1a12024c6a4811d00b616942fe8519013200cc09a8a37147620b4295884e80f700e4051830f1b7d01760518dbf1a1200cc03d805d014636fc04c8039053217f42d281270282372412b847f04aa159212bc5fd0b4a00bc263856304ab0bac28f41418bfa169424d869d0da6159435c851e824f028c7848dbe80bb374402e8d09014636fc01c81271bb21c8c6ea82cd124234aa093c0a305d636fa049c0a31b7e3424019807b826a209486a825a80bb342401980a31b7e04d441687e700ba373441290d50072094c03d809304aa0b6203dc07b00b6096c6a4405d891e01ec02d805d1a920b9c6d540a38146373409381338e5a3762093c0a31b9a049c39a8dd0824f34240518dcd024e00cc09a882d0fce15ac35c813304ae093400a8dab00ba01ec23f848b200a3722099c0a31b9a1ccc6ea40a39a120c0c051847f02821b546e840a39a1200cc09a882d0fce0c0c01c82531a5a35240518d2b05aa048403d805d1b560e0c2728dd0814734240198135105a1f9c6968d49104a435404c813305fa374414f85151bb2028c3938dab09ca375214fc03905320a7a17ec033026a20b43f38d2d1a92209486a872b1bb20bf43788daa870736fc1acc2fd0e5637620a0c03904a6024c12a82d4813302640a08d08853f131c276802f1b9105066df8141006604d441687f1104a435401c82990bfa15ac2f78dcd024e1cd46e8829f08fe122c6e4869d200a117402784c70a0634ac71d80c50d5e1afc00382751b550a7e0938033026a20b43f38d2d00f6352402e8dab0d7e0bf44738dd90e4a37520a0c1411bc109562b5847f091a37242759354813302646f0814104a904d601c829902690956684803300720a6414f8135a096095434a868b067a377409a8dd0853f37342fe85a5104a20b486a87e704b6352428c805b023a28dc296807a84b70bb41738dd9014636aa0a0c64d1af102661878038812715ac776403983fe0adc69583591a1200cc14f81410d2a026401c825b104a20b486a87e7012601743788dd10daa0c5423f811300f50d6614f809903fe0adc2d68d2a861733446bc42f9891a21e214fc09900120a7c6e241419bba05043d28de0853f10bc6bc41419d3a07fa09ac56f0ad6362208fc1e31af1026614f8dbe80730cf41ac81351ac500260048dab028236fc20f82ad013200e44138847023e0c2a12bc56f0ada1a6492b4125885a378208fcdbf023e04946a4411f8226045c08d811f1a5634246e6804300d20be2092c6bf049a04942b7856d20c207fa092cdbf1baa1c9c2b34039828236fc156834904aa095c01c86911ba902660a08dbf1ba202643988dd4813300e404c8d78807315ac02080391b92048c6954099801236ac7498d0900d205046df8349055a37443458257105a1fc4126856d0ad615c41c1804910ce12746f88123005637342638d2b0132049406243839d2634240a08dbf1ba2094c6e483831a560b443124383808604f47538d63070611fc2448dcd09e60cec6f04383828236fc1a482ad0d16095c416887b001236ac126856f0ada1cac1c18dd91bba1b0c92c4e939ba205046df82ad04a615ac0ff8e9305a212340918dc89e13053c6bc41418012024e1728daa811b010c2d2859b012602340a084a49ddb11fc246848f1b924f346e64e9380660d2412a882d0fce00246d5872b1a5a376417e8d489a5b016c08d807a90cf01242b58f088acf0bf46ec433b8c9a159a17fcf631ba104d6025924280130d242b58eed105a1f9c00486970d221a543458dc91baa37746e8812326ee34ac684803900ba248403d807708fe071c31f8d62801304d41748eed105a1f9c0048dc90082219c69582ff06f6370c12881351d96342402e8d2d014e15bc1bc857106760e5412985a90b3636fc20f82ad1d2607fc16984f301b6012c6b181ed07ea071c5534f0d827a) (ReplayFast.packedGroup 6 0x14ae1508e3c8a2f0a8415683531e2514562cf85a10d91140e3cc83d486cf140c1b38fec8a070a741588ea2899b3e6414e8fa689970f8460e44a3894612ae15082ad1e99128e799829d1e61127e7d290ed053a3eba24ec43f0882145c07d449b8936127414e82b31f3912767d582a91f29126e15682b91b95123e055865909131bcc3d7431f81560c7a231c0ab052d11763cc832d0eba1d2c3a743cf83462b8498b88a087830f047f082ad1f2d0f06150829d1f450e3631087950eb61eb21c1c015004e065c66c437b83ea068c720932886d33fac158829d1d410d9e1538eb086b3008400980e0869f15ac98c4347802a009c0ce43458c2a1d5c38d43218b9e04da18fc04301c100fe01f8f5885ab0b54600430b8f924b4209bc621026d0bfe310858885fb4e8453d42fb802605ac24f42e78042004c06c42d5a2ae2e32022c1db008a0652165d181052d0b26390857485470da499a429f8c5223ba130c0732675096e496924e84af01d45ca42559dfa3bfc3918efa84a704d44854121849204840c2816903350486090824984a60cfc1248349069a3cd45c58f6a84a73da444d8343068a3be45c58f7084933da41a58ef6843f181c2fa92ea8337066c79b83531df1066e1a4834b1de506160c28355069a3cda0c2cf7106923d0a0c0c623103104860c08f0104f2004c090418180a24654336826a82ff2aac2228aae811308bc04481e682c306cc470414b82ee20248904141a48a23da09bd3130ff904d687089e902de073208fc68f11a6047a099cb21025b0f6c60d4127833234a41b84125a09e0aaa063cd27210a031a090c3631ffd047e347803b088d046627a843312010326064909d154d032684e93d8818719a41c6409d813a0a8c1e740b58c3a363a051c62309fd026651c829b17ad024e69991951b65023600791ea80f700448e440779b66077474440698d3a1a6c725405f8026024202ec22f036a179a02ac2272701012657e82271645011e6bf8236807b153425c91df22f100de1d581ec80630a2c0ff402f85b607fa005c2d703fd0026023802f001636fc0048d99049617fc2f780371baa0acc0248dc5083e07fc13087b106c600f40188d5f0d7e21da01bc03700120b3c6cc4049806e00bc0048d990bfe17bc1b482cf0f6100de01b8047824a35e201bc00b1b7e34ac158802f0012366401b803984be07fa01bc56b0ae200e40cb8036807b37146e185a70b5236ac1c9837b180900de0058dbf1a56358c104803d1a56358c10485ef005e00246cc85fd0ad60d6c1b48dc31bba0d1c6e48055219600dc24e85030e0e42ea01bc56b001236646b18d2b041200bc1ad8dc306d237741a38dc900aa131c8658161049200dc01c800b1b7e0ac41258d09024203243f58049008e35e2024c00b1b7e34ac68481211a92016c04d87cd122615640aa40478ada15c410f80f7046d00e60058dbf1a560ac4017833d001236640e180391ac600dc104804706b6370c0bf88010fde1f9408f8d090242030c0038076808f34ac01c8d630412002c6df803d9b8a107c58c4039801636fc69582b103fe0b5c1a780091b3200bc0058dbf05620d9c6e2841f03fe17fc300836107aa370c67e856b0b52166c68481ef0242304c5188c2707820efc1188c290e0e38546118dc90992253c41e402f801236642b58571165615c42b785ff0c0200bc1ea833707020fcc01c8d2b001636fc6e2841f1ac60d2c1048b348073002c6df80091b324abc6ea803924ce00c201cc0091b3201340058dbf1b8a107c2b585711a1200e40cd8d63038e0d2c55d40398ad615c42d4859b033a07b2018c7311ba100be2b785710672370c0048d990ad600bc19f834500723712017c0311a5600f468480091b320134925802e807b00246cc92af009a499c01e8dc5001236647ff82fe807b00246cc85ff0bde1bd43d84031801600246cc80b700623424023910c806302dc2b785710672370c00580091b3200c401e804900a2452c46540499ac60824589403d80e600246cc85a90b36371401e8d6303da08240e38a7a807b15ac2b88b2a80733f9c6ee402f9ba201cc0048d990b4a166c8798dc9095612345fc400b801236642b78571001600bc1ad8381066d00be00580091b3200bc16585ff0bde4e140048d99005e370c01885ff0c020f5400582cb1baa0b2469585fd0bde43cc6e4850509aa31a401c842318e500e62f785fd21e614141ed8b38806300246cc8343068a358c5c58ddc801700246cc802f059617fc2f787b11b8a002c68480091b3200bc1648d2b0b52166c5c58d6303da0824018402f801634240048d990b52166c0178d471ac6426c99a8d2b06d208246e281ed0063071c53c402f9bba00bc0048d9900a2377446590db1b8a1a7c01e402f801236646b1802f1b8a42ec6e480311ba20c848808d2b06b6370c10483468063358c0048d99005e371485d8dc90af2002c68480310b4a16a42cd86cb091a12ac01c81c303d210bc0248d2b009a0b3c3fe8dd5067a0d6c0c08dc2809315ac62a85fd0bde02dc0248ce909fe053c18a404981822dc201cc5a50b36002c36584ab1a12372424685fd0ad617bc8588d790286053c6958dcd09fe1334674402f8016358c2d4859b072a07b40058d09038e00246cc856b217637242bc8aae80170ba40058dc50012366401c8b8b1bba00bc2c3803d8efe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2446488913e922f1d843ae871511a5210e2dc884289bb15e426e49138c461e4c9af87af0f5a1bfc87891108a4711a42918d6692231d8487888d30f5d23be30d88e18a9a45e2469d0e70e022f8a450cb8d14562fec5fe838f8a520e3a278c4e309e21822449c01b035e224a38ac71f01f61c5244dc3e5143521e61ed83e5148521de85c87d890cf07d493448558a622eea427c5f5044120f61ef8bb08fdf0f6c1f28ab88f1332e465e8cb90a5a331a080c10110a91dce080907e8e4f156c9d7412d907a04b437b80990f121c9c2068b9b193e28e4184920b18191d1e1969060826703e4038412d8dee04b43a381328e4f101c3c4412d8dee04b43b98c44825b1bdc203812d0e4e1fbc60d412d881e04b23b9c3051819078625c87770e2e1c743b9868318a60782423c2f10f61011e023928c907b2abc41e86f70f1210345cd86d383ea1db40d383e50da6415a41ecaaf0f1210343c486f7080e2ef420792a519621bbc6f292d311e2208c6eb89110e564c4240cc83127e50c8e4529281064622f23c4c12d0ded1d2e0fa92ee8e4f0f6c66546f78132309a25fc4bf0ded026659083f501311c860c680888133100460d8b9b107a02646a59157188911f6045919881330264590438f817a185c2598b791b2102661fa84010131071644c89ab115a21d491681c5221d02663908c1b0132100c57c83fb109d026623e838f18721d2c3c4847d0c3a1f241c7883d10324a9c04c87271d322f5a04cc47d0c6e3a641fd8098907b100c6234789871e30e43a58a390c2e20f42018788907b14a42c8c4b30b211e269038bde8e9718743e4823525aa3d3c3a5878910333a645ee47898f2218ac30b84b30f12494c6ca93328f1326445eb474b846a1f2496a8403225a33c2393cc39147202f403a8e7d269e38ba390c1f503ee2f2a324cec905523a8a2f8ce0d0ac511f61fa847c892717c430187ac88fb306c62292b9071e30e423e931b1172429c687883d080a0ffc5858e53169911f662292b9071e30e423e931b1172343c20191c515f111f6622874b080a44e45cd438f88fa0e3c40c84930c360fdc3cc87c906161ae458587af271a28e42798649174111f6249838f22da206430d820f1a961e643e4830b0d721ebc9c68a390a42153427981ff1cfa02ec23e45c782ea171a1c7c81909261f248388235045a08cc1c784c70e4e1c841f980988e4308cc3e4938d03fe186c3cc87af0df241c411a8a3907e6211c567872115da4734366854711b21e22423c233046a28e43e4907107f24a9489e9093186120662498d4b071e2b6c249861b103245b465d85c90d9a1f2418586b9147214842a68075198a3e1c8a0873f10ea22646664819871e2b6c5ad8493046a08b451c8bcb03ea068c3e49071197601d42a38403199a4684662854d012a3972324c0bb1cf911f65b886cd08f90e3e43b8d4b0c920e3c9ee4099908e02645de464990ee2a1c40c916d16e219245a688670eda48cc5c388f1080a429c7298b0a8c93192454345118e221442324c3ff07fa19245c3481990ee08b440c8403170d21de1c784c70e4e2e141f08c56871f0e3c6a58492871f1d3c1c78c46901304d440e438f87f60e3c2638727188a20248b686d5272a1f247c34867969a2dc4366806c901308b442784251011213e54c90df159d202674c8bbd04a6202240cca870c933a645854493898e1c9c622447d950e2c2c5b8849316fd0e3e1c7847d098e1c9c32487c90c3606641dd87070cbe1ebc91f879525622682324caf719f62174657447d898e1c9c6458c5f191a2b048ac876f1216243c45686c524a62ebc116916d246631fa1c7c4c70e4e0e3c324881908fa4b44622447d898e1c9c32487c908f920f68e28b86903308d423e4649991a2b042098e99175d0e3e0cc84c70e4e20641c7847d0c3645b438387c90cbe1ebc3ca809521621d9c71186a906a638e223ec3df17090e3e40c81990776131c393883d041e08e4317861b0f9241c4383865f0f5e17fc30187950ece19a49b386a909fa2684324854d04f2006c23e838e907b0f7c41e484795ee08b454c483d970a08b45854819991a2b0474c83fd175d20269798bbc8e4f1c9c59046f58b821bd23f5d2631ac9163668288b91aca163c2c691828fcb0a3c8cf47278e4e1fac3f248018ea2198a3f8c611250d1fbe8ab8c468fd7100c3938c470c2245523f2c3db184d1d2e1fd85c30e951dee0398b288e97100489c874b17791d3e311870722a11d2e308863d1172429c6878e5325e51c9e5908c1b0e4e1d1e2068b9a8e4f0fd461c87270816309c31b87cb271a4fca393cc3907ea309c207863722461f2c9c6872686af0d2c1ab925a8e67147c07d4731819a453a393c3e7189d0c6e18d922a8e432be41fc8ada8deb359470d93fa8de30e7c04b45df8bc2177a369c3db27710c160d683051cfe22da35cc61d263905fe0bf8aa88d2b1ae434a43cd81660f3235cd0d11f1d01be03783510ef5177e2ef91f28d67171436693d28d3b08d469a4695a62638847ff8e188ce3174c11381b103d118a630d8ca08c4b494422545fd8f6613b448043338c6a0cdc19990af0e9a4dca2b2c0fd097215922f7c76d2541179e2f382ad26c5179e7d682b11d1916b678283571f5916865ff8bf90a6e2fea266cf99054213322c3c7470ef5159e19f834b1e3d1596007801901c1) (ReplayFast.packedGroup 6 0x64c3b1861920de172c7258629249a35143e28ced081a107411b80b504de101c5e08a530a1a32b2137c41d081a08dc27a8521011a35143e2862919da060c2e486190b961d8c72584431c0205bc5eb8d9b240a289a0c1c183037f0f6c5524183811a060c19283291c02064c3b1861920de172c7258629249a4fc42b5862f27e624b40df4183a13a023470081930ec6186483785cb1c9618a4926840d0d46060c221818b27e22a8c37c87990ed64fcc38086d704de185c5c5872703ea07c497291cd20aa1cb4446939e8e4f24a454b80f7051644bc83b86050e3a49dc1ea426f92762a540f8837f01ee0a2c187826e8daf1dac20e8237016a1b5c30b8b8b13fa1d2c54b46d7952a1d2c4fd4183811a107436b818315651b5e04687db081a219a314c08d0ec6129640793f283071d9454c408d894a0f943148183074a023436b83db177a2e94393840717451c9e3b585cb0c32207c48591ab0f762eb4385810320ed1b5e0c1841d0c32129431480470f8a0f9454e8bb317ae101c631408d83060e9420e8619094a18a402387c507ca023411b8a71016a1b5c5d98c850a1a3222314c3e5081a3132252c183074a0f9425286290e4e0f6c5de8ba48e4f060c1f286290f7a186454e87c50e7e1c9a3dec6cd18cd1c9e3e283a5205e10541da4629894a0f940c183a50c521b5e5de8b8c8c530f940c183a50c32107460087c50e7e102c1d99365205d12961f28183074a1034252876b07b6319c849910f148622b45bb889918d512961f2840d0b961294115911715391296046818307ca10341d28619083a1ef44d587c50e7e105c1d98eb7205e1b3463e80bd148d060e1f28aa0811b4fc42e586190ad618bc0c190710aae114c9818e57089a45c403d808d0f861d6c3d284fd260200ac25d81630949060e0c183a52736101c3f74183883a172c4fc872703064fc44f983e5189e29c440c83db177a2e9436b896d0f321e0c3148899175920661ed881918dd29c650d8bbd149927ce0c183e513e64fcc41887ee93f3060c9e389f907420e944f949f9883218640c193c713f215ac1f28a47149a1b341ed8783148622641008799194229224fcc41d13f21b345388a010f8a1cfc20b83b3205d29c63b5910f11e2343c8e2840d13ed060e9f885cb0c3215ac317841d0226060c8b690710aae114c9818e57089a08dc8b8807b0f861d6c3d284fd260212ec0dd84a58d0611cc95b84a48307044c2e5841d14e208dc393929103060e841d28bf9157e39a20c1c5cb083a044c538823725221c9c62b83e5189e060c849876b1765313e5d48bbd19052afe10b8abe94e329c420b8c4f074a103462a4c6787b6319a627c40d0fdd29c608985cb083a4e6c1d98a71046e1c9c9488c57189e4fcc27a880f0ea20f948d2926d20f605bc10487b309da39ca62bc3e5151e2afc10b8ac494e310741d9939b0b96315c6a78a71189e1e4c62fd2ed27e529c62e586190c9e15ac69d938d09c629c40ff4c57a7361f1420687ef18ab26ac3b583db07ca424c6334c4f93560f6c1f2912718d5311e03a8ab28f7b172c30c930101b601ec3de4c3980ea2a92105c2a5041530c629490aa919b23343fe44c1893a13025bcc52916f11c861d78720853f1f1414f430b846a0c2a5b3c61519d50abe34582ae8b2702645b344598b9e116203fc59300fd07262e281c893d7151c4f5450d8a4e1432180c5af0601088e1118c80981b0c249cc4bfd8c6246a222ac6190b960b6c16980ab08a92fe61d083a5151d2f7e076888a97bb413c22a4bd78c32172c40f881d20c52f2e3bc91f4977b17240fa90a90ea24b9c9604037836a00da5d7c39d07422e8a5d0d04f09fd2e6e1ce83a114811e0e456929b1a821e0a480d18d1f8120be0d690eb20c51f6e3b1913e8f531f6c41747658f8a24043b187a909d6349a2aec765274d0d861879161051646242ae86b706c2140c0aa808504092e2e29384b32356491c26b4b878e6205525bfc18919b918a62ad86190ad612e4314930d04061cc49e782048e4f445c3e28727046d2a663b18d271c02064c30e87c50f52011c92641bf8f3206fc54c4b718c621de47034b5b887e11043994abda0c22af2595c3df17fd2ca691e82050c512c2e118930a8593349c2aa855d0ab6031c926912b0cd219ac1644afb97da4f4222cc18f08b112be25791b895f3088c67b4af78a3203ea56dcc9b07be318a427c84f0ca1211e83b90e30d4d1df683b90730e3a1c5c3019061108d0d1e30e87070a9a48f40f09179007a035c067877d158103fe40787070eee1d8401e40f9836208c42e9841301fe0d1c82d40f5850a46ec10080f9146a08c40d880f516ee03ec56d40ff8ba606c420980ff076248241104aed8a9a478256dcbed005606343384acf8ea208fa4c0c98106e12b063b08e0e95730f6c5c84aaf94960f7c52e4aab87b632fa54ec3db18dd21364268c8e83e31dbc0f84a99a2fa4182457c0d5115d26ae1ed89aa90cf0f6c56f439b8736219a543cd7518b5097e0c6825e810706cc04181ee94230f945d949e9a3562e624d5c3e518dd097e12f83769323188c72a486795f62a744338ad287370e6c659913917810e6e8e8839b17c24d745e0403d8c3600f24c0d13306dd253e2a6919c8b7b16f41cd8f208523043c28d41bf837e06e4102829092431dbc3159063035a428a2dec5bd1301)) (q (ReplayFast.packedGroup 6 0x1e4c7db83db27e621e489f87af123a245a088c08d025a18542dd80f500aa07d4107861d083a0c2490581390f8a1e4c088852107b64fcc89f87af0ea21be438287010f9e26fc873870b0e72236446d88e311ba429c33290870ff222b44d49249017215ec2bf80eb01ce165c0d4843904121e0409586cd00fa1f843e68415137904f62e983ab068d04e619280f5881e28f420380f4808f011c1b040f5881e0154184920b1821015609c805501ea2ae209cc13900aa03d42038e0a827304e42e9808d025a16ec02a80f50c3a04f489d82310ca215543b590950f0e23c468789e8827b4fcc046812d00aa03d4203813d171e2e5c50c830909b904f62dd880f0ea2496c47e887327f6286209cc05501ea2ae402a80f5011a04b41f28a8d080e12945c740f58c3a023407a85d3044e1944096840d027a4a143cd813907b6305209ccb770b7615a429082270ba61dac31586cd02721e448e2890b1182475c1ca84691346088a09cc5d302720e544c98222827343bc5bb876b221e22b444c89cf198204e43fa816f0ce104f62068275081a0f6c09e839d032504f607a861d044e174c3288521011a04b420683db027a089c60a8d8f224e306209ec3090b76089c0d885d301f204f41ca839d03d6483c0b780731076104c64a92911925064e2098c02827b0c24366909881eb064c046812d0c3a0f9407a83db027a4a1420684a50826324213ac3db145d04f607a808d025a1034209813c83170f9451f413d87b60f9409e84a5149d04f609e875107b60e942dd876b0c3a023418485bd03160dfc64a810f115241cc64986030a821ec435386f904e90dfe18483db0b7a4fcc09e8751074a185430e871106fe1e2c283437f8a6a1ec40c086f919261ce405e84b309b509d63658df6848b14b407c419383262ddc046812d0b761dac1228177074a0f6c20686cd221e464447d889904e6366c2098c94848b064c5bb840d082609141ed837e848b1dac1ed910f15b222b444c4193811a04b43b5861d01ea05dc1d283db027a1d440c9840d0d9a0f9c88787f5232207fc4798a591132421c383818114b62d9c3018aec832703d41d2876b212503e6366819281eb10340df405580aa091411884a1173e08c4250861d22760f9407c8c8301ea2aaa07cc08d0c3a43bc0968231094233b43cd85d30ca21b3407c80f507b6155429089d5199204e42348e5b0ce103d63cc80f481f3107407c424587b6091413a808d025a14348d9813c8a1b103c5484275973e09161ed841900aa08ac5bb861d250a0234096840d15be32fc66486cd107e14b4661855b251101561ed82750f26091430e862f0f8a14348a68fb707ca01544ba891127e514361ed850d011a04b44fb8a1f074a105c8988a4e8a1b0f6c3e2861d083a143420c8a91008e2ed414d8bc48a1b1f1430e841d082e2a440238c0d17890dfe1ce8cd684eb0914192413d8c2a04f2122c40f081a2e7a031c1f106fe1ad47fd88ad0ed616ec3c289210eaa10ec0318245107209d226ec0bd0c2a16ec3b5909721321084434886b1a1e199444088eb262217a42f2872309ba42fa252c3a507b616ec3b585bd2402144c346890b11fa376a1b0cac9114e2b2a084c4bd021104f60bb83a50faa165c88e408d87ca04f40469113189901565d28c6f0f8a0152137c7c5022104f6203813c837b172c21e80fb167a4ec43d28d4e83271c4439d88d9112e343c93d413d811a444c20e813d193e064c1f281bd173629040f88939185a4fcc3858711062e291c1458a490a0615443029226837b04f41f2808d22260c249058bf283271074046813d193e444c0c983e5081e29320c9c13d0612482c046911307ca103c631413d881a023488985cb0c3204f40c981bd07ca2eac50d913b161608c45d491d3175906f60c9840d011a444c30c83e514362ecc3e28d7c832704f40469113081a2ebc2e58619081e28441f28bab0a82449c9fd8bad10d221b44378d0f273a1fdc9888ba91896419209ec08d22261034877889b011a1164889840d175e1e642b5813d03260f944b6896f224e2ca45d6413d8f3204f20c9c40d011a444c5084183a3fe1eca09ec7c518bd023609e818304de0f6c1d28bbd172204f430c85cb011a38040b7818304de18a41ed93f10ad618bc0c98453180606f48be93f30652264c164c8891579064e09e818304de0f6c3da85c9074a023470081930ec60d8411584f505920c0c84c86cd18290d86046813d0c32172c700816f030609bc31483db0ed60e94209818b9922424c527413d880e14340468763094a395c20686190b9638040b7818304de18a41d28bbd27e22ee44b893f31c02062c0c980f70c2e186484887631cae41bc37c85cb1c96110c0b78361016e032c09e81fb25b21b2c3c188151122472c10646298ed61724387881f1b36242c34687bb11fa1cac6eb450d811a1d8c2528e57081a186483786f9030609bc1d28bbd0b96392c2218e0102de107411b84f5016a1484203876b0a1a2884511861717151436184870f17722eec8ee88db1b05129630c85cb011a1d8c725906f0d46129485a426f811a1f6c137832587b6307a137d3f3064a09bc0468e0103261d8c30c85cb1c9618a42068d450f8a060c0c593f1080e33b430b816f178227240fa8849100e199407b820d016e0d82192c08d081a35143e2818317ae2e7a137c08d1c02) (ReplayFast.packedGroup 6 0x2c02283c5c5272d13ae2ab93b489bb12945ac44db801a21c226bca7721be29fa259c00d06122812252c5351edd12566238c34890f14f4531445f822a26920fec963001a277a0dbc1b703f9037e21f844115ed008e0118c5301bd0a9638288d2801f003c00c80d882b70a940ad4439873e2b0a20fc79325d9056e0ad88250c81019e033890287cf0a6406c43e58bea38da1edc60321ed0d6e33f84410e2a0d6a1d5d19706690e7600b879b01b50e6e2e5869486ff06e41c94361a18a19821adc43f0e650d1e35191f6865b281453c807516350c965728b6a86470a6418a425784ae2a3218bc6cd160d0a3e50680ed16c90a2e8e28ad68507399473a85791cf509d669384eb09e909c60a68bc284c3174c0d8916484bf0a6483787b10de6126a0f2c29903c908fe2a784b927ce3282111c54718e1084e0fb813883cb3a0496393e5218506fe5e9811117a105060a08d7a835732d44438cde831715ac5ee413d946201d461041398a4e1642095d159103e242a07cc6cd0b8a151c3b58511113211a407c887502361252088c76b0e22044423485de82231dac31586cd113211a48eb4109851e0b62023c39923b100de05e8c22801b00340849139022200dc20381090c22011c09c4109806e101c0844111882a00da023c413006f0f6c01b8047081e300a031c7510ec6347c0964047801a1db40d38323031600de00683a5008e018c45b88bd115a00dc64d876b0256375a01bc8b7117a00341d281c3006e1074206811123ca04b4535839b2322165c095c5830e561aaa088c00d07ca44e45d14063801a17241d28037196632642068bbf03ea37ac87a84871a6e318409690ad194d011e006876d034e0c8c3b6800d006e10740238ccf07ca12946368513025a242c475878b0f96228a023c00d0da600dc20e840d17c20f942528bb123ca04b2006c3db001a1054023400d8222018c45b88b9214e418c0068c02822304440068b90808f4fcc03188b71172429c09e800d035626a407281f5042616540d08395008e04ac88988c50ff622f443a88bb210e18440888037083a1f2c09681bf22aa1d04681878b0e161c449768c19182e107c29e8b47182a4b0c11e8a2f04c2422a0dfc00d064906ae031813d07b622dc45c800d118a21cc60f8d0311ea1cac210413d801a018c308811102732e7c8aa8b90801b4fcc023812b222604b4145840705320eec03188b7118a21cc45e88ad1176220445c90a70c2217040888037027207d4831821313521654072800d081e20c4604853d1a1e225c20e87cb182204f46818d3f0bb21be43858c0b09ae4b0c9e0400d80c622dc45c90a720c607d44c7898b042606ac0d489a9117619940888037083a08f451680e701720c243d5800d1066210413882831e9a0b947a341398f32444c1458407083a382c2108303081e1f2c09c823d027a1c143808b8f0eda4bfc0df87870ea2078c0f286cb212a08fc6898503146a0cb41ad86830d6e048c4c641bf883a1f2c9c6879922261db497f87870ea21b2c84a825f047e1754539808b1be2140c51a898d0e8d04f61458ca50cbe345c8508502827310743e58f7302724bfc92d8bc082731d4411f865f0a060d6c1ae82d11e06048c7be40fd8972153c07e8b8682570f6c1f28bf5080e018c45b88b9214e2a0c08883e51719018e1ed8037183a011c0959113027a04e42038063006e303a031c03700c631120c9c6d10c1104e609c83db031700dc2078c1c827304f41f383e507b6011c01b841d199e4e1c62c87990b76101c1458cb3253a4db4831882f103a0c5c456813907a904f60888037173904ae01b89608223011c5f381110256103445b88bd115a18448aa85c1006e104c60187b5083a4bfc3a8823f15f228ba09ccacf25fd04ae206812b082618448aa8c0282570e7437a4111881a042601b8a8481ff1f9417840f5a49a0b6a046c011021101562a3939c808f06fc2038047006e1074206823b23e2015445b88b9214e418c5514055806e2b4499b89fe808f10345464037811a01540968b11008e015420e8037193e06fa023c407006e0154023808d083a327c09680631545011e9f9808d083a015430e8037193e04b402380f50f8a1e4c89f8d7f25da1d441ed8ad5114e2b5a07ac047083a015401b8c9f10cd011e046841d00aa187401b8c9f025a16ec107883101ea35fc8698751259e011c2058ced114e2bc207ac7c5083a015401b8c9f156500de1ed8037145e03d402a808d006e28e40318407145900de02a80f5042e023409681f516220c241ed93f301fe0444095813918320ca430e8c17132a264c05e8541111603943be80f501fe04440958055011a04b458883db154a0eac2e981f5042e4fcc09c8c17017a305436a86cd114e1114421875102de097c01b845f1e1e036c75c41399832187438388e101ae033c59e8993154a06e409e412b80aa023409683db00c6300a088c18b01ff101c08880f500aa02340968063042e302c0468055042e04b43b581f50b76185403193f301fe1e64184861d181202f42a0888b01ca04ac83786f91bde1cf436586cd0d4e301a095cc090ea21d844538847180d03fe30e8707101e1d44605854d097203fc27e870b0886340c9ed4111880e03d402a808d025a2594031c56903ea0e740f8893920aa1b7c3a2806281eb0154107861d0c5e03d408881390f8a))) (q (q (ReplayFast.packedGroup 6 0x1a4c1328c1d053630cc39b8b9d080a31248ac890b21c2073490086aa8e6f3a6462490f50f8e1e4c451809884cb069c39981550c22170c82892e90c7a05bc45c8265214e30547298b948d2728ec3999139143117ae2e383f5140a2c5c59185c320a61fac45c8afd1a1e10148ac8b248b8f0fd42e383af075227c45588aa5154610042e087eb1519171e1fa85c70bd61a4c55883ad181d1a4e31387330c520ffc1d6862d9566455c546462987be2fca313cc03075a2a922f5c3f50b8e0fd42f585ed165617b439985c107be1fac5c645ed983a1ccc5c892930806307a2f5ca2f147628ac39992cb1431171e5028a79075e15f41ca8b13162e2c8c58a85490b821db43f58afd080a2c948bb879121124e5c3a887570c1e2c6c04c8e57163915f61d68a788a9742fc0a5850b82de380404c44c987be318224bca5d14be293c9498a1e89232d049658b0e890b1524951446b8c52111e223858d16a1111e2e087ea87072d3c86f8b8886e72d7c5ae8b4325262c0a07ac3ff0769014e02980f481430284591435b93e243d450c432781da18b2161cb2514f22bf41618b1481432c940508b14851714c42a48a12842b03ec081807283c3068c2e341cb839222f204fc09f15bd069668281a4823f152c49f811e834b473462d411f836a047a0abc7990dad05561fa840302ae307c0ab8155013216dc308863d117247341fd8c0282af02642db86110c7a22e485381551ca6455c20183fb1821055639e8b91013216dc308863d1172343c39e8403238a2e7a08fc5d503c103f632f8707172d031604f80c481e72e945d191251765017e00d805e818b2b7c3f58ad2813f18448ab9273158d026e31191d480e719bc1ad403b87ea100c01d405d845e340201dc09900760174039809b033e31ba04dc5b71aea067c1fd8c5a80e700ec60f80990076017482c88b9214e07d403983af013628bc045822f111e422a04dc09920b222e42db8d75117a21d445d9087145e0ebc3b58d0f112e08bc04d850b02820fec64a8c9322a6340a04dc3fb192101ce04c803b00ba027c517847f0622416445c88bf11be22f487088bb210e199468790a703ea16dc55281771a3e068c8da932916ce21640e580e5034a026c91b80b70efe01cc3f081550fe61484079871123c61cdc3c782bb023d027e04c803b00ba1dac2db8d75018a027c4fb848514ad031656384851921027e04c803b00ba1dac82c88b9062222ec8438d0f112e16dc30883a9182a121494b86cd0a86142c4998931126a2b64081809f15d215f405b8443132217b204fc7510706416445e88751176220445c8d0f0b6e05bc0bd857906e6124424b832700e603f404f828a80bb00ec39e8b908077026401d805d20b2455c45c83df214e394c1fd8c6280bb031439e81571766289c0be80471ad62f042a1805d17b1055e062873d02ae1d1c3b585b70e7a184411783fb062211f410a817d008e21546b54215975a14c497e415787f61dac3c8873d0c224dbc5d48047176d0316062915707be44e456240c583ee15a439e86110c4e1d143a58791018a0f7c82c88b91a1e17ac9db84b11b2e2eb2062c76b0e7a0f7c5478485175100ee01d80c502ae08520f0c62303c108568ab8a3c82af026482c88b9214e394c45e88751176421c8ab83af03ee08bc1fd83e118a20c4c0ac8ca90d9a150c0a08215249248b465580e50ef5031639e8b9f00760264062873d143103162db873d0c221dac390822f0f220c4497e85210ed64dbc2988b950baa022c23e8ce71b02055c4bf80f6807700ec89c91571565027e104846a80771cf45cf873d143207dc30887910c4e02642b49059117217ac25888bd10ea22b445d90870cca343c39e87531a3e2d9c99483e10d2600ec264809f018a1fb4463876b090a111a3a9c7910ed64edc3dc8a970e16365c431810315260a2c8cd8b47221d1d2e39e874787be286a3a2c73d07be2eca3a0c53d25f905861b2835f02c11cfe4768eb08e7b1034399c733080200346094733882610040068c0523f2106461544878a92121a393d03524423afa07fc7750ee241843c992ed03021efc07f470f84a21f5a380c02b03f604ca36fd3eb1e051b5e0c081fe8a6f127c247936089b3150c36692a0896f1c1c32f446d801a276485f891e81eb434407a446b8c22469c2228537169211ac236817309b21d4c3aa84b68da7003460245659d8a3adc3bf8ecc8a2330546019201039a42b460d439d804a0e721cdc6190735003e2b2800e84171a44105445b8ebe116a21dc2270a210c868898320868f13e41a3407f887601fa0f0c54b03c1134e269819485f7008417d44d58ae2224a08fc4d5023d048619e81208d6f00346da4485914a22f48708875115a22ec84388b90b86189c2a186cd221e406c2424105821e03ec08246b5a7c20dda355c16f04ca026222dc45b05fd12162b4817716ce22ac24281ca8d2b259c00689e08d1b328c0068b4e89ef13dc3ac46719e2e402c2bc90128b33083c2cc41c98a8e01d4456887521c207244f540478eda011a330cf031efa3e42320c1f916a518b623485c50c5a06b43b6910311fd18a650392cb1411177e4028d528bb336b4690837e8b7b043c42745918b96207a0dfc1bf17a9160e52a800d141515ee5e8800d160d153e530800d141d06ae0d58ce48a2707d45e145118ba6483a286caff0732) (ReplayFast.packedGroup 6 0x206c33281f5034602f490193290a162b6a177c70720e2197c654875113d50b565298e99149d094e30e89f5253e2b1c56991831a0a41ac8fd888511b22b349538ac90b1e151c36692a9245a1d4408d92190cbd07ae64c8cb31d322b420d2cb5125b6460c5a1409780aa100c1fa806d034a18740f585c9073e094c16a8ffb21be025c456813506ae2cca16ac20f16be394c404849084a70e7c0d6924921ea20742c8809883d707ac3e4861d0eda06b4107825309ae437c8e681f5111a120c3c592ed0f5e2b5c37c817484a71f2430e81ad15be2a2c9658e53158a207443a825315e6480c8bd816f15ea3804953809915e2311c47b4253a5962b1438390710cbe2bc43b18761255a00f457a41eb93ee437c50041a5841e08e40624175817a15046f640fd841e015406286370471015607e8d4b00aa03141128b9c81fb01546a58c0f00aa0fd42018d4b1892352c86f8c1c80ab0314112840307ea015430880fd02ea2f048aa8bb482eb03f402a815507ea100c062822503d503f612983f500aa0554889838d066a1844036840303ea03f445b88b9214e415c924858f15b6387c0d2878b039a4bb40b791572506324a07ec3f50806352c18c405587ea100c062822502ea03f402a8b0e81fb031411283f51a96100c1b980fd0132444c23540fd8c1a499407e4253885a03120f5c61103d61fc445e88ad1176152488986210c2217043b680f30732384c8c5875114521d0c0b7844307be47745e28e57178d07ae50e8a271186287a08bcaaf1429031620083fb022e07ac062806d04a60fd418684370f922c345df8a9b179a1e440bf883c84a707ac0628d4b1739045e0f580c505aa045c5f041eb83d603140368403061a0fec1fa8401173e152431b85c10ed601540aa861125764bf45da825307320e7c0799113013d01563b585c10a922c0c8e292fd1216243c305860f0c1a22b47248b090132414c53b91130b9e143402a8785262a2c1a129c2530bdd07ae062806d03d60c3421b84010f9228920f5c1eb018a0fec1fa84011406287c50e815507be0c7450d911313dd07ae16a80c503d50b563e382d483d7100451340c587f6031408bc7c905a903161fa835b08060df4036830d07ea0314607806d061a0fd40628c4921be17b2062c1f50a9217040aa8611116e44e41778925018a444c2e788b9117606840d681eb0cca05bc721820d022e3d847af833f034a318a1bec20f06e6111c1c1435b880601b418683f5086e1f2418cc20f058a125c18c81f521be415c5758a74863329448ab8a5285ab01b49174265951e41745d1425b8f2205fa129c72b1ec1073e53d839f166107362b3901d1e4505d65018175141105fe12991c282eb4a4c50b414b82fe35dc81c40f5979a2b742e487d2813f2b7454885c1013d01b607a806d0d3a026411a8395029605d40bb861d0f920c2c8488f4f030343d42008b97172a42542918b9882eb1a7404c812b16361f2418591cf0daa199c8a18b1c82971a7411a812b1a961f2418591cf155205fc240412b8f923452036c12b080601b41fa8c1d189209945588e9908022e72095c40300da10041fa812b116e22e48538d0f029618b416a83a902ea2e7c8ac8b8e82eb1844464917e829722dc45e90e102aa18841ca8aa50b1a130c1d4851082570eb41d781c30c22170409581750c22232431492cb180104ae3138c1f24e62e42036c3f5080601b41d68b17164a104c08cca791d322bf2036cb23162a03d42018119075e0fd458b8b2514f245642e4806d2516243c33387511c924c6c58e870701aa15641ed81808233100c07a83f5072a2c5c5928b1516261e443b78319101a21744858a7921d205641be858f0cce230207ec8c916a103d607e83bf039a0fd407a83a91806100c6088d4b154642042008b8e81eb07341df8119025603d40a585cb039e096c1ef8c00829702641df81cd01ea04ac08c81f70f92352c1ca83b507fa052c12dd08102eb0f7c5c6414b896e068c5cf40f59a9603d2095c3bf023203f42e34119839a03f41df83f5072a28bc601862717ea0ff40ba8b910b921f740fa9137013220144038119214e199481990bf1832153460b40fd877e07341ca8d4b0c3a11842f5825b01fa172c70081cf02de052c0958b9f0b9234da0a5cab321be2a3207ec25b077e11840fb81cd0f92352c1ca80990d26100487a81a706b6451c0a5875101f912de51e914902961d4425b8c3c8d27352c2008ab30f224154546425b8bd607343e4861d1a960efc1ca87930e9e109489f829f127a228c35c928d0ea21d843ae80990ac2451c12d4461839a352c1df83f5072a2a942f585c90d2602642e58e01039e05bc230469387ea352c55281a7072a448440290a720c610045c844619a6e2e421dfc3f5162e0efc2be8b1507fe2c943b583fd1bfe2bf21dfc3f5162e28140e6876d0f9218746a58a79034e0e542018b2522b201b4485890d121e199c87488210d8a174483892a706fa073c58e8b1f077e118457e45eb839a352c1bc83b48b8f0f7c55083ad17e515f62be8b1484cb0ebc59541cd8b8e0fd41ca81cd04ca0b541d48c0f145a172445b873302aa22f45c7862121c2072489b90ad180d0b560e183f5076a0ffc4af87330b1a0f7c16a458d97ea47f45c84265940a2c5c5918b1507fe2c942c683fd15f907362e381c307ea0e541bc85eb076a)) (q (ReplayFast.packedGroup 6 0x4184084405d8c4206d42e7805d075a3814989930108b20b0c59685cf0c4207fc118831503c90b0e0ff9113031e18840da805d075a173c98982c316260e044d042c3801a1ac2132c621036a01741d6818f1452188402b84590c6218bc14687a504c90a362fc86330c5e18848a242658abe0e1c7044247848e0ae415b8e78848f39b415d8f3e839b0a7473385791d2d069615882a71e2615e47f14193856e0a9c930415d8c4215ac3d0865902b905e6310856b258e126c15f80cd0f4a1e842748193203105b685980ab0cb2081c37980f1069d00fe4ce829d007d0576342930482b3011c64e4151886210cc0a0c141055a0ae47b241419e660acc79f41358576405208cce71055a39b202ec5cf00b903d602381fe81e73a040ae849a81d31b549b285a1207d032e8ad932e813f0b8c1708b5a80f703a41c9406d892a28f202ec18f26d501560d89224808f0fec02a83f5008e032c04f807b08061004624805d177e2b4474c8c9880bb2ac41cf8c1d0e6e2e7202ac055062601b411780472226026402e87c702b21c841fa809f00f603cc6248c0f183a30cc61d915901132424485908710ea0502041c7a506e1011e1fd83f5008e032c04f807b034a04d45ff839f0196027c03d83df080203d2023c3f5008e01540ac805500da08bc2e780830c42032c03d809f06fa02240c7818902a20f7c4da89b70231054602a822f013e01ec4e989d1023336e40a8404780f60154036805d0f8e027c06583f5026a213404c8047023210045d841358992326208cc047035a461463640cb813e01ec591409f80aa01b411a87c91a0101ee1fd806d07ea01ec065816d023205e4308873d0c6e4c7c8aa88bd013e04d489c8bb482f31cf445b88b9214e2e7c60f92531ca62b4a08cc16d019601ec1fa806d080205e408c93a1048d04660bc8119160505e65458b0f063a2d420b6c0cb00f60fd403687930f8e228c0aa8099080a416445c88bd214e0b0c09a8b0124a62d0a065c07b222602640aa805500da0c4c117872102b20fd4065816d01e703543118707218203ca0b6c60d0b8205b445c88bb117a343c8438875238a2d540a08b5682db18e498d8b6c81e7444c06a86230e0e458416d82d721960a34457850515f60d8c1b6860502d9032e03d911302aa0154036805d0f8e2c9203dc5c107ea01ec0e6862101960994177873d0c2203cc45b834b02f222f2177c07b04ca032c17742658196073431083f500f610143e387930f5a1d4417e88b7117222f485388ad04ca07d489c9057156d0bf65998b3115fe457453d40cb839a18842e083f500f60154036822f00ba05642e787c724da0bf439e861106fa02240c7818901960d2c5d2874117550d2e8ab8a8681970154036805d0f8e08bc03d89bb1372032c0a8c0f702a10bf65998b41166e1e442a1834b0222183c59d8865167107360e6840302aa01ec177c63708020bf20e6c15507ea01ec02a806d00ba05643e38b3301322d0459b87910c1a0d2a0bcd11b158a318c261881f0b9a320a090c96d12de00aa08dcc8324da198a03dc3f502f21cf408d807b07ea04840bc915723fa2a92090c05500da03461fa822f024101ee0bc815501a20e5c1fa873d070601b41c68621067a18cc1ff87930e9e454449e82ef0e0a07343e1807b0da205fc152834f0e3213121cbc3f501a205e43e3838387be1cf456f91fd179d0bce30891fd253e198c57840d182f20554310833d00aa0c4c036822f00ba1f1c0ac837d01a2022402987430f4a0bca044c5cf00aa01b40448b7a81a3173c0688b7b0312032a1bec0550626188406a870705e703f416d40cb82de1cf405b80cb05e6170457442f3930a261c26942c387f20ffc1798a7c82f30df40bc82c307fa0e0c53c8afd1d322c5a1bec3f3058710041614247848e29da161c1790f6a0e0c161417982f20ffc592417982f21014592417988060e0c02a8a8b16a20df40bc92dd072e4b6c04c8bef0c4217345be881f164d0e0e20083f500aa0e0c0ac85c10cce4cfc58b438380aa01b402e81590f8e0fec1becb51161e2dd40d692db0b820e6426c910f0bae183c4788b7d17ca21945c14373887231821adc61f0e850d5e29e8b1c869734c45984319a68e367a179c31914fd054602a831302a245848a5828d05e60bd45ad8bec866b154c68d431d8b8204d440e88bd27450c667298a7685fb2bfc59f82fd16810c36340821485df48fc883833485ab3c641a4834b067e3c1a12dca19140a0f3c4f841758ec605d2129c61d0d724a342b041eb92d205544f64117822e055450341a7a4fa442a0d2ca8915ba0f7c561417f91124c2208dc3df172103f62e790f326263ffc3a1405587f60152062c615225205f48414097a6264c0416d4055818a025c02a80fd045a2e3a02ac30d00da03f43e480c5045a01541fa8403012e2a341cf9009034a069c08d879110ba05fc5c6411b8f9218743b6829b178a41c49538bc717922bbc83e811b0bbd069e5018a1f04b61d1a0d2c0c5073e069c11687c900da289c5878bcf03ee0f7c5d98135102a152c5ed870720e2197c6b68bd882eb441c8cb40fd818a01542008238812f015407e809707ea100c0f587c904a60b540d187c90c3a06940fa92d3103622041778e990ed6120c3c587af25da1be40ba8c9285df068c0d292d3103a21d445687c906320bbc6554319a5a6) (q (ReplayFast.packedGroup 6 0xc44425800a81b701cc02381ff01f6005c33e8029004a19bc00f861d0f9208b41fb8655109615343848c9680e72524039869501ca03ec5bb82770c3a35bc00689dd139a036c06e827c81cb03ec00b844100521a04082907281bb05dc0fb800d13ae210c4ec86c71679036e00680fb16ee09dc21e8017004a174c1139291016a036c4ec924113ad01ce03180170052009400f873d12d2214c306873d22aa10344a9406380c619fc340866f0e2a005c0148681020a2d6a031c0dd00c6259c014801f002e0094429840312aa1a0482c88c510e601cc10a81e5081637f44a84073928a254c0fc80fb0d021c7c039849d082a0394290926b1172429c8f490571381037633780fb0f8a0a3489f875100c6005c33f80290d0210fc012801f10a62564453895b0e2a253a031c403001a1e4c07d8017087e277403189d90c46067c59e82430a9a37a43e2870701ba48c20cfc00d0b7603ec31886810d2a1cf44bb8fb70816067a031c00d13ba16ec34080630f8a1a5439e8977082a067e4e181ad236203940394063801a277430a85bb01f610f400b856d005210fc143828d0d2a14f439e863b12ee22e40cf90a71366103c4e68e53138631040cb827d0476018c330428d8c3a4a9a143c43d0cee19bc367922313ad037606f8654813f03ec30e84c7002e19f4012866f008e3d3c38480dd013d037e0a2812f01bd09f649b800d124d09de48a800d123d09d615c8fae813f436c04f426587c2274a12ec3e9136d027e0ff817f013e3a02005ce630015090e07d843d08824cf2077c0ef1fda0aa480a41e592aa0c2448a41cb89e64eba0c7c6050bea155c27f417f85b214ec0ff415d83961512084c5c11a3103ce1d293fa81df0a741599000813b02747e782a91f41027615082b92001001e04e800d000d01a6310875f00d2115c35640c38c424b7a059c097001a30945c98ae71461025e58d8b1f048a2c9203dcc7118f6044463a405d933200344a34001880e0fec2b585cf036a01748be85f90c4203bc3d6807b0ad6173c0da805d22fa03bc23f80010cf219d488986210ae6025c8ca85811c0603f46d4929500821a5c224887b105a097414c80c316c60c5204bc56b0b9e06d48be86330c5e18d49818d7101fa030c6d482cd06a6350c1048b3915fe2d0459f8b330a7a44d203dc56b0b9e06d402e828d22f90176889805d080e029202ec09700021de433a805d036a173c88983ad085202cc914807b169502ce214904d1695025e000831122261884000809701661ebc3cc830f01e502ce88980b30e0e101c079cd0d03fe031e1f483dd07c62d4a059c001061e030a04bc001061e025c061841521de1f2a04bc0012226188407e866900ba2cb431781ff04624f2c27a80c7028e1e7c04b853a80072e4c0068afc80031de433a867300ba06d42e791130ad60004190800304fa0e4c059917d0b6607fc23d80f3078e0b2a079c6790cee173c310856b258e126c1a387430b0a1e8c0c4910881671de40da827d072607fc34280f1057e0f1c32c400380020c841d680030c6618bc4cf400380020c840598df90166017400083ad0ad6173c0da917d0ef216cc23d80030642188407987990f3e123c07440f381660174000856b0b9e06d43bc85b308f60c8433c86770ce61884827802b16fe0a5c074c49b03fd02ce02e8001075a15ac2e781b522fa1de42d9847b000619e433b86210f4602cc1a3904f211e1612059c05d00020eb42b585cf036a45f43bc85b308f6000c3d2832126c207fa001c3210cd2188451487430312077484281ff000609d427c930f26c20574058c40f0f95000e33c86771d021cc407940018002011c31080030bf22112001c05d0ad6173c0da87790b6611ec00080470cf219dc889800305b60b4c055802b16fe02966868053013b2c641eb8b1680a700345fb800787be304a001d1130c4203f2000d1130c4203f4383804700ba06d42e786210ad6000416380030e8602c48c4400380021c1c3bc86790cee01740da85cf038618842b587a50f46000c827917d0b662dec23d81891b724122001c2c705321abc1bc8da91bc6014c70b86e1013a1afc6de88030fa220cc41b8d5b104e43643f380a504860a1c68e8e030006001c8c4847f00f902762d5877922e9014e6f98da90d5e20d43618e111b7a1a2c17b8d1d078a1cd4704400185a20bd4310805d0e0e0b4402987a3012e18bc3d282990b9e15ac0da8b71038615cc04e85630abe044c045847f1b52350c6f98d1d000233bc3f18e03104e44ac1578e1080a71c1c02381b50b9e18842b58a290e86014c058d17d0bf209da04ec05d0c421e943d180971be6385c3968e08812f173c2b581b516e202cc3bc86790cee45f42d9860916f611ec058908e80bb06d42e791130c4215ac0c7845900ae4c4c514805d02fe04245b8809d012e1e9444a838701d1027608481b50ad6173c13287790b661b045b8817f002a005c31093012626063c22d8a290eb601740f2845900ae241c1618a6900c20b7c16c87a51ff23f2c7ee9043013a3b0a161c30f00b903a67e580e906a63ca2084c5cf002a005c31093012626063c22d8a290eb6042402e417f80ba063c514875b08b618840da8e0500ae116400b80150b9e0b5c0bf90610586025a16bc56b0b9e06d43108e0500ae11645b8855f04621582161c14f067507961a881098d06) (ReplayFast.packedGroup 6 0x1f2411a91190ba20c2c8e786b90aaa00ec36a83950132007c0a58177030100ee11a87c9086d007e11781c3003e0e5401d80d10afa1db42018b2500c623ac3dd85db0e220c4426c8b1f08fa2c6a031c0d1003e0ebc03181c30afa00ec2e0876d013e0e54485890f115a39242c585bf263602640de8b1a81a3007c1d7815900c500ee00f83af008e07fc6a5806307d22c8a00fcd4b003e2c8c02381ff07ea132a00fc01f02aa03443e38b250132183408983f5162e042401d85310a862c7c87f8b1a81a30344031822f062243ea02ac249030a26240cd401fa226018c0ac8403002e08bc00f805515fa0fec58a81ad2226018c592905f07ea2c5a0decb631639007e00f819119b100ee01d8356833f166c2d481ee82db0a74718415d85720aec741413786920d347e44121962a0c1457e411b9a7a335453340fb808e03a40ff40f18856011c07881fe81ef3e7c15b8e9e81e34d5c07840df81be3a3c15d8fce81bf0ae406f40f18856011c9ac81fe81d33d141508f5c81bf0adc76440dd92ba0374298853514dd03764ae8a6d0a9233d2060c21f03fd027e00f805c80f70b4c074401f80f6093c1258251013e10ac211801f06920cfc7dc409f808e07fc127824b0936127c1258251084e1e946d9407b87ea26bc02381ff07c2252a039c5f325f501be0a68ba680c701bc03986eb049e011c0ff8311004a018c99286210b9e4f943848b630daa4d9415a8eaa80e701bc012804703fe0c4403193250ad618842e7849f057e4b1c3d087a52602441427c835a80df011c0ff8311004a018c03785cf026e126a037c40308020c4401283fb008e07fc03186210b9e04dc740806f19fe14da037c01701e2173c310856b049e02ac980825f01c21d6c3cf875f16c60c04039806f00f60a54341809f17da03dc482802a813f173c2b58189040613dc2c2407b8156173c14b816d0ce6161c26a4073802e093c11f88630e2e0a5a031c155162501160b491950e9a1ec2014c2b71f3500965ff861d1a96174c11884a121de194489d85210aaa01ec0068b41166e2cec8e98b38803f011c8c381fe802f03ec31880630c420114039893d002e259c4b483fb12a2007c4a28d6f01ba254c48a9159121e392482989270b9e36ea00fc017008a01cc4b383fb12a2018c310893d252625a200bc0630c42011449e843d013e17041fd80df0b9e444c3a185850ea205bc00b91ef018222f44e593e91375005e0318621087a037c3a187512226027c308873d008a0fec49e80170052009400f898712e604843b58399252e4a8c4bd8521127d037e04f873d008a0fec031843d01be05bc17f8751023625cc97b892a8237046c031843d01be05bc17f8763008a027c1fd85c11aea24bc8fe89ac8237018c21e80df02de0bfc3b1875127fe027c308873d008a0fec310893d130e0bcc08d40df80c64ffc022809f07f61704310893d01be47bc06088bd13ce272c4a188ad1aa9037e04f873d008a0fec4b9881712550306022809f07f6170402381ff01f610f45748d75016e02ec060891b1322271204fc0630c42011449e8073087a27b404f898301be274c0ae91130ec64fdc4a082ff0b6a0fcc0b786f1138d05760228073008e09740ff40df808a036e02393dc813f018c310804500e6011c0ff8d6f04c901160318621087a011404f800d12ee35bc39e89cd0d2a1ecc9f881912785027e04f895500c618840f5409f80c6188402289451ade254c4aa911312990116107806301f610f406d819f001a011404f814d13ae037c4c889d90c2e14e40ae93f10b31057604f89d70d9a018c07d8b0b22264f5434a89c3255617ba022c00d0882018c07d86310f260d3c0f98621087a09dc0ae91130e864f543a889c325561db402284a10d2a1844242415d80c618849ff93f104fa275c0ae8694833f036c031862112aa067c0f281bd03d74ffc9f8827d12b2362c34a41bd8882018c07d86310f260d3c0f9911327aa254426d8576833f0c3406dc94901b61dac1078063002e00a400681f5033e09dc02281bd0d2a1f2c9499157138627340f58d45032a09f496b89b283d718442e0800d00c6188407d843d0d02173c3a185850ea205bc941866313b2047c4eb41bd801a018c07d86770cde06f41ce80b513b21b3c4eb80bd0d9a39da022c00d00c6188407d843d005208dc11e91130e861ecc0de80450ea205bc99c846d13ae1acc40a419f801a036c3b5820f00c6188421e809f029a1e6c4eb823b0d2a1d0c308880081b7278c0068968813f018c19a80fa80e725f4031c949001a027c039806301b61a544bb89e322ae4a4c4e684071385036e4a4809f00e6018c0f5815501b60fec4e340db9306437c1fa89d2813f03ec21e80170052009433b866f003e036c2a685510d9e027c429895b12b24da4072c44501c9027e0cf80fb01b615343cd8277013e248a0cfc00d01f6036c2a8854d033e275c4f2809f8f92027a0cfc00d0cde19dc07d80db0aa21b3c2a6839d087a1b340728beb008e07fc3e480bb1d8903967bb864d2071036e07d8441087e4aca06cc09d093610d4938407380c601cc04c80db03d6037406c804703fe1cf41fb826481b3011c00b802501b2259c1fd8951122a03946e388b91a1e45641fb895281cb10f422085210a7e028c4ad40dd808e03ec00b867d005210fc012866f003e1dcc1fb93430e12))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad415b8fbc8327064c1c143879d2a0a847414383a6ae3a8a0c9c19301e90dfe1b08b34805300a474d437d8dd6097a14ec03f06fa0ac4156829d1e624abc737437d9e9a0a9c1508e71255e3cca1b6c11901e904d609a8eb086d32284589436795fe2d049398b30858703d467f82c3005d0d8e7c682b91e890d860068b12869306b41a441bd8cd606f2049c33d01250c9e297832680d31c0c0344359813e05da020c041277909a613480f484bf097c07a43578e1e027a1a6ccd9013d087e04f821e852f15c414b434b82ee1eba1a4c3490bc6178482a43498c561dbc4418ffa805f3a040174347a56e1f7a19fc52b1c6504f609e800d06590cee038802a866b34cc6d9819902ce4c1a09ec13d154d0aa61548f9705723fc2154c2a105523ef2190c8ed01bd046619082b102310c8608c82b71e650c7e5718500863b06141ea4121801a048459140c7818e0c041f083d916690c561d0839919461cf45a243138b9e1d0c8428e58861f076c120430d89de138208dc30f061a046a187c53d0a82299a186c30d06161ddc243430d99b61ddc185c30b19c214d4533430b8a9214c45324305899e003417a43019666003463242ff87de00341f642f1996e00345ae4133837604cc0154107820e0bc217ec68f0dc50bee100850308124de217bc73d16310bd61798b810a5a2dca179c5430a622dba178c80b16d106f633984bb03790bbe364812a85cf09b427e429987c60b2a04dc299013507fe14c84628187030c0ff4287850e07fa07fc0ff03fd0b7614c853683a30a640e840238532008a16dc29921ad0b6620f81fe85af0a648ed42d385322402124c24903fd0b4622a81fe859b2b040ff4235846a07fa165d2ed03fd0b2614c9104858f0a641ac400f8532003a161c299091d0abe41881fe824b0a6409242ab85324c9a152c29924fd0a8e14c82e6852f0a6417d429585324c12146c2991be90a0e14c916684db0a648c6426985324be2133d38d03fd097e14c90e4839b0a6437941c7853209b20d2c29922d5068e14c87fe831f0a641554115853242ca06bc0d703fd041e14c8b2e819f033c0ff40e18532099a06ed3670ebe349a06ac0d503fd026e30085fb0c0e02a499381d103cd0146004829d05423672023c25f015601ea009c61d0f61004602381ff056e002c1588d9d016e4b1c740865d26c21e9c3d083f52609002e009800b0f4a0044028804703fe0ac415d842d1ec90146009800b0f4a011c35490d70022011c0ff842d1ce20acc73c40118856002e008800b008e004c35490d703fe014415384291eb901462148e7c8023002c02380130d52436c00890d70a4a4cd43b190a11a8e068c85d82dd01ba352c30e809b07f20fcc67f80630dd60b8438481a500a2131c0c780e1020e397c71182090ccd041e083901f1e563bbc10481151411041e0838fd91e223b7c7ed81c708bd041e17c8f250659038670e8ebd1d220be476240dd87ea002c00986a905c60b7402390db0022435c29290bb22ce42cc14b82e10de60c4486387af0c4638342f880dd09a240dc72e8fdd05f240fa04dd1670911002e1fa804700261aa486d801121ae07fc005916706cd014636a90710ffd002e1fa804700261aa486d801121ae4cd43b181ff00161bcc20183fb08021ebc30e80a102aa132a009c0e10346011c04d86a521b600440ff90bb00a20b3c17f8099020e459c00983c704d1038602390bb01361a9486d805105fe0b3c0ff809905be10a40e6409b8cbe10ac32f804703fe038486b866b0cd219b404d84630505026e32f824b008e07fc3cc809b1a9a0a0e216803e81c3197c21682830016011c85d80e100a2436c34f82f50ae90a0e215865e81c3011c0ff82ff01320a0c15d8f8b271e3bf2009c04703fe3d5c992932b002621fc67c84350015004e02387fd00260044133866d0cd64c9487e80e1034905c60b882b105663aec76385791cd506963cc80472471068e1fa8047119642ec15182ff03fe0694008804d0346459c04c8107085e073614182a71ea63bd42bc8f5a820f041c1b441a385fe011c0ff865f086210cc0d141a5808e232c85d82a305fe07fc86d88cd0cd61a942188433007e118c0d1c09905060ac40b8c6710576348a083c1a5039a348a070c3fb066d01f651d873d140901e686a836080b7011c0a081fe805b011c0ff849b1d0202ac00f831f05560384016804f028204bc0a2805b00fa0acc6d88edb1e0a38cc7d38079038e0fec1da8fa280fb3f1c5fd853d17fd016e02381ff0282041c1568db11e2e3b8c8078e450d2e016c245807d200e10cc80a407d838e0f0c03e4107808e0ae40ff407f9d3207d40d185c90ed618ac1cf9055239a3fec92f8d370bc21e3c3c688f102e2220c3c287870d0e01fa00bc017020d0a1e00b90f88137005c04d427d802e1c0207fc01701fd09de00b85d88047005c011423f802e08fa132c01706fd097600b84ae8493005c1644243802e244a11ac017054908be00b8730843f005c2694215802e0bc20ddc0170375081600b8300815f005c05741eb802e342a0f2c017153d06e600b81b8837b005c8f34185802e08120c0c017249d05de00b888882b3005c5f1414b802e314a095c0170d0500ae00b802a821310c49ad40d1a6ea2262031c31100c62c94031803b072a04ac58d876b046a443c4568899163e155435c40638d3a) (ReplayFast.packedGroup 6 0xfc02d80f50156097c33582da807f10ac07a803f00b60b3c251405b885603d40058118809b09b40b8804d054a23b405680dc808f3b9477085791d9d00b6005802d0f4a10ac216805a805b10b401680110176187c2b58047085603d4200804b026e392c078859d01360f1c3a68294826f13e408c40f18c3e16240b3835d10ae046205dc0470f9200b421580f5026e109c14f82b500960f041fe80bb01e20cbc35a4137885a05b2078c37302aa073a05dc3f707fa0eaa04dc3c707f60eaa023c02d0f4e00b43d0802d0022026c078842b261e03d434282390f9209441868263052a3284023835b07ee0db421980bb050a0ddc0c681eb0daa071a05dc42b01ea10cc0bc801f013210ac07a85e701760fec30681550b6e1f1c1b382c50a9204da05dc42b01ea05443ab8b3f190e0c1c05d85351d5105463ab8a4a81e300b404d801109d203c432c80ab07a60fc40b583eb0b5e05420b5c5a902a3007c07a81d105ae07a421981ec81e3004404d842b01ea0afc02880f08137007c21580f50bea18140b5815100964c3c112809b075a0ebc19941518c0e17ec30085f507a20a52023c0ab237900b607a8151085601ec01780ab01ea1f240238623031e23b46998377005910f62988c24887310e48168725204910e6397872320510bbe2d2856f05dd10d67698ed70e463b52218c17d0259108e21181f70a25108e3208b0487470e841d18a808267167c099441f803e0662205c12d1699101621583b085630ac41598ec88687053484a4037806e28c2185c30b1e360d4c7d9430b86860d0478541838a52060a0adcfef1faa3eec773815b204d091e123800d06150ffe63a853514890fe6617853514650fbe00f885687db0d845fb43e78d421e940ac92cc87ab0dac20a83b0879f1d7c3ad800102550a0600d857102c60a021e5cc29001a2c8a1e2c71115cd00561288015004e4d2a1e1c8570bf9093e2968f7e8497092c127807a877f22049a943598c32015c2e5856b013e18bc8b685572606113472b818903b6074c25481eb068e1a6c25e83591741060e30b80bd18622de40b7888d0305005e00b84c085730ae473043a9876e032407d439f83fe02721cec1b105d208821cbd03120561ca48134387847a03a215bc2b71cf90e0e1d0839918090da611e82f785ee30a219fc4f326c10cee3818010866f0cdc6b483531b410cde1a183411ac10b9e20c8b92847308e415882b71b390b865178c3918290b2651c80ed187d0b1e5198b9501da30ba032c06500550a7630085ff0ade15c41ea8409066d094e2b58cf2824b0d8455d40fb870e0a9c129404f85423492008c01101ea013c07d81248023004400580fb009e03d414e804f01f64c3a14ec42b07050a2e6d38da90c1108e669782ad1a4903ee07d86eb009e03d47c48f1d0d321a840e386eb01ea3c7435086991f1203ec027842b085e159415b8fc31fa61dfc7e641c781ea179c755877f26c210cc0bcc179056e0ac47d141799d4a0ab4741416d88560db207dc0fb02da013c7c480f505be4d820b6c0f501f63e24027842b023103ee02780fb01ea013c092c42b00164d6a07bc0f7054e0a8474540fb80164c3a027c2cf056a03d4476801f058e03ec15f805102da1e9c3d087a500960b2409290190452013c0bc416d81ea127c07dc42b01ea23b40a180fa824f0cfc156816d1c65048e00482a11b4d03760e382e680970a2c3d2842b01ea014498782bf0516048c093823901ba10ac07a930f11da13cc27c80430096484c1bb8d33053a310c36a429d885603d47d4885b26c908e621580f5024e0a2c98787a70246014415f8239053a1e84155423982461f2411c42c18f4e1b9c0788f1c853b0ddc14e4127886603d4145842b261e1e9c0918051057e23b415184f9024e0ebc3d082ab203205e698780f501324f840bc412781ea10ac160412388564c3c14580f505c2049c1bb84330f4e406404c812302f312ac906412785c2109c1b8842b261e012c07a8051057e0a2c164812707960f241f54127803e10ac987804b084e049c07a828b057e01440bc82c98f4e1e8416442e1885603d4216829c858310cc14e429f867a36cc45a8d32851710ac03d4035891a1a2401a87e8848f091c14585351701091e1458a14834b3d541508f3a83270fec050415d8b5216942b8833a80e3167c2d18070821323b407a40f18f420faa06ec8ed07ce13ec3d0904e81272ab41228aa880771f2401d819301ea03c4049403b832600ec07a80dd02ba10bc12340f1885203c206ec0f501ba064c08481a4805300a4153839c834b037401d81a501e9094e7cb82b71d2906969ab8ff481bb03d46a5861d032600ec17082c1236e100c35180dd219e018c04c82e305064d1c0d2842f1b49069688c82530b3e22720c9c0f5032603d447681a38806018a049c06311d900ee07a83950126068c01d88ec8347024c07a81938f924d82049c7c90622024a078c2eb053d024e07a838d034603c411680f5072a0e344768d4b0c3a069437c830303260b048db80dd219e024c1cb82e3050649e49a3837706d1064e0c980f4873b0a84743439781ea0e54476861d0aca433c15b932d07c2199c7e643938dd20e4a078c0f5071a23b488c825305d6167c078851f0a120e4e24986a11e3903c617080f0871b0c8407a42bb8c920aec1538dc085bb002c16e415d82ba)) (q (ReplayFast.packedGroup 6 0x1ac0bc8d27032d01ae571817f0c46017c039806109da45b406b80d50ba601dc0ea809103be007403580ad00ca1b5c1b8806327660e441d540ad80ee2b8c0bf80d700e6077c0ea86232702017c03080cf0da205ac31780f502d21e7c27885a704ee106a03bc0730c464e042e98ae302fe017c03084e3019e1b4431780d700ee02b41b5879f069e0672056cae302fe017c31780cf0da201cc311806109c6174c9c0807709da05ac07a80d70bee019203bc62303de067c0d98609050e1e7c1ab407395c601ec0bf80cf0da203d40b5862f00be05bc18180d5016e08dc0e981dd0ba601dc056825102d20a1c32f86d700c60eac91e864d0bfe01cc221813d089e45f40bb413d8006025c0fa800d025a235c2dc8c20815b017c571817f00f60c0c06786d101aa03d411b80772646076c0ee816b02de035c05b82cd06e202b409e803d012d04f62e9816b0c5e188c2ab907122d21e7c27386090b4e169485e80e30d7e4974132841a815b1d44006812d084618541068815105216ec2bf40778ba6076c0ee81d301ea2b8c0b5862f019e0354311856b22260fb404f80451b660a1c056809b247a4adc275813c80c313d49d493e080bf2b8c0bf80d500f605940b385030312017c2a6916302e203d4833863f00c20bac148406182ce08dc0c380771a19017e0b280f515c6059c281817f01aa017c0308413036a08da09ec053012d018602f816503122b8c0b581670a06006c0bf80d501ea131c6ac841b044e0edc06480611c7e391c71a818f1c990186571807b0312017c31180f502fe03540b281670a0605ac2b8862f0836089c00d8d5902b6058c09e85d1068e0a0437682e900c1056e07a864d0aae04f40cc4061876e0324030815b03ae0ef4774811d0b05075e3928c371f7e3bac7f98fd7006700cc36e406180c2393c3928e4c833303d41db80c91ca1017e571818902d605940b3850300f603d40c6841b03322b8c0bf807b031205940b385030ae218bc0b284f109da006c06a818d057a2b8c07a916d02c6059c01380d7019e188c02f86d503ae1e7c9c0813d1c5d075e0b5862f0606197c69386ad0c8e05dc1a8877904ca0e5417584350006025c16382c9001a16e49c88c2b238e304a0cccae302fe03540c4916d01ea006c06b8623098e13d49d4808f03320cf409e8e271c5a389410587d8831305942b88ae302fe035407a8623098e062431987930dae4eac278860909ce106411e875102de073e07a83cb048e204c79d86251ee9071e1bf83610e7a31e20dac18701490626571817f01aa03d4263807b02ce1f2c0ca8189079506563e5823d1eba3d147c68f6d031f1f641a0820a83131cf40c4818d85d206da0c4c65f0ea205bc120881303122c820bcd3ef032d05c62a684b91b0e4a4417684b482db00dc58c416b8c3a3aba0a2c64f028a194a084c2bf00a20aaa054c0ab01520afc02883ea8127012c114803e80e304c409f807080db3f2c1508ff8800f08f4251400180020e640038b1907f62c52003c00107d203d400383e901ea101c1c140018ed60cf404f830300da196c09683e901ea308451885c5048a443c2a38c2511e223e447d8df7214e237c13986f90c421cec3858053006210343cc906f0006030c25f875b20c607840958c0500022a9a036c76b067a2c6458d802f23162c8a011c16b080600bc07a80b70212186c838806d065a0f84170826921a633fc1fb90b104b21d740e585690046167c04980d18e3a2fa2049c09301a2151c1fc409381a20c1c12b809300ea0f1461740d18ed618ac4f88a33146e286423480d082d703d45f888ec82b30c8c03d41519f9e0ab480a4141886600fa09bc713097d04660ac8066814f06ec69c4065832a0d6c0ce40438086029c03240e1883e0b5a06ec38317ed02667968f2f0e463caa031c6750cda05dc36b404d8f32031a01dcd3b046d00be01d8063007e100c30e86b9251a0134008808d0a9a00bc181809916762d041228b368133018c026808d007e4c846a581990dbd0136031803f0132197a01dc063007e03740268bf10075013607a83e907ba2c5c02683f30769013606e8063007e4c840268199066a49d416a40dd81ea0134070409980c600fc990804d013e1d9c33a8098811b00fc00884f30c361952017c04d01ea018c01f843701c200bc0088bf1202d018e07a808d05a61f24031842926c1018e04682330806018c07a82a3078623b2046c04d01ea0384214808c813318741a5408d8806037400887c920e202343a8823303320264116804d00c603d43b392c50e92096c18389a126ca404206ec7c90806018c07a802f00f623b430d82c2811b1f2432f87c901ea004419f801120e2186c07a849f002203d48678659011a0a0a026c40300c603d406e82d30d4a1aa408c842b007e193432282330132066402641358ba607ba08cc0dd0d524d3206ec33b01ba03c6216803e81bb03d406f866b0806018c07a88ed0c3633fc1cf40bb856204d200fc14f03a6075c0ec85b10b46007c55a80bb094e21f4699837707d902ee36a8ab5003e074c0ec814f03ae16c485e813b028606d411880bb01ba003435b866705ea409206ed391099e3c9c75f8209163102ee28c84b91b0a147417187cb07260aea056c919037a412204dc75b0ebe04aa02dcf831ef238b417c8f4a807f03d402d803f0856026c15a81408137) (q (ReplayFast.packedGroup 6 0x1b5c3a8803d03364b241c0923e807b0dfc1b08045174e31e408d87770b8224943088c710b2e198a01ac033003a2b8c0bf80d5016e03d4311803500861f2c02d803d01ea2b8c03d801d006a00cc02187cb031a016c02f82d504f20cd202fc18d134e4b2202dc26108260ec2021c0f50f8a1e4c20b81c70dae48fc96440358c6a00cc00e8ae302fe035403d80f505d2086c01a87c50f26105c3e081c70dae48fc5fe8337048e13c4185403595c605fc019801d01aa02dc07a86230f96089c01e83b9006900f61bf8361148a0c0409281f718f64714484890b0cca4ca40969303039231c201ac7cb044e0cd416a8413247d00ce01a8ae302fe035407a80670066055c021835f04ce007407a803d082209843e5403d82ae00cc3b18ae302fe010c1958251050e058401a876100f60c0c07a86e502d600f402cc097001a30ac61082451849010e01a815700661d843b1801d08ba00143cc826715c605fc06a807b01ea188c1b785030c021814100803b0dca010c2e981d903c613f4175921f233e0d1c02e812a806b099c07a80b10066055c01a835f0a0608043b1833d04ce0eec00e8ae302fe035c03d80f502d645b490e82eb07ca1484323805910a201ec8b686d502e20bac12a833d07760c0c0bf80d505d20b9421a879d00b501667bd8f4100b2010202dd16d00b645b407a8a31037e0c9417f80ed01d6039c096817b02e621844ed87cc80ab21dc458403595c60074019833d077600d46ae8d731b1a0164458403595c6099c311817f003a00cc002836f07921e6407a84f1006a1944058403595c600cc0028623003a0dbc1e4845d02ae1d841a6825d00f600d417282eb0a2900d613380f50daa45b405840338f320074571807b060605fc06b80d5016e03d4311809f0066006c2b88203063a3284198805f031a00d402a405f80661e6404f8ae302fe035c00d831d0662099c03d840500be188c00e8ae302fe00cc10187990ae2035407a89190c12139c9d284f100f6027c06b801b063a0cc40ab874919420c0c05b840d008a1d9c175869b0706018a02fc7990066080c04f8ae302fe035c00d831d02ae188c2b88ca1003a035403d80f5213e017c033c40d046d018e21c839680bf0c0c05b818d00ab066c022c37f06c229145d38c7507fe07d45ef40438c9a1b92019c157003a03d4203937907620b541f6401d95c605fc06b805f006618d400e809f033a215c921804302ae08040de8503079e2622021c01d01ea029201ac0f507610076019805f15c605fc06b80cf00f603d400e804503760a1c021836b21fa018c01a81970aba092423d8f930ef20eda021c287019e035c0dd804302f2065c0ab837100c615741248bcb0755010e571816b01ea0a1c31a816f0606174c113843b032245b40b88043257e180487e80670ea21da402a805b801a025a02ad391163204b430a871a808b03d402e4035844e0e7200ec03300be05bc571807b060605fc06b80cf01aa02dc07a80730ea21d8c1b587610eba0d9401a8411082e00741438055048e011402d82f119c62da40fb86150b76420c4c0405b8e7a355c2c94045808a00345c2868d0b764fe202ac10b030211e2022c813081617049fc40358ec61d440b780d7019e03d401a801d803a07f439e881310a500d63118ae301ea1f2c3d787970182035c0bc80cf01aa0a1c10a847b020a09fc1ce830f1b5d00ce57180f5006a016c571817f00be00cc14380f501aa00d411e80d702f206cc02a819d2486173c034875b008a18cc3c9871507aa467c08c81ee808b03d4571817f01aa00d402a8623098e06543e5826700890156571817f01ae017c0bc875100660a1c07a80d5006a08f41b587610eba0d94043863f00a90166415828905fd01560028ae302fe017c019828701ea035401a823d02de033c03d84c70daa06543c9840f0e2a03fc17286d1233e043417784f1039d00ce571817f006a017c02c80330a4203d40fe809f003a05bc06b80cf00d6064403987511aae0152039cae301ea016a035c0d715c603d40bc805b8cbe46fc36b4059806a03d40fe801d15c605fc06a805f01ae033c02c8179032e395c0474059813e00740b7819103be0d5c3a8881300ab04b4429403395c600d407a817f01aa08f403d82e903fa00cc2a182470a9241e42a74033813e0cf41268f811eaa3cec7688e2900663d2201ac05f15c605fc06b80f50c4618bc035815702f2174c01a84ed11aa18fc9d4836503a6076c2818601068e017406780e308a100d6571817f01ae017c035815702f21e641338623006a193427e83e50976140c51a898906ca0f3c0ce403595c6458c0bf80d700be01ac0ab817900f603d401a932306d60d94281805500ba0a1a02ac60103e6055c3b0916d0ba603d4571816b0c5e0c0c06a801d03664a3c05782eb080e10d40018097058e0b2400685b9146230146158211184900d6571817f0c46017c030852122da458c06b806b02ae05e43cc80f502d601ec18180d5016e444c1f6809f006a077c02a83cf233e1c2c059403595c605fc06b805f00d6055c0bc85d30c5e45b4034856b0f32188c889809f040a4a3c03084e3069e06141dd813500b2444c04f80f50ae62b8c0e184c707620f3c13d86d900b601cc79c8f3d006a3892039c6910dfa233c46890c5118e22cc2258f5280d7017c571817f01ae188c039806109da) (ReplayFast.packedGroup 6 0x4c3c028804d01520fac36a804b8f4a034c92e87a1008e08bc27c8e57009607ec9f08085094e3f942e887cb082a0eda023c00502ca011a025c00503d6061c023c29706e900f600d849f0066009400d803d008e4d6c27984f9027e050c25492d103fa01b40a6854312f21cf44ab4047a4ba00f601980250dfe001c002801b0c4600f43cc87ad042a4d6c09184f309d213e402580d3027e050c1f5806d1a764b440c2847b008e139403884a70609011e03693450952133c006814d062d00f601980250e06001c002801b007a4b440a1935a807b041c9ad812309e613e406980cd027e04c40a1806d029a00f4023934509ca013c58283d91605013e0dd81b704fa04cc94740478d9612a418b81b705e6003c117403d801a1cf41f08270806700cc00d8323093d00ce00d8033003600943d0803d000e001402383eb0646086c251403d803600cc00d803d008f0c8c028403d8036001c002802509d21e8415187a50c46182482782ab06ea0f24103403386464c3a012c07b02fe00f40a181590035001e023803b0066009400d800721de0fa41d1804f05521e9419a404f807643bc01283b8800f001c023404b81a64d242d2823e808f00ec0198025003602749ad849f028e04c40a184e900da4b441f183e916d2150c2988b611b262d9201dc03b008e013c31187ad0066009400d935b00960a8c17d83868077011c027935f0c461eb488f8033004a006c317825326b613cc27481cb0556195415185d3134200ec13c404f8036011c01987990f2a02749ad87a320420a8c19c404b87c60f745188cb70a9201b404e84f326b5011e01980250036188c02387a50f42012c027828d0a2e16b2027c109261d011e00d804700f5013698784f300f5001e012800680130024153804e806700940268033000f001c3e5404d804a001c00d804d06c231ec063805500b6017c25c8c7505d61c4407b405fa1de017c5d3829d1a75017e4d8837f024a01fc2038c5c80b7027c069813102860334053806e80ab006c012804d06fe031c1b090ef024a00cc987807b00a202dc27484f90f4a34ec6938ba718ee11bc1bd404d803618bc01980250c46012c987807b00a213cc27c87a1209e13341b081d114620ffc99c82228097006c023c025064500ce012801b0c4600cc02687ac806700cc01280c7003500ce012801b0c461e6488f935f0066094c9ad849f09e613a432a8d3b0286373a019c0250036071c1c3935b093e050c074402580360094019849e808b00bc1f08c6f18da0fec39e85c118b635d45d24025804a0104017841d0036188c3d28093085600fc02587a1057e4c3c054805105ae0fdc1f584f309f2074480c81170dee08642668127060e04740234025804a006c02283dd162d01161f4801a804b006c1f4862300361e6402083f700964d6c274802509e601b486787030dfe00bc04f82530c12413c1018045013601541f782d680ab13e4981858505ea167c06840458ece03843a489a08083036400d403da4e2006a012c5fb070a0a2a003c007004a006c3e38033885203a2012c0070f8e127c00d40078f26006c019930f00f6014427984cd008a1054003803d093e1e940208361174e128c2cc812f0049010606984f90c660fac0208065076234ca020c29702ca3a2201ec7c50cae11bc1d983c0800f0114019807b261e13cc00d826f000d00ce20a83b1003618cc3c9804100aa00cc02d803d082a017c18a81c680bf00cc020805f06c201ba02fc01b0c661e4c02080550066016c20a838280b703ec154813f01a603340f3819f043e05941f540558082105400d846f07663d441508f3680830104022c01b0822031a020c03d047a04ec00d8143029e341c20a803d047600941d8838301f5009601283610a8614c42ee8c70807b027c0b5913f0dfe0f9a01ac149019500ce191801a804f2c6461581f118090076609800d162d006e571801b006605fc32f9071003a17f490f84c700f60bac0138035008200f479680990fb2069c46780791e2101067e28fcf05fa233c862846505d23b7201ec35300aa40ec0208825218a11941748ef0806b3f4482380551e5d009e013900280672b8c00d80c1003a05fc06b80cf01aa01ec07a84c705d200cc209803506d201f41e586b70de900d6110805d037500ce11e8f5d1e063d1402a8f8c804f3e8478a8ff7200222c434786db0f51006e0138419004e00f402d8227008a009c571807b02fe035400e8033006a00f402d82270c9a192c10e8005060603d41a6836f06ee1e7c20982eb0522367c669919f003608548b9834700b1016e571807b007a05c48b6830301ea0162022c0f5222900f607a87ca804f03d45718033006a05fc067807b007a010c3c987c1026e1b5c1748623242225ac23b8207004e0852021c7cb0a9a0ba4175851a807b03d4571803300f60c0c0bf80d5016e00f42118a310006010c612403d80f603d40bf80b70006003418180f5007a28140fc800d06062c7c021c53517bd00f62c18b590a6a03b42528128806b00cc00e8ae300f60c0c0bf80d5016e03d404f8035007a0ba411b86e502d6106c17591af008a057c3cf919f079e010c00683a108420f5c434858309ba2c0a021c4231462010c0d580c5051e2d4c9c98b6a80872f0c1ef8b04807b035405b803d01ea0c0c8b68ae302d605c402c403d860603d486687cb0f26)))) (q (q (ReplayFast.packedGroup 6 0xe6c2e586190ad618bc3e287931146225488b81450aaa053c98783cd014900660038c21184614e461384450f8a44fc8e78751206a02042aa8c24802b001c001800d001e30840058c23185600dc5188015184e44fc0b587510df2137a00ac0070016000c00680371856003c36a93910c5e18642e587c50f26228c20a818b01ba0ec4759400f800e000c006800b184630ac30e87c502d64a9c6bf86f9184a28c41c782e68017001c001800d18560174003800d0f8a0b6412186b08007001c02e8b1900162c740018b250f8a1e4c14c824306c1000e0078a790c6e00540018048802b001c0058b1d1632003c53c90ef0966174c3da916d25220162001c00700162c740018ae31632003c53c90ef096628142e987b500ba085c58f854d1a9e48f48b188ef050e15c40d7801516e2047c8528b1b0cce151c021900c802b001c0058b1d1632003c53c90ef0966002435b93888007001c0058b1d1632003c53c90ef09660f6458b8407081a002435b93890005003e0038b19074a003c259801a8017001c58c800b0f8a2c9400a84b3003229e41d2801b8dde377c57e840d162d0066003800b002a28142a08b1909661f14592861d0c5e18dc00c801b003e2c8402b911308a609ac5898023163e15446c7847100924e2c3db8355034206b47dd88e907160022011c01b002a281400587c500462c9200fc007003600640058b19002a12cc50287c5164a131c2b9801f163e008e0039127163100862098008803f001c30e8b190c6e363c0248ddf1bf62c5c36587990d4d006e0038019001600545028b190f8a2c941d086b706c2444c5908613000e444c59085690826000c10b8b1f2682101c58b4019800e002c00a8a050a822c6425987c5164a1dac58d86670b8a00641d086b706c2104c20391130006007459091831a0a11142ca923a8033001c58c876b221e37ec4788afd1a1e10348e2801c802b002c3e28b250c3a003c53c85d3046244ec9d48b1b0aaa474c58f400f800e187458c800f16364a140018e9925c22c5c008c4070011003e0038b19074a1dac88788f1115a226458f8b771bca000a005c0070c3a2c640058b25227e1d448e0800f140a35f46bf8a791636199c1d288a7205e2c843b183b8801f001c0058b2502d61be458c805d0612150400782350e161ce446c88e510e600440798a788023001c0b5913f0d422c6431b805d094201247b793fb163e0e8435b818106520d82005c0070c3a002c953801116320c2400786670daa404417282e905d60b7c7ef8eef208a1c347fe40118c3a002c9538b1b140a155429c86d50cce40fa005c0070c3a2c7c0058a051afa35fc3888a79163647b49b8889f10420024411890d276e2c5c204800322be17a43dc400b800e2c6408984b3000e18742638113002a2c7c31b800b003a1e443b5880d121e1b140084015a51a158432a4011800e2c646ef921b074a012453c400f800e044c2638323017e1cfa005c007081a085c0014009800e1b4c58a4007801e068c0788007084a002c07a800f06c63d1404682b6800f00440048007001603d43cc80188023001c008800b071900465f890710022001c00580f50046025415c8e3880230054003c011001e2fc4017800b04d2001c1fd837d00420a4c18c4019a23e0c8200ac0f50016037a007c3f5001303c400780f5002a092c05d80ef03fe19ac339867b001235340a882b304e90056005800f01ea027406f80ab039a0c4488f88ec801f003c07a83dd2661003e00880f50c46003c21587a10016001c32c8283022a08e43428474801f004431180f505ba004407a800f085e002c003865926a1003e007840301b610040c9400f962e0044311800b0806003c60e83fb02ea0552007cb17008a03d2004c1770296447a003c005000e00fc074801a800f00240028007001e05040168082801f001400d8429093d00260208005804a1c0c003801b006600f43d287a10012006427984f901a60334002800f1cae12a40458085002a00aa007c01b000e0094381803d0f4a1e8400c8005003e00cc2798029006a0694025822f001e0c12002c0050ae2011c160404b83fa05342a1857a806b1f2c2798411034a00d48668100805313cc0a1812f0052133201ac78907b2133a014c305219a146a00fc0330032033401284f909d213cc01e87a10f4a1c0c00380050036188c8778d27003e050c11580510582011c10393e127da0edc7f2401f8ca20fc402380611fca0dd41c083b680330064004801b00524c3c01e8033003e43bc3e5908d08320d0c0a78d07099e0034333401f807a006c1d48b2d261e00cc004801b0052156c683872905d603da00cd30f0012009401e87a10f4a00cc37f80070036156472b801921de45b42e8801507520524256847303c9006601e87cb006643fc00d85591a0e106420a83cb024210f2004c02511ce013401e8033004a001c00d86790daa012c01a801b000e0094019803d009a19e436a804b00121e9472b85590d761af43d0800500b6013c02a86050436006401080a30932007c0e0934707123f9202dc55905d2054a02ac01b000e0094019803d009a1b5402580090ab21e843d28005009e18140518499003e0ea46db81b8809f002413184a70baa17441d484130475012e2ac84e50e06001406980cd027e04c4025815d05810136012803d0f4200cc00380050036) (ReplayFast.packedGroup 5 0x146118015184a185c0058017003a444c61385692681005e003800303ea00340078a31000a308c00a8c2508e2150430b80370032002c3da85d300ba0a142038c05004e473482a870b111a17946f68de7002e1bec37c8da3007200c40bf4015800e000c005800d001e00545184019800e002c001800d001e28c42a88557184a308c00ac015042e2e4a00ac0070006002c30b840d04260072002c007000600340078a3100a600142a88557184a308c00c8183002900660038003001a30945fb800f1462309c0be8c31002b10345c94005800e000c0068bf70c3a0fa402985d3001e19441138b9303ea00c40028c27018a02dc0b6831f21e600ea002c007000600345fb83e900a6174c30e800f146200c444a87990c5e0d6407e8c23006e062c2a08e8502fe0d543d28ec08003001c0058003001a2a9c2e9800f0c5e1dac9c8861d002a2fdc02983e900021e64018801901fa00140c5930e8033001c0068c2708620d1200ac0070006003455385d3002a002c9c8800f146230842a386d50c3a19443b582271726444c00c801b11e2008c00f910e8047001c2e28003001a003c518800b0f6a3014013832706921c2c6128467129d007e003800303ea00340078a31154e444c613800b0036204405c833d0ed6265c4cd8379080e0e9c00e885f230a41ac0d491928037001c68291cd0022304a00cc007001a309c6108c23006e11143934015800e000c0068aa7000e000c006800f146230842a385d300161ed400a8c230a9a309402c80f902220c1c3c5864d0595005600386d5000600349c88015000e000c006800f146202f476284c71842006461391cf01c90066003861d0ba6003c001862f2226062c3cc8052802b001c2638003001a4e44005800f0c9a190c00a839b22262fdc029800107d21e6416880c30f4a0c4a00ac0070006003436a939100161dac61085d3184e374c4538bf70ea214cc602801520de004c00e878b22b202241ca8506802b111426393551eed003e003800b0006003430e80151846003c55385d3227608c43288c210aaa474c612400f800e002c001800d00322e4c0e1801518463a64609801f0aaa006c61086d5272214e4203800e8037001c0818003001a00645c9800b0f6a4b0c385801a803f001c00587b50006003400c8b931d32304c61287110037101c0134019800e000c0068015184618740058b77250a309461093910ed6172429381c4802b001c30e8003001a156c00a8b9316ee08ac9428c2518421b549c8824e802b001c0058003001a43bc55389971d32304c15783e900fe0042007c0c9076e4092005c0070016003c001800d18564e4436a80150032)) (q (ReplayFast.packedGroup 4 0x145929059234618f4590860f163a002c58d8e570ea21dac18d400b800e00042a183ca8013000c00680050002103420380a0800b106420a800300020482001c007000600142078c12800b001c0018b1900020bdc1e588b71172429c5c98e53082a0022001c00700020bdc5c983cb1632184461588c918264a4c0084001800e000c006800f001600045188c21000a2e4c14d80208017001c001800d000a2e4c20680070006003400a800b000a2e4c007805d003a014c3c88007001a15442388a3120ea043c454870b0e2e1c7428c8c23006e1ee410a84b10c06185c2a08909077e004a00ac007000600340028b93002e07dc00a4017800e000c0068c25001600145c98001002e308c2ab840d003a014c9db89090cca421c1f080190ea21d8c5708c268033001c571800d1cae1b5c613940307b5005e003800b0006003461280051726185c09c8015881a304a002c007000600340078a310002070c005820f03ea08dc0028c21016a30942879032800b001c0e18a3108fe01d404a86d5272238aa000c007000600345538001000e000c005800d001e28c4002916d044e2e4c00a8217184900560038003001a45b41138b9300161ed402e8777023e1c2c0134005800e000c0068c230032174c00a8c25000a2e4c11381b10b7900160038003001a) (q (ReplayFast.packedGroup 1 0x34445924001800e000c006800b0012007400083cb20b20f5c590911306c1002e0038003001a29e40028b2500120074688800700020f2c2e18003001a) (ReplayFast.packedGroup 0 0x38001000600340028009003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32650 : (runProg 6 (evenMask 217) (s32650,get4 s32650 0) p32650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h84 h87 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z7629 u64 64),(R u1 Z3 1)⟩,⟨(R u109 Z660 109),Z4750,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 (R u87 Z1606 87) 95),(R (R Z5351 u20 20) u84 84),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u109 Z2324 109),Z6648,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3641,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z986 u84 84),(R Z4911 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,Z5620,Z1838,Z1838⟩,⟨(R u113 Z2520 113),Z6934,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,⟨(R u87 Z1197 87),(R Z5061 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1992,Z5960,Z1992,Z1992⟩,⟨(R u126 Z2769 126),(R Z7186 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z483,Z4232,Z483,Z483⟩,⟨(R u95 Z1387 95),(R Z5173 u78 78),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨Z2201,(R Z6255 u16 16),Z2201,Z2201⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7384 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R Z7732 u64 64),(R u65 Z28 65)⟩,⟨Z772,Z4776,Z772,Z772⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5373 u20 20) u84 84),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6758,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3707,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1100 30),(R (R Z4939 u20 20) u84 84),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u113 Z2553 113),Z6969,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z365,Z4016,Z365,Z365⟩,⟨Z1278,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1278,Z1278⟩,⟨Z2049,Z6036,Z2049,Z2049⟩,⟨(R Z2834 u120 120),Z7255,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z512,(R (R Z4282 u20 20) u84 84),Z512,Z512⟩,⟨(R u60 Z1426 60),Z5216,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2229 107),Z6306,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3186 126),(R Z7422 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R Z7839 u64 64),(R u1 Z45 1)⟩,⟨(R Z829 u78 78),Z4826,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5398 u20 20) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6812,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨Z1125,Z4985,Z1125,Z1125⟩,⟨(R u109 Z1931 109),Z5725,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z7025,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z392,Z4104,Z392,Z392⟩,⟨(R u30 Z1312 30),(R Z5126 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u56 Z2065 56),Z6096,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u49 Z2898 49),(R Z7304 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z559,Z4472,Z559,Z559⟩,⟨(R u30 Z1473 30),Z5257,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6404,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u95 Z3246 95),Z7451,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3598,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z927,Z4859,Z927,Z927⟩,⟨Z1780,Z5593,Z1780,Z1780⟩,⟨(R u49 Z2495 49),(R Z6880 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3830,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1177 87),Z5012,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1972,Z5769,Z1972,Z1972⟩,⟨(R u49 Z2694 49),Z7111,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4169 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R Z5148 u78 78),Z1341,Z1341⟩,⟨(R Z2098 u120 120),Z6174,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u126 Z2990 126),(R Z7333 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z606,Z4572,Z606,Z606⟩,⟨(R u30 Z1527 30),Z5306,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2307 45),(R Z6446 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3351,Z7568,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3434,(R Z7651 u64 64),(R u1 Z9 1)⟩,⟨(R u30 Z688 30),(R Z4756 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u95 Z1610 95),(R (R Z5355 u20 20) u84 84),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2328 109),(R Z6672 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z178,Z3654,Z178,Z178⟩,⟨Z1067,(R Z4916 u78 78),Z1067,Z1067⟩,⟨Z1849,Z5637,Z1849,Z1849⟩,⟨(R u49 Z2525 49),Z6942,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3882,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1221 56),(R Z5065 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2015,Z5978,Z2015,Z2015⟩,⟨(R Z2783 u120 120),Z7192,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z489,(R (R Z4262 u20 20) u84 84),Z489,Z489⟩,⟨(R u95 Z1392 95),(R Z5186 u78 78),(R u95 Z1392 95),(R u95 Z1392 95)⟩,⟨Z2206,(R Z6274 u16 16),Z2206,Z2206⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7392 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7756,(R u65 Z32 65)⟩,⟨Z811,(R (R Z4784 u20 20) u84 84),Z811,Z811⟩,⟨(R u95 Z1659 95),(R (R Z5377 u20 20) u84 84),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3715,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1104 30),(R (R Z4943 u20 20) u84 84),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1886,Z5679,Z1886,Z1886⟩,⟨(R u113 Z2557 113),Z6976,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4054,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1284,(R Z5090 u78 78),Z1284,Z1284⟩,⟨Z2053,Z6048,Z2053,Z2053⟩,⟨(R u56 Z2846 56),(R Z7282 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4296 u20 20) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1440,Z5238,Z1440,Z1440⟩,⟨(R u107 Z2234 107),(R Z6348 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3205 126),Z7429,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4831,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R (R Z5411 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2479,Z6833,Z2479,Z2479⟩⟩,⟨⟨Z273,Z3771,Z273,Z273⟩,⟨Z1133,Z4993,Z1133,Z1133⟩,⟨Z1950,Z5737,Z1950,Z1950⟩,⟨Z2626,(R Z7033 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z396,(R (R (R Z4128 u20 20) u78 78) u84 84),Z396,Z396⟩,⟨(R u30 Z1318 30),(R Z5130 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u56 Z2069 56),Z6118,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2928 113),(R Z7314 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4510,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u95 Z1504 95),Z5261,(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6422,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u126 Z3306 126),Z7477,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z932 u84 84),Z4868,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z1789 43),Z5600,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z304,Z3845,Z304,Z304⟩,⟨(R u95 (R u87 Z1182 87) 95),Z5020,(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z1979,Z5790,Z1979,Z1979⟩,⟨(R u113 Z2713 113),Z7133,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4188 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R Z5152 u78 78),Z1348,Z1348⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6190,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,(R Z7343 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z613,Z4648,Z613,Z613⟩,⟨(R u30 Z1536 30),(R (R Z5317 u20 20) u84 84),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2311 45),Z6468,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3359,Z7574,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7681 u64 64),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R Z4760 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1614 95),(R (R Z5362 u20 20) u84 84),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2333 45),(R Z6688 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3674,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,Z4926,Z1076,Z1076⟩,⟨Z1858,Z5654,Z1858,Z1858⟩,⟨(R u49 Z2529 49),(R Z6958 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z348,Z3886,Z348,Z348⟩,⟨(R u87 Z1235 87),(R (R (R Z5073 u20 20) u78 78) u84 84),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2021,Z6007,Z2021,Z2021⟩,⟨(R u56 Z2795 56),(R Z7214 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z501,(R (R Z4268 u20 20) u84 84),Z501,Z501⟩,⟨(R u95 Z1399 95),(R (R Z5197 u20 20) u84 84),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u43 Z2216 43),(R Z6284 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3121 45),(R (R Z7397 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z7763,(R u1 Z37 1)⟩,⟨Z821,(R (R Z4789 u20 20) u84 84),Z821,Z821⟩,⟨Z1669,(R (R Z5384 u20 20) u84 84),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6780,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1109 30),(R (R Z4947 u20 20) u84 84),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1890,Z5697,Z1890,Z1890⟩,⟨(R u49 Z2576 49),(R Z6981 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z382,Z4077,Z382,Z382⟩,⟨Z1292,(R Z5115 u78 78),Z1292,Z1292⟩,⟨(R u56 Z2057 56),Z6056,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2853 56),(R Z7294 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4429,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5242,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2239 107),Z6364,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z7434,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4844,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5453,Z1770,Z1770⟩,⟨Z2483,(R Z6847 u64 64),Z2483,Z2483⟩⟩,⟨⟨Z285,Z3813,Z285,Z285⟩,⟨(R Z1142 u94 94),Z4997,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1959,Z5753,Z1959,Z1959⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7062 u16 16),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z400,(R Z4144 u78 78),Z400,Z400⟩,⟨Z1322,(R Z5137 u78 78),Z1322,Z1322⟩,⟨Z2080,Z6144,Z2080,Z2080⟩,⟨Z2946,(R Z7322 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),Z4534,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1509,Z5268,Z1509,Z1509⟩,⟨(R u107 Z2273 107),Z6430,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3319,(R Z7487 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3618,Z139,Z139⟩,⟨(R (R Z957 u20 20) u23 23),Z4882,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u107 Z1815 107),Z5608,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),(R Z6920 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z318,Z3858,Z318,Z318⟩,⟨(R u87 Z1187 87),Z5028,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1984,Z5806,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R Z7169 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,Z4206,Z460,Z460⟩,⟨(R Z1355 u94 94),(R Z5159 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6232 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),(R Z7360 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z617,(R (R Z4735 u20 20) u84 84),Z617,Z617⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5326 u20 20) u84 84),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2315 109),Z6488,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3378,Z7593,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7694,(R u65 Z24 65)⟩,⟨Z752,(R (R Z4768 u20 20) u84 84),Z752,Z752⟩,⟨(R u95 (R u87 Z1618 87) 95),(R (R Z5366 u20 20) u84 84),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R u109 Z2356 109),(R Z6712 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3683,Z194,Z194⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z1866,Z5658,Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6965,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,(R (R Z3987 u20 20) u84 84),Z357,Z357⟩,⟨Z1255,(R (R (R Z5078 u20 20) u78 78) u84 84),Z1255,Z1255⟩,⟨Z2044,Z6020,Z2044,Z2044⟩,⟨Z2830,Z7238,Z2830,Z2830⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4274 u20 20) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1417 60),(R (R Z5201 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2225 43),Z6298,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7417,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,(R Z7826 u64 64),(R u1 Z41 1)⟩,⟨(R Z825 u78 78),(R (R Z4793 u20 20) u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5391 u20 20) u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6792 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z258,Z3758,Z258,Z258⟩,⟨(R u30 Z1113 30),Z4980,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u109 Z1918 109),Z5718,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),Z7017,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z386,Z4088,Z386,Z386⟩,⟨Z1305,(R Z5119 u78 78),Z1305,Z1305⟩,⟨(R u56 Z2061 56),Z6080,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7300 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4466,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5250,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2244 43),Z6388,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7443 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R Z906 u20 20),Z4851,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1775,Z5502,Z1775,Z1775⟩,⟨(R u49 Z2490 49),Z6871,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3826,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),Z5005,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1965,Z5762,Z1965,Z1965⟩,⟨Z2681,(R (R Z7067 u16 16) u64 64),Z2681,Z2681⟩⟩,⟨⟨Z405,(R Z4156 u78 78),Z405,Z405⟩,⟨Z1327,(R Z5141 u78 78),Z1327,Z1327⟩,⟨Z2088,Z6160,Z2088,Z2088⟩,⟨(R Z2971 u62 62),(R Z7328 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z597,Z4560,Z597,Z597⟩,⟨(R u30 Z1521 30),Z5284,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2299 45),Z6438,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3326,(R Z7530 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z163,Z3633,Z163,Z163⟩,⟨(R Z962 u23 23),(R (R (R Z4905 u20 20) u78 78) u84 84),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1828 107),Z5612,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R Z6928 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,⟨(R u95 (R u87 Z1191 87) 95),Z5046,(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z1988,Z5831,Z1988,Z1988⟩,⟨Z2734,(R Z7178 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z475,Z4218,Z475,Z475⟩,⟨Z1360,(R Z5166 u78 78),Z1360,Z1360⟩,⟨Z2175,(R Z6242 u16 16),Z2175,Z2175⟩,⟨(R u107 Z3045 107),(R Z7379 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4742,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u95 Z1602 95),(R (R Z5343 u20 20) u84 84),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 Z2320 109),(R Z6532 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3397,(R Z7622 u64 64),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R Z7631 u64 64),(R u1 Z4 1)⟩,⟨(R u109 Z663 109),(R Z4751 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u95 (R u87 Z1607 87) 95),(R (R Z5352 u20 20) u84 84),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u109 Z2325 109),(R Z6652 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z172,Z3649,Z172,Z172⟩,⟨(R Z1063 u23 23),(R Z4912 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1840,Z5624,Z1840,Z1840⟩,⟨(R u113 Z2521 113),Z6936,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3875,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1201,(R Z5062 u78 78),Z1201,Z1201⟩,⟨Z1993,Z5964,Z1993,Z1993⟩,⟨(R u126 Z2777 126),(R (R Z7187 u16 16) u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z484,Z4236,Z484,Z484⟩,⟨Z1388,(R Z5177 u78 78),Z1388,Z1388⟩,⟨Z2202,(R Z6256 u16 16),Z2202,Z2202⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7388 u16 16),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R Z7753 u64 64),(R u65 Z29 65)⟩,⟨Z808,Z4777,Z808,Z808⟩,⟨(R u95 Z1656 95),(R (R Z5374 u20 20) u84 84),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6763 u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u1 Z211 1),Z3708,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1101,(R (R Z4940 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1882,Z5667,Z1882,Z1882⟩,⟨(R u113 Z2554 113),(R Z6970 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z366,Z4020,Z366,Z366⟩,⟨Z1279,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1279,Z1279⟩,⟨Z2050,(R Z6040 u16 16),Z2050,Z2050⟩,⟨(R u56 Z2841 56),(R Z7256 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4286 u20 20) u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1429 60),Z5235,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2230 107),Z6312,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3189 126),Z7424,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,(R Z7841 u64 64),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4827,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R (R Z5402 u20 20) u84 84),Z1731,Z1731⟩,⟨Z2475,Z6823,Z2475,Z2475⟩⟩,⟨⟨Z268,Z3763,Z268,Z268⟩,⟨Z1127,Z4986,Z1127,Z1127⟩,⟨(R u109 Z1936 109),Z5731,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2614 113),(R Z7026 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z393,Z4120,Z393,Z393⟩,⟨(R u30 Z1313 30),(R Z5127 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u56 Z2066 56),(R Z6100 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2902 49),(R Z7305 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z565,Z4476,Z565,Z565⟩,⟨(R u30 Z1474 30),Z5258,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u43 Z2249 43),Z6406,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,(R Z7452 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z929,Z4860,Z929,Z929⟩,⟨Z1781,Z5597,Z1781,Z1781⟩,⟨(R u49 Z2496 49),(R Z6885 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3831,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1178 87),Z5013,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1973,Z5774,Z1973,Z1973⟩,⟨(R u49 Z2700 49),Z7114,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4170 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R Z5149 u78 78),Z1342,Z1342⟩,⟨(R Z2099 u120 120),Z6182,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u126 Z2991 126),(R Z7338 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z608,Z4588,Z608,Z608⟩,⟨(R u30 Z1530 30),(R (R Z5314 u20 20) u84 84),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2308 45),(R Z6448 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3352,Z7571,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,Z7669,(R u1 Z12 1)⟩,⟨(R u30 Z691 30),(R Z4757 u78 78),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u95 Z1611 95),(R (R Z5356 u20 20) u84 84),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨Z2329,Z6676,Z2329,Z2329⟩⟩,⟨⟨Z185,Z3656,Z185,Z185⟩,⟨(R u87 Z1070 87),(R Z4920 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1850,Z5638,Z1850,Z1850⟩,⟨(R u49 Z2526 49),Z6943,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z344,Z3883,Z344,Z344⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5067 u78 78),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2017,Z5980,Z2017,Z2017⟩,⟨Z2787,Z7196,Z2787,Z2787⟩⟩,⟨⟨Z495,(R (R Z4265 u20 20) u84 84),Z495,Z495⟩,⟨(R u95 Z1393 95),(R (R Z5193 u20 20) u84 84),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u43 Z2212 43),(R Z6276 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,(R Z7393 u16 16),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7759,(R u65 Z34 65)⟩,⟨Z812,(R (R Z4786 u20 20) u84 84),Z812,Z812⟩,⟨(R u95 Z1660 95),(R (R Z5381 u20 20) u84 84),(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,(R (R Z4944 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1887,Z5686,Z1887,Z1887⟩,⟨(R u113 Z2558 113),Z6977,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4056,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1286,(R Z5093 u78 78),Z1286,Z1286⟩,⟨Z2054,Z6050,Z2054,Z2054⟩,⟨(R u56 Z2847 56),(R Z7286 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4312 u20 20) u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1442,Z5239,Z1442,Z1442⟩,⟨(R u107 Z2235 107),Z6350,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R Z3206 u94 94) 126),Z7430,(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4833,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5435,Z1756,Z1756⟩,⟨Z2480,Z6842,Z2480,Z2480⟩⟩,⟨⟨Z276,Z3773,Z276,Z276⟩,⟨Z1134,Z4994,Z1134,Z1134⟩,⟨Z1955,Z5738,Z1955,Z1955⟩,⟨Z2628,(R Z7035 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z397,(R Z4138 u78 78),Z397,Z397⟩,⟨(R u30 Z1319 30),(R Z5131 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2076,Z6120,Z2076,Z2076⟩,⟨(R u113 Z2934 113),(R Z7316 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4512,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 Z1505 95),Z5262,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u107 Z2269 107),Z6424,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7478 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z933 u84 84),Z4869,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z1792 43),Z5601,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2507 113),Z6913,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z305,Z3847,Z305,Z305⟩,⟨(R u95 (R u87 Z1183 87) 95),Z5022,(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z1981,Z5791,Z1981,Z1981⟩,⟨(R u113 Z2714 113),Z7134,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4192 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,(R Z5156 u78 78),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6208,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7351 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z614,Z4692,Z614,Z614⟩,⟨(R u30 Z1540 30),(R (R Z5318 u20 20) u84 84),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2312 45),Z6472,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3372,Z7576,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7683,(R u65 Z21 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R Z4761 u78 78),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 (R u87 Z1615 87) 95),(R (R Z5363 u20 20) u84 84),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R u45 Z2334 45),Z6692,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3675,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1082 87),Z4928,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1859,Z5655,Z1859,Z1859⟩,⟨(R u49 Z2530 49),Z6959,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z353,(R Z3979 u78 78),Z353,Z353⟩,⟨Z1241,(R (R (R Z5075 u20 20) u78 78) u84 84),Z1241,Z1241⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨Z2827,Z7215,Z2827,Z2827⟩⟩,⟨⟨Z505,(R (R Z4270 u20 20) u84 84),Z505,Z505⟩,⟨Z1410,(R (R Z5198 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u43 Z2222 43),(R Z6288 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7398,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7768 u64 64),(R u1 Z38 1)⟩,⟨Z822,(R (R Z4790 u20 20) u84 84),Z822,Z822⟩,⟨Z1670,(R (R Z5385 u20 20) u84 84),Z1670,Z1670⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6781,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1110 30),(R (R Z4951 u20 20) u84 84),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u45 Z1892 45),Z5701,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),Z6996,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z383,Z4079,Z383,Z383⟩,⟨Z1301,(R Z5116 u78 78),Z1301,Z1301⟩,⟨Z2058,Z6060,Z2058,Z2058⟩,⟨(R u56 Z2856 56),(R Z7295 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4432,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1462 u124 124),Z5246,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2241 107),Z6376,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7438,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4848,Z883,Z883⟩,⟨Z1771,Z5459,Z1771,Z1771⟩,⟨Z2484,Z6863,Z2484,Z2484⟩⟩,⟨⟨Z286,Z3816,Z286,Z286⟩,⟨(R Z1143 u94 94),Z5001,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1961,Z5755,Z1961,Z1961⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7063 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z401,(R Z4148 u78 78),Z401,Z401⟩,⟨(R u30 Z1324 30),(R Z5138 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2082,Z6148,Z2082,Z2082⟩,⟨(R u60 Z2949 60),(R Z7325 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z592,Z4536,Z592,Z592⟩,⟨Z1510,Z5270,Z1510,Z1510⟩,⟨(R u107 Z2275 107),Z6432,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3322,(R Z7488 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z141,Z141⟩,⟨(R (R Z958 u20 20) u23 23),Z4884,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u107 Z1818 107),Z5609,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),(R Z6922 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3859,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u95 (R u87 Z1188 87) 95),Z5035,(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z1985,Z5810,Z1985,Z1985⟩,⟨(R u113 Z2725 113),(R Z7173 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z466,Z4208,Z466,Z466⟩,⟨(R Z1356 u94 94),(R Z5160 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2155,(R Z6234 u16 16),Z2155,Z2155⟩,⟨(R u107 Z3041 107),(R (R Z7361 u16 16) u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z618,Z4738,Z618,Z618⟩,⟨(R u95 Z1599 95),(R (R Z5340 u20 20) u84 84),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2316 109),(R Z6492 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z7594,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7695,(R u65 Z25 65)⟩,⟨(R u95 Z753 95),Z4771,(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u95 Z1621 95),(R (R Z5367 u20 20) u84 84),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u109 Z2357 109),Z6725,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,Z4932,Z1096,Z1096⟩,⟨Z1875,Z5662,Z1875,Z1875⟩,⟨(R u113 Z2550 113),Z6966,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z4004,Z359,Z359⟩,⟨Z1267,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1267,Z1267⟩,⟨Z2046,Z6024,Z2046,Z2046⟩,⟨(R u87 Z2831 87),Z7242,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z509,(R (R Z4275 u20 20) u84 84),Z509,Z509⟩,⟨Z1419,(R (R Z5202 u20 20) u84 84),Z1419,Z1419⟩,⟨(R u107 Z2226 107),Z6300,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3150 109),Z7418,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,(R Z7829 u64 64),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),(R (R Z4794 u20 20) u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5392 u20 20) u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),Z6800,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z261,Z3759,Z261,Z261⟩,⟨(R u30 Z1115 30),Z4981,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 Z1924 109),Z5719,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),Z7018,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z387,Z4090,Z387,Z387⟩,⟨Z1306,(R Z5120 u78 78),Z1306,Z1306⟩,⟨Z2062,Z6084,Z2062,Z2062⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7301 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4468,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z5251,Z1466,Z1466⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6392,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R Z3236 u31 31) u64 64),Z7447,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z907 u20 20),Z4852,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1777,Z5587,Z1777,Z1777⟩,⟨(R u49 Z2491 49),Z6872,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3827,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u94 94),Z5006,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1967,Z5763,Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z7070,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,(R Z4160 u78 78),Z406,Z406⟩,⟨Z1335,(R Z5142 u78 78),Z1335,Z1335⟩,⟨Z2090,(R Z6168 u64 64),Z2090,Z2090⟩,⟨(R u126 Z2978 126),(R Z7330 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z602,Z4563,Z602,Z602⟩,⟨(R u30 Z1522 30),Z5291,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2300 45),Z6440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,(R Z7551 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3635,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z979 87),(R Z4908 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1830 107),Z5616,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),(R Z6930 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3863,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u95 (R u87 Z1192 87) 95),Z5050,(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z1989,Z5856,Z1989,Z1989⟩,⟨(R u56 Z2750 56),(R Z7183 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z477,Z4220,Z477,Z477⟩,⟨Z1362,(R Z5167 u78 78),Z1362,Z1362⟩,⟨Z2176,(R Z6244 u16 16),Z2176,Z2176⟩,⟨(R Z3047 u124 124),(R Z7380 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z637 45),Z4743,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u95 (R u87 Z1603 87) 95),(R (R Z5344 u20 20) u84 84),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u109 Z2321 109),Z6560,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3399,Z7623,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,Z7646,(R u1 Z5 1)⟩,⟨(R u109 Z664 109),(R (R (R Z4752 u20 20) u78 78) u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u95 Z1608 95),(R (R Z5353 u20 20) u84 84),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z174,Z3652,Z174,Z174⟩,⟨(R Z1064 u23 23),(R Z4913 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1841,Z5631,Z1841,Z1841⟩,⟨Z2522,Z6940,Z2522,Z2522⟩⟩,⟨⟨(R u87 Z340 87),Z3880,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1216 56),(R Z5063 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1994,(R Z5968 u16 16),Z1994,Z1994⟩,⟨(R u126 Z2778 126),Z7190,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z485,Z4250,Z485,Z485⟩,⟨Z1389,(R Z5178 u78 78),Z1389,Z1389⟩,⟨Z2203,(R Z6268 u16 16),Z2203,Z2203⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7389 u16 16),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7754,(R u65 Z30 65)⟩,⟨Z809,Z4779,Z809,Z809⟩,⟨(R u95 Z1657 95),(R (R Z5375 u20 20) u84 84),(R u95 Z1657 95),(R u95 Z1657 95)⟩,⟨Z2382,(R Z6764 u16 16),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z213 1),Z3710,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1102,(R (R Z4941 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1884,Z5671,Z1884,Z1884⟩,⟨(R u113 Z2555 113),Z6972,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z369,Z4048,Z369,Z369⟩,⟨Z1281,(R (R (R Z5087 u20 20) u78 78) u84 84),Z1281,Z1281⟩,⟨Z2051,Z6042,Z2051,Z2051⟩,⟨(R u56 Z2843 56),(R Z7277 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4288 u20 20) u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u60 Z1432 60),Z5236,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2232 107),Z6336,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3195 126),Z7427,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,(R Z7847 u64 64),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4828,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,(R (R Z5403 u20 20) u84 84),Z1742,Z1742⟩,⟨Z2477,Z6825,Z2477,Z2477⟩⟩,⟨⟨Z270,Z3764,Z270,Z270⟩,⟨Z1128,Z4990,Z1128,Z1128⟩,⟨Z1939,Z5732,Z1939,Z1939⟩,⟨(R u113 Z2616 113),(R Z7030 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z394,(R Z4124 u78 78),Z394,Z394⟩,⟨(R u30 Z1314 30),(R Z5128 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2067,(R Z6108 u16 16),Z2067,Z2067⟩,⟨(R u49 Z2911 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z573,Z4484,Z573,Z573⟩,⟨(R u30 Z1475 30),Z5259,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6410,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u126 Z3293 126),(R Z7473 u64 64),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z930 u84 84),Z4861,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1782,Z5598,Z1782,Z1782⟩,⟨(R u49 Z2499 49),(R Z6901 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z300,Z3832,Z300,Z300⟩,⟨(R u95 (R u87 Z1179 87) 95),Z5014,(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z1975,Z5778,Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z7116,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4171 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5150 u78 78),Z1343,Z1343⟩,⟨(R Z2100 u120 120),Z6184,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2992,(R Z7339 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z610,Z4592,Z610,Z610⟩,⟨(R u30 Z1531 30),(R (R Z5315 u20 20) u84 84),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2309 45),Z6452,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3355,Z7572,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z7673,(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R Z4758 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u95 (R u87 Z1612 87) 95),(R (R Z5357 u20 20) u84 84),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3671,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1071 87),(R (R Z4921 u20 20) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1853,Z5642,Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z6944,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3884,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),(R Z5068 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2018,Z6005,Z2018,Z2018⟩,⟨(R u56 Z2789 56),Z7200,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z499,(R (R Z4266 u20 20) u84 84),Z499,Z499⟩,⟨(R u95 Z1397 95),(R (R Z5195 u20 20) u84 84),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2213 43),(R Z6278 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3117 45),(R (R Z7394 u16 16) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7760,Z35⟩,⟨Z813,(R (R Z4787 u20 20) u84 84),Z813,Z813⟩,⟨(R u95 Z1661 95),(R (R Z5382 u20 20) u84 84),(R u95 Z1661 95),(R u95 Z1661 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6775 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1106 30),(R (R Z4945 u20 20) u84 84),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1888,Z5692,Z1888,Z1888⟩,⟨Z2574,Z6978,Z2574,Z2574⟩⟩,⟨⟨Z380,(R (R Z4058 u20 20) u84 84),Z380,Z380⟩,⟨Z1287,(R Z5096 u78 78),Z1287,Z1287⟩,⟨(R u56 Z2055 56),Z6052,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2850 56),(R Z7289 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4424,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1445,Z5240,Z1445,Z1445⟩,⟨(R u107 Z2236 107),Z6352,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R Z3207 u94 94) 126),Z7432,(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4837,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z5443,Z1768,Z1768⟩,⟨Z2481,Z6844,Z2481,Z2481⟩⟩,⟨⟨Z277,Z3774,Z277,Z277⟩,⟨Z1137,Z4995,Z1137,Z1137⟩,⟨Z1956,Z5742,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7036 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z398,(R Z4140 u78 78),Z398,Z398⟩,⟨(R u30 Z1320 30),(R Z5132 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2077,Z6124,Z2077,Z2077⟩,⟨(R u113 Z2937 113),(R Z7320 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4516,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 Z1506 95),Z5263,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u107 Z2270 107),Z6426,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3317,(R Z7482 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,Z4876,Z934,Z934⟩,⟨(R u43 Z1793 43),Z5603,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2508 113),(R Z6917 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3848,Z309,Z309⟩,⟨(R u87 Z1184 87),Z5023,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1982,Z5795,Z1982,Z1982⟩,⟨(R u113 Z2718 113),Z7158,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z455,Z4202,Z455,Z455⟩,⟨Z1353,(R Z5157 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6216,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7352 u16 16) u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z615,Z4708,Z615,Z615⟩,⟨(R (R u30 Z1541 30) u62 62),(R (R Z5321 u20 20) u84 84),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u109 Z2313 109),Z6480,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z7577 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R Z7684 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4763 u78 78),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 (R u87 Z1616 87) 95),(R (R Z5364 u20 20) u84 84),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨(R u45 Z2336 45),Z6696,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3677,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1083 87),Z4929,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1862,Z5656,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6961,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z354,(R Z3980 u78 78),Z354,Z354⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5076 u20 20) u78 78) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2032,Z6012,Z2032,Z2032⟩,⟨(R u87 Z2828 87),(R Z7226 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4272 u20 20) u84 84),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1413,(R (R Z5199 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u43 Z2223 43),(R (R Z6289 u16 16) u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7411,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z7818,(R u1 Z39 1)⟩,⟨Z823,(R (R Z4791 u20 20) u84 84),Z823,Z823⟩,⟨Z1671,(R (R Z5389 u20 20) u84 84),Z1671,Z1671⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6783,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z244,Z3741,Z244,Z244⟩,⟨Z1111,Z4957,Z1111,Z1111⟩,⟨(R u45 Z1898 45),Z5711,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2588 49),Z6997,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z384,Z4080,Z384,Z384⟩,⟨Z1302,(R Z5117 u78 78),Z1302,Z1302⟩,⟨(R u56 Z2059 56),Z6064,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2859 56),(R Z7296 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4450,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5247,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2242,Z6380,Z2242,Z2242⟩,⟨Z3211,Z7441,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z904 u20 20),Z4849,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1772,Z5475,Z1772,Z1772⟩,⟨Z2485,Z6869,Z2485,Z2485⟩⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,⟨Z1144,Z5003,Z1144,Z1144⟩,⟨Z1962,Z5756,Z1962,Z1962⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7064 u16 16),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z402,(R Z4152 u78 78),Z402,Z402⟩,⟨(R u30 Z1325 30),(R Z5139 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2084,Z6152,Z2084,Z2084⟩,⟨(R u60 Z2960 60),(R Z7326 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z593,Z4550,Z593,Z593⟩,⟨(R Z1517 u94 94),Z5276,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),Z6434,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3324,Z7525,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨(R (R Z959 u20 20) u23 23),Z4897,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u107 Z1819 107),Z5610,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),(R Z6925 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3860,Z328,Z328⟩,⟨(R u95 (R u87 Z1189 87) 95),Z5041,(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z1986,Z5818,Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z7175 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z471,Z4210,Z471,Z471⟩,⟨(R Z1358 u94 94),(R Z5164 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2173,(R Z6236 u16 16),Z2173,Z2173⟩,⟨(R u107 Z3042 107),(R Z7377 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4739,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u95 (R u87 Z1600 87) 95),(R (R Z5341 u20 20) u84 84),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u109 Z2317 109),Z6508,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3392,(R Z7596 u64 64),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R Z7696 u64 64),(R u65 Z26 65)⟩,⟨(R u95 Z756 95),Z4772,(R u95 Z756 95),(R u95 Z756 95)⟩,⟨Z1625,(R (R Z5368 u20 20) u84 84),Z1625,Z1625⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6730 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1097 30),Z4936,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1876,Z5663,Z1876,Z1876⟩,⟨(R u113 Z2551 113),Z6967,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z4006,Z360,Z360⟩,⟨Z1275,(R (R (R Z5080 u20 20) u78 78) u84 84),Z1275,Z1275⟩,⟨Z2047,(R Z6028 u64 64),Z2047,Z2047⟩,⟨(R u87 Z2832 87),Z7246,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4276 u20 20) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1420 60),(R (R Z5203 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2227 107),Z6302,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3151 109),Z7419,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z7834,(R u1 Z43 1)⟩,⟨(R Z827 u78 78),(R (R Z4798 u20 20) u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5396 u20 20) u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6806,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3760,Z262,Z262⟩,⟨Z1122,Z4982,Z1122,Z1122⟩,⟨(R u109 Z1925 109),Z5720,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R Z7021 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z390,Z4092,Z390,Z390⟩,⟨Z1307,(R Z5121 u78 78),Z1307,Z1307⟩,⟨(R u56 Z2063 56),Z6088,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7302 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4469,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1471 30),Z5252,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2246 43),(R Z6400 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3237 u31 31),Z7449,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,Z4854,Z908,Z908⟩,⟨Z1778,Z5588,Z1778,Z1778⟩,⟨(R u49 Z2492 49),(R Z6873 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z296,Z3828,Z296,Z296⟩,⟨(R u87 Z1175 87),Z5007,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1968,Z5767,Z1968,Z1968⟩,⟨(R u49 Z2688 49),(R Z7081 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4166 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R Z5143 u78 78),Z1336,Z1336⟩,⟨Z2093,(R Z6170 u16 16),Z2093,Z2093⟩,⟨(R u126 Z2979 126),(R (R Z7331 u16 16) u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z603,Z4568,Z603,Z603⟩,⟨(R u30 Z1524 30),Z5292,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2301 45),Z6442,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,(R Z7556 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3637,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z980 87),(R Z4909 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1833,Z5617,Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z333,Z3864,Z333,Z333⟩,⟨(R u87 Z1193 87),(R (R (R Z5057 u20 20) u78 78) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1990,Z5903,Z1990,Z1990⟩,⟨(R Z2759 u62 62),(R Z7184 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z478,Z4224,Z478,Z478⟩,⟨(R Z1383 u31 31),(R Z5171 u78 78),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2177,(R Z6248 u16 16),Z2177,Z2177⟩,⟨(R u60 Z3056 60),(R (R Z7382 u16 16) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 Z657 109),Z4744,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 Z1604 95),(R (R Z5345 u20 20) u84 84),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2322 109),(R Z6568 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3412,(R Z7626 u64 64),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3433,Z7648,(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R Z4755 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u95 (R u87 Z1609 87) 95),(R (R Z5354 u20 20) u84 84),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u109 Z2327 109),Z6664,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z176,Z3653,Z176,Z176⟩,⟨(R Z1065 u23 23),(R Z4915 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1847,Z5633,Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z6941,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3881,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u56 Z1217 56),(R Z5064 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1995,Z5976,Z1995,Z1995⟩,⟨(R u126 Z2780 126),Z7191,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z488,Z4252,Z488,Z488⟩,⟨Z1390,(R Z5182 u78 78),Z1390,Z1390⟩,⟨Z2204,(R Z6272 u16 16),Z2204,Z2204⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7391 u16 16) u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7755,(R u65 Z31 65)⟩,⟨Z810,Z4783,Z810,Z810⟩,⟨(R u95 Z1658 95),(R (R Z5376 u20 20) u84 84),(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1103 30),(R (R Z4942 u20 20) u84 84),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1885,Z5675,Z1885,Z1885⟩,⟨(R u113 Z2556 113),Z6975,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,(R Z4052 u78 78),Z372,Z372⟩,⟨Z1283,(R Z5089 u78 78),Z1283,Z1283⟩,⟨(R u56 Z2052 56),Z6044,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2844 56),Z7278,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4294 u20 20) u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1434 u20 20),Z5237,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2233 107),(R Z6346 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3198 126),Z7428,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,(R Z7850 u64 64),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4829,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,(R (R Z5407 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2478,Z6829,Z2478,Z2478⟩⟩,⟨⟨Z272,Z3765,Z272,Z272⟩,⟨Z1131,Z4991,Z1131,Z1131⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨(R u113 Z2617 113),Z7032,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z395,(R (R (R Z4126 u20 20) u78 78) u84 84),Z395,Z395⟩,⟨Z1317,(R Z5129 u78 78),Z1317,Z1317⟩,⟨(R u56 Z2068 56),Z6116,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u113 Z2921 113),(R Z7307 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4496,Z579,Z579⟩,⟨(R u95 Z1503 95),Z5260,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u43 Z2251 43),Z6412,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3294 126),Z7475,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z931 u84 84),Z4863,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1784,Z5599,Z1784,Z1784⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z302,Z3842,Z302,Z302⟩,⟨(R u87 Z1180 87),Z5015,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1976,Z5789,Z1976,Z1976⟩,⟨(R u113 Z2712 113),Z7131,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4172 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R Z5151 u78 78),Z1347,Z1347⟩,⟨(R Z2101 u120 120),Z6188,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2996 u124 124),(R Z7340 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z612,Z4620,Z612,Z612⟩,⟨(R u30 Z1533 30),(R (R Z5316 u20 20) u84 84),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2310 45),Z6466,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,Z7573,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7674,(R u65 Z19 65)⟩,⟨Z724,(R Z4759 u78 78),Z724,Z724⟩,⟨(R u95 (R u87 Z1613 87) 95),(R (R Z5358 u20 20) u84 84),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u45 Z2331 45),Z6684,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z189,Z3672,Z189,Z189⟩,⟨(R u87 Z1072 87),Z4924,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1856,Z5646,Z1856,Z1856⟩,⟨(R u49 Z2528 49),(R Z6945 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3885,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),(R Z5072 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2020,Z6006,Z2020,Z2020⟩,⟨(R u56 Z2792 56),(R Z7201 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z500,(R (R Z4267 u20 20) u84 84),Z500,Z500⟩,⟨(R u95 Z1398 95),(R (R Z5196 u20 20) u84 84),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u43 Z2214 43),(R Z6280 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3119 45),(R (R Z7396 u16 16) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7762 u64 64),(R u1 Z36 1)⟩,⟨Z820,(R (R Z4788 u20 20) u84 84),Z820,Z820⟩,⟨Z1668,(R (R Z5383 u20 20) u84 84),Z1668,Z1668⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6778 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3724,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,(R (R Z4946 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1889,Z5693,Z1889,Z1889⟩,⟨Z2575,Z6980,Z2575,Z2575⟩⟩,⟨⟨Z381,Z4076,Z381,Z381⟩,⟨Z1290,(R Z5097 u78 78),Z1290,Z1290⟩,⟨Z2056,Z6054,Z2056,Z2056⟩,⟨(R u56 Z2852 56),(R Z7291 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4426,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1451,Z5241,Z1451,Z1451⟩,⟨(R u107 Z2237 107),Z6356,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R Z7433 u64 64),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4838,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,Z5448,Z1769,Z1769⟩,⟨Z2482,Z6845,Z2482,Z2482⟩⟩,⟨⟨Z283,Z3810,Z283,Z283⟩,⟨Z1140,Z4996,Z1140,Z1140⟩,⟨Z1957,Z5746,Z1957,Z1957⟩,⟨(R (R Z2675 u120 120) u124 124),Z7041,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z399,(R Z4142 u78 78),Z399,Z399⟩,⟨Z1321,(R Z5133 u78 78),Z1321,Z1321⟩,⟨Z2079,Z6132,Z2079,Z2079⟩,⟨Z2942,(R Z7321 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),Z4526,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u95 Z1507 95),Z5267,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2272 107),Z6428,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,(R Z7485 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z4878,Z936,Z936⟩,⟨Z1807,Z5607,Z1807,Z1807⟩,⟨(R u113 Z2509 113),(R Z6919 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z315,Z3854,Z315,Z315⟩,⟨(R u95 (R u87 Z1185 87) 95),Z5024,(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z1983,Z5802,Z1983,Z1983⟩,⟨(R u113 Z2719 113),(R Z7166 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z4204,Z459,Z459⟩,⟨(R Z1354 u94 94),(R Z5158 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6220,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),(R Z7357 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z616,Z4734,Z616,Z616⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z5322 u20 20) u84 84),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2314 109),Z6484,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3376,Z7591,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,Z7693,(R u65 Z23 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4767 u78 78),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1617 95),(R (R Z5365 u20 20) u84 84),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 Z2338 45),(R Z6708 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3680,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1093,Z4930,Z1093,Z1093⟩,⟨Z1863,Z5657,Z1863,Z1863⟩,⟨(R u49 Z2532 49),Z6964,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,(R (R Z3985 u20 20) u84 84),Z356,Z356⟩,⟨Z1254,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1254,Z1254⟩,⟨Z2043,Z6016,Z2043,Z2043⟩,⟨(R u87 Z2829 87),Z7234,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4273 u20 20) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,(R (R Z5200 u20 20) u84 84),Z1416,Z1416⟩,⟨(R u43 Z2224 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7413,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,(R Z7822 u64 64),(R u1 Z40 1)⟩,⟨(R Z824 u78 78),(R (R Z4792 u20 20) u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1677 u94 94),(R (R Z5390 u20 20) u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2435,Z6787,Z2435,Z2435⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨(R u30 Z1112 30),Z4979,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u45 Z1899 45),Z5712,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2591 49),(R Z7000 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z385,Z4084,Z385,Z385⟩,⟨Z1304,(R Z5118 u78 78),Z1304,Z1304⟩,⟨Z2060,Z6076,Z2060,Z2060⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7297 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4452,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5249,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2243 43),Z6384,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7442,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3574,Z87,Z87⟩,⟨(R Z905 u20 20),Z4850,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1774,Z5494,Z1774,Z1774⟩,⟨Z2486,Z6870,Z2486,Z2486⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨(R Z1145 u94 94),Z5004,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1964,Z5761,Z1964,Z1964⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7065 u16 16),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z404,(R Z4154 u78 78),Z404,Z404⟩,⟨(R u30 Z1326 30),(R Z5140 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2086,Z6156,Z2086,Z2086⟩,⟨(R u60 Z2962 60),(R Z7327 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z596,Z4556,Z596,Z596⟩,⟨(R u30 Z1520 30),Z5279,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2298 45),Z6436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,Z7528,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3632,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z960 u20 20),(R Z4904 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u107 Z1827 107),Z5611,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),(R Z6927 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3861,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1190 87),Z5042,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1987,Z5827,Z1987,Z1987⟩,⟨Z2731,(R Z7177 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z472,Z4216,Z472,Z472⟩,⟨(R Z1359 u94 94),(R Z5165 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2174,(R Z6240 u16 16),Z2174,Z2174⟩,⟨(R u107 Z3044 107),(R Z7378 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z628 45),Z4740,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u95 Z1601 95),(R (R Z5342 u20 20) u84 84),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2319 109),Z6524,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,(R Z7617 u64 64),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R Z7726 u64 64),(R u65 Z27 65)⟩,⟨(R u95 Z758 95),Z4773,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u30 Z1636 30),(R (R Z5372 u20 20) u84 84),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2360 109),Z6742,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1098,(R (R Z4937 u20 20) u84 84),Z1098,Z1098⟩,⟨Z1877,Z5664,Z1877,Z1877⟩,⟨(R u113 Z2552 113),Z6968,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z4012,Z363,Z363⟩,⟨Z1276,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1276,Z1276⟩,⟨Z2048,Z6032,Z2048,Z2048⟩,⟨(R u87 Z2833 87),(R Z7247 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4280 u20 20) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1423 60),(R (R Z5207 u20 20) u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2228 107),Z6304,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3185 126),Z7420,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R Z7836 u64 64),(R u1 Z44 1)⟩,⟨Z828,Z4805,Z828,Z828⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5397 u20 20) u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6808,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3761,Z263,Z263⟩,⟨Z1124,Z4984,Z1124,Z1124⟩,⟨(R u109 Z1930 109),Z5724,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),Z7022,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z391,Z4100,Z391,Z391⟩,⟨(R u30 Z1308 30),(R Z5122 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2064,Z6092,Z2064,Z2064⟩,⟨Z2893,(R Z7303 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z558 107),Z4470,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1472 30),Z5253,(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u43 Z2247 43),Z6402,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3242,Z7450,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,Z4858,Z926,Z926⟩,⟨Z1779,Z5592,Z1779,Z1779⟩,⟨(R u49 Z2494 49),(R Z6877 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3829,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u95 (R u87 Z1176 87) 95),Z5011,(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z1969,Z5768,Z1969,Z1969⟩,⟨(R u49 Z2692 49),(R Z7094 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4168 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1337,(R Z5147 u78 78),Z1337,Z1337⟩,⟨(R Z2096 u120 120),(R Z6172 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u126 Z2989 126),(R Z7332 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z605,Z4570,Z605,Z605⟩,⟨(R u30 Z1525 30),Z5302,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2306 45),Z6444,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R Z7560 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3639,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u87 Z981 87),(R Z4910 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1837,Z5619,Z1837,Z1837⟩,⟨(R u113 Z2518 113),Z6933,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3866,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u95 (R u87 Z1194 87) 95),(R Z5060 u78 78),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z1991,Z5956,Z1991,Z1991⟩,⟨(R u126 Z2768 126),(R Z7185 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z480,Z4226,Z480,Z480⟩,⟨(R Z1385 u31 31),(R Z5172 u78 78),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2178,(R Z6252 u16 16),Z2178,Z2178⟩,⟨(R u60 Z3067 60),(R Z7383 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4746,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 Z1605 95),(R (R Z5347 u20 20) u84 84),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2323 109),Z6640,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3415,Z7628,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32650 ok32650)
