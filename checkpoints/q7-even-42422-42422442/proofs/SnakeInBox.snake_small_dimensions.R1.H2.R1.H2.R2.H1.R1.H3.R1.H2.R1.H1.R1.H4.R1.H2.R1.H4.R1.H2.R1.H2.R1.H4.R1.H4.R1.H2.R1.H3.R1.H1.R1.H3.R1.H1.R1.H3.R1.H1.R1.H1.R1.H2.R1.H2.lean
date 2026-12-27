import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 1008911880453030032) (lf 98967589650460) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490512007) (lf 828737101985349640) (lf 13490512007) (lf 13490512007)) (lf 128108608430249)) (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828755251310133384) (lf 11544100904) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16175079631) (lf 17181179952) (lf 16175079631) (lf 16175079631)) (lf 17114718443)) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 31339638579221) (lf 109963242962996) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973286937) (lf 1153049060304551992) (lf 5973286937) (lf 5973286937)) (lf 8389615675)) (node (node (lf 954862087250813074) (lf 7822320286348798918672) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078618) (lf 8855392031758801862734) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 843877) (lf 3227907))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 918836583665713180) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270217) (lf 140748226920460) (lf 14564270217) (lf 14564270217)) (lf 15906726091)) (node (node (lf 110511187435657) (lf 3506545) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115115) (lf 8265096200508301541416) (lf 15772115115) (lf 15772115115)) (node (lf 1080987069697327248) (lf 140753058922600) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 16175194345)) (node (node (lf 26939175837705) (lf 13826023502) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573477) (lf 9371810782835944980538) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 17181868148) (lf 1827037) (lf 1827037)) (lf 1711436586065756268)) (node (node (lf 101715094462613) (lf 1080947480969052184) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325179) (lf 9372081013107238862932) (lf 17114325179) (lf 17114325179)) (lf 1990851) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3408207) (lf 11074084997) (lf 11074084997)) (node (lf 1035920284480454790) (lf 1008916274136809500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551661581) (lf 738678309751390228) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873069)) (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 16040583339) (lf 12081004596) (lf 16040583339) (lf 16040583339)) (node (lf 119311307415701) (lf 17181212708) (lf 119311307415701) (lf 119311307415701)) (lf 9224480056519836713138)) (node (node (lf 1204243) (lf 7822104113566684741648) (lf 1204243) (lf 1204243)) (node (lf 1396149973103820838) (lf 9371954898024021098554) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6510321749) (lf 1720444884832141422)) (node (node (lf 7969822186296669536392) (lf 8264979098121896673304) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231119008) (lf 1044957720103157796) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15638241445) (lf 3473693))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 1135020364117164060) (lf 57728185999397) (lf 57728185999397)) (node (lf 1504262753983479878) (lf 134150351650836) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 9298226494919463764140)) (node (node (lf 9887580933094851559428) (lf 102265520603164) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1369155863667154984) (lf 1135020367338766414) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1827033) (lf 12751192112) (lf 1827033) (lf 1827033)) (lf 1135041812513849524)) (node (node (lf 46732801155093) (lf 7084306408210998558736) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 7822347338732888768584) (lf 101716973658265) (lf 101716973658265)) (lf 1135030266232471756) (lf 141304359002353)) (node (node (lf 1279072873654468620) (lf 9371900836136794882072) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115943859833552900) (lf 1152999579059339272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257831) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 113261241024540) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 8560117987306438590472) (lf 57729259987013) (lf 57729259987013)) (lf 8855486620552901755048)) (node (node (lf 79791760605869320014209028) (lf 3178861) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044936279962452104) (lf 8264979106917989695528) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16174915785) (lf 13154648132) (lf 16174915785) (lf 16174915785)) (lf 9372026984762366017742)) (node (node (lf 5301723147) (lf 13087752250) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 113261777895476) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272265) (lf 130854635290686) (lf 15101272265) (lf 15101272265)) (lf 17114833147)) (node (node (lf 10268893319) (lf 116557896908816) (lf 10268893319) (lf 10268893319)) (node (lf 4362592315) (lf 123159127523406) (lf 4362592315) (lf 4362592315)) (lf 106994141370981130044981282) (lf 3350935))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 1135009369000722460) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 129751768203276) (lf 1663051) (lf 1663051)) (lf 16040943787)) (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 123156577386536) (lf 130303739125901) (lf 130303739125901)) (node (lf 680003) (lf 747687701318516772) (lf 680003) (lf 680003)) (lf 17248952557)) (node (node (lf 1225005488064790536) (lf 1144030862041055299) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702591025301) (lf 9298077849736501100602) (lf 134702591025301) (lf 134702591025301)) (lf 1810587) (lf 1711436585663037532)) (node (node (lf 88520954912905) (lf 7822176175558769311768) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 139653010145376) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315726437) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 1144024264971190300) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601103884) (lf 140748226986004) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104396091621)) (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 12483657786) (lf 16040386703) (lf 16040386703)) (node (lf 8117540287063797563540) (lf 140748628820006) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727329300533)) (node (node (lf 10403094675) (lf 94567663894544) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759832051750) (lf 139650460008506) (lf 1396180759832051750) (lf 1396180759832051750)) (lf 6241820749) (lf 14093884496544902529086)) (node (node (lf 237595) (lf 105563317338136) (lf 237595) (lf 237595)) (node (lf 581699) (lf 116011227922480) (lf 581699) (lf 581699)) (lf 16443547845) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 14227767324) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714443) (lf 11007164452) (lf 16040714443) (lf 16040714443)) (lf 62129856897103)) (node (node (lf 9887797112474236461060) (lf 1597468) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11216124835161333628944) (lf 1144037462198173792) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1827015) (lf 1044942872669356080) (lf 1827015) (lf 1827015)) (lf 8523800691)) (node (node (lf 46732801122309) (lf 92368640737296) (lf 46732801122309) (lf 46732801122309)) (node (lf 1531963) (lf 9371900862525073948744) (lf 1531963) (lf 1531963)) (lf 1843297) (lf 141304358904001)) (node (node (lf 19193643034) (lf 138548666662936) (lf 19193643034) (lf 19193643034)) (node (lf 125908377247941) (lf 1044923083607834632) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 1409052) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 17180983304) (lf 57730333745161) (lf 57730333745161)) (lf 7449976939)) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342130965958639626) (lf 105564391079976) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 16174915729) (lf 16375873652) (lf 16174915729) (lf 16174915729)) (lf 62129856913457)) (node (node (lf 9731956871) (lf 12886237248) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007709) (lf 129755526299716) (lf 1007709) (lf 1007709)) (lf 17114816755)) (node (node (lf 48932092846089) (lf 139647641436176) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523358271) (lf 123159530176596) (lf 8523358271) (lf 8523358271)) (lf 1876163) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3408201) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 927847081589604380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99740291179273090748661770) (lf 10738581518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941613)) (node (node (lf 7379454317793767399556) (lf 3391869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062944631225090188) (lf 138549740404776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 828752495148138532) (lf 1728707) (lf 1728707)) (lf 8255348851)) (node (node (lf 88520417992841) (lf 15033983072) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098979476296319124) (lf 8265096210403906191418) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1728715) (lf 139104664527069)) (node (node (lf 119307280490633) (lf 11543969816) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115691389089) (lf 139654889193596) (lf 106115691389089) (lf 106115691389089)) (lf 7315693637) (lf 3277077))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 1080976068271767580) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480325) (lf 140747420860436) (lf 15906480325) (lf 15906480325)) (lf 132507057627309)) (node (node (lf 11476885643) (lf 13087408144) (lf 11476885643) (lf 11476885643)) (node (lf 130853293572238) (lf 13423181896) (lf 130853293572238) (lf 130853293572238)) (node (lf 729171) (lf 129753513033766) (lf 729171) (lf 729171)) (lf 139104664576181)) (node (node (lf 7748434236364146507923) (lf 900799095143366672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 116561118134336) (lf 3825639449) (lf 3825639449)) (lf 6241755165) (lf 141304358887615)) (node (node (lf 483355) (lf 8265060162915189489688) (lf 483355) (lf 483355)) (node (lf 1663171) (lf 15570108499) (lf 1663171) (lf 1663171)) (lf 7449944167) (lf 3522847))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402149) (lf 1135030259721961500) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532684431) (lf 11141382182) (lf 131405532684431) (lf 131405532684431)) (lf 13503584177088541573198)) (node (node (lf 112711552868493) (lf 13087604776) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816485367955) (lf 16912842876) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023575) (lf 134152364916786) (lf 2023575) (lf 2023575)) (lf 974951)) (node (node (lf 117108257235091) (lf 11543904272) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 139651399532616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 23623114844) (lf 141304224555201)) (node (node (lf 106113677861009) (lf 900812289282998300) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412634141899923931268) (lf 738665108900970504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454243913) (lf 3326251)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 12080021532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101532535098123517960) (lf 1152999579327774732) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 8255266859)) (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772000427) (lf 8265060171711282511912) (lf 15772000427) (lf 15772000427)) (node (lf 16175079569) (lf 1062957274937262148) (lf 16175079569) (lf 16175079569)) (lf 1657386792527921200)) (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007691) (lf 17181769832) (lf 1007691) (lf 1007691)) (lf 16846250171)) (node (node (lf 10330573028832560971784) (lf 837753097467166744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1040447) (lf 9298239993616737894484) (lf 1040447) (lf 1040447)) (lf 1892547) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 12885426204) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 140747018207246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429788193594314408036)) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 12819194023) (lf 918833291573428276) (lf 12819194023) (lf 12819194023)) (node (lf 64327135043605) (lf 101166076067876) (lf 64327135043605) (lf 64327135043605)) (lf 16443662515)) (node (node (lf 9731940489) (lf 16913031292) (lf 9731940489) (lf 9731940489)) (node (lf 3825623079) (lf 9371900854828492554298) (lf 3825623079) (lf 3825623079)) (lf 1663131) (lf 1153060609606910172)) (node (node (lf 119309428007049) (lf 98966247473176) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624272032) (lf 1044957718224109576) (lf 106115624272032) (lf 106115624272032)) (lf 6778560549) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 954876376337989660) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886822541) (lf 1153022669609173012) (lf 130305886822541) (lf 130305886822541)) (lf 139104127393965)) (node (node (lf 42332338626571) (lf 10939990040) (lf 42332338626571) (lf 42332338626571)) (node (lf 62126769446953) (lf 1135019267827138636) (lf 62126769446953) (lf 62126769446953)) (node (lf 974931) (lf 12348489776) (lf 974931) (lf 974931)) (lf 139104664330421)) (node (node (lf 46731190509587) (lf 9663905808) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542169) (lf 9372026958916594040896) (lf 35737953542169) (lf 35737953542169)) (lf 16980386013) (lf 9445881521099733975230)) (node (node (lf 15944730714125) (lf 113259898847256) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 2097375) (lf 55531042054213) (lf 55531042054213)) (lf 6912794663) (lf 3260709))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 1144046255204073500) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214353) (lf 104464342564912) (lf 13893214353) (lf 13893214353)) (lf 140203907735783)) (node (node (lf 7527046280383705464964) (lf 1597612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1089970077883973778) (lf 102266661453876) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385289) (lf 134152767569976) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 117110136316053) (lf 9297996761853464100880) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610987) (lf 131955086458956) (lf 138001528610987) (lf 138001528610987)) (lf 15101272225) (lf 1157564758318907584)) (node (node (lf 105563922038928) (lf 1080956277062172700) (lf 105563922038928) (lf 105563922038928)) (node (lf 6912811079) (lf 747672308155727880) (lf 6912811079) (lf 6912811079)) (lf 108807456308923179341512744) (lf 3309873))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 1008911880453030032) (lf 102266124582940) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893165191) (lf 855758700152225800) (lf 13893165191) (lf 13893165191)) (lf 128108474212521)) (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 8264952085320225423400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15101190289) (lf 12349341752) (lf 15101190289) (lf 15101190289)) (lf 140203773452495)) (node (node (lf 1140973579) (lf 12482723875) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864371) (lf 9298059832039456702516) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101272277) (lf 8781713129760258621496) (lf 15101272277) (lf 15101272277)) (lf 8523833459)) (node (node (lf 954862087049461892) (lf 109960827043856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998013082) (lf 116562057658446) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 876645) (lf 3252619))) (node (node (node (lf 1597587) (lf 3178821) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 1008908577555300380) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638012041) (lf 882782497342357516) (lf 15638012041) (lf 15638012041)) (lf 15906726059)) (node (node (lf 110512261177481) (lf 3178869) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 8855392010868080934952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069697294480) (lf 1071986464424575084) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 17248952559)) (node (node (lf 1224988445433233416) (lf 14228414548) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322573461) (lf 109963645616186) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810643) (lf 1153049060707205182) (lf 1810643) (lf 1810643)) (lf 1711436586065756252)) (node (node (lf 88520954929289) (lf 10200776728) (lf 88520954929289) (lf 88520954929289)) (node (lf 139650863194298) (lf 131956428636256) (lf 139650863194298) (lf 139650863194298)) (lf 1990819) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3440975) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1080973869248479260) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601153092) (lf 10738630676) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104127639757)) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 1144013272942362676) (lf 16040419471) (lf 16040419471)) (node (lf 134704738771093) (lf 1153049058962374692) (lf 134704738771093) (lf 134704738771093)) (lf 2007157)) (node (node (lf 3422724115) (lf 83572547584016) (lf 3422724115) (lf 3422724115)) (node (lf 1396180759832100914) (lf 131953878499386) (lf 1396180759832100914) (lf 1396180759832100914)) (lf 6510321741) (lf 1720444884832141374)) (node (node (lf 7969822190145161576584) (lf 102264782405656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140750441873568) (lf 122606686961702) (lf 140750441873568) (lf 140750441873568)) (lf 16443613413) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 1144027563506122780) (lf 57727112224777) (lf 57727112224777)) (node (lf 1504245711217672206) (lf 17181081620) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 9298240007367613317292)) (node (node (lf 9887797105876965343236) (lf 116553869975580) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369155862660448272) (lf 1080980470345105492) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1777863) (lf 15838576688) (lf 1777863) (lf 1777863)) (lf 1103514964915290292)) (node (node (lf 29139004465157) (lf 7527028265980833103888) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288604825) (lf 113263120072776) (lf 106115288604825) (lf 106115288604825)) (lf 1843423) (lf 141304359002337)) (node (node (lf 10478164980977407000588) (lf 123155503644696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 1153002877594271752) (lf 117111747322053) (lf 117111747322053)) (lf 16577847527) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 116559775957020) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 1153022668803866632) (lf 40136939708425) (lf 40136939708425)) (lf 1049465172316979368)) (node (node (lf 84122371432583) (lf 3195245) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 8855274917277769089064) (lf 1400875) (lf 1400875)) (node (lf 13758963857) (lf 15570567272) (lf 13758963857) (lf 13758963857)) (lf 1974385)) (node (node (lf 5301723143) (lf 1080969471201902627) (lf 5301723143) (lf 5301723143)) (node (lf 31339638464533) (lf 9298086853637220974644) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272217) (lf 134153170223166) (lf 15101272217) (lf 15101272217)) (lf 16980599027)) (node (node (lf 83573018345606) (lf 123154966773776) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823350956091) (lf 138552290541646) (lf 69823350956091) (lf 69823350956091)) (lf 1892581) (lf 3514795))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 1144016568389681180) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302231115) (lf 17181016076) (lf 5302231115) (lf 5302231115)) (lf 16846250155)) (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 942163) (lf 6789149506826970382372) (lf 942163) (lf 942163)) (lf 17248952553)) (node (node (lf 79724190736521) (lf 15033172003) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322458773) (lf 7822347331036307374138) (lf 134702322458773) (lf 134702322458773)) (lf 1827019) (lf 141304224768245)) (node (node (lf 101715631349909) (lf 8264898033328603856920) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028280) (lf 9372081019704308629600) (lf 175926223028280) (lf 175926223028280)) (lf 7047258181) (lf 3358995))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 927853678659469340) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 90169885884436) (lf 13758980293) (lf 13758980293)) (lf 132507057823917)) (node (node (lf 10403045515) (lf 1597475) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 12886310976) (lf 16040583311) (lf 16040583311)) (node (lf 9003002018649834406036) (lf 8560118003799113007142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329169461)) (node (node (lf 12013707411) (lf 810727101253779472) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 109964048269376) (lf 1515577) (lf 1515577)) (lf 8389369941) (lf 141304358985967)) (node (node (lf 3959660571) (lf 7822320290746845429784) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 127558314950704) (lf 614467) (lf 614467)) (lf 16443547813) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 1135023662652096540) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893165199) (lf 882795697656070180) (lf 13893165199) (lf 13893165199)) (lf 69826572574799)) (node (node (lf 95117487743115) (lf 1008913530189774888) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 16107536496) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 140753058463792) (lf 1826967) (lf 1826967)) (lf 974963)) (node (node (lf 83418980840616371454885892) (lf 837764098355052560) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (lf 193520556802136) (lf 141304358772929)) (node (node (lf 157234323734542) (lf 139648178307096) (lf 157234323734542) (lf 157234323734542)) (node (lf 117111747289221) (lf 1071944681372106760) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 139649520484380) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123534404) (lf 1153025967338799112) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 7315742795)) (node (node (lf 110512261111943) (lf 3162479) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994736881380117200906) (lf 7822320299542938452008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16175079625) (lf 2097312) (lf 16175079625) (lf 16175079625)) (lf 62129722695729)) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (node (lf 11363446580124630417428) (lf 9371954894725486215220) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 761883) (lf 17181474884) (lf 761883) (lf 761883)) (lf 17114816747)) (node (node (lf 1261038683667202056) (lf 756688302966538264) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 516155) (lf 9298167936022699835476) (lf 516155) (lf 516155)) (lf 1876131) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 954868679756480540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 855771899660582926) (lf 13893214411) (lf 13893214411)) (lf 68727060930667)) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 129753983303820) (lf 139649252048936) (lf 129753983303820) (lf 129753983303820)) (node (lf 1990867) (lf 1044925280483147812) (lf 1990867) (lf 1990867)) (lf 7852679219)) (node (node (lf 9731956873) (lf 1135030264486920288) (lf 9731956873) (lf 9731956873)) (node (lf 9002839869819446395028) (lf 8855392020763685584954) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056403) (lf 9445872513900345131228)) (node (node (lf 101715631349897) (lf 1144008873553674264) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197744825) (lf 1004392885984198664) (lf 141300197744825) (lf 141300197744825)) (lf 7315693605) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3490133) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 13690830876) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758931085) (lf 97866467393556) (lf 13758931085) (lf 13758931085)) (lf 139104127590605)) (node (node (lf 13624500363) (lf 1144021517400522768) (lf 13624500363) (lf 13624500363)) (node (lf 130854635782286) (lf 927853684967718988) (lf 130854635782286) (lf 130854635782286)) (node (lf 729159) (lf 17181229094) (lf 729159) (lf 729159)) (lf 134706483601589)) (node (node (lf 1220629) (lf 918813493921284112) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 8855446067257749012544) (lf 4362543145) (lf 4362543145)) (lf 8389369885) (lf 140204578824383)) (node (node (lf 12550627475) (lf 112160387203096) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 15838576723) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3178789))) (node (node (node (lf 40133315338247) (lf 3490145) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168335497) (lf 1144037459110920220) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092016033906830) (lf 140748629737510) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13503584177088541540430)) (node (node (lf 112711552835717) (lf 98967590559796) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213615283) (lf 17047060606) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002143725928598) (lf 17181327410) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783987)) (node (node (lf 117110136283283) (lf 1135001673762045968) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104749883086422042) (lf 113263388508236) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 23623114840) (lf 141303419248833)) (node (node (lf 123705863905425) (lf 918826688060915740) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172895966150788) (lf 6789140484234552836104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129453998121) (lf 3178801)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1135006070465789980) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012101) (lf 666609713886167052) (lf 15638012101) (lf 15638012101)) (lf 7181262891)) (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 112161460944936) (lf 102815948431499) (lf 102815948431499)) (node (lf 1080987069697327304) (lf 1071964474192019524) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 132507192107241)) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 614427) (lf 130857722298476) (lf 614427) (lf 614427)) (lf 9372081034555501134010)) (node (node (lf 1261056277933662216) (lf 864774695634042904) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 12953575611) (lf 9372026969911710318676) (lf 12953575611) (lf 12953575611)) (lf 1892515) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 11342766215) (lf 1135012667535654940) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 104463134605326) (lf 1679437) (lf 1679437)) (lf 13429734148749317144652)) (node (node (lf 2885804043) (lf 3539325) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 927840490828185652) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400632900) (lf 8560118002699601379364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846348531)) (node (node (lf 10805715085) (lf 17047249022) (lf 10805715085) (lf 10805715085)) (node (lf 4228325415) (lf 8855446063959214129210) (lf 4228325415) (lf 4228325415)) (lf 2056347) (lf 1139548161054703836)) (node (node (lf 6789122479188201341064) (lf 9297969744653746339864) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140750441922744) (lf 17181179987) (lf 140750441922744) (lf 140750441922744)) (lf 15906709733) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 1008919572671741980) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 104463537258516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167116)) (node (node (lf 15944059559941) (lf 10201096216) (lf 15944059559941) (lf 15944059559941)) (node (lf 62125695639569) (lf 1144026467081896012) (lf 62125695639569) (lf 62125695639569)) (node (lf 974919) (lf 1044936275599491120) (lf 974919) (lf 974919)) (lf 134705544077493)) (node (node (lf 46732801122323) (lf 1134986279256293392) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638497305) (lf 138551351017536) (lf 31339638497305) (lf 31339638497305)) (lf 14832804045) (lf 9445881521099197104318)) (node (node (lf 1279038238836817932) (lf 8265096191712208519192) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734143692805) (lf 720652915320127496) (lf 46734143692805) (lf 46734143692805)) (lf 16040927463) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 16912449564) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101190345) (lf 127554087092272) (lf 15101190345) (lf 15101190345)) (lf 16175194343)) (node (node (lf 918828891648401546) (lf 12080021539) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1089973376418857106) (lf 9297996781644673400884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385241) (lf 17181376568) (lf 5973385241) (lf 5973385241)) (lf 8523849851)) (node (node (lf 117110136283269) (lf 9371783738148436525072) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260109995) (lf 138552156323916) (lf 138001260109995) (lf 138001260109995)) (lf 141302345441441) (lf 1157563658807279808)) (node (node (lf 123156108083344) (lf 11274616860) (lf 123156108083344) (lf 123156108083344)) (node (lf 6912794631) (lf 6789149491433807593480) (lf 6912794631) (lf 6912794631)) (lf 13282160193960348811304) (lf 3326257))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 303139) (lf 109962706092060) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 1044909887320358920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080992019110461640)) (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 98967321215016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174932113) (lf 1062950677867495480) (lf 16174932113) (lf 16174932113)) (lf 17114718439)) (node (node (lf 1140973575) (lf 12483584058) (lf 1140973575) (lf 1140973575)) (node (lf 29140480991253) (lf 112162266251316) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368585) (lf 1153051259327840312) (lf 14564368585) (lf 14564368585)) (lf 8523833451)) (node (node (lf 954862087250813060) (lf 112159850332176) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 9298113889528636407886) (lf 1564735) (lf 1564735)) (lf 876647) (lf 3260675))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 1080966172666970140) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906121) (lf 1098955282677366796) (lf 128107668906121) (lf 128107668906121)) (lf 16846282987)) (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 116559507521576) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069563076752) (lf 140753327358060) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 141303419347177)) (node (node (lf 1225005488064806924) (lf 14228676692) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101716973625493) (lf 8265060181606887161914) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810635) (lf 1153049061109858372) (lf 1810635) (lf 1810635)) (lf 1711436586065690716)) (node (node (lf 101715631349911) (lf 1134990677302804504) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581121) (lf 9372026976508780085344) (lf 1581121) (lf 1581121)) (lf 1597603) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 13422362652) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249052438445024641036) (lf 1071944682177413140) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 139104127639725)) (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (node (lf 12819161231) (lf 918836590108311610) (lf 12819161231) (lf 12819161231)) (node (lf 134704470204565) (lf 828753594659766310) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415253)) (node (node (lf 10109185075051814354963) (lf 9297843639466133225488) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 1396180759429398566) (lf 9298239979323086733370) (lf 1396180759429398566) (lf 1396180759429398566)) (lf 8389402717) (lf 1720444884832075838)) (node (node (lf 7969822190145161560200) (lf 9371783742546483036184) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1597507) (lf 1044957720237375526) (lf 1597507) (lf 1597507)) (lf 15906676933) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 1008922871206674460) (lf 31339370061833) (lf 31339370061833)) (node (lf 1504262753983479822) (lf 1153025968144105492) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 1957999)) (node (node (lf 9887797112474236461066) (lf 116553870237724) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1369155863667154960) (lf 14228488276) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 2023641) (lf 2097200) (lf 2023641) (lf 2023641)) (lf 1135041811574325428)) (node (node (lf 46731190509573) (lf 7822176171160722800656) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565532881048) (lf 116561655005256) (lf 105565532881048) (lf 105565532881048)) (lf 1827023) (lf 141304359002305)) (node (node (lf 1279072873654419468) (lf 131951596797976) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377215173) (lf 87970057420808) (lf 125908377215173) (lf 125908377215173)) (lf 16040911047) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 123156845821980) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 104462731952136) (lf 57729259986953) (lf 57729259986953)) (lf 1080992019110232232)) (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342104577679573002) (lf 102265856147496) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 16175079629) (lf 15839002732) (lf 16175079629) (lf 16175079629)) (lf 62129856946281)) (node (node (lf 9961593089371192508422) (lf 1080969471201927232) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325255864357) (lf 116560312827956) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564270233) (lf 17181425726) (lf 14564270233) (lf 14564270233)) (lf 16980599019)) (node (node (lf 1253401) (lf 131951059927056) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 139651802185806) (lf 532543) (lf 532543)) (lf 1925349) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 900825483422728220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5167996939) (lf 1153051256375050252) (lf 5167996939) (lf 5167996939)) (lf 15772246187)) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119165653132) (lf 9371954888128416448552) (lf 95119165653132) (lf 95119165653132)) (node (lf 679955) (lf 8560036937906308562980) (lf 679955) (lf 679955)) (lf 1153054011731837160)) (node (node (lf 88520417992845) (lf 15033720928) (lf 88520417992845) (lf 88520417992845)) (node (lf 828761849185206420) (lf 113262180548666) (lf 828761849185206420) (lf 828761849185206420)) (lf 2056415) (lf 139105067245805)) (node (node (lf 119307817394325) (lf 92369177608216) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223028272) (lf 138554572243056) (lf 175926223028272) (lf 175926223028272)) (lf 7047258149) (lf 3391763))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061863) (lf 954875276826345500) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906480331) (lf 9932505108) (lf 15906480331) (lf 15906480331)) (lf 139104396091597)) (node (node (lf 11476787339) (lf 864780748316999696) (lf 11476787339) (lf 11476787339)) (node (lf 104465014505614) (lf 918844286689706056) (lf 104465014505614) (lf 104465014505614)) (node (lf 9002984002601856041108) (lf 1153022670817132582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724936101522781798452)) (node (node (lf 12013723795) (lf 837748699420655632) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 112163071557696) (lf 4362543157) (lf 4362543157)) (lf 6241820701) (lf 141304358985919)) (node (node (lf 221203) (lf 8265042148516679974936) (lf 221203) (lf 221203)) (node (lf 1614019) (lf 12751364158) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3473695))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 1080987063388209180) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040714383) (lf 1098968479770247204) (lf 16040714383) (lf 16040714383)) (lf 13503584177088541573222)) (node (node (lf 112711552835723) (lf 1080956277062393896) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959857203) (lf 1135039059036438640) (lf 3959857203) (lf 3959857203)) (node (lf 2023623) (lf 101167015591986) (lf 2023623) (lf 2023623)) (lf 8523800679)) (node (node (lf 83418980840616371656237060) (lf 918828891647868944) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638576050203) (lf 131954818023496) (lf 34638576050203) (lf 34638576050203)) (lf 193520556802136) (lf 141304224686305)) (node (node (lf 19193643022) (lf 810740295393411100) (lf 19193643022) (lf 19193643022)) (node (lf 8412670172896167502018) (lf 140748226887688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266164902) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 10773132748219717271556) (lf 837768490630152220) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12101460469257547055112) (lf 1153049057083326472) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 7315742763)) (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550774955) (lf 8265042157312772997160) (lf 12550774955) (lf 12550774955)) (node (lf 15101141137) (lf 1044939577892864062) (lf 15101141137) (lf 15101141137)) (lf 1657386792662171752)) (node (node (lf 13892706439) (lf 954873085252239432) (lf 13892706439) (lf 13892706439)) (node (lf 11363716797751741530148) (lf 131953475846196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 680011) (lf 129757942218856) (lf 680011) (lf 680011)) (lf 17114816699)) (node (node (lf 1261056275853246472) (lf 94568200765464) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8523341883) (lf 9371954912317672259668) (lf 8523341883) (lf 8523341883)) (lf 1925351) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1008911876090232860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 1071944681774759950) (lf 13758980235) (lf 13758980235)) (lf 62129722662989)) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 837768498280611892) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 140748494602276) (lf 1728659) (lf 1728659)) (lf 16577896691)) (node (node (lf 10805715087) (lf 16107462768) (lf 10805715087) (lf 10805715087)) (node (lf 1098977826827436180) (lf 116560715481146) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1728667) (lf 1153060609606975724)) (node (node (lf 119307817394313) (lf 7084360455804573614104) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197744801) (lf 1004393985495842824) (lf 141300197744801) (lf 141300197744801)) (lf 7852564549) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 1135019264605519900) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611405) (lf 101165002326036) (lf 15906611405) (lf 15906611405)) (lf 139104127590573)) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 130854635749518) (lf 1080976072298594380) (lf 130854635749518) (lf 130854635749518)) (node (lf 974937) (lf 129753781469226) (lf 974937) (lf 974937)) (lf 139104664461525)) (node (node (lf 15944596496403) (lf 1008885487810871312) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543129) (lf 123158187999296) (lf 4362543129) (lf 4362543129)) (lf 15101305045) (lf 140204310388927)) (node (node (lf 12550627467) (lf 7822347312344609701912) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 2097235) (lf 46734412161093) (lf 46734412161093)) (lf 7449927719) (lf 3195173))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521160359) (lf 16107044892) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893214409) (lf 101165807632432) (lf 13893214409) (lf 13893214409)) (lf 140203907735787)) (node (node (lf 774698310208405636) (lf 1409059) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 837768498751226002) (lf 1144052855360962684) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 104465953177656) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276699) (lf 116561923440716) (lf 105015911276699) (lf 105015911276699)) (lf 15101304993) (lf 1157564759124345056)) (node (node (lf 123708011454617) (lf 927833887449874460) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 8560027915313891016712) (lf 1630279) (lf 1630279)) (lf 13282160193960349040712) (lf 3211569)))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 1144013269854748700) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 87970325856268) (lf 13490495625) (lf 13490495625)) (lf 16040960235)) (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (node (lf 129205167038635) (lf 7822347321140702724136) (lf 129205167038635) (lf 129205167038635)) (node (lf 1008919579920498832) (lf 1062977066146562152) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 141303419363565)) (node (node (lf 26939175854093) (lf 13691543628) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025331) (lf 8855301948771138011194) (lf 134702591025331) (lf 134702591025331)) (node (lf 1007643) (lf 17181802604) (lf 1007643) (lf 1007643)) (lf 2072701)) (node (node (lf 88520954929301) (lf 918817891967795224) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200686117051) (lf 138552693194836) (lf 140200686117051) (lf 140200686117051)) (lf 1990891) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 15503532199) (lf 1144019866924613660) (lf 15503532199) (lf 15503532199)) (node (lf 42336231399437) (lf 129751902421006) (lf 42336231399437) (lf 42336231399437)) (lf 13429788191944845590604)) (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (node (lf 16040419495) (lf 1008905284121002036) (lf 16040419495) (lf 16040419495)) (node (lf 102762089264516544363790356) (lf 1153022670682914852) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 10805715081) (lf 684626310076760080) (lf 10805715081) (lf 10805715081)) (node (lf 7986470969) (lf 123157785346106) (lf 7986470969) (lf 7986470969)) (lf 9224371956932425629850) (lf 1153060609204256988)) (node (node (lf 7969714099905612644488) (lf 9371756720948718764056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1153027620231119008) (lf 1004393987374891044) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16443580645) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3473751) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 1080977167783411740) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 129752305074196) (lf 1695823) (lf 1695823)) (lf 8855504637150434525356)) (node (node (lf 42333143965709) (lf 13087473688) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446929) (lf 1080977171810222158) (lf 62126769446929) (lf 62126769446929)) (node (lf 1540295949653000262) (lf 1062950674377408560) (lf 1540295949653000262) (lf 1540295949653000262)) (lf 1135041812513980628)) (node (node (lf 29139004497941) (lf 1143993478645252112) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703145) (lf 139650862661696) (lf 106115288703145) (lf 106115288703145)) (lf 16980353237) (lf 9445881518900173848766)) (node (node (lf 10478164980977407000588) (lf 8855392002071987912728) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 1152998479547695112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577798375) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 17046683676) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174932169) (lf 129753110380592) (lf 16174932169) (lf 16174932169)) (lf 17114734831)) (node (node (lf 918828891447050372) (lf 12080930868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 8560172056890246201400) (lf 6510288969) (lf 6510288969)) (lf 8389615731)) (node (node (lf 810731505810817156) (lf 8855301925681393827856) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855786745484361882) (lf 139651667968076) (lf 855786745484361882) (lf 855786745484361882)) (lf 17248821409) (lf 3162371)) (node (node (lf 123158188531864) (lf 1134999473395925020) (lf 123158188531864) (lf 123158188531864)) (node (lf 13893181639) (lf 8560036922513145774088) (lf 13893181639) (lf 13893181639)) (lf 13282160193960214593576) (lf 3227955))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 112161729380380) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 140746615554056) (lf 1646665) (lf 1646665)) (lf 1080992019110461608)) (node (node (lf 79791760605869320014209030) (lf 3342697) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044936279962468488) (lf 7379535391378320605224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101173961) (lf 12751994942) (lf 15101173961) (lf 15101173961)) (lf 17114718415)) (node (node (lf 5301739535) (lf 12482797626) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 9298077846437966217268) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368537) (lf 129755123646526) (lf 14564368537) (lf 14564368537)) (lf 8523833403)) (node (node (lf 10268893331) (lf 113259361976336) (lf 10268893331) (lf 10268893331)) (node (lf 4362592315) (lf 9371900865823608832078) (lf 4362592315) (lf 4362592315)) (lf 843843) (lf 3293443))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 12482723868) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262138234951729288) (lf 140746883989516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943819)) (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 8855446054063609479208) (lf 130303739125925) (lf 130303739125925)) (node (lf 696403) (lf 140753864228980) (lf 696403) (lf 696403)) (lf 16175177961)) (node (node (lf 1225005488064806920) (lf 1144030862041055267) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702591025317) (lf 112162668904506) (lf 134702591025317) (lf 134702591025317)) (lf 2056413) (lf 14020088513050675347548)) (node (node (lf 101715094462601) (lf 1143997876691763224) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356228145) (lf 138553498501216) (lf 35738356228145) (lf 35738356228145)) (lf 8929278100447367282850) (lf 3457297))) (node (node (node (lf 11074117765) (lf 3490127) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 1135017065582231580) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153036) (lf 1098966279941685268) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 130307900154029)) (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 16040583335) (lf 954865387127341114) (lf 16040583335) (lf 16040583335)) (node (lf 9003002018649834406084) (lf 1044926379994775590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329300565)) (node (node (lf 10134659219) (lf 756683904920027152) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759832100902) (lf 138550948364346) (lf 1396180759832100902) (lf 1396180759832100902)) (lf 6510321693) (lf 1720444884563640382)) (node (node (lf 1269787) (lf 7822284261949826400280) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 679984) (lf 565315) (lf 565315)) (lf 15906676901) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 1080980466318344220) (lf 57728186064937) (lf 57728186064937)) (node (lf 1504262753983447054) (lf 90170691289124) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 62129856929871)) (node (node (lf 9887797112474035109892) (lf 1335324) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11216124835161333628944) (lf 15033794656) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777815) (lf 140750239547440) (lf 1777815) (lf 1777815)) (lf 2023543)) (node (node (lf 46732801187861) (lf 8264898028930557345808) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 9298113886230101524552) (lf 101716906541208) (lf 101716906541208)) (lf 2089183) (lf 141304358904033)) (node (node (lf 19193348110) (lf 9372026936926361485336) (lf 19193348110) (lf 19193348110)) (node (lf 117111478853765) (lf 10738532360) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 131952938975260) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 129751499767816) (lf 57729259970569) (lf 57729259970569)) (lf 1080992018976014504)) (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342130966965346338) (lf 8855301938875533361192) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15101173905) (lf 15973220462) (lf 15101173905) (lf 15101173905)) (lf 62129856946225)) (node (node (lf 9731956875) (lf 1080971125838446656) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 8855446060660679245876) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 127556503011396) (lf 761931) (lf 761931)) (lf 16980598971)) (node (node (lf 31337759285257) (lf 138548129792016) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 8855446078252865290324) (lf 8523358271) (lf 8523358271)) (lf 1990885) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3375433) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 918839882200645660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7181295691) (lf 87970460073998) (lf 7181295691) (lf 7181295691)) (lf 9224444023324234301610)) (node (node (lf 7379454317793767399558) (lf 3375485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129753983303844) (lf 131952670539816) (lf 129753983303844) (lf 129753983303844)) (node (lf 1745107) (lf 1153012775078117412) (lf 1745107) (lf 1745107)) (lf 1990771)) (node (node (lf 9731956877) (lf 15033172035) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319140) (lf 9298086856935755857978) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1826971) (lf 141304224719085)) (node (node (lf 101715094446217) (lf 837764098891923480) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047669808) (lf 139654083887216) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852630117) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663433) (lf 1008918473160097820) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 1098959680723877908) (lf 13758980237) (lf 13758980237)) (lf 139104396091565)) (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (node (lf 130854635782310) (lf 1080973873275338824) (lf 130854635782310) (lf 130854635782310)) (node (lf 9003002017000365523092) (lf 107763280150566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576213)) (node (node (lf 12013756563) (lf 864770297587531792) (lf 12013756563) (lf 12013756563)) (node (lf 3825639465) (lf 113262583201856) (lf 3825639465) (lf 3825639465)) (lf 8389369933) (lf 141304358953199)) (node (node (lf 221195) (lf 109961363914776) (lf 221195) (lf 221195)) (node (lf 1630403) (lf 13154017348) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 3490079))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 15033171996) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717199) (lf 140748495519780) (lf 131405532717199) (lf 131405532717199)) (lf 13503521126143666995278)) (node (node (lf 95117487743109) (lf 11275624488) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031319405306755432466) (lf 1144046258291196016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1630359) (lf 104465550524466) (lf 1630359) (lf 1630359)) (lf 1040503)) (node (node (lf 99516071190675) (lf 1080958478233501712) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751532957909018) (lf 138551887888456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 193520556802136) (lf 141304224686273)) (node (node (lf 157234323734542) (lf 837761893560287260) (lf 157234323734542) (lf 157234323734542)) (node (lf 7822338331541218279556) (lf 6125057697579801018376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908841) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 10773348927599102173218) (lf 864790088797028380) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12101532535098123534344) (lf 720654015100207116) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 7449960491)) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234443) (lf 109962437656616) (lf 11611234443) (lf 11611234443)) (node (lf 16174882961) (lf 140750240350270) (lf 16174882961) (lf 16174882961)) (lf 1657386792662171696)) (node (node (lf 927820697673220230) (lf 13422362659) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11363716797751741530132) (lf 9298239976024551850036) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 679963) (lf 134155988795496) (lf 679963) (lf 679963)) (lf 16846315707)) (node (node (lf 1261056277933662228) (lf 810731499300290584) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 8523341883) (lf 131955623329876) (lf 8523341883) (lf 8523341883)) (lf 1990887) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1080969471201902620) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 140748226936846) (lf 13893197963) (lf 13893197963)) (lf 68727060930637)) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 129753983254668) (lf 900818893063913524) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 97867541135396) (lf 1744981) (lf 1744981)) (lf 16846332147)) (node (node (lf 88520417976457) (lf 16107724912) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476296204436) (lf 9298113878533520130106) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 2056395) (lf 1153060609606975708)) (node (node (lf 119309428072601) (lf 7527082313574408159256) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197695649) (lf 122604673695752) (lf 141300197695649) (lf 141300197695649)) (lf 7852564517) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 1144026463994478620) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480269) (lf 9002839851673342902292) (lf 15906480269) (lf 15906480269)) (lf 130307497500845)) (node (node (lf 15944059559947) (lf 10200834072) (lf 15944059559947) (lf 15944059559947)) (node (lf 35737416572945) (lf 13691617356) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 17181261866) (lf 680007) (lf 680007)) (lf 139104664461493)) (node (node (lf 29139004465171) (lf 1080943082922541072) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825541145) (lf 131954281152576) (lf 3825541145) (lf 3825541145)) (lf 15101305037) (lf 9445881521099734106334)) (node (node (lf 102264984453258) (lf 8265069170114444247064) (lf 102264984453258) (lf 102264984453258)) (node (lf 55530505183301) (lf 2097363) (lf 55530505183301) (lf 55530505183301)) (lf 7986798631) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 1135039055815114780) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101190349) (lf 1310768) (lf 15101190349) (lf 15101190349)) (lf 16175194347)) (node (node (lf 918813498284261508) (lf 1409187) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089973376486105250) (lf 8264979113515059462196) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 6510288981) (lf 129754720993336) (lf 6510288981) (lf 6510288981)) (lf 139654554599654)) (node (node (lf 117108257235077) (lf 102264245534736) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (lf 141302345474209) (lf 1157564759124213952)) (node (node (lf 123708011454609) (lf 1008898681950502940) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302198343) (lf 1153011673687425032) (lf 5302198343) (lf 5302198343)) (lf 13282160193960349040680) (lf 3244337)))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 864793387331960860) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 1062937482385784844) (lf 128106595131529) (lf 128106595131529)) (lf 16846266603)) (node (node (lf 92919001391241) (lf 3482023) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550758539) (lf 113260972589096) (lf 12550758539) (lf 12550758539)) (node (lf 1080977173958426768) (lf 1071984265401319528) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 16175194349)) (node (node (lf 26939175854089) (lf 13691805772) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 105565599039546) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696388744587329562) (lf 17181818990) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 14020088513050675347548)) (node (node (lf 84122774184073) (lf 1008889885857382424) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 139652204838996) (lf 17114341567) (lf 17114341567)) (lf 1925315) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3359055) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 927851479636181020) (lf 15503515783) (lf 15503515783)) (node (lf 59928551710733) (lf 17181032462) (lf 59928551710733) (lf 59928551710733)) (lf 139104396091627)) (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 12819193999) (lf 1080962878159061044) (lf 12819193999) (lf 12819193999)) (node (lf 102762974726248130400632852) (lf 134151425392676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315699)) (node (node (lf 720655664502898824) (lf 6641512492847125954576) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7986421799) (lf 9298167921729048674362) (lf 7986421799) (lf 7986421799)) (lf 1810525) (lf 2089087)) (node (node (lf 7969822190145161576596) (lf 7822257240352062128152) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140750441922720) (lf 122606552743972) (lf 140750441922720) (lf 140750441922720)) (lf 15638241477) (lf 3440925))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 13825064988) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 130851816718356) (lf 61028197556239) (lf 61028197556239)) (lf 9298240007368015970476)) (node (node (lf 42333143932933) (lf 11544059932) (lf 42333143932933) (lf 42333143932933)) (node (lf 1369129474381381648) (lf 13825835086) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777875) (lf 140749836845104) (lf 1777875) (lf 1777875)) (lf 1135041812513980596)) (node (node (lf 46731190542357) (lf 6862945479326081286160) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703129) (lf 112163608428616) (lf 106115288703129) (lf 106115288703129)) (lf 16980353229) (lf 9408965512754617893054)) (node (node (lf 1279072873654468628) (lf 116558433779736) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 720654014831771656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257863) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 1144052852273938460) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893181585) (lf 130852622024752) (lf 13893181585) (lf 13893181585)) (lf 16175194319)) (node (node (lf 918828891648401540) (lf 12080144436) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288921) (lf 8707908139066776682552) (lf 6510288921) (lf 6510288921)) (lf 8389615723)) (node (node (lf 954846693886673028) (lf 105562780467216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078634) (lf 8265096221399022469198) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9445746397716005191840) (lf 3187075)) (node (node (lf 123158188531856) (lf 1144006672784883740) (lf 123158188531856) (lf 123158188531856)) (node (lf 15503794375) (lf 1153012773199069192) (lf 15503794375) (lf 15503794375)) (lf 132506789404841) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p32013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c047054ec583a23b0e1a1836f100f201c408c8b310213b0625383d50975201645f88049d7f1a0475e4857917e215c26e4ebd8de61bd42d34ebb8e6e1ce430e85c30cb93ae617583429d6f147470f44cb8a0e132a40fc821103d3ad64628845913e2112759c63701ba111a697cd2f0a360782758c7090eb13abe03c819a9d5b1b642ae87369d57057c0cb4ea987323a2a60fc0dd183d3a9e1af83c29d4b0e741df4ea38e8638ae715856e9d430e1c1d54e9f8ee23a6a74ec7631d3715642bf4e9982f2132a74bc4b30a793a562f086089d271c2c39b4e918df6387a747c15d03bd3a3603c81949d171bec73ace7503d13a2627e856c9d0f151c2b54dd1895e3742742ce2f0ad51f4641087d09d0714ec39b4e818732343273fc343101322a44044e7d8a8e13fc73dc56b032e39e64378e7791521eda73ac37f1c3d22c645988b10e4939ce2ac88738e1e1cda40ec819103a22fc43a87c710e607a4289856e9bdb37b40f44e19871e38647104de99bd222f21d4c819075139c61c98e709c6738cc3e34e7189fe0744058c0b103d139be38987110b4d39b6022817d003603f2735c4b30e221b02734c8bf0f8e34fa733c4af0ab6132a732c4af09950f8e1f184c69cc71514730c86b0ae1397e0808e5d83c2396e06a813e9cb312bc2634e5790ea21ca72ac14b05e9394e0e581de9ca3065c727c1df1c9b1ef43da4e4b839239266f181e88163351c0cb40af815e00240584e478ab21cda722c7c7117e390e40c83ac9b7b176c2dd8dbc9c830bb46794e3f8d021a142d34e3d8cfa1d5a6fcc4a71bf138e61c98e388f9f0bb43e781c510ea205271dc7010e4538e617e82f705da33ba33cc6750cf2169a71bce2f1a6538d61a883429c6722fc4354e318ade38be43588bf0f8e07a2700c5531c0138b617681c49c0b13ec2538e04901b20844064e2b90d638a645f88bc9c4f1bec699886b117e22f470f4e2582360772711c55f0c9a1ce2710c6ef071e1d0a70fc6ef07321d0a70ec2a10b4d38061c88e009c371d0c70cc8bd117e20641d54e1783a21c0417683931bff0dbc6ff88109c2b22cc4584e13871238460e881e89c1f22d442784be9c1b21b46994e0b90a621d445c8722909b1064418c84d116620c2427c8a9109d382625384f7097e359c6994e07916222cc4604e05897e065c701c84d11661ed2700cde7116237fe45987c903d137f61d087589bf7213445987c89bf312fc42788a90f7e077a6fbc7230ade35666ac88b09beb041c0934df390ea1f3a6f8cd5b03bd1ef645987bc9bdf0e3469f8ded875637ae3e38de9917e20626f3c6fb0e4537960e48d3f1bc7077c6f0c7c7117e1eea10cc03b04311f7e2ad83e3099117ae04187df11561e322f4c5eb0bd213ca035c20f0bd601aa6efc2990b4d1ee643a87b89bbb17846df4ddb8b7a181a6ecc623018e0aa415147e985be03fe3f487d481f703ec00580fe9baf172436f4dd58c2e374e05d82909ba315542654dcf9b1e1f4a6e6c213063a1ae417c482b90d220aa6e5c401004937263ea87e905c134ae1098d2a9b8f052c0c14dc5816a04740704dc3840a0a326e0c50509e536fe2dd86069b7b1a6c304406b80d60902262c04d098936ee3fb8883914e220a6dcc1d503a600926dbc39b06f91e6645687988efb1df40034db5823a0b7a6d9c1d3070136c63ef88ab1b5f1fcc16f4dad914e22321f9c3cd08b20fca39ec50509951cd639a85270e7936ae03384f29b530f341f94da780d613ca6d2c5db0c11229644b88a48c7318e41708da38fd2222a3bfc61504121dfa448c7990fd322b43fa477f816e110431d88890efe1fa414847898f1222426d0c8ab0fbd367e106804f0b9a08ca6cec5db0c0d1f8e444863a8f071e0c3f14471879e019c23885e50809188630a828e8c3f196c30f86210a79366e1708d998fbe22ac3f94d97816e0a326cac20d0d72172c11a800d05f11fae45687ea9b27363c3cb4d91879a013c2e683f09b1f22ac3f4479d90d21e726c6c79b1b17229c4134d89841a013c2e682308faf223410dc8a70fad00de2d980370435361e31680d3054521ee3c1887b0b11198e3f488ab1111197e32f858d0cc5361610480570471360e3d28d81917e1f1a6bfc5bf0c0935f62e287329af71ae419086e29af325d44dc8079160135de02a85d3047135d654085f315a135ce14382810b8218126b8c0d30a79183e35c85bd0db91836307858b0c1935be2b184af0a0613ca5fac251048a2fd26b6c6250d111c6638c87170b4d13161e684c50b920fca312c6270c4a14f26b5c50d038135a628681c29acf21b42fec8b3109917ee2fe85810bf535962a684bd03ba358e4278d6191521efa6afc54703ba35762b68d5b8f7a3566459886c908f10ac2224437886e11ca3c5c78b108d355e1b081790381355614a82d29aa71c3c6a8c2950705353e38a875a9a9b1c3c39d4d4b97f2300412a8c049a93066c6a3c7c7117e1eca6a2c74306ff1f3c43a88c6838b072c1b741bb838a139c0dd437d86fe14ec1be4d438ba2185c3374d418b7a181269fc1c91a6934f632286550b4d34ee0b081989a730bb418b4d37920223f42d34d35871a07a2699c4f70a8215ba698cd3106aa0d4457f4d3193920d344dc4d2f8a861112696c4ff0ae515ae27f856a81930314064853c9a57052c17c4d29840a0862693c04501ed) (ReplayFast.packedGroup 6 0x3d4e0838f52985b18dc6164f9381523e4600a817c9f1f1c543ac4c2d81ba30b27c6c8450f993be63618ef89f17011407a4e039c06064a7c4c5190e813e1e14f83829f0b36047148eb79d6e3bea7c1c6110b5217e431d886511013e0601f80a89eff006c0be4f7d8b7a3504418c5970db912ee41884ba90871f2c4218f529eeb0e647ba8e1e9e5b1b0c796446f8c4a11bc21c4f7b86a2066a7bcc3f708c53dde02183ee9eeb231c6f981ec9ee707240f34f718a8e15bc0e48f6f90d63db66c081e69bc307746f081e690a30f5425e84431076214279bc54907aa3cdc25e478b88c21a543c588a09cb7118c72d84469ed71bec3a14f699de61c8a64cc3d519313d9e41a88c30e911b9636c84ce8dc317241f842e98dca163c37040ff9a5203fc1744d678ada359c25f4f65899e364419b4d978aa2057c74c83d51b2d217e3c3885e9ec716fc1f84f618d1a11827afc5531c753d7670181949eb71fe416f47af8efa1eba7acc04f0b9a08d27a5c7090eb13b6638487569d1f3d2c3ab4e678856118271cc7bd112538262f782889bf3110c28c87249ba701341f84d659aca038a6cbce03097935de33584609acb1e043cd4d5782a6399a69dc3571ea12fd601f8043099122fe0a984cc9167012c26648ad8dde1d02455c44308c220fc41b48a98a0e3b62453c3691c71227e2a68df89133129c6b248978a823822449c5531d1d222e1a68d38910f13ec69d487d8eca3a9210cc5b9043121e61038dd290eb093c5fa486984ae35da433c2091b2d18861048620806f081401b42ef8a0e355a105c20b05dd08e6103823885230824148428d84120a32147c209051d0a4e104829287bb0f1c1ee43df878e0f7a1f0c3c707c1085e1028216897f129c25f44bb894e12ea10ac2050429217643a885c8f5b21d43d647c390ea1f0a3c0c8a70f011e464538790904b22b441247d5915a1f52432c8ad111520ee44f883a8f4f227c3d34835915220d2400c8a91001216645988588f0b22cc3c24839916620e242dc8bf10b5051645f8144901f22fc4074817902e2262431c817110d20b640b882c886321a421847a390d21e8a3c9c8690f251ec644b87b08b1322ac2c4477d91561df2430c8ab11251e8645587a08b1321e42c4485f90fa162228fc8650a3d2176433851e90b7218428f485990c6147a26ec85d09b920d642d84dc8f5b217c26e47ab90b21372218c835086105163d581448f0b1eb40a240078f0a001a3c0c781000d358638381d11ac10f8e282855b07c5131e2ae84c69d571c247554e558426395274ec5671d393a7e2b18e9e9bab08246ea4d7b8b9635ea6cac3211b29353e2b38d4e886f159421b4235841a08d2119c20d04650fb61e683ec8d8312cc3604151896a0542117c20d045d08c61068230845b08341164241841e09022bfc5630afd133e25784ce899312bc26444cd895e133221cc3d108710fbe1e683ee9eaf031469343f1879a0fc2202c3cf08090a8e10882a288e71594239475f8ace1d7a3abc5670ead1d6e2b3875a85f7084c17d42f984260be217ac21305e90bde10982f68eb3159c3ac475d8ace1d72735c6f31cd537661088dd89b0f08446c34f55830e06f27a9c1e70a36118a7a8c4ff033639e42b54f4f807a029a7a6c13d015d131e25786d5098d3d2e36a86cf0cf13d2631f8ebc9e8f17743054f45861e0c4465c4f4390221f2276cc1bf038605c47654e0f8d96383a3e3c7c7117e3b626d6c3571cf9209e31d8dad104d3d062a98e529e6b1b2c79a4f3f83923aa241ec8751079383e25385531c1d3cf642988b89e7707240ef4f398b821822707c72302ce383a6fec5670e2a37f279bc83108253cd62a98df89e67393c0c94f318a9a057c7294f2f82a6064a796c1531cc93cae386870b0b4d3ca6294853b0e7520ce45488329e4f1924793482190ee394c3e2c8210f893c9e31f85a69e4b072477d4f238ec21c2471e4f218ac615643b6857e9d37158c74d4e3d8ace38f23fec8a70ff922f645f88bd1e331c1c1ca8f189e3f151c3838f1d83960e5c718ce3109aa351278dce8910d622fc45e8f198dde1d0a716c707072a38b26a5c5071a953c5e06a84469e2b20fc41744bd894e12f2789c5630afe3c4624c81f89cd30e3473483a89e1f1ef440d4f0d8c3a3af2785c3f7082d3c261c68f009e0f0d4c16c83ae9e0b059c0ef4df982ce37e23c3c00710d21e1a781c353075d3bf63878efc9e03151c0e48e849a971b646a544cb895e15742654eff9cd221aa77ec3a11d553bee1cc81e89df3129c0a984be9def054c06a81dc9deb13bc0de485390ea214a3d4c8210f5120fe45f883e9d57159c7554ef38a3a14440ef4ef186863bbe18481de87c712bc1f14eed81ba04923efc4af0fbd3aae3b0867d0eb5227644f889c898f0f94263473d895e157436c873c9d3313ec7554d4b895e157474c426b998e09ac6a54eeb82be077a774c4af1d3137ae1c483ab1bd6384a773c55302ba3a3c772ce4d032d35861cb8d448f6f154406e87b71ac20772771c6d30db6169a770c17b02e6009276fc1cb1d1d3b7633e877a9db71b5436785a69db31eec0f04ed78f8621d445c4ed58a9a057c7024d459a8a07a2769c60d19153ac62b387651d613b462938529070137a66f483ac9d9f03740f04e5b8202396a766c0a11ad13b2e04a808b00493b263b783c29d8f)) (q (ReplayFast.packedGroup 6 0x1ecc3da883f0bfa12fc847850f14a611dc8018a5e9ec3041c2314d7794d228640b08fa0989310ac1fb8d7690a310ac7b0885091af0d741b190a9017a235c6248b0c9d7707240ee87bb0f7e360473b81e7023e064a46bc35d06c642a446b80bc9ce712642418c47962a19ac58448538732201e0af84fb1007072405840bd93be26e44d180bd1006201c36186cb1ce627a2403c9a3100626e44ef81670a9a236446e88070ab23a7c75d84f513d6418425f4807934626e44ef8167188d200e4dc89df02ce1dc43ffc2e9062f27a43658c60817b26e40b3834b138602f43b5877120e627ac36587fe817b270c176834b017a1b0c36589e90ab242ac40389ea817b270c17681670a9a0c5c4018853097e13d474f80bca15f38b440888c11e3142b61cd83bea1571c2439b4fa1a0ea14fc7024c4982ba3122623c2e9188d33be33e86ac91b710ac42c48d782be312242ec7c703cd1c9e31b8726902703742a881e08e4f1c04392434182c2411218ac4390a7905a6176839319dd056e4dc8d791a923f1205ec4a711b6235c4e189e905da07441c9854b0d961c041b78813102a203c40088091be621744578d39062a0d041a181ef0e4e05a40ad86eb0de202f402b85b31f4142a61b1835d0301429e42e88b8a14b0e7c1df4e0b9c1612fa851c7130ebd428610d879a9d8f13ec2a586cb1d8e3e7a84fc64f056d42760a3818aa137165c37150998096425e2e58234a12b193c1575093809a36a2848c0791ea13d9e1fb8f669cff1c1c73f508f8a9212fa846c5df0bba13ca845c9df09fe2e42844c839088d415e2de9056a10f082410c50859a4233cc1838cc0a107171c1558234a0fb420c1cc907ca1070e645d850818766324a83fc3d5097941f658d8b9f13d641162a59044a0f702ec14650798736354283bc295055939fe73f8742901b20344645073a0e62c623ffcd391e3238a43ff50758a1215fa839cbb1168e41c678c839505da41be3778e7f9cfe230a836c2ed100f0e543778e2d100e0d0a835c7eb0fe941a674c89b8a0cf072c2a981e0985f305c5ef8121185d3cee2a38f3a903b0e3440e83aa985b30b4572506586a23b9a827c15d1cf9412e36b8734a0831e2431d46638c2a16bc31d8663052140c60e581e09f4b05748204c2d93622b2c8258a11185a2bac81885590ee607dc0af854d12e2215436188731f4940c6565904f20614186830884aa0631dcc0af854d15e640c47d24e0d8f8620520c2c7bd1c1906060c2800d0301357e06e8d5ea0c7057c73e50619b023c9282fc0771e65414e7e384668f0f1e1c3ed8d28a08b1b2c822504d869639f2825c9b1209a284280dc54d209634ca616cc2d15c93aee384839d203621ca321c70907623aec75887370e72190c2e18ebc9c4b3d7c6f0ce150f9130b65659053185a284242ac1c909f6057c2a68f5d097e212c42a8d810f8a38940f34c2d985a26c427d815f0ee215642a6905f1bc22b4403c8f5d032a1b0c3d988731b023f145644de18392121c56b847b01ba378456f505f83ee25c2616c9b1185a413e79f8af0985b13ec0af81f718593e968278ac8985b1a2c578897115e61dac7d2865f01f630b456b4fa5890e2b4423b807915be0fdc7d2505da04e1eea82dc04701e941661ce83baa0af16ec39a5055870a38ba829ca1115ca26c4826d04d15cd37c60af854d1be141466ad8e86a09f0e4c725504d82be1534743904b90da1ef479d4df19be23a1a824cf8d08cd411e33e875aa08b0d44702504385e6169a820c351032d40fe7c2886a9e9f017c7a7503d87a214f281dc5cb0db940e61ae8286a06f19f43ae5035870a0eea819c76920630e74817c67d1a9d049e03d8126a05b0e6c1dd502b86fe1d1a75dc70907623aec3ad50298d9638ea813cd811f8940966999023872607447175021901620246f9901f91863ada718c1d1072e1c1c7184603808e08d2300c6010c06169a80ec23b0501406e39c85c31d623c343ad50198b861b8a80bc6290b4d3f0e0838fc308c9048e0838122a02b041c0f34fb183a23ec2809c637140d404612d8cdea01f01dc69d500d905a1f72805c5c507e13ff67fe8466a01307240f45007880a13ca802c16718c537860838de0a007041c7bc5001907a231a7ffc70110b53ff642487d103d53fee1748ff98d96059c6304ff79dda1a3c2234ff58b7a35047f9c5970dbd3fc635b86de9fdf030c07a4fed8e2a1d7a7f5c08f031206f27b4c7bd1c2a3da27f4c519088d3f9e45c8e570ae13d263248f489fcb10ac42d4fe389ca13c40de4fe18efa22227efc4f1037d3f7608381ea9fb70fdc7334fd987ee3d4a3f1c5890fc53f5e309885a9fab08ec0364fd39c6615b27e8c09f03753f3e04f81c29f9b138c27781c09f971bbc7b548ad8cd622b27e4c5cd1b51183e196860f066d3f1e42288709f8b0e4c7084fc38a36079a7e0c3fd09413efe30e865c9f7b017c1414fbb87a61b0c72c4fb98f7a07727dbc4ed08e53ed6743886b1b0213fc0e481e70236357a7d9c845118a1d1a426c3d50a92213425e4fb1872e07a27d7c04907e13eb635f8d2a9e7b3cf438f4fab8dde1eb446387409f53118475a87409f4f2fd41444fa5820e0654421ce7710853d767ae84be9f4720cc20a4fa18c26217a7cfc54b02c21b2c25f4f9d808602a27cdc0d508b53e662238f9790761f027cac05b0151) (ReplayFast.packedGroup 6 0x3ade24e8e8f88da1ab272fc04b099d35e6025804f099123f62c9800f0b4605f436f8e648fbf40fc2b747b58e723a3c39b415ba11221b2003c0070f6a431c1ae8363137213fc05e834b02b625d4696886b10da21bc6c08e290f7a39dc75b819703362c6c0a98d790eca14143ef8b1914322c142a281c91d9d056e00383b70f6a431c1ae8363137213fc1a5857310d621b44378d811c521ef473b8eb703362c6c03787651632151450c81c91cbe079a003c0070f6a431c1ae83631372056c1c281e91b0221ac7438a18800f0d740ad800703d236044358a1906ba0d8c4dc87b51d0e431a003c34b06ba02f43da90c706c626e40ad8edb02a6001c08c84ff11fa240447d88ff04860e641c98b1b15f21c546a790b50eb219943438b190dce2c242a2856f1ea221ac437802b1b0220fc0f38109021628640aa877d0f1a020c1fb88350a2a118276dc4ff11fa2404738819701622be473b8385073221bc58d8d4f0d021a1476d8b191edb15142b6415b86ba072450c40078f6a431c1ae8363137213fc47d88ff017a12dc1a589751eda056c8658fb50a26073c0e6856d1ea221bc03a80711cee001c0cb87b102d5432e28284ff0f96360473b886b032e15ac0a985430fbe2c127dacfc51df607a40f38af916360e1408390ca82b726e427f8d791ea2066c28987b302b636041c281e89edb1ed41b181c9218e151c1ae8975137213fc05e834b0ada3d444368fb51af21ef40a985050fbe3b3c58247b5817a0d8c1ae834b0aaa140c3da83b1076e07dc50c89750392056c243847b1eda2c1458483d3020e13240f381531ce5056e4ba89b9160235e4280819b02b61ecc57c8d81107e3bec7ec8b1b21973ee45844f6d8392121c23d8b05161203742a8842b088a041c7b688369f771f3442287cb020e0fdc41a851508c53ee63438d4e9ce71f2406e85511f711ed61ae8a19017a140c74f835d16321ed41ae80bd0a0615542bf87730ed62c6c58a89750dde1bec7398495091e120c3a08b01160a2c24462884518911ed605e85030aaa15fc3b9876b1d3e0d8c1ae834b13722c6458d8b150aa61bbc37d87b50a022c04243847b160a2c2406e863720011ed637d855302323eec58280dd0f693eee4dc848708ee35e4584819b0cd61ecc71487408f6b1bec4dc85030aaa18dc8008b0908f635e40cd87b5107238542248fbb0e3d4006215866b088e40043a050c18a06155485f86b91a564302864c5c30dbd42f672c90bd1cc9431e1ae8b108c870edc7558eb10e12190c37986f5218b34f439c50c39c9a3d02860c6df0b92132285fce651cb2052c85ec04d02f942ee2938529070542e61c98c86a16f0a5415750b58aba3ac438484e50eb6399434086d51d7940ae1cc902b1e493b6e2ae8edb10e542ce7958ff0a163002407b50a989461284847c5050fbd420e022804909913a3e3848f491d1d3eb61c18fad06f942062dd8284a0fb08ec16650759d7a1d72839c10f02220092834c097011a0092830c047210541367378ebf8eb21ee675f875a817b1ee41b1835d017a26e2822c1c9073238da728c7071d4502f605e87b906ba39445884ef189ce13bc2134e518f720d74586834b20c62862711c00d05f1378e1d890808fff1dbc71147b98ffe29a46f187ff06c61ee41b189a30a8213dc1a58e7a9c9f1b2c44b4d678a82359a6f1c7ff017a29ba43ed00d07b9202614a82b28fff393c1b187b921520d741a588091cfa1ffa404c3631c9e1ee48268e5106c6393c2a387b903920d2c4ef84f7101227ac6f183631f8a21f44e14e5186c6393c2a387b906ba0d2c1d883b71ca2277c27b880913d61eb42948ef11f8a270c6a989b09de313dc2a38fd29013072437783991e4a1f243e587bd0bfa202477884be9ca30d8c72785470f7207241a584ff1ca1393e1b187b9039202f44f18b910a9a13ec7278fa4a033157c32c87389d770e544f547ff93be1ee43ff4e058bf2020c6bbc793110931960ae85471dca3b7a627c46d0941313601e80f6862f10ac23240bda1520d8c1ae834b017a0ec41db831691af193c39c48b5852a0df2443c66b0e8d214e0e982f8862f07dc18b89b9161a286483489750a9a057c3d987b5039236043de81e703ba041c06e8b0908ee2c1218bc1f70f720c5c2ac87ad10a6221c53e4853916a235c3878c4d0a9a3a643da87bd1dbe214c5a44c4d973e41b459a48d78e6e1b0c46b8887173d235e2a68e04916b27ac443c39918b51eb675887090de61cdc80c8738862f1ee417487ad110e22d418b89de916b22d45ce89890aa607246268f3302423aea45ace99208a1ecc4c78d8103923f140f38b47020e353c3438b8a910f1ee453489a3208a29ea3dcc7b914d205844d147b982ba059c4ef47ada0fa319205ed0a906c60d7405e87ad0ed61dc43b987b9110e2c340ae8c42910f057c621480b8d7e0be23dcc2e914d2286453e8a7b14ea13ec0b086ef0d963e7c37d854b189e212c4278e29116a1d04347871e8f5b0d741b190a9017a0d2c46b8a691432129c27d8d770d861b2c53d855910e641d45138a4521560bb453e86ef072a0d0c40587b90f5a221c1fb807914be120c4ac4d7794d228640b084fb1aee2564247849514a629142a4908f109620fc830849909063cdc53a885114bd418624a8a4507ee3e862418a5e9aef29a450c816109f635dc52280790332))) (q (q (ReplayFast.packedGroup 6 0x46260fa81e49b8312bc6e0446f9b02384a067c53d019e11ba455c42b115545d68ba8336889311248c48d32a3431dc40f2519f873e190a8cec39b0771466e2cc85910c16466624b86069c171b2c705519786be0ee28cac5030aaa39628c9c39f078146461e685a10b22141c2648e5902f21b7a0cfc19f09e514ee29d8738a3071cbc157472b879a0f44258855d0e5639625f7c39b03ad21d65f7918310ea32b412d8bfca31f0f341e7850d084d46367788d6886ef0ddc29e518b8e1e1ce27eec3971fb9462641d8870a30f0f341e8855f0c9a116a8c2c64f0e69460e5f78c05196609246634edf9d0e356c76f5181843a0a2279bc1670a9a3792428c3f70aa214041ea815f097a3cdc425883f10a145fe14a82af06420df28bec55509911ca614a822905591c8639085110e5113ae2858e9c814713ac27080a303e2070a8bdc3931e0140fe81f8570a2f3144428e8e84a2ef0cdc2e19175865a1ae436e5173873637628b8c2f107010fce02485c507e545be046901c8cef19ec33b85a692f70e4c4bd516d858e0a1a88ec6ef2239366602b8d9890d3081c4344bb780be029a5d9cbb3176d43ce02390f2a2d717048b4c04704611ace30b828e84171acc1054bc5978a2a028b3c25d150145963c887eca2c7170413e9155808208c26a8c27722a92f063c987da97731e84086452f8a5e14b46a84bb397662ee412d8bc0976709745d951618bc245728afc5e7048145763528dbea2b7108c0554bcb86ae201a5dfc599047e00925dbcbbf176e098c5e551598bc209028abc05f00b60b42590c399164137563e98d8f1ba91dfe2d8877ea2ab17845e1c05f04812ef630a8290976709a45d94bb5976a2f0c5db8249177d2ed65da8245049e2eca5dacbb504b62ef28a9c6110c752f168a99155177a09745e2515584a209145e05153977e2f2c1258bc2a2a314b429088d6a29f046c029807ea29b0dfc3a44d618dde35828a5c43b0935452609082dea1f3084c11d90f90b4200928a3c5451c6145162a384fd0fbd450e3ce80e09e3b154c3808f1ca28301548994b2187262c8289fc0bb052144f622b8c4e840306cc100513b8c2e0a4289cc6910ba217e289bc057226544d602b8238a267175411c510d81764432898c617221544be30b9122a25b191c2d3512b80ae174c11c51298392151c0ee512790c61f9a892c05b022d448e05d910ba2160b7a890cdcf0521447e285857ea23b0e64810834886170c2c65f511b833e427288cc02d1a51445e2e382a70f721dbc33047d78b66444c3eb863aa22b02dc8865113806634a2888cd9107e2010c144510f883a3642886c61705c6442e8358290a213015c884489185c6224407151098ba636661718d99047116062c085850c75441e05b8290a20b0d44836510382ba0d6c73e51018a1607d40df50ff83e20ee2875c6b905f143962cb8d40a1b700f40958edaa1af187432d50cb88e6431e09984a49f6701740cf90fc9e1b052406580249d6313f47b64ea389fa15ca462c8c5118e211472b846109a615b2651c66b18921bbc7d94c7f8a0e02540bb81bc97e313f475148f7808616fc20f83f08f73188c2e382a70cb91eb66518c7f0d26327a33cc2a5008e03f2329c653069e0d444d6465393720d5c54246439d621bcc3b286790e6a194c32185910e121ce42ae86e30ab20eec1a5835f0f5919e63b286790aba43b433c855f0ca6190c86d8eb10f7215641e686f50eca1c243ad8ac50d0e0efc0f88bf109451ee633c855d0ca6190c2ac876507760d2c3d6c8dd124a23a483189308cf3194c3218eb1079a167c27287650cf2432c3d646798cf21d941af83ba8cf3194c32180110046007c00c8eb109ca1c243b286791d5a431a33cc7650f5a194c32187090e6e1b0c87788dd124a23a447883571da9194e47b8211041a003c00e8653042208341078765077e0ab409682cc8ca743ac15746439d621bd437987650e121d6c1df83bb1e1a02f433c87b90ca619f434386430ab22fe424d8bf189da13945f84bf98b8a172439a4bf1884e04f42504bef97e20974128826917dd2fc65f8826304962fe25f8d0d717e119e682b867921c93c3638487650aba3ab478646538abe194c39c4d759aea2baa87ec03f015943ee19b90f982960bea3dcceb10eca1c243dc50f78016006c0bf50f5801200540bf4ac58d3636fa4b5c96b1406037456250f38b8e08c2878c20f0482006469e50ef86ba0eea876c0bd07750dae1b58cd68f531ea443b50cb89923ac43b283bf077606ac86550eb8cb203dc15650e983ea3a7a873c5cb045d439682b8606a1c702f41b34f0d9d6213943b287090eb61eb439c8d7d1e1943860038366a1bf0e4c57c50dd85da0d444e150d38726339a865c4e50e1215748658d7d8aba1b546be8e58a197434c00f90ca913f072c44f50db8eca1c2482350d9811e0092869c55d0e123af436a90d30e65435e12b8ca8a1ab28641768a26a1a32c441768b3c98cb13fc63250cb89ca432c8688ebd0032431a07ac0c9210603d2869c4e5217a39642e290d18042008c75e50cf8b8e08ba866c0450305432e00780111d7942868508d2883cb1554281857e83b7076c28981e4a18f05f401283cd09911d763ad875d0dea39ba395c72b0a7942d62a1856ca11303ec6104fb580923b6e06180f69a5f21b441c87bd0a8e34ba767c0c701ed) (ReplayFast.packedGroup 6 0x32261ea8c88a5c713243708e64a5c30e241c88a2a821f043c064813e82a305bc0a852df852a0b3296ec38d03d94b6e28681771c894b660e481e0a5af04fc0808462a5ab206c3de8ef2a5a71b646e84f4b9d3a13947a552d18d863742058c1c902ba02c2967c16510bd4b3611382aca283093c8a047798ef2324a965c3a718ed4b26109821106f9488e2ae9222a58f194415b52c59eda21b43de8f3aa5870fdc20a52c185a601960328240a57f17142e18e58a57b01140bf484990921f440f34ee59dca3d0295dc21d216d4ae6847832907c53b5e76b8724a56f337c15652b58d861332959c3931d094ac68289066a55f41cc09f52ad9a92079a933c54b24cd4aae45c92a99cae3a22742c5451d0939ee2a28e7a9e873d0c1b84f0f875a3c3c0f0415183a60542953c09902ea06ea952d08d1a81228e2c488a287b70f6c25e52a387424a3a1f4c6db07d2133a950c6d30d814a7e31b8aeea53b0e8445a4fdd83a23f7228bc5171a69459e16e810722cd49a684180f68887110c934871e9c8b0f9c5fa90831af20142682ce4503d11f0631b855301ba07843e087c5107622ec682529b85ba041c8d148fd804223f294cc3e923293e8e7d1886ea52f205c3ee4dd78992375c7324df98a9e37e294aced703c14a4e33f86aca52332045f6825b18dd2176083885c9f3303747cc8812a51f0a5485d528d86c248ea200c189080130e66138c07023630e28e9c1070856474a945c2a524090fb62e283eca5131b5c36885a6a50f1e0c3cd528590ea2a0278bc2af055a18c478b52779b2249dc1f851d3a3a607b2316c62d08714a0e2a781d10e0249ba940cde11f89400e215900292e718dc4b9527f8ece40be1d0902e9ba3140c6e8527d84520aba93dc1170599372e1e78dcaa4f31db446b52778b8a0aba93ac503210648ba939c7990f1d49c63b39036a4df10ac08391d503ce135c936c8590f9149ae5ee857d17b549a61e986c32329499e0b08e0aa4cb1b0c1a58330a4c716ec3024f49885618d22f5c86900aa17aa3b0c7090ec23d2479152618dae1b4471f525f8e121d8446b525d85160ab292dc42b107e216c26b8e66a4b3164c2d186dea4af11b409f5255808e48027f9c58b1fe5494e2c885a10dbd49462f482408b2b162c2ca524f8b221664302524da11a1812925c5930b36083c10686050505492615c8282928326a403d89409f93013c7e4451f906a147a923cbf907d949161929243809608ca920d02107320d0a91fc4230c1948f60259206a477087419b50fba1f60cba91cc58d0b1e1c6a91bcfbd01260a2291ad08d1b7d48ce6c89194a4631ad436f858b0ded48be2818dd10dc245f2916c41d17ea0fc2200c4011b8148ae31182a2a453083410882ac8c030a24300922096830e4c1cc8b40a44f087415652258eca1592911c6d91ec9488614482810bc235028f1c76b073a478c2bf521f85d60dca90ec3c307720e743ba521b843a0ada7b1c41b1ec548660a5831b05f1485e0a58380a42b171c11952138c46196a908c5bd1fe6181a2cac5950cb5483e3b983c2a1932314864520d8d6e1c6c2c68ff092f70e644bd4d0380b6029a67fc58d0b3a1b7266eccdd19fe1a4468151ff918a47fa270c4e10a79482e35c91dea413170c2e284ce918b163c2ce865a8e8f23143a351938ed2464a903c5c70469481606380f8a4070a6c1c152018b9608ca8ffc5c30db9407e3e5901ea3fb0e7c6864403880611ca2b2c7090e710ff62b283fd1b8147ee1fb91d4a3f30a5416751f7819a0b528fac39d1a9d3ef67de8288a3e7356471d4c5785d2315a320c6410b4d47c68c0821d1f7b3ef405443bd8ed20e741de51ef86ba0ee28f6c39d1f1d3d267a48738a3d71da48f4c39f0775479e3b490589f833f0421351e583ce040423951e389ca3e3a8f0cac510e9477e2e586dea1af11cc1fe84a4a147435c851865a9ae3159c38a8d7107053d9673285051ec94776106832ca3b702741118280a3b3089419b4e51872e39428ebc57d190d4756215810703ce474e7c68462a3a30b6454051cf872237b428e8e1a9a0b3fa43924c859a0a32128e6d1c519193fa62888fe8a39718dc39051c998ee471e2be8ce4a38b15f468e4d058afa34128b3c38923453d2e3b18f4a9eab0f3c25884f299bf03ac0778024997b141c0b88f54984b32f466f91671a01054617881509837309425c8c1aa38716342ca860a82a3061c0a84fdf89ca3f7a8e0cbbf0481466e0c4806c9fab10047ea46a58d4a41841444ef589c63bd28c7c0a12336463a8dfc05b007a02aa76ec3a11bfa3b747f651bd918220441b74635894e152442c44bb8976104a044c1792371021e043800101110f5e31a83d7088546ee33587471d6a0c5a7ffc1d11ffd46e61b08fd0a36f0cdc19686b905f546d60c48091037946ce38487591d7e13946be51b18de60be28d7c66b0d2d41fe2a4907ea213094488451ad8a8e1f7a393c54f0e4d42ae3b290aa909b13e4426518186ba4602051c36301452efe1078bbea22f188c88b511b84b64462185c30f06151e162568784828b12b40a24431879610c2700c1c91c012b162ed8ac49f3f017488d4679818e19e210cc4fb1f3d08161028218a2fb140c8be50e98a1643a284cc32b2131131e28284c6a3571c3c75651a985e639aa8d3c2eb06e60a2c15951a582ce406a8d1ce4503d5)) (q (ReplayFast.packedGroup 6 0x3b341af8183003612d40a48439092e122c53a85610e8f294c52f83990dde150c215866b0e8d15862b48c7f0e3a158453e85670a7a1be450c8a9314d131fe53e919f14f52fbe0f880a10a1a06f40a98bc102024dd409f4bc18a8e2ed60e48f6f0ae113a653a8a7d098f294c52f83990dde46ea1ffc1f11d9a0d7c050850d037a028c24590930466131c1ff84270bc213a45e0908d176a27ea5e0c4b5030513a62f0835f030612d48468bb5150a469455244c783e23b341af80a10a1a06f40518183002a09040a584b50466122c8498153231e13145e082af098e3cac69e864f0c0e48d421384ed09d1131e0f88ecd06be08cc5e082af014214340de80a3030605240a5848b2126006c25a84c701aa054c2b482e918fe2fbc8428a1897df0ba48428bef161931fe050850d07664574213849709da428c3ba4bc183e23b341af80a1091614340de80a32126060c00d84b50292052c2638015048208cc23f849717812fbe27b9302978303540f880a1091614340de80a32126054c8c78569098a181c43a842709da4b6c79584e91bbd1ea60e48e3689d31b0436188971549131e11980a10916143423f918f098a125c15b8e0b0c0e188c21384390b4e196c27684e90e161b04398853c898b028c0f880a1091614342c9859b001e00842628da9098e0d7c39d818303791cee05091991de1131e05091992319028e24b80a2898b083410783630501028e051820d041e166c2c980a1098e0d8c26244c7841a083c2cd859305021316303887511dd028e0f88495014232f428684c5092e463c051808906c6131c0f8921d1202242470b89388e572f0410244c7803e0ee41e18bef0e5513160f880a1197a122c63f80ef01d6337c6e591b503123b341b18f97098e15743d484c5014207c466f847f03123b3407780eb1b9641cc24b919b177e3cac39d87370c8a0aa43b283b30d120b4a7cbc0a103e232f463f8cdf236a054c245847f092e125406a9377174e2e245378b77174607242a9842b0c6e111c7cb81e2a6ef03549ba8a5f14ea294c9088a7aa6eb0354894c54722521ef44368570a6e72cb45848e1717154b6e5588a9b153e2abc55492118a9e056a63fc1f1014232f424b813f25b64dcc1af836320e6028428683e718fe05dc26692111de14dce05081f1027e32f40dd937182ee41ca96dc0a103e204fc65e855d25b641ca91acbb5246a21d23d4c0a10a1a109c24b812f0c0e17848cd415b885618dc0ad8570824b134c3d48124a42b4854159822ca6df356c7a0536d9172395c699536b8b8208ca9b4c4b5095e060a9b3c6b905ed07be0e8839303dd35762a780dd1aba419a921c32b24854d9602980290236020a3f0c5ab10d20f7441287e0a6c706cc0535361a6c20afc15653618096485415f82b2a3ef47dc1514ee98a0e3ba2722c5051c894d7e0fa8c2ca6bb18ac15142ff99e232fc17f8cf8a6b70e449a253598a964792968c5530f7a38547a092d11c754d5e3dd88af1e823d7c968c15325a14d566998d591ebd4d4e3b581e499770c9c9004cb184ba444a636ccb1197609446554c6b86b626c2620cc6d188212e463553518bd2401a9a7c7090ab21d8c39b533b874a34c21a3c6ef068d4cce33b86ac9143057472544d38a8615c2230c89b114220fc72b85710ae6143c2698460a1c3150c7f247338aba1c243994ff7829205f27c4d0e106c91196233846509b63e22424d33d10d64ccc99d47a78856041c2a880dd0392079c42487c90f9a20e43d38ff6a69b003400482f90b2e09029a5c40f07b94d261539206a68f0e349a2c1c91a094d0e27c8e0ea07740ec1985341870a38da99fc5470add307e07d8c1ea3cb057c725440389de479208ac11508054cf641f8d811f854cee2b8850f1091438e2a285709ec34c444358f609fab438c1b2409381263f5299cc3591bd5411e1cf9046a0ff13e483f51bf825646fa8dac50d236903d625780f4a1f3052c87c4d9789f6365a7aec4fb1eb91d2626d8748a66f15148f98f6ca66b1b2c59a532d872219ac9944f61820e4cb42b985130a1e134c0f58f8d1ec14cce28985709093041c4248464a6631a1c995532fa65a15c41c2886b0ebe360441f86651f854cb62b8931110d520761a6881ca6570e847f653299b0238a43a2851d03d1386637d834d1c31382e159921505592a4e2a284f71c1525964b2807915254c9e3878382a64b0f441e6845aa6471bec39247ff8e1e1ffa990d17917614c7e25a84b305f1228e45186cca63b1bec3a253198f6639dc6c0886f2631100e2198402a63715142a08b9ca3b30d748ec531580ee4c52823c769208d4c662b5851303d145e627f83990dde1f7c8bc85131a8939ee27f8e7aa62f01f469d531586ae066a989c295244d4c466c081ed820e07b2987c5e30ded4c363078288a07b12c481e503ba0760cb28eec21323b94c2e32c873aa61312d425982faa60f0fac264530587423afa74bc5a70e323a5a7d1cfa31d114c0e2a38d5d22514a9e1b092a6a6030a5c159434985d60d227c3cdb91f0e009297fc15f097d4bf60af8f3aa5af035496b52fb801e00840be52f9819203f297bc1530e794bd641a886ea5e7399426785051b214bc62e28da8a5df31bc1228c729fd7141c7f584c907d6009296ace1b25aa0eaa976c2c5027d4bae0788faea5d3337c09f52e790d63a8a972c8170fcd) (ReplayFast.packedGroup 6 0x3d5600c802303163d529e9cccb04ba33129e8c4f9097d4f3e70b8ac8a79b1ef440943ef809a0fba9e5c4ff26294f261938366a07b007c01181d7207932de36c855d0e7a133c979900b196e0cd29e3c3b10c854f1686790e70e6947962a691e4a78728444b88ad115be07247fe4ad5941e25bc56a8add10bb154442e4ec585da3b12773c1c91dcd3c4678881e48f6b157438487b49d8713547614ad395aa120456953c18aa222829dfc0bd076207929dec4531ec535b629e87091ad94eee3c6807ea773063c0158084a24f06e49284d858ba617e48938d84a76f218433753b58a0e3962105c05d034e029a0a1c14304154e062e993808087010c8054f0385ae3c0a8ebd1d71a194ece6c484cc88cb1f4446487cd108a041c3358464a76316e41ef900da01a08129d1d3a320fd397e0278e5e91af1dbc46b53af871a4b5e1aa88069c870e4445e8e42908f0fdc21592d7108d4eb604f813ea7570fdc23353a9871a0e4c58e53a78abe19648c544bd82be12f29d2c05303294e8e42593a1907e3f6a9cfc1c90722351297fc54d25fd048e06e8a4d0f4a048a9cec1c910254e6e01e80a92733004c07b53978a9a057c0ee53958aba14f29c9c1c9072207843dd8d8120114e460fa850b06be05e484981baa71f02640e0538d86fa0e0c0e990eaa71718c476b485d8392037442e53898d0e1d6a9c3c62f2511189e3138438a70b0744742538388a63ed2921c5cb24854d2e2d5934a9bbf175430b8dde90f336846c78d850b0a21e29c0c239224e17da956c1c9020e4ab28d9c76323654dfe98f8d2b0d7e14f26b4c0a51ad14df61568acaa6f7362472c53798db215743b892d3232a1cd439b817b0b8a114438683f1092619729bbc289050e088c11d8f86a6eb13fc743886f26c339dc7d2533582360652994c4a107c6128a986c0c501ed448630a9241016e4482978d335168d3d1660e811b17c935266c680e699f32d6c5a886cb15fd11a63128469087132e603b84fb1a92384265bc00d05f5315667c8c54860f0c1c181830d196d0c1e65c830719d933e67a28cf881370e7432140918122026c96dc0251b72480a825c64920953ff61fb81071ff94b561a68deea00f022c05081a7200d3c162a68f04a597157c32c8d4ca4bb09d48ac52418b66444a91ac83f1c52399c26d8740a41318dc57151bd873643ba8ddc0992375466e047823b23360b542f28d72a37705d4111930ca36b0edc63b51999c0e1c9a8c7c1cb20ce0dc406a925c9ab3356485a518d85da46f478c51838e020712199cf5f02a60bac3618332a2bb1bbc1c792d4a27f0a2c15850ab87224ca47214fa389fa0fdc7d150a397ea4b8a849c55517ea48ba076c0ed01e600927cbd0b521c221aa621cc872596320a4e5c2e10fee1e0c89b498187360a8a4b2d209099e399422c85051f5d0c3e6218c91061e320a4a0c94112ca01f403b8980928325044e54ef18c2a44fa678c4e7197f01ac120806909e50c461cd88b4806f0c4401b4c718026002c0554c69854e458a629cc6918ee09146384305860a312c65f8309196d0c161828c53060e3182182c311060a33c2766c68f22a53abe35a86bd066939ae0dc8425015d1cae017872b0105380e08687a30fdd1f9e3f387f11bbf08e400282909b9716fc3054dc783e6447a664c5011d5d31fe1cc8ca298931bbc0e8870705da3b0a458c6370aa61bec62488b110812fbe0fa911e9527380c83f4a4d9b02236e0e490148e7748b40dd44c58dde4902124c24904b633221ffccc118c60c1467943239822103c689414d864634aa051c1f1029a028c8564317a5e2109a051c0a3029a0ffc1d988b4814705341ff8363231e0d7c26280a303e20284286831711b606f40c382f90b1e165c39d8d9f20ed236e0f880a3098a0ffc1af8363231e0c5c0a6814b03061d1e0259076862f03bc6e38a4c829b0ffc1af8317029a1254588414d898a0ffc05183170e8e07c41ff835f01420c5c286814d11b52936050850d236a06f40c38cde91b712548688cf28e8f143405081f106be05341a583b3092a229c32182e91cd61d1a453cb3d114e2ea20a6c2f51caa05340de48a7a0da29ba3a3c8a7167905260a481d687ff13140f880a11ad206ec0c3818907fe463c66f813f20e605d49b090fe87ff028c1ff81f1014235a40c48187062e131466f849512610c5e05181f1014215a418b80bd1ad206ec0c384970e8e03bc0758183078608741dc828107360e7c87c82b90eea460c1974747862e028c1ffc1f1014204fc05e8d69030e06ec1dc80bd058a0a0410e821f03050c5e26280a303e20284245918f07fe061c0c48cdf092e04fc23f84c7062e1d1c09f810117691d1e53a87470ac3467c53e44c78a82150c2a38a4c862f13c4080931b098e2eb418b8560898f4c6c08084f111b62ed453a8317976a294c52f8a69098e34cc53e886b073a20fc7f68665062d236e08088db166a289c27b8f7091b71c040e881ef0f923604435856d1a6613445ba88db170515865a384b5a04a2e721ffc1f1014214340de83ff01de012c25a82b689d33c7c55944b5814214340f881bd07fe0134766800909d2012c24580a301de125c09f810108fe2f0425a44e980d609042f08426896b0d7c4fd8875246a16ec6df85230966165437190ab09d10ffe5f783ff0b1a07c4050848b0a1a028c23f81bd02a6)))) (q (q (q (ReplayFast.packedGroup 6 0x24e44928eb10e0226bc43689010f7a385471d87250d8e1b1431988f91a4a17cc2f8869311e2162410e87d3042e32d2692c3cd1a4a12e47a088e89f4724dc498891b12723ac4380854510da38543938725123e18c447c855b264a03c42514ea180e6244c4908fa3126e3f4c7504f31879a00440118ffc9d430f34008802311d2237475083551e6224947fed17d232a3f8636c817c9d4323a446e893906aa3a84798881b25a224927e9c3691dda31cc4748939124a072c2a68387094e25cc48f848f253623424b9c701085625ca7d1c073126e244c490893b1c6a231c6f98fb080e7248403988e90932123448f885d11a110be38e83c880e7246c49884fd182e247c49089311fa613f434583c511d2072c2a3857310da1ef470a8e5303c200c406a918711a2035c465893911f21c0439187250ca216bc992855b124a129c25c815910b23e8c21780731fc218ea7e9c491123d3e6e2ad91909e9703548334f15a2fa42648ca4eed8ace3bb2789c70920793c2e0e891d49ddb1c242ac903c9d3f1c242b3855f2079119e083870708cd0c1e0e8901485ff0c1c17f4e739fa6402260bd0232169234e0838c168e9310ac0e885490c6a49bc3e48fb111a5119e3e888c90f9a211433583970e92119a731c7010aa6419c7a08725006202dc0718d93177938d61c58de89c4343847314deb8c620a2c1574de98e0e19ac3a24d7d86aa37aa6adc1d11c6d325e27d926698e715548c84bdb8e5e196a5ddc7bd27392bbe0e48e7320112b8e299852d09e52b8627e8f0a8ce732041288c728a7714a429d46718ce216143394add820e1e947764ad99af24daa56ac55d1cb12b4e09d80fa8c83192c3204acf902e1fc2566c2bf07752ade13c8cba942718548834a03823a30fa4d7c54526da40a24cac3251a4e0ab244cc11d17b5118e1fb83d508564b0c78a8462908f072c28083d501ba057c44c44dd87ee129c2a483d50f56215c26e8839105e2114423496d869e2b0247ac3f720a5237e383918c91470e54406c6ef101a3c62399c35513611c163778af287932bc41e4870503ee25c43998aeb21d207dc6f4873311be0724249848d0902228c55b8ab923f62aea451d0e903ee37a439988df092612340e488a291bf26545078a0106a2124c2408a0510862822399d0e903ee37a450881c921d22b04399847b08ee228e4d88ad115ae0d440ae87b719911cce87489b115be0d4442187a71ab51c161e48af115961c1408c81f9071a1ccc16e934514211cce399876d15d51cce565838d0e66123423b8487141e2b3c56e81c91a7e4b541fb81071ffa1f343e88abf0cca21144648d4b08c62b8c28c84f91c423eec57786e71db11cce565873315a6228c24087c7141d228e3e38a088e67046422e873309262b52399c733140a21745664733820e4b743e6884520062b5a382c97107921c140f989b08e0b2bc41e4818d0e0a2b2c1aa87331bde0d5450986ef239d1cce281818d03f22b2c3b187090e6612546be848f27ba23d446f8a012672228c50148f586aa4b546f588f3260a2ad2451c3a123650fe62ac876d1c6a3c4a1e4caf10792123c1fc47059f362b2a1fcc70513621264575896d15ae0fe4565877103ca2b949f28a1087f32b5c4b6870509322bac1c688a307f22bca451c76303ca3e6a382c49915d625b487484eb091e2b2c5798ad7071a0fe62418ca315bd0f2657883c912e2142c79090e9159613ac4b6838d14222bac57981c925aa1bbc7c28ad91a8a2b0441b8adf0a2214646a5847715ca2b5c1ea80dd08890f265788ae1233e2bcc508897107321bbc0e48d450e0a1c0c288896d15e21dc45dd8e9f09ea407c41a83f90792325c7c2884b0f6635840f288a3073626ba451c0791ef623d44518ae495c325b45658f4b15e625c44d88f8506aa2b827cdc9b114224ebc5724f4b92da101c3b18e9d1e9613941c28ed90cca1a1c9e14e3589ca3c8a6f4c1f926f24f9a123c24719b5228e97f84bd0b6a228a6add3e315a132960ae8f3a983f0a2c1b9480d901a0bb471a4af58c623e6a576d3db09a5076e06e84d31ab6076a570c7b319910ea61c78f8506aa0ea256dc63723992b661c881ec92e7429c39341ed88ca07b24b6c96d15a125be6f4874492db25bc243896d092a03ec56b8a1112e22b2c06e82dd183925be2498aea92db2b4450893e90a123a7c4b7896d0ed62bca4b7c96f0a123a7c24389730ee61dac32f8adb253e307a4b9c487023203ec61080dd15ad25be2848e9f090e2bd456c876b092625b423d8aed0f4e2b824b6c4870926125432f896f12da25cc65253e983923aa42848e9f15e1211e961806f108d41261fb866b020e412480a53e783f20e946164e8d8a023a329f2c3d509f607240af885111322b7c06e848312e1210e08383f7108633221f7c3ef1eee06ea9f1c48715ad4f862ab8bee982f037460b53df9af2425a9a8c385100d1f1e2a880dd03921f1c69a47338ab23a7436c87331a964b4c0bd8e5903f2114424a900a9b4f369c9a844bb89f20f541fb84ba983f046460f53dd804600440be922ea7b7356c40953d983924f3679293cd0f914f5e21184a4a7a3152c9e8414d8d7205325f9cc0117f609145f94c6586a231927c9c03f1f254f560f88ec8a69728141ea8a069e633cc4726ce4d1d313f3e017934a8ceb07c47e7462f8cea18ba399c6d90e65) (ReplayFast.packedGroup 6 0x232e8288930908b056c233884510ef123c49848458a2e23742a38845108f3604435856a908b072477d893a8f9b38e4436451782b6119c247848b1262246c27e851703e2244c47485470e933bfc2b6451780e62424233815b091e24c4245891b09fa145c4748547039215b44358d811a7e244c1ce864312723e6c4928f3512020d7c87f451788ce056c245891b0b32164428b88f10c161244422451788ce056c245809f092224ec48d8921079a167c2cc8937249e1a243358c9b193e103c5f5415b88ce247c0ad87491262150c28b891b0ae221dc3e887cd014623e23e6c9131a7e23a228bc749126213f449083f7123e01cc48487cd0e2a0e844238eab208e24e44898edd21c61b9c4358d810a2e215a423c749080e126a3e6c931127613f42a187de8e93056c48f846700e6242449087cd0e9224ea422c93b1242167c2cc89370d1219ac2f98c9e8f9b07cc24a891b0a16247c1e6859f0b2249fc74e8937127231cc32d8637193224923a4c49512360e6465187cc82b724842338073121223743a4893111d23a1c4358d811a7e244c48f8e8710d636042a1859f0b223c9449d87150136411c49c89370cb6056c47c80d510111d2647487490f9b126449b474991ba247c2cf85910d16125448d8851124a3cc449c865b15b5119e008801f11a21d2446588e908ce244c3e6893705ba2114423891f01ee037460e4847908a24843a488cb11a22374008801f0032121c48d80a900f2045c423484588ce1d240fc47cd91a223744748011003e00642468493123e03dc48d80a901ba01e49354467924201cc48488d11196041c47481c903ce1f3442288d3126e119c3d3893b123e1dac24391f5123619949d548d391a21234249891f2006246a233c8e9039223444658921126e1e9c8248467123d232e468874911ba24c4490810711d21d460e48f6f1d0d1d264908749126223a42a388d1020e2ed23a4c92111a2041c00c801f022e01cc484859f0b321d2446588d30aae123461a911f0d121d448f18c33071a244a469c8d111d2232c2ab848d126e19ac258893b23c6244a465c8e911a2004400f88d3123d1d26468892103ea244c47484b1126e123442e891e89630b749a34467890e246a039c8e900e624c422dc547111501ce00f802306d2075c22d80730e9224dc490801107a212c42cc856321d23cc42ac8eed11ba24940bf8d6d1276057c3358fb1188a119c0fb88d08e93116c039892111962374474896f12761c1c7d887cd1b0221144358e8712623cc4249848d09321d2448f496f919623741b48e9f1dda247c6928930919743a449881d106d2167c2d085990b220e4c7e28e370f922494408855d1a9623a46ad8d371c5a24ea423c10717bd116e039892111d22f3c49b88cb12621dcc4b788dd0932124c468848d1236116c48f8847124925be039877311d22484008801f00322fbc0fa8557123e126408b88d111a703dc46948cb9272154c0e58701079a25bc46e89af1f36247c2b8886b10da438426888ca935f24e44b788dd124a26bc480835f12721c042a989251a6621b470a87250c621ef4435880f135e240471088f892df072c4b78e87124a21b43de8e069a4b13fc60b4c5f83ee079222dc93908b6317c498445b8aa60f341e884ff0ad6357447c886d123e19443de855b1e96116a62fc939079a07948be81f702a623446928f40979f24e447485530396248462f8bcf18e63e6c498891f0e4e25cc45c84d11cae42d25e7cc5f11d224e449088dd12de2f3c498496f83961c041e684ff1d0e21b4465891f0ab625ba5e7c3cd179d317e47480730022008c4928e0f126238d446e817f02be1a2c03989210b3e1664631876b12761a243358c5e9c6b248449c88e90396154c49284a712e6247c0398e0f1262155c2b183690b3e16845f7876b0e3640f2707c9390396154c492870109ee383c2b6890110d621b440787bd1c2a381c39288dd11f218c41af8e2183961c042d08f4120ce054c06a91a72075381e2a38eea9ab7159c789496f9d0e25bc4364d258f7636041834bcfa2fa465457ac1530d861b924b7c553079a0f443de8e1503c22bd439249159c0e1c92465ce150f7a151c0e5870120ce3e5c3928441179d17c62ae83cd0022008c2f884c88e931d244c49003122916261cf9270842f1dcc88f407380e6244c4908217124a162481289309117408c2b84821870e356a2c4c921122601cc249893711d2072c24a916711a1085e1e68217126245f48ca81530d86162449c88e90dcb154c7a087c5117638ea2c4cf3106d231cc24a8eed0926234449d893705ba1c1c1c5866b12dd085e282821711d2072c2c489391f361c0448f8e2109a2438c6ae886d11a2385424b8727126d16261e688e90a8e167c2d085990b2215746a584c91cb234dc0a986c31ca61efc400888a842f237428283cd0022008c10b81530b1215742f8cfe11cb1162627f89390a8a3db441088e8842f14141e684c9099a23a429f855d0d863a1c8f9893880e70f34750821700e61574498891b09fa17c446e857310da1ef447485471dbe394c2c489008be313f41e6850711d213242a38153104215ca2c4c1530dc90f1685a8fc71fb501ce48980731d42085c1b48921126224dc4928d3310d638a471a893b0ace1c2481e855f0935085e7508073249e0f143bd8fa3126e24c4465891b2636)) (q (ReplayFast.packedGroup 6 0x154c44549c785ee33ca427c4f71e691f3e0b3815d138d1f0e0058f7e8e9b477c91940b98ea6086405c8e1715fd086605c8715163e1f0c38a8b430f9e1d4c7cc874d109e063410c484f8e2a149c42789c28f9f3e643e78f2d0ed21c4438987090e2a149c4828909138607242838f5b02a63cec3dd8d8103d20e1433e8bef20e93cb63a693751f311f3e3a68f990ea63cb43658167112d1f0e05c8715163e1c5457c87531f321c5429387c30f9e213e7bb8b3c8f9f1f0c10cc71513862cf40ae876b0392224c3dd87bf1b0239dc42781e704322cd462f8977020e3a34596847b16451f0e38a87c326ea270a3e1c7110e121c5429387c30aa61be439187250d864bc431b8507164e07243e783e310da3a2459147c391721f0c8d28f3b166a054c7ad4ced86a233b2727c1611c9d3f1e0b08a329f333e6450c4fa383a24aca7ccc7530e2a3cc670b8a2697df4afc2df86ac8ea71c2453d87090ea602e47988b5b0e122fbc3b58ba697df1c242938bef174d3dde3b58bee8b7f16fc2de8e588ea73cc43a987090e2a3ddc3dd8d8120120e4c5a34f778e221c2429381c91e763c140a98f5b17393cc63a98f310e121c540ae8165168d3cc638489e89ddf13dc5ce4eeb89f63c149b087be9a1304dc1df4bcd8a8e280e8118e888ea71c2458c40b98e121d4c05c8b188e9b1c5457c474b870e343205cc38d179a1d4c50c874b0e9a347c38a871105ee33cc5ea86f9017207242a98def268e34fc19c87c919a61ef41628a0303c12f361d2874b179a342464391d703fe046477586f9017307242a98def268e34fc6f283530f921ef470a885903c21c9405c843f00621a3c4484eeb8ea62862180c30118c5342e1768a888ea70e343a987091dd612dc3658d0a9dd70e341d28eeb1eee4cec775ceeb071a1d4c38487150e221be42938eef069a3cc2685c2e91a161d346904e0d9e8238348c14eef869606ac1d58f5b1032206c59a8a69101e1ef470a81cb06de154c7778f5e9eef0d947984eeb871a3bac6434f6f8a06375a7adc5071bad3d2e97d83fe9e5b1c5459a4dff8592334a3e7c5530df2149c3de8e1503be3cb43914753871a37fc38a87090df22d1c3e78d3e8e971d4c3a58d0c9e6333d43a68cfa9e27171c8404eed84420ab4157865701ed3bae3a68c929bff1c2438a8a2905da0e1c37c81d11bfd3b7e04f82889daf0e440f44ec383e63f42676c2ed19d93b060c090049d6b04d40ff4eb1866e1cbc8bb4eab824203a2750c41d1eed3a7e08e8d989ce70ae41434e6b8d1e1844220863a9ccf09448954e3980ae081c6d0877d0b0e44d271ac251250e44aa719c283048e2a02716c7f70bef220c2fb4e258c2e44ec34885d10fe2205c3364e2186aa01fa707c04104f24d8a704c82b111e22142c085f89c0f020c6b8c7931eb535b60988d02849716b412585d30bf1359e21d8c4c9acb1a8462747e1881e1f826adc6cb15c934de029811f010513862c085f689bf137c2704c618baa44dc972866e98ab1f943d1810c989736449218e58861b13e4760430b98aa0c2c625830d18c10dde1bc83769847052c0bf4c1b9836308a692c1a927323e02678c4f119e1336e38a93048fc300bc3f0487d807621f2665c029229d19d627b8674998f154c9914cc58136356a25dc549097518be389862e99671dbc8564cad80764ec2655c1f1275912f627d84bc9953140c8494c058b723012184c3b3277d050e1848142993f04bc9c14c9d89f64bfa64dc27f1cd532662418072956f010455b4c8f855643ca316c0d30c5931f6242807298db156c7f54c45801248da224c543089130d60ea8d70986703c49634c1d8ab249e2604c55524e9301601d83e08e831d0475a93aa980338947e24bfd8a8e39ca41dc5511076146c28c8ed7102520ee2a880dd088e3e6441d851d116e1c925fdc03d1fdd2fce13d8cba90fb16e443e820497d716cc694426b849e09345f942618ab64c1a12ac2430c0d094e129825504d6099c1328bfc84ab094c5fd8cc504d2332a129c25304aa093c1288c0884ab094c600825719b5094e126825504a63012123c261048e31b41268255196509865f593d304b209846634beb995632a41338cac848f0914125824697bf16cc88c47ad8f5a2f7c347869119392f7e63e868d18f522a63938e62914302d40858d6483bb060c012818911510596176839303a20d4445088030a223b0a06dc54d01b605940ee4bcf843a0d84140460f843a183a36fc6dd0dbe45f419483b8976b15643879278935f125c305496f8cd640aa490c42b1e2d247e8be832923290cae72c832b0991246e18f8321099d24060378e0880470f34008802302fa494c266467582be359a31ac2f907fd11161b1867483b33f6c42088390aa210ac1ea93a30c6a076422241eb839207aa47cc3990dde453479248f19e4a1f243de8f0491a7226c8d7487782a636b226dc54309aa136c2b68fc71ccd211e0508d6a908b38cc871459f8a4e145e294907888cf0e14804415b81e24c4a039c8e902b6119c43b851702b6119c0398909108e124449d88451242167c2cc89370d1219ac647484791ba211c7848912919703c432c8808908f151c2b48846908b145c46e815b08ce01cc48488e9108a123c49881fd0a8e211e42381c9073a190c49c88cb112624042cc801903ce040447c80f1052a41dc166821d0481) (ReplayFast.packedGroup 6 0xeec1e18385057231f417a904b0db23ab47b290fb1e5605ec11885ff050f04f414342f585160bd446b89d71382288c9e08b2493af33b44f148d79626473c57b464da386119c32680130016235a4d9c6490ede0d9c7ea91991e4e19dc11e9186819b12ec06689b091af0efc1e1813f0582125c056887784fe1ab2326cad3018e119e65982a2819b033425d8a1083270b0c09f40d38ede0efc1e184bb0c9a18fc4c080d3092e34ec05e835d0aba3d2c39688d6819b275c1a584bb1366119c915800b0026151c27f84970ada21bc73b80cd00de02b40c9815d000d03364d9869f092e275c25d8467245603346ec863f0c9219343b7813f076247dc1d8922b003e361c1088877017a43bc11e855d1e9642cc46b4877a456004c1d283670482165c6168a8110ee32da4ebc9b309761dbc1dd83c305721a9c09e8253050e2a02233c9b30c9a192431f84970d3e1214039862d13ae13fc2a3856d10d61dbc38784bb042230cc23380bd1a760efc39b829f230e274402886c11bf608fc2d349d18e1e27426fdd1c11b7245c269dc98122e60ec4009800b019a02b409f4c33874a3f545b5cc2d0785275e38784bb04221dbc2ae91992356169c46b8981215a40b48c3823d06cd1cde387832906361cda360c70f05e61b4475786c093a30c9c18c87379da21cda4d9c76f136612ec7808385074a30b41df49b38ad212ec108876f0aba462c39a87392332489436c86d526ba19dc00f86ad1e5617fc7808a01073226ca46bc00b01a21f0c26f92e28a9302f430544bb852a12ea263ced5193a0d2c425846787763604233430d8a920c3225dc4bb0ede08448cf84c7070a0efc4e8864f0e6a3f541b391990daa235c13d88a693a31dbc3278735064e235e09d909e898f12ec3b7864f0e6a1b0c46b80bd06ce412c3688327186627343568499092e12142f78f2d098e2daa4e6c2110ced235e25d834b0ede193c39a8c5f0db214ec7c448a78cee1ab229dc8a70a7613fc4e880b1144d14ee4e189a320da27aa25dc76f0c9e1cd429d9151051608441dd83c3070a07dc8cf82c105321ab409d8491092e121482b909f00e618b425d84af0aba466436c853d0b4e1be42ff8ad909ea235c4f18f4315122bdc511834f0161235e46b89cd164e2a345918543262d273632989cd13a331948388a7c939b2a1450c8b0100fa34ea46bc9c31372268c4f5865320d912ee108876f0c9e1cd41dd82c10d5a17bc8cf83850d860a2c46b8f2d235e12ec263c4c70ada21ac4368d810bfa3f148a944bb939a37ec4eb84bb13a137ee6fd914e939b2a544e68bcb148146be59a8f2d235e2e548e7c7071e8546be26391b291af01cc3b790570bde193c39a86c30bfe3cac46b853f235e3cb45b591b3a04615b28d7cb3d13863c0451351a78bb6179c71951998aba1c2c36787369e971f0c00d800b0aba42f48798505201523ce1098f4b11e5014609d813d092e014233bc67f00e619da8c3c13505a901469238050a2cf003c010817f23b939360e48e4d272d2dae5c49167172212ec5b5514f9446453c532516793a62dd46fd8a52a2a72cd45138c9d138537ee64e8dfb2011453e52d8a7303a23ec438387c91e92293a8a6c5ff1e5544fe00d800d01f944ae2579394956b4bbc6404a01957a2b0c5008f1f1569447e06682c32456447c15141b1830e060a0cfc1b126d2067a00ac0150012060a7ebcfd70a79447e35684972385440e2ae8f5927be2b52879c55d099d2ba674389c286b70d6c4c849b395d226cc8818a8098d731ac5404f4383a23d0c7e242f585ee0bd42ce801b0545438600382889063162c41843158f863fdc18a4607873a181c6ce86f51fd9437e2e086068d0b1a1437a932a9daf06fc0c391b6861f0ba4187480b86fa202c1c14cc78abe4c2a5edc427093d1f8e2c782328ddb0adc15683c30b86188c3548bda8c270bf41af8007015d02560f88095037513661c88f6b0dd21bb426c86fb0aa607247008ed727261f2470a8859198e184c2d7843f0fc53b5e0e48ed6a16b466478c4fe78a8a3f9c39350a7951a211455450998d863002849c70103920e4c69f87c910220dc470a87bd0e4e4d1c16e8e62908b21147e24e3b872634fc3e4881123060bac70a85531bca054c6f792651c753f5e29a81490192032c09f47b782be1edc74c4d3b8a8e34ea37fc6ff1fae1c92845c4b90e3d342e16c82d713192a0e6858a82a1030604611832ea0ff0d4c829507586c24e3a835c77b1a9d3da62a98f689e0b46546e98dd09ac7059c7828d6320fd1a363469152a0bf16c401a83dc9f071a347c15053935a0d54548505188da127a826c5ad04c634a212bc2570bd700a42f5504980e64134344503b823e3bc4814d06b05c5409e0e587c0a03f1b6c7324f999dce2792796d08b09ee13ec4f142199e5a08623a9d19525320f9424f42199f3202e410c87529c971c443898e3f20e91d4e4dc8715161a437c8f242199f321d4c10c85530e221c2438a852716223dbc0a990df1c9540168139356843302e44dc87531f4608627fec1cb0aa64a547af4feb815e25046084fe18a0642f21b5cd0d06d633ca7e9c20f04220b3a7ddc0d5227d3e4601d80fe9eff3eec80a416582ba059279ac0091f210d6e0ae835b20bd3cb610c8e170ea502e63a98f9904323cb405c4d599ab21c9a796cf2d0a4e3ddc70b8b109e5b))) (q (q (ReplayFast.packedGroup 6 0x2a020d0cd5b158105fe109820d06090336814907a81171f3c7e3899a80a30334353808b0ede0334327805127aa0d8c0f88ea7219e43a424b834b09220efc1c28ad715822b445738543210a13f4175856d10d620141a1919f0e09022e066864f00a24f541b1876f03e23a9c867864909220efc24b87310e5a022c2cb86e3034205fc5d98a8082ff32f42cd859902fe04fc34f93711dea3f8c16285ec8343141c0d790a282ff141c068c4af21064be2045c08b0d3e0332045c0cd0e5a1cc4327805127aa0d8c3b781f11d4e433c31f864909221214039808b0422119c31685a7002603442598241178a14f2045c76f00a24f54066864f06c607c475390cf03420194120808b02fe04fa0d0c2d102664a12066c05127aa1dbc0f883bf0e6a03343568485034209642908523050e0c040dc825286031d5417ac6b50ded0a1e3b7873500a207c475393d5077e0334356836324aa05fc160909484b301443b781f11d4e0efc9ea80cd090a0684356873506c61ce491285330a5a1c2c37b82cb037204fc92a876f019a1ab402881f1077e121439c93d50342489416585330a5a1c2c37b81b9027e0b041b1909502fd06e60dc900683431dbc33d86ac819b1dbc39a849100a24f541b181f1092e3a9c87490571e8e182c2cc859b2136177c2ae85070f6a2b648c5873926ce2b8c0d092e30992012484f83ff1401025e0f883631fa1014604b80510c9e0acc09d80cc82630c0467940cd812e014484a876f0c9e1cd42e5820d056603bc1e18cbb017a2fcc8cc88a6812f1dbc04b80cd008e04c4825823106ba04ec1e14131a40e425c39a40cd8ede033404b813102fd08d6004801301f9075e02a85d31c0905fe540817f03ae33ac1318139180d075e12e825b027230520bfccc3196a09a409c8bf682631dbc0668131017a46641ae8007012e124473683ff227e0be2098c4390785025e066876f03ae05fc11a919904b24864098835d000e23cc3e190850daa130c2f880970e5a42cc14386ad028e179c8348284812f1dbc0eb817f019a08d48cc8259243204c40038bd9210a130c2f8835d11e6157425784910e7218fc2428f27062a00240068097050a062e0c585e8850f1cb485986ad0bca178c57141318ede03340eb805104b208d48cc817f06ce2a04825828710ea2ad41d8813105990a1e540820f050e017c24b90fc850f4a441d88677026a0b4a12cc3c308722a0424b8f4d04b2330c5fb8269196905fe0bf805103ae1dbc0668491046a466414382f506ea10e4612896d150110e609e828886eb0ec47c483ff05f20bdc0a7932685eb1dbc0eb80cd092205fc11a82872332157431f83c3077e3e241ff849705f20bdc1ba801b001a1c3c97184850872137a143d199235632da11ac3a5185a0f0c05e8a8118de328412e8c8082ff075c066876f0d5a1214039873502fe15748c5823482ff0e9461683c3017a05fa11ac7350aba466436a86d90e7223cc17b90b307fe3e248d341d7819a1dbc1d2820d050e172c0eb86ad0c9a03343b781d7050e1ab42e582f5046a01041df8253859604fa0ebc2870b960bd411a801104a60834066876f0c7e075c1e180bd04da1a7c8cc91030b4e138c27285ec83af124414385cb05ea08d4005863f0ce61cc4396800d1b2a01442ff8db703ad19ce24284388bff0e9426f93df18590bd614382530ede0e941ae86d916d50a1e3b784910e6a0a1c027849720150a1e3b7873504a6033417a923d064a0f0c2ff82868c9b30b48cc86768bff1dbc39a82f5247a0c941e182530c9208341d28c7d047a3cac7568c2c85eb1dbc12990f3017a0e945b542538ede4f148258231009601046c4849105ea094a25dcdbb05cd0bd61d282f50786488c61642f5874a0c9c8798c2d25da0efa129c76f019a4f148258231009601046c483a51502094c19390f3185a19cc6504257881e095a135c27104bf1784032425984be302c12c8c0684bf097c808422f821a1e8c3fc417f874a0d9c54086d9185a0efc1638ab481a709ec8b540cd8ede1a9c39a848500e6125c06683c301a609ec9e440d38ede0f0c82b80d3017a152454085e11569034e39a90570aba1b6439c836711e64532066c6a70ede1cd424280730932415c1d2813d185a157436c918b0e72489450080cd11e6339479585ff0bc20d9c5408c6b04d63332066c20d229a08ba028c76f074a12ec02880cd01a6462c2ae8c2c81a7033425d89b2819b014425d84910ede3b24066904b06ba1cd43688cb3223e273435684970c9903363b790ad1d921c347ea405181a6014425d863f233e192406684910ede07dc1dd83851302002c00d86c10e1a05fc15c82f5236e08c435382868d831dbc816805186961dbc43b835d01a60ec44e0873713a2014211fc2f11b6501461088c7d0d823c9c14f876f23561c3c06981f7019a124424b813d0d4e014446b8875047e37ea4e0c4bb01a626ce1d2870d1859235e55089f713562a646cb8a9490ef31f4108876f1faa1c341cd89b321591c362ae84bb0ede235c4e0836713ae1c341d882bf0582034c43b813e8e1b270446b876f097608441df870d2456007c4d9470da332157410887350e721b54386935d139a007c8fb86ad0bc2169a4ebc0c71bb24d7439c49c191ae1dbc8cf8c5f019a1b6439a80d307622d0468648d78ede157425d919f2332084462f80cd0922) (ReplayFast.packedGroup 6 0x1c045d0452d876e321a287c55f0cb2489226cc547236500ae5348b3500562d44261c5471a7e3604730424783fe324a015c02b048e2dd2222c66523f10c062398072848f091c18043438d0a4aec94e86570c8e410a180c30113122e7c5e08101020e2e0c194c4330d0e3edc9954301865207c40e48547172e2e7c8cf8479173a2e0c8718bc110da21bc08087bd1066078406a8cab027e122c552806f16ca17cc57042478a8e072412387df1d523bba123c7ff0a8e1bbc3ef902b09fa2e5c3358b6508ea2e0a0eec5a70cae49f20e7c0f32599066e743886d0f7a07244498b9c832f35ec157402b96ea091c0ee89df068600aa0b5c0f1101100ae27f82fd0602238c4728a6b14663db41aa838d263221ac0cb819b1d0a360401581cd039e4b740b580530f5d110e32892ba86870d0c59a443981e21ca4896880886870d0c534437588a60ada1a1c9df07360e942b48343017a0ee40fd815b18590d0e743886f1cee13fc55283572796066c4c4807d09162d92194d033173d0c5666c8305a36a3392123c24714d2277c180cf0916a1091e59a81b922f2277a0eec5691e5a277c5348e8710de39dc7d28b0c8373026c5cf419993c2026c4df418b872e074446f41739eea447408082370599051e380918e821f0dfc26c40eb893221744c440ad892a140c2aa848f028e02b41238342815b07dc24a85550932051c306810f09064d4c24791a10a0612bc2b18173015a00240068bf5210606e4075818b0331031615b80c5055906e62aa8503015a2fd40fb9083092a12640a3860d091e468443a80eb83722a0415b80c5a57e484a056c1f7092a123c91781730932051c306810f26a6468406281391f6602b402f80611ade0bd4918859506520adc71940c583ee1254247922f02e6155424c814701d64d4c8d084af0ac6077419486db060a0c0432f861f0dda03140a443018ac612bc0fb84950a064d4c241810f028e123c91781732342126407581dd0da60ca4180860d062a38ca180c30100d2427218ac1f7092a123c917817323424d4c24c80eb028e077418286d3055e123c0fb84830c5a4d4c8d08555095e158c14c871b1fad0c160fb8495091e1264075814702e61b849a991a103ba1b4c36d839b0dbd07763068503095e158c7f99231197e21d454241739ba207740b9850303ee120c9a985550932123c24a8f050b16163434485930b1e396402681471932079425785630dee32fc83982d105aa18b41bb83b321f507762818555091e07dc24a8f05257e163c2c68e591ba2013424c810f01d6120c9a991a1095e158c18a871b216e07720a3c0eb0aaa12640fb93530906123c2818495095e158c0038147048e0c141ba8dd11e0a163c2df90e105063e7c1804375848e1b6c9169220860b07dc24a85030aaa123c0a38247093203ac0039353090612bc2b1917d232a1b4c9108f9f06024a9414142479b220caa0eecab9157e2b0c57884431575051e0fb8495091e140c2aa80eb000e468424c852d087248bc0879353090612bc2b181dd0506091c180814702f90c066d385e90ded091e2818555087248bc25785630b1e16747828ff1062907760fb8495091e140c2aa80eb000e468424c852d087248bc0878483095e158c6c883750e99043e0fb849926a612548d0848f272203ac2418b1b162a07740878b0483bb2c1c5818c7f1615043e2218b0881d712640fb9353021e2ebc08781f7092a4684247855509320bf426182870a061bec2878305068603ac1a58aeb0dde0e6476290b7168503ae28780eb02ee0252075c1f7092a140c2aa848f05fa143c24c810f193246841808305068614b45578247095e158c917817103ba41cc00980eb1f664942075c13f01d62baa182c1f7092a46842478555093214b41808c990a0611141b1809f030e3b7c21c92af060a36440758f148a1f126408789e506a2043c24c849516da279428084c31f3229d221ccd791f4d066643a8cf105ea369a087c50f03ee12548d0848f0aaa126417e852d09860a1c9a985330332043c1b18438821f07dc24193530aaa126424a91a1091e0bf40cc874d0b2e16743448d91232a1adc2818287098614b45be86370a660c0464c84af0ac633741a889eb013e043c182419983ee12542aa848f26a612648d082fd050e130c2968483171a2df431b853316e2166c144806f1952027c0a989eb0a020d440cc8cdd0f6619949d0459b83ee4d4c24a8b7109860d2c1b189eb0a023b9c53e453396fa18dc5b88ab30be63452296c5550a063fd42df8f048a1f130c24784830a1e2dcc2a786370a471bec48a8e1e8a1f1254247852309861bec335844316be0fdc37788ad1f52230428d850f1c2a2b5c24781f70a06155424c849523420bf41cc84c30df60a1c8c68de7164e1b0c8ce8dd106c6312c85b45238986123c24a84830a4627645b1850106a23b9c52f45238df619ac2218b5f13a61bbc1fb85010a2b3ea428a8faa888719ac37d854f0c6e10ac91a8837115e110a290c3971bd1130e0fb91a109322eb49a98bb1091e2dec2418b8b092a31fc5b744678c5a14f221cc4830aaa140c24a84af0ac636446bc874d22fa0dd68ca859d0d6e0c521a1cd79189648049794305888a0d8c04b818702ee0772180c59324b23c12143c50321924afc7824259a01a3012010c021001e06ac0be42538422084c6db41b9855a)) (q (ReplayFast.packedGroup 6 0x48c4c480dd09a621b43de92d888ff26242698bbb10d9109e7928ba087af08a417cceb1055d048e0158123014202e40f882f90ad21dd485642f9873a1c541e081c3017a2b9414a907906fa074c17c858f118a202485b80ef046502e609180a100562dd405c83d721d2014404d898927b22e521ebc0b902460f5c0fa8773042e149c2948499131200ac5ba80dd014241e484443d7817218b405040b98172048c8748b9087830d7c0e1c39b21fd065e0cb8d4c817302e40158b9d172e2dd42a886370a462e7a0cdc21d2436066676782ae81d706240e140b9824600ac5ba80b917221dac75280a0817307d40f88b8f17261b7c4c440a180562dd42a88123014203ac8cf8b3921d20662050c1c90142048c0158b7501d602e459881f50ee612642408989165603740838c210c9a30da05ccb3701723aa459c40b980562dd405c86c08217400c7c68fdc81d73584050812300562dd4085850b03ea1dcc2bf85270902411c0758b8682172e4401586b516e902e609181f10172028206fc1f11d4d02e6823919306be02e2050c12301be43a4050802b16ea15440858199a07e2cc2085cd610141037e5cb80df166e3cfc05040df814200ac5ba90b51739028609180a1233e00ac59c90e9233e2e545ba8551111502865ce80a103922cd4091802b16ea037c4c4810b173621747bb876b1702149c084410b81be00ac5ba9027131104261cf938881bf1c04091802b092a037c5cd876b0211037e24180df16e904260fa850b0afe149c1cf875907821b9c1a5835f07263b1458640df8e4e22dc44e88b9107a22bc41f86370e0215440cc892712522e1c5b4842b12e63f6c7bc844707ae12ac25686670cd2042408580df10bd06660fa8f770ed60e7c29383c10eb602f4332925b0d2a2d842f98a9c814300ac0508199172612d459b419993122dd40e481990f822cca0ccc0dd20ce1ef4436902709a62e3a050c02b16ea15440cc81230056028423f811303922dd459a8551172e1c040cd839f0d0e0b4c1458727115e203c1c9837083372e545b492ab0e4d02865ba80a116fe2e045958fe7170902865ba8551014206665c9888b166d02860e48b75093602840cc80a3158d06660f88551172e10ac31b872712e622bc45c84d7107e20f472d412394d2066409184d903361dcc85641998336048c240819b02461dcc249802b16ea13640cc898901ba0e6c8768941015e2f74213864d818642c408b44278336048c3b9849300562dd44c480dd09b20e6c213829521da0b4c1668941015e457c5ee863f80124e62213c39b01f63064613811f17ba43b47a64199824613640cd87730e59048e091842713ba066c26c87710ab20da40cc872d13120e6c87689a905b61c3c39c86310e1a11ec4ea8a4d11a5048e26c842703361dc41cd90ed00562dd431f89890dc62a8c03b8123170211ec32646e389b2066c0158b7513121c3423d86e28e1b066c3b8839b21da3faa371c7a7170518fe3b8872c884f2e7426c870d0056066c39886e30c7e1dac8f4842705fa3f52398c70d131200ac36f8b74884f0e6c14a837d04a61c543b591ed23ea1a14398873723d241e47c484e509da1a0418c9049055a0abc2e2930d0b7600f421347378d0e47d2398c76b23ea1a1c24f470d83361364398870d173e3cfc24a8b668e1b066c3b5870c8e63066c398876b00562dd45cf873709063cfc5c2473783921cdc7548b988e6f22c45ce473183361364396c1f721591c360cd81f71d49136626c8b351ac2467c5cf44d9839213647548b9c89b300ac5ba819b09b21cb44c4870d09b2066c240802b16ea1cb44c4873110ba2caa396c19b09b207dc3b98c9289b3066c0158b7509b21dac3968989166a2e74398c0dd20ba419a396c19b03ee324a386c48110ba2e12371c02b16ea262406e865f01f6482461444d996722e842998b9a8337066c534412581ba04920cdc6e313b600ac5ba819b09b20da40cc8551207d1c1686b84a08ddb39dc98a46e3972213640cd809b22f22e7a370c04518451b7e31b883a8337277c5c89179173e2e440cd8b0d09b240cc26c802b17220e749648e8710d6201427f8b751ee204045728311052a0bac17982d3059a1994343823700e638fc394822901aa0abc98191ff02a60cdc1a5834509b62e0a368c21d22de4ada1a4c23706911b0657689888d6b408c269464783f6324a26cca69166a2e4479684d88a674a04393402b805614cc323871d0ee24e9c1e4464794d200ac32385330aae478c3248b9c8cf70574746467396d23cfc5b345378a6e14e483c464d815e3042323c3a5005607d432385330ee24e9c61646478c8e29a228ac50107ee19ac37785148c8f00ac0fa8533173a277c0e486470c933cfc5cf464783ee26241ce87150ed61d6424386e716ca11dc2808f7f170518fe79f8b9a8a6714cc59a462d83922e4c8198ea9172917fe1988ef7056514ce299802b091a2e5a2f8cce5076a33822f2c39323f914ce2f2802b0aae123c8748f77131214cc2438477173e2d945c186ef0cd6041c3a045e58bca00ac3b584870be202f47ea85ff091e184c4a08bec8bff02f47ea81f70762184c4a08393182517c62f2802b0bdb1dac8f4402b887600ac5c845e59ac22e7a015c02b14d1178e81185728bbf18c47dd45cb8a8e15c2015c45b0055166e10c90468abf1da464945338e0e) (q (ReplayFast.packedGroup 6 0xb5c0dc81c906061ebc4e188bd1c861eec16e881313ca12344e9430385ae0e440e481bf0a9a057c42a900926b22bbc3e487cb0f7a17f473b80db097a3a342da83dd1052229436686b10dd24e7a0dfc2d7037e0c0c1fc8974860706fc18182d7037207cc247850b0a9a0e2c790849509060fe45828b1516022c2427c83d5265a19ac1fb88ab105e42ac349841287173cdc16b8f3f163106fe18181bf03720b5c1c5898d1ac23cfc4bb898f176a25c21c5c303037e0e2c2bf896887170c0c0df81c905ae15347c293471ac21eec44589770f5207820dfc2d7037e0e2c6f78d6106a62a320dfc1b9093206fa277cdef1e7e0d4c558443780e641ca0dfc38b037232640a881f305ae0e44285854d0dde237c69f8de5268e37bc33287d102a60d2c1a988c9037e06ec55788ef10ee221c2778ecb11c610dc54f438b837207cc2a691b902a63792181c2d7072247941818942870f35844e1430385ae0e448f281b9096e0c0c1c389e909261db424689cf13a6491c458438787220724745430385ae0e448f281b90606120c4ec430385ae229c4f242d786660b5c4c881b9268e1f1c16e8b7d091a2eba16bc333275e27ac0dc81f3066615346f28def02a60d2c1a98fd115650716383838b02ce153472987bb101e07143de881b1c521d0c1d584d50606227a0dcc84d208a21340dc83f916210ac6360832e837306e4822884c837306e44c5884d071e1bbc2a682d7167a072c3838f191c3623044648ae706960d4c3de88111c2a207c554903106e20eb410e80d505160b741c382b11746193c5d342d78372262c1998915174e1de457393470c9e0b5c95d8aa88ef30e940ff8778922b3cfc42641b995ce21341c792d713c607242a68f850f76078406a8def06a62aa469f87c9102222bc1a58de502a606e2426c333109a2ea2479c2dd19c923968d28afa91c704448398cdf044e41da0b5c65102d5021e2fd8d77010d237e377902a91af0ae414048b187aa344a453c6ef12dd1b5e597847716511b0677c832c8d6b059c36b457f85b21ad2275c20f041a0a021fcc167069a4572199cf3706661b041fc897509d612042468b0910ba2c12275c4eb066625d42588b1489d73cdc1fcc3f90d8212641998b1503e613ac58c848f160a07242a68d351bca15fc3e4484d9dfe34ca36bc6cb1ed11b0619981c91e6e0e3471b8b108b3317cc42643338666166445887090ace156481e87630e3a1b5c3e787c7123a1b023e7c7090ec61c7480c83c88daf0ccc1fc859909d622c438485670ab240f40f987630e3a233c360c3c90dae4d3a316c5f30831166645888a707f20ccc2cc838d11ae1b049a383f905ae1f3c24681c91a7e37bc3e4834b0f7a204470a881316f62c9c3168a9a8f9f2d0c5d687551a7e0d8410e86df8f921ef440886de8d830e344bb898f1a7e37bc3e4834b0d821f3a46bc499126e24d42138def06a62aba2ccc8b1114e0ccc1fc8599096222de4bb9093131d166634588d3116e027c2cc820f179d234e1a98dee8b330d84213821d0b22166424a86051dbd22de5589093151922c6453854d115b34fc3e487bd107922a632b912c914f0ccc453876724fe126424680fb185625ac71d83c8914f0ccc1fc854d039237946f7867302a60d2c1a988771d862bac445c2dd12e11ffe1d087fe90ef474455747ff871a475a3a4d261270d0cce2a683f90ffe1d24199483d8e2a0e84342929d052a4b241798383038e078406a8729055a1b8c10e883ba58247e2199c3a5125a24c40e48d3f1bca37bc1c686730f92054c1a583530f7a204470a8aa903c2087406a81b903fe262c7ef82dd10262e8c5bb8f2306862e9c1998b3c83730874498892d0372027c76f8b3d179e17841c38ba724760adc32292888fff1534573874989ee1d223e7c35312d11f0668683a719f51ece0ba90748eab0b746858aae87f30fe49d789b902ce0e941b2933b096e06043aa87b50f6627a23dac4b70e3a1b2c62b47b38ec631621fcc755074a4ebc3d987b507f227a23dad3af0f6634fc3e481c90eaa12044ec87b50f5e270c3808f490922274a3dac48113b2250c246885d13a51ece9d7854d13ca1ebc4e1909313d21d542ac87631bca054c38488d911ba0e946f7834b20fe26c491d86d78dae498439887388f5f4ebc2a68d3f0f921ef41c681c9074a37b40f089b120fe1ea606a93128eab0e3425b8f2d0eaa057c1aa88028eab1ea44f1474d80e600923a0c15f13711cc676c86451d791cb601e8c7101ed1c36157925505651b8e34380731c7d1b7e70a83328d831ef44088e150c591ad61a98e688ce70e3468246698f7a385445483708ccf429c55544ad871a12b21c3c387066519261758e6306e518b610e83328aff385441c8637239612e46fc4333a3060ccc7a044d98e3a2ed41e444d78876436a25ac57d0d5912ae5cb80b9095600ac5a88d3f1b0220641c681c9124a248c96a8f07161a2a945728427131212b616e8d04884f08741b081f31d86027c8b792a702de109a255c02b16a211fe2618b90884f337c95741b9852a05441b086d0817302e44ef812386aa37ba05cc02b16a102864579322805729a40158b750172048c050805108fd02860158b750172072436080a10172048c24b90330ce63a8c4358d810c92109a091c0b9005602840918b7509a621ac7c281b8824702e40158b750aa2) (ReplayFast.packedGroup 6 0xe646b093cd03da1b5a4cdcf3f13d125b658d89db13d607d44b6802b05d2266c648496d95e625045d88e17169125062aa821703ea12bc28585630736467414a836306fa25b44a049dd88ca40524edc96f039202247548b5a8a5b14b468649d782be00aa4eac37d029a42fa4e8c6fb0e022d224c2c08913092736044897e90830a541cd88b51aa614bc28e858f0d7a1b3c9658e6515aa05dc4208dd2938f46644e349c1969a121c5a549bf83a637324d9cba9162242bc59e4445846e11124d4c08916a9266e3658bb0930b42bc58f496f81122d724b6c2950b2e167435e86e9197e1a244b5c46d059925066958f6e926f02244e449359d8200aa496cb570c6e2d32492c21d12491d26342870f052a34f43a447558c9e1d5449647498e92353225cc4b9095524b63278d4c92531534061905b050103d607d855b01e9249e80582b6924b420491d49239a4615f464a466f807a3492298c5d50cdd11a62988468923b1dbc1df468d8b521a3248ac3a520fd085e0fa821691ff00b482648fb8882417a2a6c12b17f50c86190920a897b153425e48d38b5a32c2467c02b146519a62838668916f01249de44eb89d64dda048d2c9012118062758600915b0d848dd48a5a5923e1a44cc35d23e111a62928468878b13f41e2488b8ba23e0a443cc2f1e8a047c44c484d8aaa140c15b82af018e49a2420c4011b7120f635c8f5a8fff032493447c7916a0a5417888e305a51db60ea84351d2d15fe08e8be089871a141d084630b4e13c415081c1063a0df2258d1c7239a11fe3498d18821f0c9c6e840898112043c23f84b116ea20f4044810f08fe126425544b1891a12aa237d0af13210d964e189b9215e27aa091c6f31c79022623783650112048c6a587c711f511be23f8365091a02242378d4b09622132237c47f091a11bc04444138db64a621b2c365011211fc2098d3f0f8e1f245bd92d1164d104e0448365096211fc3e38b7916f649fc79f8b7c86cb104c261847f091a0d92221c57f17610d9623f8bad06ca2d0a209c4c301121db496a838d1a7e234c3e888c908863f2c58c841315e1110e5d788871566110c579476d8ffe11fa261c4b10111112e29e844b232911be2588914811311fc1d2808908de130c6a58499114911be044847f08de12644c785bf9e7e2642237c08908fe126493f898f12ee0d962379356811311fc281808906ca352c452848303e63a7444392d5188e237a1b2c0890eda048e23f836525a6054c0918de50aa2274a1b2c3a51a6237ba044c76d06ca02244c2898d131e15449a388a51e7e22dc44588ad1321022623f81f30b7e4b544698b1901122ac22dfc47f0aaa12540f98503039216fc0bc90a303760d2c399c38d1bd916fe23f855511f60a1c56d884c86cb1db423f891d06ca210409189ea86cb24742a983650e66248a1b2c47f123a0d94420888686cb23ec48e891508fe43041d283651a62248c2aa85bf03a6233c8648fe0919f18dc642476d88fe233c3b6848f1a9622923b6c8cf08fe140c1d2876d11fe26344c888df08ee19ac4c348cf88fe24942478f9b119e26344c79347114a3cfc685888b132222dc1a18968924b23fc09189429247245448e81232126270a48ec12313d1245609189e48e6737bc456873291ff123c23f45bf8e2a0e841c045218b7e1812130c17b04c10dfe1bf85209083154c0e483911c021b0c6e881531c91207e3e488411f851db674e848f03f1130e3b68f1088ff130c23f47af89fa2c8a23fc47f167a043c5c8881f0f5e352c71d8ba688ff130c23f48fba5aa2c1223fc47f0f5d20f63e3898888ff20f439f881f08fe352c44f8876907b130c23f8ba9103e352c5d38d3f0f921ef42a9883d15cd11fe087847e91df319458d481f8986207a45fcf0113d122ce737875e8bbf0dc42ef872491630b7472148ab87463432452d2d512e9227e2a3903e910f4b5458d487797523cfc5d34855879e0f4418048539c963afa426d2d5162920ee59e88299ac22ea240fc12313c51ebe96a8b108f5342bc5a247799e5630723aac2950e190fe61fc8ba48e87358457b47238d86355a374c29510751b366b08b3e8d830e8c358c38d1a190b5e2a382d68cd305dc130451d86fa214c1c144efa352118e371932a83b7134c0ed8aed08c621b40a9851d07a6385495a872288c7037469784d287cf0f9c26643f9961e41b459d43e5895e4afc30f42d78ae221b43de88391c2a0b5a1c5c80f0cd221b216bd1cb0d8618dc16b872486073d6445942d79bf23bcc1e988be83d70f9426641c58c6e1a5a0dfd08f15ea0f8a0dcc4f908c5043e16b81b9037e0724087838b05ba07ac0e28b4309262c8c2468d63164d07ae0df810f06060e2c16e82d7039206e457c8b15117a1eec409848d1609043e16b83f9037206fc181854d05ae23ec47f810f16320f245da8b1505ba4d6c16b410f87224e4c9ad811d05ba043c0f5438b85ae0e440e481bf0372153472191a31e1e041c06e8333965a11dc5934303837206fc16b838b07921ac4277839103920c0c19983a50dde3e146b083a31032351478186f9151a30741b08b4318860b742be8ce68d6313bc16b838b0aff35845a344ef837206fc16b838b079207242098bb50ce6072408c82dd0eaa4aec9e6865916f1104e0e49347279a13bc16e8b7b257619445d6438b9e7e0b5a181c2fd037e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c4707826f19f6099c4fc40cf8c9a3394064841d1a26108c68c85ab08f601cc20380a106d22f5c5ec80d5023a48a46498c3f0aea016c14a8cd705660ab405b828d0b8e010470787ed1b7233ec441861f04ce44e438780cf1a3d0326672864d01422f5c5ec849f185600f49cd80f70536324c93b85750cde07d468980c918121c3c42082dd14a2290c1ea8a66893f127c22e8ce50c9a028406a811d187e016c8288d1f052a335c15680b7227601043f880ab102e09f468c86911a8519366728c110c9a03ec615812112911936608896d18561acc2498c1112da30ac359840719ca02841b4864d12a6255c14a8cd712de0aac660825b005a261461f8fb51a26081439587d3000a363c6e149859a6e459483d496f9a3a18dc4ad8559231519363598ce5023e30fc23d864c8d67339405083690d661a2c4b78c3f023e0a5466b907b1b1e1fcc171825b049e09941348cc119a633ec68c8047273249724b7c6b309021932359c0a106d2127c22e86b312a6254414a8cd712de30fc0618fb501ee344c02283d5181226224b7c05320f602ec70146b399ca02841b4811f187e030c7da905101ee344c68f80471982096c10287d31b1e0a543598cd692db304467280a1024200a449fc369052a335c05b828d1b260382479c0d51a3a0adc22085e491c311043a2c41d1a2510be21787449157251c4c9807913e1225614a80a090b3347c421c2c3187d046e05a811b01c11b066d08d8f20f60a341478c3f000a161430b82391bfe347a2f2cd911a25176661f887919a514fe68f8cd30c22318202cc5d900b208e226ec4f909b9148e5e18c10895b047c256423384660aba256cc11014a12921b5c03d1a050286050836b14de0e8c24080730932324c51388e714a6297c4ac928314f615d43b043a38d820e8a1b5c36b0142324c29181f712b2124c24084ad14ae28ac5318a4907ee3c2a291c53f06d70284291848100e60e7c8238ce506d60efc1dd821903ea07dc1a5835d09263d3460885e504b609a466085c11a3117964a3899313ea210c4f845238bca288a050c0a10a4628e44d18d7d144d0e8e1d18b211a191ffe1028cc08a47148c33847eb94ea19ac52f467194fa12b66b08a26814319c40508a6f0ab2371c256436b90a6084c108836b11c112b653a87eb03a228e425689588fd725344798a1e8ce3148c05090e90a7f288c6b08a728a47467c050c523014225b40fa8c928a4702842918a6e8a671b2c690452394ea29ec2918dc70a7e120c5ea8a53144e297c0e889728a47148c39f8bd50a6628dc512895714a229dc0e883890e024a0c2a78a5d0d0e347c3388fc51e8622543e486170fd6216421682908a6714cc514895b0ffe28ea299c8ab127e14cc4a6493f91e614cc50f48ab944228bc4a987ff83a212b2291c7ff25c222aa050c523127e02824b6ca71149e288c2998a6c8be30b6c2f8493f927e1794514493f94ea294c2998a268e8b197c3a28d1c8a47148c49f8a7514f6289c4a0c7271bc2384a49fca211afa2672291c523146a2f545178a3b146e287c2a781d112e6120c5184841945e28ec51b88cf145a18dc1ea8d1d07da344a3ffca2f147628dc50f90b51479148e0fc8c92814321042918a2514a229dc0508a788a4724fc3ff854f0a4614cc5154841908228946b08a789083210449fca291ac229fa420c6370fff295c6b08a208e8b283c80983c88143153c45e80a08e870744936473b857e343238dcd93227518ae2d493808bbf11448ca45c98c561c6a0f1c1cb0aa63c641ca88c10f7a204470a85df03c512ae8be85030aaa1cea222c17d1fee485a1b2c03d1f790c0e1278cae845b439c181822c83db02245a8401783da005c579844503922af475483c8802f07b43ff8841127e005c3a187ff06ca210200bc4ab1e7e2c640c68f890ee233940af802b0a0646840a98dd122fa17241e680ad0aaa12bc2b1818d01120eec67d8385031e402460887d117ea107491688c9015202bc7ca86592032005c02e823b048630fc37c90b3211a334c3a284b1139524fe0f684451083210458d452d872614b249bccdf20ed21060f687ff175207244208eeb005521060ae818d108205945a448418a06155414a839b06fa21043b890c090830a544ea8c628fff07b44b7808915fe11160ae84aa86cb0e6c14a837d05d6237c222911c83db07b41b28ae68daf14b449b436586ca1ffc01581ed16221b5c5d447ff83da26cc1b281ed0ffe24fc387839b052a094c42085a10a3914b66f1852c927f2ea41cd829521760df441e8153095520f6283883c90831c3c2ae850710811c666dc80250e32480a41ec83d1cc924de6418cfb076a33d23ffc1ed13c512ae0e488f11f0a1eec7794365935207b60f6871d079212ac87487ff06c923c61cc8e748fff1dc487481c90e1e4e9c3ff89bd1f1226dc9e6893f03ee0f0a3ffc77121d215642b189350a0602b43d48c2b13a603744a144ab8e3a12ac1e447a9895e1ffa255c08915fe24dc285896f0f523c8447886d7095523c64b78985126e1ea44b783990a163a6c0e48f851cea1eec2888ef303c2054c14a80d509961cbc15947a9926e25bc3d481f313991ea64c287a9039202249e68b4c8f5315f49d341ed93b625b44cd81ed1e7e00ac58c86d7839223c20f6cf3f15e202b44c78555042e250436b81ed162d1b5e3d481ed8392) (ReplayFast.packedGroup 6 0x31c07b804905c6347c32f8d190d260c8c1258d370cdd25be1648c3e8cbf1a846b284a5187e101c69b42e39822096c5ef87d50fea1f4c6d0868f05c5186e2d685d3049621fc4408da10faa08e40008d28800744ec0018d2881f33304672803d0c6203542b4813912aa346412e896f240a03e466b80b312da347c34f8fbf094a197c5fc84070c3525be2b4813912aa346412e863101aa0aa466b896d1a3e1a7c62784a5187e101c20e80bb0c37344c8438cad10fa1f4c2a08d331b1e21b414888390c36111a4b6c9551a3216b412e896d080e107489c8d1311021f54843496d92aa3464348825d093a010c22e8d131a864a5c84349558d4e4f5a49fcc111a260c8c44248958d3e3efa442c02f0b5634dc6bb91388e573304608805319ca096c68983230e5516e66608ce50b761a9c45b865d1f7e344c3118d1f0b72335c6ea911a908316b412d802d0fb61f743c988631a6e44e461f872d1a3d17d666085ad1822339412d84a50d3e347c0138d13064644e444087d5040910b66608ce5116e344c2dc85690d4e1294203825b005a18c406a9119195a21f43e987db0a8234cc6d08d8f0f2621b469b8839187e111c396842d1a3e44ec8a085f519ad00e61ee803918c514c6121803d17ae2f6409c928b19ae14c468c825104ce334c67d805f0843082c055842124a114c630a81390846210c252849d237e017c34586a108ba30fc6698d1f1de22b3c298453f8ad20f1e672803d1a3a04e48878d130b624a2c66b83c7080e108c4208d19187e1a4c7788d850fda363c66988830fe6017c649913905c2383c68f82c70f810f1e09c8d1d094a127422e83c7187e4a4c345827d10861a8402f853e908700f409c915a9083347468c85a919ca1a4c02380c3025e03e41528cd70c2a210466982c91a3e1ab489c85d1094221fc22e93b69083174c2fc88630fcd1f660978eb70949186602384a50d1640ec9458cd68beb0aec66942e3a282334c064811f05c510f6014811b24e634da041c79301c20014041436d99ae02dc1b68c3f02661cb468f86910ba244ec3f688830be90db62d580b70e0610f42a1803517aa37143cd87970f06362c6c78e6707be0a4489d907b19a634cc30c8d1f10d60b1c42d836d1a191ace20388e10b6223ec326882b0e06047444780b7187e1acc66b47b19a3e210c66b473791a609743ed87dd0f3a218c6e29139187e347c099872d8d3e313a381c0351a920f72359c423058634643468d1e8cff09a444187912272020c69b8d1f00aa19be6ff8c3e8c9b00d422088fb1b1a03a230fcc2b19ca048401a8cc104b6081439587db000a450a2bcc2c31a3d15d605a8e6700ae3152258c1330155102627e840910ad0286660820511a6028224fc28d094911f689d8d1e885f30ac01a8ce5001215a4660842f0fb61e746e290c7187d10be10288d30486091468c8cd30b763a521ffcd1d0b62339401a80090ad212741e38c3f1b8a1e7c3c48e6b0cfe347a1e3c04100b63a3c13e80aa851b04f464941b98bb609f479c416d985600a467281211982096c2dc90a101d1033e0148121001215a42d8844101d21e6c3cb879f1b161e843c48fcf1cd6346468f86a1093611742368c3f00a602d408640cd84d2048488a8cd70052103c2d5913903ae2214669879326ca032615d8c3e8143091468c8d5119a5009e2e28fae801303246158027001203345064009804e30ac00480a1141a30440148119127d009e0048499085e009c00480cf1856036609b8c92819f009c066c0090232033a013c0271856032600480798276324a013c96d085d002605080c912aa033406c8c2b0012436c61f8c93004e11f40838a5a804f4e6c0d9902d03fd002606c8c2b019a33940648955149e304408f8c3f01863ed407b8d13001200340138045008e318c660825b040a1f643d88079148211f408b407980f20f544cf8a6502da141c26682fd21d60ffa06cc0cd0d1633940648955141a293c05080d50242036408e8c11192630fc02d81b9080e238420e84231a3a0a546898d190d3e335c15685ab1a3e44ec70785d10fda33ec44182670bf106e60648955149e0364066868b141a0284479849d0d4e1a7c22e8d191a3e0a5466b913b159e350a066c0c912aa33940508a6d09420b7451a873707363a0453940c98192252406480fb185619340378ce5023a324c61f85790aea016c2178493090203340d48ca91412281c50281b9141503360548f9d17ea344c9a58a0a81930a34249828d0d1603243268ce501420da41e38c2b21b600f43968c3f01ee090c14d80cd19ad0a3606489530c9a3394050836912ae25bc146889519ae0f1c61590db055630fc660907b0fda086c20e84231a2612c468c43c78c9a0324067c0cf01410a360508369052a335c0678c2b21b600f439682ab187e402c1218cc120f6344c6e78204819f0a5406a893f055a00d48878d128193193405080c9092612040678c2b21b600f461f80f70536324c93b866f1a2630240838a4b14b20f5451f40cf99ca032432680a101aa047414a8cd705660ab410480b70d4e1a7c8878d191a3e344c2d586172276174471283c70fda21ec3818f748193339432680a106d2032420e84231a2634640678c2b21b600f461f80f7002602cc14d8c9319ae0a343f6821b0f06399c669849f05563304258c25d0409127e68c8ce5055e)) (q (ReplayFast.packedGroup 6 0x9c420d8dca819f34740218c1119ca002421d84531a2616c406780d31a321a4c13483231c123f3a069cce51a3a020c68f84531a2600bc02385c122d6034c301824304e233ec669805501c2335c30a80f902da0b2c61f912310f21e34710416d99ca1f041dd8aca81f3046408f8fef187d0386063862905460b048de87c11595033e00484531a2616c40218c1119ca10ec1528cd70c2a033c68c8693104e3f3a067c043054a335c30a800901e2339460880831a3e114c689802f0b821a8406780e104863672070c043182233944a3827104f608746698cfb1296015407082cb187e448c43c83592775038667287c10776253a067cc11005e16c467280090876047c6498c3f0592334c02a824f019e101c24383dd105a1e54042818d03f5033e67280431822047c61f82c919a6176c35085c10c1209ec67d811f187e0cec1658d0c817f18542d887d30fb61f746c7882b0f122ef431083e10c7a0cfc05f80c10a961c0428f408388a6344c2d8843b1d9a22244468da11b1e362c8a08fcf19a63464138916b054a335c778826b187d010e60880090876010c22b816d08a2344a021cc1119ca330412d802d001210ec68e8beb0fb61e740218eab1855010e004843b19ca347466085b3182200b412d8beb0fba1e247668d1f0faa1fd43ed882b0fa6363c2298d13180a12dc0218083187e047c7788cd705821ac416f408399823394608825b150200b45f587d31b1e0b0c1648cd70502185405e828f15960b2c3a54043801210ec6728d1d198216cc016825b17d61f743c48ecd1a3e1f543fa82af01e20b0c61f811f052a0b0416f874b129900260708d190106010c02080cf0b8e33940048bd5221e344c2d580f9185600d40d18407036a22541188d1f048609bc13c86910ba217e46698cfb10fe22046d0882500b20f7c19f84f725ea34ca0dac1a3080e020c021910f1a26033c07c8c2b01c234642d58ce5001215a4153836c8347020c14680cf0086171c10a88951a3e33940418041046209bc66980e11a321a4413c824301f230ac0048569093a11740d191150aea335c61f8acd057e1f044a741a3801215a424e808300860104067821501f230ac8878d1301c234646728bd717aa2f6408e8c93187e11ac7ca81b5034613cc3738a051d4610244354215810600242b4849f019e020c02180f918560a9c66b80b7221e344c01a80e11a3200242b4868b0d3e347c89d87ef0fe21e7440b84411a86046422e849c81f30aac09c80fa81c3033c021808322c60aac61588f71a2600d4004856912aa108c08c842c819b1e6c10d80a0808733046728083019e00242b480f9185600cc0218407084634642d68736808733040048083019e03e4615803319ca15a40218d13014210bc3ed87d50d161a9c34f879d0fea346468f8dc504ba30fc099896d19ae324c15f82e1074a08043e040839822339410a8c2b024200a404180cd080e038468c82690bca30446728083042a30ac0148121019a038468c8269080e25240908029019e00242b482a7088210f466b8797187e02dc6c7872d08f903862038c2b019e339431880090bde1a9c20d87b91a26335c05b80e10f361e5c3ce8d8b1b1e1fe4883913b0b060f7c6998871113a1a54433882105c903366088ce5042a30ac0908029019e020c2e38d911a2610b468c83230b5619fc3cd8441112a347c34880cc88830a9c07080b719ad10b661580cf001215a435387b90936335c05b80e10f2e363c89d8d1f1b7a11b412182710bb1085604180cf055601e407d4083982210b410a840702323394660825b005a1104615861f1a26106c68c85ad11a619fc3ed879b010511066728cc104b600b40978c3f1a6e1e3c3ea844111fe3462220cce51982096c45b82051a2508562168c1119ca330401680cf001215a42208c2b042a346425088d2842b00242b480cf085a11046158c1119ca330412d802d0b761a9c2509113040a08542db8d1305fa34848058dd321ca003431a444182323044013812f187e11043958d188883014c0138d1319ca330412d86a70b72126c154845d040a335c3e980bb177110b66088ce51982033c0048569085a30ac09089490882101c30f8d13080e106c29f44418012254c2a180cf0c6215a44a884fd0ada129443686a70c9e20e470a8d1912b6103c6fc442d9822033c0048441080e33046728569085a14fe68c884111fd11060678009182215a421685f51a310b8e2208d130497106c6c840cf85c6033c1468c1083731a840dc40cf85c604641258c2b1a3a339429f80cf080e1934689841b1a3209a42f2c3ff087a30fa067c24b1856347406785e48a7f30ac0148d1d19ca330412d924109431f6c3ce811b187e0ffe09a8c9285c70b8c6088ce5049630ac68e80090ad2128415b910f1a261acc1ff84a489430b8c608824b1856347467280090ad22524503811d0882238461f8d13094a127447b8e8e85c7092c6158d1d19ca00a409089531292110447982b31a26101c20d8d190d2616a413481d712ae334c15e86ac8497092c06c824b007a339468e80090ad203ec07b80c7055e14c429f424b99ca3474608824b0cf2011c66b8079001215a407b80b3018630fc08f80531de21fbc6c787a30fe6043422e84a10d160b941d28246849701e46088d1d19ca330412d8bdf0fba218c3ed8793005a00242b480fb055e) (ReplayFast.packedGroup 6 0x219488c8205226a30446898581087623da1c7c27915990dee19c8e0c86f321e46d74133818e0a9482d40ff89fa2ff2050c13318ed016e68e8cd319ca028468c869304a203fc1bc804115020dec61582b3037230fc161805b1a3e101c470888a86f7339468c825101fe075c1bccce504a2347434980090112330454082b70c360b8420387f7237e1e0c7338c3e81ff3394608825100aa3474349862a8143334c05080fe85f710ec05f420b823e448a07fc0ff247e304207fc60d080e3474672800901fe2a04044820b05f60cfe68f824d8d1e05b2105cce51a3a3304157802d17be1f4c3ed8da10f26450469b885881ff0914127824d1982304467d85c1156e49146318d210c1a107c2128d13099a12e2050c68b19ca082c68c86ad0ba6094405080ff03ae30ac54082b305863a7c61f41d780720f1a07fcce504a200240448a81055e0b0c61f80f99b36399a050cce5041634641288d1d0b52174c3458c1101fe028408c849709223644689832303ad0286345820b1a32174c672825101fe30440508c2b024225a2050cce51a32094468e85a90ba61a2c0508407091217e433c8863067e335a050c04719ca34641288d1d0b52174c0508c3f1fde1f64152843b01f1028612880a10c3103fe6088d1d0b5233940048089198200b447f8a8101fe1f7415b811f10c630fc2fc8c9f0645082e67280090112082c1bc8c110d423394540868b0012022468f8423139630fc02d91bf00820ada1bcc68b02da0a363508d1e84173394122824f049a33046088cfb008217045ec8bd70846182c1468c9b041642320ebc02f03ad0dde6cd88688117022c4da436d951e02244fc43698402324a1b2c00901122b2a1acc5c11b49039e2d083d10dc6039a19fc6150fcd0a8e137826d05450c06078849a85f717046ce42a3a2da0eea099c133186109ae1bd86bf05f509661b2828884631adc1bc85c8842b01045db41cda14e27f20d1c1171b56018e031811682db366c8a04133823e2f9a072c05f007a04e4210400181ca22244468da1043608145f58ccf000244ca073c3cf060103962d98ecc819b103c44240b385720eea055c13b1919028621d84530fc2344a021c4071b1623ec20d8d12806735446084009806602842e3804300820834004845718561144689803519ca10ec0598d1f0d3e18740da8d190b56033466b80b701ce1c0c3cd8797080e1e0c6c7886706d202ac6698e67187e04cc2368f9500e6128c9f083a30596214a055c041041a017c13785e701560b1c23c9048819b010c05080b31a3e06d468c80330b8e0104004845718561144689803519ca0a9c1618231187e09bc6e28e3519a502ce01980a10b8e010c020800908ae30ac2288d13006a11542268ce508762f5c5ec80cd19ae188c63482a71a3208c4348824304f205b41bb82a3057e02cc61f811d1121033605b871b01cd0286019800908ae30ac2288d130086339406680a11a3e00cc004845718561144689803519ca10ec6e280e7187e02dc07240a18066002422b8cc11856114468980350086339421d80a10fa61f6c6d0879d1b8a039c61f8005016e335c15d8cd3048a44ca072c2c319ad029e2a68c3e806734740d18d190b52339434980330086002421d80391856039468f80a719a609442e9803b19ae0b0c61f81b9823a4422072cd1d0012010c01981a3007230ac0dc8ce51a321a4c21d86110ba21a34444888f0f1236846c788610f3a1fec0728cd304a2399c6ef866d05c230fc66b838f0e75039602080090876017c137805b015630fc08c80b501c906e60218ce50d661d1201ccd1d1a3210ec22980390b523394349843b014e334c12885d30076335c15281af04f22a020d7c2a5058205b2053c05f04de457a01ccd131a3a34646728d1f0072334c12885d10b521a4c34685f7111900e609c80411a3a339402f826f0156029c20385a911161a34133888d19f6362c0d78038834700cc02181b51a3e3474672868f034630ac021803304fa170402080090876108c0dc8cd30baa016c61f80b5023a3664072824d0f3e33ec3c48ab71d9a16bc690405b80b612c20dcc42300be178405584910c11068e0218033034606d621181b8834700cc0219163054a09f40219157108503e666b803b8c2a41043f340339a3a33946608009087600ec615803319a6068c68c869304ba1f5c30886151a3e0af466b4033806633942d98009087609145f587d30fb61f746c7879d0f12284c07c41a39aa2010a07ccdc51d9a1ec201dcd1d19ca33042d98043001210ec2298d13007602fc68c869304ba2fac3ee878910c6138205fccc10076347467285b317aa17bc0678cd3048a2fac43e82590fa61f7427c8da10f123b3468f80f919ae0abc540805904fe02fc67d40f980de2f541618c3f226a01642eb841710ae20ba070c2c11a19033e02f82771085010e06780431822038467240e9858e4122070c0090876114422b8d13185600bc09080e90f361e5c3ce87831b161e446c787f91f9e346407c8cd300aa093c8a08d1f01c2335c8838585047103e635385e104e236fa067c04318223394004843b1a3a033c6158029024203a43cd87970f3e1e743c187911b1e1e243fc8a1319ae10ec0698d1f01c3048401482c3187e014c05a82bd19a6093c71c807f05be07341aa873281a73b348a0868d0b62334c68c8d130bc2))) (q (q (ReplayFast.packedGroup 6 0x415e8d1f0d1e00e454082b701aa010c553800919ca2a042d982bd1a3e1844347808905c218e414a87f71516086c7fe80372251010e68e8ce50b660af468f868f00120224021403980723302021c6ad057622dc0678c3f1a26304408f8f908073016c67240338012022468e800119ae185401c868b00663394349868f1a32347c0da827106b20b246088407083630fc0298d131de2082c08f85b1005e1fb41328d8b0f2223ec1ef8e4d010100ce01c8009011234740008cc119ca0abc349868f1596346468f80a71502096c01940398002016401c824300f209bc1368c110776010c1628c3e80f300e412180591a3a335c0048089000233042d98ce5000601e468f40a784ea029a001c2e10fee1fcc10d8d8f000501e603c8273014f0b1c1dd407984863044021896e807b1fdc10d911a8073335c00480891a3a000403c8ce5014e0acc01c82c9187e3bc40708d8f1a321fcc17082e504ce09a408c8cfb182200f464940398002347466b807919ca029c15980390c2a0824004808917aa347c0708d190b52174406c8aa711da18e417087f70fe61fd4441887b10c21b0443285f90dfa350c0e58ecd09fa3e5a06ccce517b22f5c000826704d233ec60880d900bf017c0d3912681b3000406c821481c3000403c8039017f178486f40a79b122a0468980a7010745ac8b48d190b1609a4291403999ca01e402c8cd70012022468e8001017e0acc04182c9187e3bc46c787f305c20b9408f8c110d4200e2041c2b319ca1ab404180cf19f60eec60882c504ca010c61f40bf99ca347430a80090112362468985b1017e0b2461f8ef10efe1fc46c78c2b0f121fcc31d82e50876046407d40bf9b12344c68e86ad22d6029e3bf8c2a80f300046608ce5055e2a0402dc25b04ba01e202cc00100b6090c02c827104de30440218c3f0592347468c85a919ca090c00480891a3e174471682e080b7335c00480891a3a000402c8ce515960acc02d82c9187e3bc46c787f305c20b9408f8c11036a00e601c853080b700240448acb0566339466b8d1d00b6046417287f31b1e3bc40978c3e80b70024044800100b22b2c66b82b300b633ec0418ce517b22f5c4be8c93040608040d281b7182217a408f8065187d020e68f82b319ca34745ec8bd70d5a17842e080e51822456404189af0c7d016e004808919ca000402d8a8f04ce099403cc0331a31016e68f804719ca347400086ad019e30441328083207601e476d8c3e80b3002404482af159500f60d98f4e807707f4646400180b6090c0048d1d19a602240008ce5007600f461580591a321a4c07c8c3f014e0e3c14740599a3a3394615824300b230fc053827b1599029e68e8ce5185600240448cc124820b0c3ea8d1f0fea1a3c1704059840e00240448bd50486015c05a8db50fee1fcc10d87830f22490489a80591982161c2eb81c904fa09ec6088cfb0052332c19c877d0322063c3c287aa807b3394004808919a6347412180a71a321a4c05f8c3f007a04cc09582c3067e304201ecd1919a6090c6608285050604ac01e83630c36101c7ca40bf8012022407c40a7818e339468e8243014e1a3c68f82c3187e02fc13d81ae817f339445b8d130012022466082050faa1fd464982df0276047c6088d67017d029e672824301c230fc1d18c1104fe2b3201dcce50012022468e805b0486335c30a803b185602dc88391212216363c66081210fe63044170827d08fd00ee66b8ce5001202246698d1d00b6090c0538d190ba616a4349828d01f200ec60884d7187d029e05382af19a6339400080090112347402d824304fa09ec60883bb0086093461f82cb1a3d029e67280090112334c68e805b048603f468c8693051a03e40538c1081fb335c672800119a6347402d80fd0d161a3c68f88b71a2606e461f80c3025e11b47c58929215202f20dcccd70486010c43c8c110fa609f43ff40fd8c2a0024044824305c203843fb87f30fea30fc10d87831b1e21942a680c3052230440028bdf047233042c08047087603f2000ccd31a3a000468c8ce50d26075c61581b9187e3ad4649428f837230fc0048089182205b42bc41d78002016c121828f03ae0a3c0008d191a3a339434980090112334c02d8243050603e461f812b06d10a3e0008d191a3a339434985a919a6016c1218c1100aa4e02146cd1d19ca1a4c004808906ed010e67280090112347466b861504150006004808900b6090c672800118562b2c15b827d1822048402187f705bd010e004808919ca334c68e80011856016c1218acb056e09f4608824d1a3e176c13d80430d4235ca000cce5001202246698d1d00b6090c000868b0d1e347c2ed88b71a2616c4146827d04f630446b98cfb00aa00bc20382fb187e04bc1618c4f19ae10ec30a83dd104620ac4168d8f111e1e54147863d27720cec1bd42fb805e047c6b88d36851b22dc6898ce50012022402d82431982081456587d5055e1fd41618c3f05be324c08c811f0406304417d84ac800300240448cd300022d5c13e8c110486339400480891a3a093414640019a3a334c67280e1187e0024044824319822b2c15783a31822436c21d82c31a3e22dc00043a380120224126857881c3002404482430746330413e827b182233ec81d811f19ae0b9c3fb87832282347c19d80e08747002404485b305c21fdc3fa821b0f06) (ReplayFast.packedGroup 6 0xdc2e380f908ba01e43444081804234646728c11187e047c029824300120224669802d8ba6034a010cc3f04863044010804704e2000401b86230b7600b422b82a90cb900b6660802d19ca047c0298009011230ac05a8db502661fdc3fa845d0f221e64064914b01c5011e6728c3f1a3e304408f805300120224669803d8baa034a010cc11187e090c0108cd304e20af401bccc119ca047c004808919ae448c16f85830079008661f8ce50bb600042dd8c11018e1812001cc1100023394023800304d21a9c68c40038102011c3458ce5004230440048089000200dc61f82c91a3e021408c81211856115c64780fb0d4e33041548d190b5a000c66b408581660b2468f868b026a0aec00489670a8e15c443688390f7a33940008cd7222a30ac0f08457191e03ec28d8f1712c500de04080470d16339460880090112000408f80cf1a3e036417387f7043600dc68c893f02da0a9c6c44081808e1a2c6728c110012022400082430102021468f80a7023204846158457193e03ec3538d1305520aac68c85ab19ae000c66040a780420204023868b1822029c0c88d18810b020416480208103090c023868b19ca008460880090112000461f811f010234640428d1f127e114417380d90fee086c3c880e1198200b44698d371856101c01340e18c461714228826d009e0a9c7e48d9107864d243308d4b092e07ea042cc3f19ca047c07480818486000434d80e11a3d011e67280211822021468c8269008e02041648d1f0d222aba040c04719ca30440428d1904d200840048089000230fc08f80811a3e1a4449f82e70fee086c06c845101cb05fc000408199ca047c0298269001202242f382bd058e335c05d80e519ca00240448001191e00e4615845d01f9011e00080210286339460880851a3200240d28119024230ac64980c308ae327c04080f715a63f0402391810a1a141449a90e0834b33941648d1f0d22064667282690012022416282e707761fdc136821b02d9050e6728c11010a34641348c3f0286347c49f8ce5023e09a400480890d220b9c3fb821b0002114406c817f8f7205b647f8cc0828733946088c3f023e02140748020826702d407ec22f1b6903e667280090112335c05d810d0f4236ba074cce51a3209a400480890546039666087e911fd021601080010bc216ec12a8021010a3042053c0a7004102162f08085187e0194053c275058a0eea042c0a71a3e00042dd85e119ca0024044811f01c2021430440e184ea0eec15c80d999ca0024044912f19ad029e00080a71bb90086010868b19a63044004808919ca093c06c816d1a3d036601080cf8d3e000201bc6a7000100866698c1100120224672824f0042347c2ea91410fca1e4c01b8d190d2205b201bcce5049e015400480890002034c08c81211856115c017402199a600dc0678c1119ca008468c85d3049e015400480890002034c08c8121227a30aa069cdb1047100860108000819f3044672824f0012022461f811f01a634640678d1f1b624502069cce51822047c1278009011236c473340cf958a0002063c11f049e002404480859ae2032201bc001018e090c6698c11010a3464142803719ca30ac0908009011236c4434408599ca015400080211a3e45043f28da10f261fcc004808919ca033c1218001005e115c8a48c2a805f1294203841b1a2600bc042818d0c8d033e121811905bd008630e846d0bb6008434440c9880e106c69b802f1a25031e61f80c719a63394608811f00023c4c12180550012022406485db0c0a101c20d8d13005e381a064cc3f19a6339408f8055001202240008d1f05a20b548a09173070a0e7c3f28da118561e4c3d187f3016a332c08682e71e0219ac5d440c799a63394608811f0486000468c8285006e30ac06385eb0f72114419140c7801202241bc8cd681670b141df408389ca2fba040c457094901e62f3820f0d0e03a202dc6870596412202ccb57011229d2021cb55011229ba010c39f077e0eec3438073233e16ec4298ac521de001c92c802102fd00e630e820d0b8e412201bd0612072323a019c6550e6100060008033057a00dc0008039006609b40598037000200e41388d191a3e347430880330d5a16a4672869301920024044890b121a243c1388d191a3e17441378c1104863394107811f127e0b9c2e6823d05721fdc3ae8d0d10f62d641ca86af1c3a2c7201cc00100660af40008033019200cc00082b91a3a0004019803719ca347c3478009011200e402c82a51856047417287f70ffa010c6898d9f009e34341dd8cbb064a0c646908c6319e60e4c0a1405999ca002404482bb1b1230fc6898043185604cc063916b22d2020c68c858d127e260468440438b621a3c08e8e6b1b460b9201cc2bd06ca0a946158009011234746728d1f0d1e00e454782bb187e047417287f510ca02fc68c82690d1a304421d88e111e500e668e8ce51a3e1a3c00480890d5a0aec61f8acb054a30ac08e82e50fee1fd43c188651aa23044069843b05c500de0198001057a00e401b8cc11a3a339401980011a3e1a3c1218ce50012022415c82e107761fdc139821b17be304201cc03300020af400480891a3a339456580330002347c347803905720a549d48d0c807334746728d1f0d1e00dc1218cc10012022400086ad04ee30446e48bde806f330468e8ce50066)) (q (ReplayFast.packedGroup 6 0x8a437186e8806b00ac0e48369006a0d94046815106be13dc4c888d126821c5404d8f710202043445688a50312024c8cd410d86d20d9401a8991005634cc0e4868509ee4d042a3808d06be21b42fe8213077606144b888b5052a1ba417983d70dc50236699886d0f7a4bf44a1403586d20f041b48365005600d41a58d3310d620146c081c909ee07a47b89063070a040446c89eb11ba1a144d888b525be1f1c17582f3046e19943438439068a276426d89d2806b0da41b28223048600ac699886f1cee21b42fe87bd10d636040e484f7094e07a47b88385011a1c5411f822f02be19d49cb84bd20c606549d28035016a16d419e821b26ca1e343c787a1104a043419f83dc845f459c46e89b1052a1b42046c22321de47bc8b3802b1a6621b42fe84f70a8e15a43ba893b13d61c3c117808c844700ac1bf809b1566088c4f5437f805634cc4358d81039207a41c283b9205a15a41bd8d3310d636040e484f71ee204040f4838510da1ef41bf92fd13590dfe111808911ba30b48b387c725be22d43a7915f05e6118c87a822922ee42da111c35720c50106020803f066d023604691670e1e43d41bf82b10702088c6dc437f81120bc495e9313185902361cd833123b20cdc17982f104462294839808d047613ac16a82cd0bb6405a1bdc7752059084e109820d05610da61b5802b03920dec015836906fe0724472884f15f10dfe1b4837912ee00ac0e4835386be0d4a1bdd3410c850de61b481c9005637c44e14377a06a38da1b8c1f107850dae1b4836b00550c8e42f832307b50dae27b91ad1691099620c8ce904ca33f21b4d02500550d96822802a86a738dc1c290fe867f3bcc7cb433b82a644a219cc50705de1ecc86c407b80f618b20edc54703b50c8e0ac92ce8333066415b43079e322ec217dc5690eea000a17ac2e505ea1bdc35e832e85cf084c2c9820d0b461b7419742e58b2e20c487d42e389ca1bcc6eb4289876e0a2214dc29b10150b86743886d0f7a31944498b448597364449342c78a523a0a162c6db066d0aee34e927d0ced0aa66c4891a816f151c3808e8710da385439287bd10d6203c27f820502a606d436192b103960224154833105d60dcc05b8e63177a10fc6c780e30fe60b945e3425f84be25da154c4ff0a8e072c3808d5d266e3a1c10292b10d8621ac436815301ae0cc44078e1505d61c943318372854f2304151c7bd102238541264293847a0af4459428f8db605ec19b428d85b60c12143cf1912ed038e2a980e280bf0d8c02f4285a45a3a8208dc0290235033613480cc850714ac234412b82560daa013c459004d09fe08388a084fb1554143427785fa1ed20cfc03f033d09d62de854884e70d748ed42678aaa3dba131c753265103a604480e8845f1b0c36c822e84bf4f2c5464255844e0cdc02282ac849b1bec0e591831bce4c8c1b882eb0d8618c414585fe848f1dd464942398eea0efa117c6750055086e253815f097a215c2058194842b38ac78c41ef89f21bbc25381ef1ecd083e0448a26841745e44e14207a2f226620f7c4a703a213e41fb88350a3e1f2c22f81ee840b4dbc7b642039e7e289a100c68721ad07ae0e58701071621aa0ebc4fd0bc506e636f8fc4836f0e4c7a141b58a8a37da0d7c3cb0952038a016cd331d4600b2099c179026506160a981791e76061401541a7a08e020c2939190834b14141f341918a9e25ca0bfcc7d010505b60e483931c6d020e33e839f1fa61da433e9047073e40dc42985270105058636d81438a0a07aa099c55b07d103f670b89c280a7268c1a8805281f33cc453d40e986a627ea072c3a11f71038e38081cb10b503862bf8bdc811712dc044815f011503661fb91d281a7022452940cf81122912064ca7b01122d6a063c08905bd02a61838d831be901865fa908f00bb02a402e80611add02ee28888f081733cfc5ae40b3a0ba204a053caff069e2a42042ca7d072e289a040c4651e4901e603e8a9280b72f9463d826318cd01561f5876d0049014e50c8a7b134605843da40479146269201ec37f1f6100e60af90c31d3100de6b08998805f0f4c41c8e151bf100b6591908f1669008611d92e880133f145a440058172233a000c003004200146728003182200240448001005a334c1648d1f005e34641348691151d00be0008005005a097c669402d800600146088ce5049e0004004808907fe2582000c00519ca000c60880090112000461f8053005a00bc68c8269151e1a4468f861d057a179c01b85c7191e01e4615868908ba04ca017c02d000a3774000402d982230fc0298ce500120224669824f005e00b468c402f98223394669824f000a00045628046800b000c00280218232091a002c02119ca000c004808900720b2468f80051a321a441ff897c800b008401c82bb007209c401080010592347c1218ce500063044004808919ae4df489882df025e115c00287f70f2200ba01cc24319ca30446698055007234642e980090112034a01ccc1119a601540008f130042090c67280030012022401c803d1a3d00e630e85db08da0b0c34482cb00b600e4466812f26f900860108d1919ca304461f811f0486000c00480890002020468f8691127e17445a982e708a21fdc3f9821b1b1e21840728cd70c2e02ec1498f1f0cd902060408c11187e0af42f380010c3a339408f80530486) (q (ReplayFast.packedGroup 6 0x151c0178a8d06ba2d0c4848905022a2cb434382d305aa0a6414b8031047a3b8a08ac21d22de10ac9088f1701aa0a6414b921b1dc20b1432d402f8c6e38542a393171b5a2c8c282802e816f040c29681031e3a00b408a8fe7016e27aa08acf1d16f901ee1db80028063087411d8ee1066d00be39086c302a600bc266402d805a045410c8031006a156c2e5886d17821ef4083839f1e764dcc0a9868705c61d7a016c133168e04cc01a807b005a3e6c78f803501062ec2099c07b006a00b47cd80350ab63ba43618c01026501ee03d8205168d01ee018802d00f6055e01a89090267020c081407b8ad204640fd8f1f19261da40c2402d805a2d1c016803502ae05e484781d716dd00b601880350ab6055c283813306be3ba40bc84c91f361b0c36991dd07a606d40818035211e2d0c591802d09fa21ac4378d81107e20cc7b88fd9201201ec0808b2d070a1b8c546843305aa0b4c23984ed052506d67af88b91cae172a0abc031023215a40fd815713863a1c780886f070a39dc0b1d1ef04bd055e0ab8569006204640fd839f2171055e2b48031023207ec12341559e7e2712018c035006204540aa8f9b0105055608a80310ad21da46498003027a07ea018c43b0a8e0724018815512ee241c48181f109162c8c27e8e8910da2f045fe87bd070a11e4596919715f23cec0f0816302ae09fa0aac155131e122c5e68b6e82ab00d4283855b037e06d427e815503d7385c5804155a1323ba2018c15512ee270c23c8b2d0392240c483803082cf45bc770403189fe3dc4743886d0f7a10ec2a38f3b006207820aac167042605544f48c651631055601a81bf02aa151c744839303d505560aa8982842707244f282e11629059e0b38205872622fa0b3c1671f46250a0b3c1c9006a06fc296816684070e4c36b41678e0205540b387010876055427e933f040a21ac4368153101e1ef470a86490661055621d89cf1232245c23c84ff25622d8c1028f71006300c40aa827e836b4cdc3918204830b3e8c4f541678d8613f40da4115806a151c08a8bb1169206fc5018b70822b3c7c0818b46820b1f3474340e78e1e41e201ac0d7022a1dbc01a8119005613dc2b48009233e0414659902d03f606cc0d580e702ce0612073d30318a204845f14009805613dc2a380350ade21ac6c0811501ae04642b4919f01ce1f7c00440e78ede40b40738cb2822b00ac27b80350a8e15bc0e4886b01ae467c08a82130436059c44b8d5f0d86080c387919f198e082210dc02b01ae04548cf84f70309084e8d28b1b03533c7c57c411581ae041404d802b09ee151c08a87df175d0456082839b005613dc01a85470ade086c06b870f013604640ca835f04120c4414a9079251e0eec08a81970e5e195412a8da9261a4c4c156831f0fbe2df455980dd035108263ef8af2822b0e6c08a42039f0a2df20d4c2db18350456965865922fd041606b919f06d5035e01591a501ae041408a87150056151c01a81c9073606a43438fed0de62b040d7c2950a3906a627b856f0e2a0e6c4358d8103520a5428e86f3265e2c220d4d0151575045601584f7030a041606b8115020a088c01584f71ee204040b68af0822b041401584f7235a2ec2082c0d7020a40cc082822306be035c01584f70a8e0e6c81682530fbe3dc40808af3052a0c4416982f30575041611180d7005613dc08281151ee204040b68aea822b00d401581c909ee151c2b7886b1b0204547b89015020205640b6c39d2592024c34287150ace05441af929d077641e48ce8295011a14d416682d302ea06a40d6831f0e9e229480e8cbe82b32b5c1948ade811b1a141ce92c9253a0eec14a808c824f15a41bd411589ee151c2b7886d1072037431b8fe909ee151c2b7886d1c2a037431b84492116357a082c0d704460e6c2b4835f0eea0eea06dc2db024d035e06b816d15f1035e06b816d168d035e111835f005600d406d80d723d6040e1018b4881b700ac01a822306be035c5a1835f005600d40e480db073e13dc2a3856f10de21b406b8ac9039217f410988331c2a20e44358d810232129c2b48907120624247b89015020204140818b2d0d0e0b54169829702b2100c382847308ea045427184ed07ea01ac59187b30ebe215c10e80250df21bac37882b1028243e41fa8fcd251a01bc20a83d90d861c7c319832282b310a42198eb3164d036e2b4877506ed035e27b85470ade21b43de81c901b63854435883f101e36042539355040a1c040d78d5d1ffe419c36186c70d8a054c0ac86ff01ae0cc4175837304120a443f687ef0f0221ec21883fb1ea505b60b6802a844700ac27b80351a66086c1bc89b90a8e00ac27b80351a6621ac6c0821b0392088c117835d067e0e7434290150dd21a1c4ec433f89ee0652117c0350ad204640864223805613dc01a8d331362086e4378e7710da1ef44358d810392057c7b99335272d04360fd919c806b00ac8d2803512ea00ac8d2810d005600d41b484f7043640cc58d421b8e7e0612086c02b234a04320cac7df13d504360158d3310da1ef479d810d02a6025c01a81f1162a2a1456080a3160217cc7694185a35a2c6a086c02b203600ac01a874081cf0d7c0fd403580560da401a80e7206613dc8d6899081cf00d41b49033005607241a9802b1a6621b43de836525fa27aa049c59101cd023617982f9043a) (ReplayFast.packedGroup 6 0x1b20cac1c906c60654003406d834a01b41b18007035e1c540dac29520f226fc1be406d83924b240d2854706c6001c1ae80bd035e1c540d384e309ce13d499f886d0f7a06d41368279043e111426783cd052a0e0c6dc806d02023dc20dac1e101aa41da0d7c1c9032b065427f89e91d5227aa0cac547267e21b43de8ca50329069e85f8db3217906961cd8185817a1574387836306ba06144398d4d198e069488b80d0834b1c3c0d28445008a41da0d2c55d1a9a259483b41858e1e1b3c0d7417fa4d203120b5cd9f24864804264800d21d63b420b1c5071b3e4ed42668ed102ee1f8c69541618a0e14bc14a90bb06fa055c0a686b921d6477c38684c903a60ab422c83e482af42ec28393b51cca367c0268fad055a055c1574093a61a0f92025c02f0736024c017804b006200d42b483bb077207ec09bc29502d60df409b832101a104de83b90b7026e1a92068d0bb043e4bcc7fb8fac812700bc1cd802f009600c401a856925920ee40fd8295090a0df403980930e1a1ae47f9864081270a541be90bb259201547d68f350296058202ac2952176024a025c02f006200d42b480d1073a058c1dc81fb073a4b2438a829520f201ac1be81d503a646c48348fed0d02059c025805482cf0c8435c860080ab0e7438a907903a60a541be91b11fda1a0496481d500d641a485d86850ace133c85f851d0a0a163c6bf8d73222208ec02a4163805e15a4086802f01a200c401a839d25921c5414a907900d642ec1be81d321d6024c025cf35088a012c49b4093899e367c04941619b72337c093ce5f20ed0346093802e80630264018802f2066058a04cc03101a200d4017807b86be05e48ee8507073640b414a8311251e0f041798ee909920aec8bf832105a619447da82ac8063034401a802f0ad205840b383c1073a0d7c0bc91dd02a200c403d82ef09e23fb434390a880f71c5404c808f014a22942c883cf0b420f440398f9b0dc6432a018c68506be05e48ee850700f600c436986db08c613c40e09155178638ca0b3c16102c73cfc5794031866e00c4198416181a200bc01a856900c901ee30686070b1601ea032c35f02f2477428384af07360c441dd928f07820bcc7749191203e1dd48bf832109861a1461a88a9189a01920a1c39b052a0c44947831d06360c6473284cf055e0ab4282802681a3034400c802f206603fe79f89ea81a3050c0688019005e072401a85691d0a1d441c2810125920a5418880ff05a60bcc0fd82bb215903460688143803200bc819854701f713fc10440d1803200bc2b480498736094c816919d052a0c440fd848505e601cc15d87c6803315a400c81fb005e00d42a38143069601240688569006a00bc00c81fb028601244d88569006a00bc00c81fb028601241a587511cf604040a980fb05f6058419490a882c315a425240fb8ad207ec01a92b901f6221c4b84049873614dc14a8311251e0c7418d8319099e08e473282ad055e012438a84df02af116498641438ad200640fd8133a33a00ba096c35719050066017839b0031045696492da80f7181c6ed8142803300641a5802f006a151c07f807b01a301bc7a889b080f715a400c835d01a2183403d8003060a0edc5f38c8b04d226b203dc5690392151c2b5875110da04043de807b1cb9034601a802f003203fc17d89b1259201ac38a8567006a03fc1a587511cf604040a980d1027e0edc0b08cda81a3423c11f8505046a03444528ed1063a069207fc311251e0c7418d83190127133c7329077216e171428292ea80cb0ab415b829d0cb5006601780350ad20e6c129902d07721dd400c80650da646a2032c25300d61a141cd8065053e0a842d386db044a059c8ec406580d61c5411f8685095e42ec61a906909d601941678281044a1b8a032c23b04e23b8401283371c8a350200cc5690eea01ac08a871500ca0a8400c8ed101263fb495086e30db60cc419781531b1204cc195409389ca3af436d80fe80d701cc0898092803315a43ba811500ca006417982a10d0a169c36d812d00d504ce27a92c4825b0bcc34282a10b4e1b6c14f8715047e00c411584e309ce0094839813d00d900661508685057a0904995801909ca3af436d803100d70cdc0a98a811b5a26c2032c5690eea1c5411f8685095e42ec1be8c3505e60aa403282cd059e044408986e3051e1d32032c5690eea159c257806b0482019403482d30cca1d3c3718cbf1b821b6c27a860d066e3db426088710b9e22743188d750d2a2baa08ac685022a1f1c3748855025a4c4a08ad29d020b0bcc371813b0e5103fe9bd832e80630c7c9d9402f805a00c40178204805b00c40e5802f005a2dec1c98fc501fe1f245b787bd10262bc4051898e80632d1c017c105006200bc0168e1703922c145768393158225d407f80a303d50416018802f1c2e3e8c4dc40b791de27aa018c157005a00d40188507164e0b5c5a14031805e072457c8105138500be22d8035005e00c40d38102806300bc1af802d020600c40e485470ad22d0c31b90e3178221ac43681011b0220e40f4838521fe25dc06e9015088e2cb42148200806300b4593402f805a00d42b480b7005e00c43b48c9302fe07ea018cfa313a63f9c4f2402f82ae270c574886d005a2c9c4378e7710d6360405b8f011ee604041c28569005e07ec0b1402f95922d0c41c802d006a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd404186410452123425a82b7055e066413a8045001a09ac19a4109802a19c409781090ee606942408073073e124c823867d0b120efc30987130e223f4c37a8ebd0c82123411484b5056e018c31f925c821300540848a27040a0e7c10bcd6114f908164ac8a7505b6434a0e7c39505b631e20dec93d05b626820d2c12f048606f43b981a4837b04bc0848243034b0d9c8c4802b05d228642998a7a8213005451381a5021225620d2c12f0ed60ecc670839514f904be09781a5030906d637688c2830b00541a58b3d030a2ea20d2c1bd06be04bc0da81a4837b04bc10c9047034904be00a812f06be00bc02f41b5873e1da40fd83be808f29fc0238a1a830b0e5436b41639332253451484ff279639e47b6412f825e00bc1a58a7b005e050e86a8234825f090c1b3812f076e06cc001412f805e256410c904718ee042616d8a7480bf29ec2a28163134500863b881f7077d00561cd801500421c3c0da4021873600546a98f2903a622d414a870f00264b2402f802102120d9c179831920ee03bc09582cd022601cc471412b977e43c2084c0151aa63ca432282c70ee20edc0e982950e1e004c9648cc700be014404d802106be028c28e802707da165c2d086e90d123b2c92b90cd05560814015860d030901b6077817d12c9009e3878cc70aba4ed42658d4d004e013602682ca80bf017c00a806d0ab21dc4084887280db0e6c00a806d00be026c010834b116a050c17589fb006a1314556406d80be01b4084c31d062101b61cd805f0286017c1af81fb077e00543878013198e00840158d53052a22d4794899506320ab41f98c4d030a458456291f880c7091412d82490605017e00a870f013600841cd8d53052a22d40da85290a3a1d5466385970b3a1ba4344896b22be4d3431f8e0a80b732ec0cc401580b60e6c129829506fa017c1cd829506fa094c02d802100da06f41798319055a0abc031810900420e6c0de829506fa0bc418c82ad00b6094c03682f3055e018c06181cf0cca008400a806d1566237c4fd401587360a541be825300b6005402fc1f70932097c64c805f05e20c6447187c7055e4b7c30e85e709061a2202fc05b07360a5424c81f7015a0df42b1802106ce4c7c285848f00be04bc4048e0b118a388a00ac39b052a0df4129805b004201b400a81bd05e20bcc18c82ad055e018c061812b042e04240e74217859247820e7c2950dd247e42ca81cf177d06f600a822e8213030c328863f0902045a031c2d300c6192c33b406385a60b342f3861d22be1a2423b863e802b0e6c14a837d2176016c2b1802106be07d4285821704564c7c0b0805f002a11dc23686e923f2162c2ca934d0465005608b8063224a00540de405f86be0b4c16685e700be457c65f80151fc501b61cd82952176094c02d80210e2a1dac34281091eee3e3c3ad801306ce01cc37986810dc60774036872884bf0e743b583be84bb00ac0c08ffa848b096c5fb824517fd096e60382491969091e228837484830e644ae422b83aa08aa11ec56308f6119a115c01b053507ae27d84be82c7403c4ac405b80b60a540b1822b07360df41a5823d002e050c18c802b055a03540f5423d80b60a540b1822b06be005a115c39b06fa0bac5398a71069608920b1c05b0456035c0b18143045d058e0a1839b052a0df485d802102c620f415781ab24320efc2cb87750d3a1ba211cca7f22f2269211ac22514f908be010836684570e6c14a837d05d6016c1a5822b098a29fa115c39b14fa0a541be82eb044b0e648378e90844745e44d1421b93fe45e44c94213955a27dc79f8aaa80b70e7402d8f8f0de61bd438a875b00264b2401082950d0e1a04371851d077e01cc39481dd027601b20f5c0d71c9a278a0ebc03f088905ae01582e9030207ac01a8a7b1432393c4d1405b8ed20e7438a802102d6016c14a81430d0a1ba40da805506ce1a1c0bb80a30425016e0b583b7073a4b2438a802100560a5434290790dd206d4035837d03a61d3c0eb836709de238c18d83190e524b7c1578bc307e62b14620805b040b2aa401a89fa83af0e7434280210dd21a1c332871520f2074c14a837d259201ac0da876900260d7c0518ecb0a3a163c109934d25be081408081d71551084e1808e0a840b1da4010860d00560e7496f8875020249140eb81eb94de2e9c7fc8b1083af00ac01a8d3314be23d4522416b8ed20e74010816b028605841b3416b8ed20e7401086850dd21994343816b155206965d1828d131505ae01a801f92b2212452f4013803e004a0b1c50702d6058a009c0130016006c08a41859882016e02d825d04b62fa2036c63f22be49ea010c0bd06ba0d8c01085030aaa0c24036870f030901b60108309017a0d8c1ae81a4804301b41b1802101360652010c06d06c600840ca41c19eea08dc080839b25bd06fe99089e8832b29f44d1917914dd00860368a6f073a4b2438a806d06c60d7405e834b134613fc14a9079036a29ec47490bb0a3a071c0e981a70a8a3db42c785051ea221ac4298a4500de36041db909103ce2564080802125bd01b61cd806c830b06d40d3406d830a01b41ae8195073a005a0d7c555015a11dc95f884c832b01b41ae8195002d069686088b4832b1c5428b871500da06d438a8363000e0d7405e834b034e13d428189e31dce2e9a036c1a500da0e740ca406d8b3e) (ReplayFast.packedGroup 6 0x1e60088023015a00ac00a834b01c60d7c51389c302be12545918079091e2c9a0a2c76b02134d441df40e38022008c056802b003a0d9c00a80a321d202a45a389d115f24d0c59140a983ee1dac8524023804602a40c240238152038c00a802309d22a32011c0e3006a00440548023002a04241a583670286151c78f89eb262e39c497b8b708287082c5a44109802a0d2c05182031692451459140e394de02a4071835f134645e453e40e38152007400a834b0163435453e80850dde39fa054d19f0045020e0178016804700540118075805e0d2c038c2031679018e0178ba68047008c00e8a7b14de0d7c7d189a28047008c1b34039828629ea011c01d002a29bc00880a314f6435452285450e0207441c9836f2552205200ec015144d00460118011002a0d2c03880bd06ba001c1b18309003a1dc4321919905ee05a401c815d169225dc1cc8aef01622c9c2808487164500e674089c4803b004403880bd06120d8c1ae8023002a00740224023802201d41848363000e0d7400a834b0046190c5138039010a203453e4039844e269a011c01100ea02f41848363000e0d7400a8a27134602a400ec5030aaa23f401184af0ac61dac10c87590eb60b8c3e181490a7a1894141844d1d7a113c11082b6802300740318011002a05140718039010602f41ae855d24be005a041c0150022018c00e814501c600e43b7864f0e6a1b0c0c6834b06ce3b5436c802a807300e41ae8007167a44142cd8ba880730d2c5558a89007200ac36b88eb072a020c55640e3828a0054071802e8153228c53e4075802227ea00ec06300220054054876f0c9e1cd400e80e302120d7403a410993560d7c541936719e5038e0318015069600d42ae925f00e2001c1b181fb123a0e1429d401d80220072054c0630022005400e802f015202f41ae836311aa020c00b40a982120072031c0e3000e0d740548063069605148278074828b29bc054822b002a178c51340e3815206340318011002a0d2c0718367028a2aa401a854709fe424473e856f02a621ac39e8d811f8a2a1a0d7c7091d5905164af917b12cd038e0548011002a27bc4fb84ff0bc502a600a834b00e20d8c05440c18eca324a054c203138501d600b8765278e324a038c015002214b4546406380220054054802f00c60d745544063805e018c1a58109000e0574495892f13162cf45d390d10396154c3808f4120ca3ccc3dd87bf09a201d4038880f028a200407183731a720c4c06086c90f0d04260178aa881530044054835d13f502a61a580150022018c0548a27045602f453d8a6f12b229d42a29091266e356452286c307c6294a054c18d13da27bc4fe89f713f21c0427f8d2d266e356464b886f0d8627cc0158e7707c622ac7bd4063803a018c01789e280c700bc1b18aa8803b268c1b189fa8023090c00e8109036a1dc400881af00c6007408481b50152081403b834b07323c9440387cb005639dc79792d2840b00541af838680c702a400e8109036a467c0d7835f002a0d2c4a1898d12ee1c1c47c80630cd614044c3847b130502a600e81b5233e00541a58205046601dc5d78b4905b63f1405487cb171a39dc23d8cc916e108ce00e8109233e0d7c4f54205a33e2642031c97b10062f2c02dc15325a600aa008c64f183a124c007848d20964614385861300b60c9c00887792666178403141b5840a04241af801d002a0d2c8cf8233048a073c1248077036a3c6427a8f2d1186157436c8e771e5e3992124cf1f131509161af89c31e3e278a119c01d021208148cf835f069627ac4c880771752151c7a842058212007400a835f233e0814117ca7d134625640da822b89fe29ba113c3951892265a102ca23129a266427f93cb1cf215ca0f2c1cb16360d6c4f54109803a090c08490e906cd04260d7801d021200540f282050ede193c39a93670423084478f80168423390458d4205802a07945a48977167a4f641cc8b2717fa12243d741e5839e07945888f1f16350796237830505b642bc5d741cf9692227c59e41af821204be00a86708213467c00ec1af003a04240978015069608141af898f168e073c5d889e903ca2eb479287cb1cee33242498b6e83cb0d7c4f48077072a072c16d81e50762300c30980a908f62e2a0f2c35f13d20d2c0f28be50056184c3db848716f5073e00a812f003a06bc4c78b470ee60ecc1db8bb1039e2eb20dac1b51e3108160978109003a01120d7c52d002a042400e8146821f089c00585030aaa043a0a3cf3f1691043e130817e808b15a400b401d802a04bc3b5839f077e07d40878b4704860d9c4c789e900ee04bc1a583931f8a32e43e5802b1cee3cbc3b58045073e140c2aa891f1ba2407c1e6832710a6091c00e817e821f0424097876b04860e7c1df81f506ce06bc087811d87263f1467087c90f7a20448338147024204741138c0d1ada30ea087c1af021204bc3b58243073e0efc0fa836707263f1410287c900561ef44088f41028e054c08741af802a04bc3b58243073e0efc0fa8367008a04244bb8211069608ac0158503123e0f34482885304521b6c0d78262845701dc0e484fb0f6e4ab419942118ed60e7c1df81f51385003e00e800f041a084491480f70ca20aba102d1e5128506964d3818b132d06664cc8341142901161cf83bf0902124c823867d0b1201cc3888fd30eba)) (q (ReplayFast.packedGroup 6 0xabc15688c501da0456047901c817b08642b38021000200bc01a812f017a0e7425781fb0a0e0a5445a90792176147441e81d32322163c3798177033a045499584f3026611c48cd4133a592159c29481d32322045420086f31d7a0a7428e412d8d524aea00fca6f003e151481f8a7c803f00dc00f411d8042087400090fb07c623140cd408d866e052c197401f826602bc3ba8a6f0e2a41e40e98015000246740fd839b116a094c010801f262601940468d2711d20d0a00fd1b126561994343801e81c74b24110821f0e3101de0bc8ed680bf1dd405740378ed200da010c0211562008402f812d01fe01da02fc05f00ee008407f89ff1ac227bc060c57d015d01de060802100be07ec03b8aa8818300844a389f70a8a0734871903f10d627fc6c082950d0a0e6c38a83830dd2071c343901513e902be000902c806f00048f44021815e030401b80ff01c6017c010844306ae000467d8f3f0aa607d41da8147023a0792060c03701fe038c010897b018102be01b80ff00be07d4057802081ff00042f640e381c600dc1cd800107761dcc45a82eb01320d5c07f814505b62ebc1128bac828b038c1ab831481ff038c01b839b000222d4175809906ae13144c840e3806e000402f802103ea0264057c0ff13d102661ce876b077500de02f81fb004200dc43b8077805e00d41cd8295116a058c85d807b02ae053441e403780be0084000803723d21da403b802f167a2e8c1c985f080ef00048f48769073e00dc02f81fb00421a1437486650e9e1a1c0b1802b01ae01dc5c48b11174e1ad440f40778e2a41e429a80150ace000403b4037804200dc017898a806f00048f48769073e159c02f81fb002a1c5434290790dd214d43a78687006e019403bc08d02da06b40d1403782c2035c4c540218132008402f81f50002038c53e81450ee640b401b807706ae302c24980ae828b026453e814514f605a41758d610622289a0b4c35704490516000805f013200840fa8a7d0ac626940de86fb073235847548f751332071c080839b052a41e41dd8bc905a60b3438b857b0bce4c3c65f40e392b62574120893d2042358437d8357068e07044a6402180be07ec04c80e307360a541be82eb028a026453e84c500420d3c015807b1431051604c80010289058e0328160828b1dd41dd839b01c5026600085ed013205144ad8a2914e23f141c98f611b0229844358ea309a6291c23a8a54828b0264099ca6f108a289a05ec00123cd02661ce86850dd21994343801f14dd01e643585ca80bf017c04c80bd00020f0c3b58078825b3cfc55940bd93f6026602f800107720e1403e80bd0266483c04c812d0289030600080c0828b030463b82db13c902f604c805f13460004907895914ea0d5c05e4133800217b402fc05f028a084c0008133028a017c04c8001132627f44ff84ff0a8a08548ce89ee828b017c054812f80020ef490e405f813201f402f812f13c60d5c038412f805e08bc0b1405f8abe026402f80010032320a084c001073e0ee200cc3570ca627a400c89e280bf017c53740e394de29ec513914714f90266000809907720e7c03c809913f502a6333802f0399026603e80a901320724000920f07720e141cf80c103d21f4446480e3060e2d1a071c1c91d522ebc16d8c768183263c4bb8991050e11bc2a988c1054625d204cc07d013102f616d8c74815301f404c802f167a2e9c70b8b11232e0e7c414409994f6289c70b81d114323aa48cb839f14f901f6000919c80f32acc79f8ab080eb2ea45d880991635008653e8a7b1c4e29ba00ec7151b720e0a00ac39d0e2a004a008c9911ac225da003c977165a27745a440018022008405e80ad06c6001c1ae8015069601d41db807900024f1c00b919905ee084400e4079800e0d2c03e80f880eb008405e8363000e0d7400a834b00ea000403c80c1002d01e600e8c65215e0bb44e3876513d5007682789c28003008405e8011015a29bc01080bd000200440568363003a268c1158c1714a5008e0b28b3c800300442488021017a004407880ad00ea196415b827900460edc0004023804202f403a850f002203c432c812f056e09ec0568363000e0d7400a834b004601e400b8c651e3e1eb44f340799386413c3d683f880eb005403c8011004202f4056807480fb00bc038407994f6008400a8a271c2e001a011c02100220adc1598279032500860088023015a00ac00a802113f62a3403c90e900a2123c4d6849509062abc54d8a9710a22a7a03cc1cb094e123c24c8a9b15622abc0c88483153d00860088023015a00ac0fb834b00f2038c054816900421dcc084402182d20d2c03e9351004101f60b481f70696125424781450212057c1d98185036a2eb45b7807d0b3106d627d815f06963b920c2cb7b16fa1c041ca81e3064a316a0b4c49906be27940b489e9091e467c24a848313a627ac4e789d90e0e19ac0ec416986be279405684950c1a273c24785f313a618dc1ea8d1507da343a054c0e306be01e40088023015a00ac0fb80a9091e467c24a848314a629f45228a5f0dde1372054c9a3015a00ac0fb80a90ee6123c24983bf14a629141cf8a7d0dde13742428a5e815329ec3808a75015229f424a8a450a2a3e82071c3670022008c056802b0ad2028c24c90e905d2038c054801681c7183450c8a7b14ea291436585f31a2d) (ReplayFast.packedGroup 6 0xa5445a82eb02e5006e00083c2802b30e4070811f02423062007c9e901fa26e2005c0012325001e007800b01fe001c221400b8016007c007400b80020084005800f03ea0f0c10e8015003601ca00ac11d001f01840038063001e0054007800b0002012200ac00103f64872007c061000e018c0578041000e003c5d3800b00c201ec01a400f801605440308021043a001c000921d0eea0ed400a8065259222b406b8933001d007e00580eb00b9003e08a802480170114030800f0016001c0008b19008e007c1dd838520121f2c73b89e902ba19ec5778b7b090e2dba00fc569003d011e4a2816512f10116030800b000215a40fa83c3003f1dac00b400f80c2000400580990089002e005801f000e003a005c00b015d01060038040801b000482c400b800e011c3b4800b001a002c000810c80c3001c53d400b808e1da4003800b001f020c53d400b808e002c1cd8021001e00041dc8507095e14dc14a88b50a5e42ec41e8d2b23224dfc0ce81770d7a36e4279823b00ce0b32023c01f0ee901065d3803f805e29ea00fc00714f602f45d3400b800e002c53d400d801a00bc0238a28801b005c538400b81ae2e9a003c01f004200040608061043a001c00d800d02f6002c10e848d092621343538898801705ec0108503095e08742b1800b090e104c123803f232900362aa8503043a00048db917d203e00341238f63050a460201fc21d000222649268f9f2441006e28181f500ed001e010801f0002001c1dd838500c20f0c0fa802b043a030407f801b02a600fc3618041098e0282020c54b1346289c0f5884b1b02384201fc21d2102095401f88d6803708748db91750c1e006c00692491dd9001e015854b00c200840378153013a04bc000801f01820184010821d00561dac039806f02a6027405080070d8632744258d8103923bec5a440078002007c0608061004208743b58073012601bc04e90f5213a15ec3b98563065e010487d93092302163c926847b0392001c5a140a182aa3aec096409d803e1dac10b80c1144d01be00f80c100c201cc2b18001004208743b582f5012615ec7aa85770ee600ac2a5832d066e46dc8ba917726121b0c67f8167029e48e490d806f0a7a0354214809d1ffa05540af8f5c813b152c2538085144e1c043a18e10812701cc010821d00020b943b983b9013a43d487b80931f0235cc91082b904aa4202049c00100420ee404e8773090e024c69382730572489a04ec21d05f2183c924407380020b9c3b98021043a07d428592a71dae023c0b7809308ee01cc01280ed052e489a049c021043a00040cd88c523fe43ea030c01f0ad2024c087801f00c2027400083c303ea43040608cfb21ba33ca04ec01f000201841e180c1012607d4050409381fe007a030c0c1003e1dac3b98093014215f42aa8503095e158c2b4802100020ee409880610016087c04e87c31fee03dc1f282b3057e221c7c9841d047a08c48ca409d80161554281856304ce37448be88c5241a443c12587a90185018628184af090e11dc03087c31e6a3e0484e8149022e02744438ff308a64652030c5550a06099c6e8917d21ca48c4228845300c2030e73982b2814315a4087802b04ba066476381a48127007c3b9876b0182158c2b48021000207d4285808f012631cc2aa8131018a002c1068221043e12ac0b88025052e030c050827d1e0a0acc90687a8814315a409880a50141030e2aa856301863c341f282b2818b155463984af000207d4285808f0ac6121c23b8669249603140b8802501da0a5c21a82b30bbe3fcc9069231080a14f40cf80cb110d04c600b8958818b07d4000910122fa061c2288453260231b2049c01f0ed615a4087801f05d2008400081f507720e143b580c10ad2024c10f8131018a07d41874131814a35a40d881ba821f005c50c40c582a60312049c2ff1caa0c2a005c5550a06024c005817e818b00ac00b813314f902762ab8563080a13cc91886f70d76112a046c1310dad0176010821d0002027404685030aaa043c44c85210bba178402e8280811b008410e8001011a460462282591f0245dc90d408d843a183c7be808d257a4c4a04ec021043a142404e810f090e024e2aa8563109a024c062409d804246f410e8001028a460404e839b052a22d461182f8828b0004307839b116a1b8498940eb8ee602ba060c01f018201f2047c08f01d504ce3778a7d1ed6230450c8a450bfa1b2c9e8411d800207d48ce4041804208740008337065e01047c0811d184504be380812f27163d02097c70103960874000921b055e03541458ffd20ce1b0c3dd832f101e487a096ce0d0dca0bac361832e803f04cc0108001003e04b4017821d0aa62cf40e58701025e054c3728f410d861eec3e2832f101e22ec17583731bd61c92097c70103960874196833705d61b0c7af8ffd115e03544078c1f244d04b61cd8133025e0084877812d0ee904be0998021025e1c540fd8065115a4aec989907908ae4c32032c00123ce0192099c01f0266020c099801f002e01f40a28133003e07ec1cd80350a0e16fc0ed803503923aa45be86510ab622d4404883d028f035419d414580be04ce10c90470266007c05e8b111c2e2cf2099c12f03f60e7496482190042000414a90790d0a14740e9858f0b42051410f80e3011e062411d8d730266060c6b541458b42))) (q (q (ReplayFast.packedGroup 6 0x8c013805a8047001c0068051004e00bc0238a7d0316289a007c023001e008400b4023801e0084003800d00a2000401781c3037e0004003800d00a2003c01781c30095003e007801b14dd003e003800d00a2006c01080230152003c01c4023800e0034028802100020e6c0e188b50472086c175800f0469008601b800c80370034003800103ee483a00cc9a3010a00469c28a26801f0d3c50c400d801e0094006801900222cf400d8ba91e320e544638df32011003e011800f001a157436c92cb00023d948d5800700fa0ed4010400f804e008c0009167001a001c07380af07360a5445a928f03aa074c17981970e5e0954007892502564b7a011c025001a0064008802b009a008c588404d8056009400680190022026c5888ba913c6408446f839906a20d1c3328237073647e2015c011001a001c00083710eca005c012c00d003200445374019800e00040fb87710785004600c8011001a009401a85470056352c020804d1c62050a026c0350082352c4f5917b169101063b281ae805701040d4802a8083001c000837107760e1478089b880571d9458d40258082009401580191ac2081a015c019001a001c00081f11a960ee40158385144e028c2a087071e362912012c0111431006e8cf800c8033003400c80350aba001c000801b0db24b2c7b2919d0736008645a831f027641da00dc00d003200d42ae80270e1e001c46580e707360a540e9938d1a9a01b483b80d11cbe485200cc019004e088a00cc00d013629f2008c019004a004400d873f1e3e050a00dc2fd003200d4008800d00a60094026800107760e148cc855d05fa159c384850f244a33140108655011a4bec3e18149003600cc89586830c4d014e0128011001a006417e8765009b02dc5a44025800240b403e800d0e1e006401a801105fa001c00083b51196039c14a81d3271a1c3c2ae82fd1a9a00940368127088900460068019006a157417e8007000207c41b883b90146014c02a805d009a4ed439782b3056e004415f8caa80bb141c0038001012a4b8a02ac50701de051c9714053800e07c42ae80f10cb219a49929229056e004404b809f00a500660208019044501062b0800c8033009c006800700020dc43b281f10772006405183850082025c04f924b144e23a452286ef0e0e2fc42a1854114a600ac078866900a705c4957404185fa289c4fd834f01610066003800d00020dc43b28a7c801f044c21b400d801a001c000800f00320104029805503ee02b41dc802b08860e140e48ea923ca27aa02ac02f00022cf45d38ba9117a3ec41cb85530f7622bc3e488110499014e00780070002017c0fb919c80830064007800d000e00040f880a301be1dd40568c99091e00ac1738427004e18341f78041175a2ec45a38ab116f62dbc3838e1f07aa13e42f988c310660992020c1c907de3aa45be8c8916e1009e003800103850066007800d000e000453d801903ee0ee400380ad0056152c1c28a7d0df60e6c5138495148a07bc7d04019800e1dd406f8194801f003407f800f0002009c0178ba7167a0e4c00c821d0371006607f802f1552011c00c8070804f003407f8007000248740f8805501fe001c000921d073a4b2445a81050f8d003e023805514de268c53d84ff1eda21b441c854511ce00340038fa3144e0e7414a88b50d0a1f1c17984390d0e1b8c5298a5f04522482006c0070002009c1dd83c303e200340298a19070a005c7808040801b001c000802707760e141e181f703e200340ca800f117e2e9a007c00700020f0c0f8804b002d00360038001004e0f0c0fb81f1001a011459e800f02ca29ba029c00123d2009e01385690ed6043c013876b0ad2005c00380ad0056000453e8a7b14ea1bec365805d0302014a02ec007015a00ac2a580a3091e291452986371e7a0c3202ac001127224c402588e8804f1dd401380070b4a01aa013c02700aa2c4402dc02f14310156013804514de0154011c02313c501563ba8047800e07c40844045805e03e2013c77504320e7401382952719009e0138007000248740f88775073a086400992c902d641e414a86850a52074c28e81a720d2163c2828d730c0a08ec07182888083000402589ba804f1dd40038001243a07c41ce821902d6015422280ef0e8d00869b38e9305ed006e79590c48023141c6cf8d7924024ed2003c041004e006c0038001233e011c41d85590ee20eec1c2805d002200846b08f85144e20dc0e488f10df2406439c8045164d00865a48a7d03a23f140b287c916361ef40108b7d01ba2bbc9cb805a804329f43b88659090e1cd401086d913ad01761c389ea808b18c40224047800e02bc3b881fa808b03747f44041804e006c2b481fa804f001c8cf802721d20104057883a8083001c8cf8041004e43a400d83b5175240846b0839911be1bbc59e8665116a0d248fc4041804e001c8748a6e804f009c020800107760e140e48e2f0b95010601380af000e467c338402780360ed400387650ede010401a85cb10d636042a3903f1f8a2f040808b491a961c3c14a88b50a3a4e3416985970b3a1af401384cb0d1206741fe4041800e1d9433880e7038e29f405d903e8037001c02087710035010600083b9070a46740208671039e07240f48d611b0201e45d44041a33e001a012d2f3061500865a48b711f8a351c746401f8736) (ReplayFast.packedGroup 6 0x345401d826900e100ee0078029008e00ea02bc0870bf60d5425d403b801e346c67180a3187a0464032910d19a900a60398034801f003c6688c8d057a04ec006400f991a04ec614813d181e00a4671824f014630f405a800d00ba00ec02b8073023202ac69b807f080e06341ac827b00be003c67b818f18ba027c16f87f31c7205040be40ab8f1e1e4c3cc87f9018e046a01dcc8d1a2a00ec09e8c0e813f0e9c1608d068077338c0518c3d1cce1f943c982510232323409d8c2900ba4d9412b8ccb080e34440c68d91091e00ea039c09f1a22023c60780731a3a34543518ce31a36033461e80a3826a323204fc0ab0922125c6c8805c811f04f4646408b81560172039c6ab1a3901c609c8c0e8077000401d4055806a3452018c7150ab21d8c72380bd0b8600c2026c3a1259200c2002c089000a032467c8d3101163f54058818104ed00962cb858f004a0132028c495091e0fc2024c6cf0daa007a023cce31a2a1a4468d4045a07e144c05d403584e202fa00dc1ed14d1003e02880a280130e84964800305e601143718055001204ec03940098742000c17992c9008a1b8c02a868700e21c5400980010d0a159c0ff81f90a1600246fe800f06c201bc046803f257e349c758400f800207fc0fc850b002600641c18535034632fc166400980021c540ff81f90a160e8400182f32592011437180550d021a1c33e807100320e0c29c80470d0a13b40048361013e06cc0298015001e2b141f98bda80131c54000874f09da13c41d0800305e64b2437180550d0e19f43328019009200243068035011203a4680801b13f500d60478b568013142c1c1823f090e00d46b5817502f23d5c0048ac5062d023e4bf8a39169e2a4499e81070f4a1e9c06d89c0808b00041d092c9008a07fc2be8d4e80930e8400182f3259201c438a8019070614e40238013047e017c037808d007e01246939176805f05441b0808f254e00ba05ec7630ac9026e04d8a908047008431780230ead02de1c9838d163d02c605880b700223b5457e40b7802226d2058c011142d02be088907c815b022424c89588153033c5a540a594be02240008b4e8143414c48a80a08147019c02e40a186ae272204fc1ab1ba20c7441e409d939a256204dc08913f502660698b4c812f19f41694003916a000a007c00f0005004e0098002812b09540014047808e000a049c6e90005024696f8002811b4c4c0014045808a000a042d227000500ce01980028107065c00140418082000a03ec15b000500fe01f800280f7232c0014037806e000a03ccf17000500d601a800280ef47e400140759012000a039d077000501c6951800280df4aec001402b8056000a036c52f000501ae6aa800280cf087c0014065854a000a031c0f30005018614c800280bf0874001405d856e000a02dc65700050156114800280a70ab4001405181de000a026ccc70005012e0788002801f003c0ee4049801e0ce2023c00f0e91011600787c68067003c0194041801e109a01fc00f068500e60078852806f003c3204035801e0242018c00f19b500be00788a4805b003c3b0402b801e337a013c00f1b7100960078f2a8047003c75e4021801e39ba00fc00f0b4d0076007801c803729d42f98a4480330a5400140178c9e000a00ac2af000500460448a18801f003c0008912801f022447440018002000a006c2b30005002615a800394220024001801700222bc40048a1101122b2c00a800f015a25c4560800d279d003e0448acb0ed62bc400782e90342329a00ac00315cd004650880891596467c50880030012005a001ca1101122b2c0048ac103924dd44d88003005a2bc47548af30d0a00444b88089159607c401a85070392151c2b88bc110da04043de81df03c2054c06a8097027e2a041168bc318a500460e48aed178204040838158800728440448acb00061b5c1c283990c862bca001ca11002213f4568800915824dd44d885470ad20d3c54080a5000640fc579400381122b2c3b28002802307242a380891596082499f90550c85002650880891596004457380090a8e00546a5804101f626c200ac089159600c45784011942202245658011001e00545648c930ed6358457940158112003c1e4808915963cfc12f8af2802328440088ac91422022456580ad12e20f2479f800d15e5004680283c8801f4d7c565400d8aaa2b2c3b58f77073a47b48fa90330ac6140c08c871501ea15541e4871d0de64b2438a811901ca1b8c13186db271a0b8c16181d70029002e04488e6800f083c58f4001800e0034028801b001600040108bab003e1b32000c0110016007c0108007001a014400d800f1682154c17e8001167a01d44e882a71c3d004600d8a6f0017002c003800d00a2007c01f400b800e0034028801f005e002c00c800b000e0034028801f005e00043b483bb070a00444d1400b800e0034028801f005e15140f880a30016008c0818a450dde13f47284023803e001c0f8800d001601440178a7c803f003c000800d0036009c024400f8042003c00d801714dd003e003800d00a2008c00f802f0002035c00780af233a0e6c09b401f803e008450e801f004645e44cb401f800e003402880450046007c0008007001a479c02881be803f008c00f8001000e0034028804a803f009437d801e804b000400691e714f9008e003800d00a2)) (q (ReplayFast.packedGroup 6 0x206c23b8e150e4e002200ac001002600440528687001a002c01487630065004600080890006001c0e8838900224a6c4ac4011800200342858013091e07cc0048e9d00220322009c0010026000c0038089042d004e0008015002601640068003000e2d7401e8483014900560008003000e00540448d6116b900560008a390006001c53e801300b222c44ac4013800200340018007091a124c0048055002612040528015021629f200ac001001a004c08c8003000e02240288b5c8027003424c803a802300040018941000d003600680110002000c22d80068023003400880011472000c00381d1071238bc0008a390006001c1c484d3001211d452f848b1ec22562008c00d0002015427e8a390006001c0e883891c5e15ca006c001008500260008098800b005c33e8ed9005a33bc02386f50a4a415c00f80610045000e0008015000a000c00680370022016451c81c900122d741cc8f8511be23c441b86650d221a3c49180131fd2035400c8077006a014a004c001001a00dc51c81c9002a0014001801100161c5434284830d0e4cc4018897f00321394379809300ee0e0c169851d08ee01bc11d80270202002401780850042079c23d89c9012a1f2c02a834b1cee332200ac001000a000c006803714722d540228b5d0d0e01ac5e040058002003401b83a116ba00140228b54800b0004006803700060014009c47716990016000800d006e28e40e483a116ba000c00880590aa23e1446f88f1106e1a3c28c844701ba120c4bf40038002003401b801100b228e45a78003074201ca001c001001a00dc0098b5d000a25fc008800300f6012c247877b00ea016c02640038002003401b801316ba002c002897f0056017c332800305d600645a78a39169a1544215801516aa15c45e083c509b621ac436810100aa201441c809100f208dc8af834500d20d2c05380a1063e211a00ac001001a00dc0098b5d001600144bf802b00be19945a6804f169e004402c8031019224b4038842b07ee17cc3c540138002003401b8b4f002201644538a38800b00040068037169e004402c8a3900160b6c02780190026000c00282eb059a08dc11d8001223a1e9c5ae8b4d003a018c02b401380020e840408b5c800b0004080801100b2003401b8b4f023228e4005806d00060054259871705e61ae435e801303461e9c5e08b4d16aa0094281850b00090056000801100b2003400c82db009e00dc5a78a390016236c3d38465169a2d7438a803f0a3900460008015205e003401b801100822d5200ac001001a00dc0088b55002a3bf4020c00100c90056000801100161ddc76e86f30cfa1c5434283a10032017c00a851c80231364000800d006e28e4064927f00b9003600080110112019c0068041093225fa020c00100220224033800d091a2d340208049169d01ae080806a8093293456e4041801a1204033400d80020044044800d16ba01244bf804127b22d32020c00100ce0044044804100020044044800d00b201ce4538b5c809300040088089001a01640338b5d009219ac2418b4e809300040088089001a0122033c001002202245aa800d00cb01145ae405d8002022405c404991be2d72006c00100220224005801923922d54024805d0cca19f43438059169e2124230897f0d2e012c318800c80bb1c541d080190706074c001875f236200fc02f40498002004404491c916aa1c541d08019070614e45a6804912fe04940808107012e08045a74049800200440448b4d23922d541d0800b0056017c332867d0d0e01645a7846100ba01245ad405f8d0a0e8404940498742006485d80030d0a199434086970c623534024808280bb000438e81c50cca41aa020c477169d00460008a390032004453e871507420e0c0e386728023000451c80650e7e017402c83a913460e340058f8510321e9444d83af06960d340748011008201bc046805f12b218c406a8699120204a201bc0010112239c01b805905ba0b644ac804f0056019c53e402b80321c541d08003015e0e0c0a7801d0056015a033c001006e016404482dd12b20194033807b14a63e840328391194601c624a805480cf00040448391006e016416c804f05ba256453d86fb00ce297c3f5931d118e37cc3778e191a6a0044289808d00fa01bc06a8a530c624002033c001006e022402c82dd12b2120c03240378112019493f803680cb02240328a7d07421c54537806700220d341c6881d075637b426a8819038e201475c838080cf02240328a7d07420e340048c8680cb02240228a6e80bb022401bca7d015a12342498a5300aa120452f839101b1005602f80370029015e033805280ab00040544051800212345a6897f09261204054810b169d013e000809a804316542b191ff0b86155401087a88017002c48840478e22048a01dc001013900a62ac80bc801f003c8e6800103fe3232007c08b0146338c007807300523344168803b0486093c1288c0f247e345201dc0a3187a003c68d91370fca1e4c032808f181e028c61e8c29027e332c00091c5031a07f2014c0730076011c02a80290076011c00682b91a0e028c61e8ce3001e346c039811917a609b4138826f19ee345460780cd067a015c6888411081a013c2e6805110ae4b9c5d1405580020db2023c00f00e600d4023403b99c601cc0478c0f04d20152014cce30052) (q (ReplayFast.packedGroup 3 0x3c4bf8003000e28e40e58013001a002c00b838520121f243de88130f9e0022007c001000a004c00a8385001a28e40018007001e2d6c2ac87090ec6371c4e491e502ca006c7568afe801f00040018007000a28e40e5800d0e3a1c042a98499091e0164004892d0022003c2ca92630e4e120c45780a51fca496c5e3869117a1005e9a780290ec6170c01c40158002000c00680b723ad004624a800c800b000404480051346000c6be8006800b00040448013001a000c003800b0022016424684810ece126400480a500764a0c0028a7a802300040068011014a005406484830002000c0038089071200344ac82dd075a) (ReplayFast.packedGroup 2 0x4002800f12fe000c0038a390396003400580a508ee02cc004400b8002001451c800f12fe000c003800b01921c04006885d020e0024246848700b2015400887a50f76036c833804f01aa385c0db8aff05160212008c001016e4c42005c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32013 : (runProg 6 (evenMask 217) (s32013,get4 s32013 0) p32013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h22 h27 h30 h60 h64 h78 h79 h87 h88 h91 h94 h104 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have good : Claims4 f s32013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z828 u79 79),(R (R Z5089 u22 22) u78 78),(R Z828 u79 79),(R Z828 u79 79)⟩,⟨(R u107 Z1819 107),(R Z6819 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2664⟩,⟨⟨Z163,Z3794,Z163,Z163⟩,⟨(R Z1036 u88 88),(R (R (R Z5324 u22 22) u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z2083 104),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u104 Z2083 104),(R u104 Z2083 104)⟩,(R u87 Z2828 87)⟩,⟨⟨Z300,(R (R Z4460 u60 60) u124 124),Z300,Z300⟩,⟨Z1310,(R (R Z5622 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u43 Z2251 43),(R Z7762 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z508 u78 78),Z4870,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1515 u94 94),Z5839,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2490 49),Z3321⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z5140 u78 78),Z922,Z922⟩,⟨(R u104 Z1881 104),(R (R Z6931 u16 16) u64 64),(R u104 Z1881 104),(R u104 Z1881 104)⟩,(R u113 Z2713 113)⟩,⟨⟨Z185,Z3831,Z185,Z185⟩,⟨(R u87 Z1083 87),Z5403,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u104 Z2099 104),(R (R Z7391 u16 16) u64 64),(R u104 Z2099 104),(R u104 Z2099 104)⟩,(R u104 Z2872 104)⟩,⟨⟨Z365,(R (R Z4664 u60 60) u124 124),Z365,Z365⟩,⟨Z1342,Z5716,Z1342,Z1342⟩,⟨(R u109 Z2313 109),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z594,(R Z4917 u78 78),Z594,Z594⟩,⟨(R u87 Z1613 87),Z5862,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2518 113),Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u91 91),(R Z5160 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1962,(R Z7173 u16 16),Z1962,Z1962⟩,Z2764⟩,⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1189 87),(R (R (R Z5440 u22 22) u60 60) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2196,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2196,Z2196⟩,Z2942⟩,⟨⟨Z406,Z4745,Z406,Z406⟩,⟨(R u27 (R Z1381 u11 11) 27),Z5746,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,(R u45 Z2330 45),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z615,Z5007,Z615,Z615⟩,⟨(R Z1676 u88 88),Z6332,(R Z1676 u88 88),(R Z1676 u88 88)⟩,(R u113 Z2552 113),Z3455⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R Z5176 u78 78),Z1004,Z1004⟩,⟨(R (R Z2017 u40 40) u47 47),(R (R Z7263 u30 30) u94 94),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,Z2785⟩,⟨⟨(R Z268 u22 22),(R Z4146 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5492 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 Z2227 107),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2995 u124 124)⟩,⟨⟨Z475,Z4789,Z475,Z475⟩,⟨Z1453,Z5796,Z1453,Z1453⟩,(R Z2381 u78 78),Z3292⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5046,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1756,(R Z6747 u64 64),Z1756,Z1756⟩,(R u113 Z2605 113),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5095 u22 22) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,Z6843,Z1840,Z1840⟩,Z2677⟩,⟨⟨Z167,Z3810,Z167,Z167⟩,⟨(R Z1041 u88 88),Z5368,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z2087 104),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u104 Z2087 104),(R u104 Z2087 104)⟩,Z2834⟩,⟨⟨(R u15 Z315 15),(R (R Z4544 u60 60) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1317,(R (R Z5635 u60 60) u124 124),Z1317,Z1317⟩,⟨(R u107 Z2273 107),(R (R Z7773 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u107 Z547 107),(R (R Z4891 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u15 Z1575 15),(R (R Z5844 u60 60) u124 124),(R u15 Z1575 15),(R u15 Z1575 15)⟩,(R u49 Z2505 49),Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R Z5146 u78 78),Z927,Z927⟩,⟨Z1890,(R (R Z7005 u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2720 113)⟩,⟨⟨Z189,Z3861,Z189,Z189⟩,⟨Z1131,(R (R Z5409 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7399 u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u104 Z2880 104)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4691,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1349,Z5730,Z1349,Z1349⟩,(R u109 Z2317 109),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z602,Z4946,Z602,Z602⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5867 u60 60) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2523 49),Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,(R Z5164 u78 78),Z992,Z992⟩,⟨(R Z1969 u40 40),(R (R Z7187 u16 16) u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2771⟩,⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),(R (R (R Z5461 u22 22) u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2203,(R (R Z7511 u64 64) u88 88),Z2203,Z2203⟩,Z2964⟩,⟨⟨(R u65 Z437 65),(R (R Z4753 u22 22) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 (R Z1386 u11 11) 27),(R (R Z5751 u60 60) u124 124),(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,(R u45 Z2334 45),(R Z3237 u47 47)⟩,⟨⟨(R u45 (R u15 Z622 15) 45),(R (R Z5018 u60 60) u124 124),(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6462 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2556 113),Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1008,Z1008⟩,⟨(R u104 Z2025 104),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u104 Z2025 104),(R u104 Z2025 104)⟩,Z2793⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1227 u22 22),(R Z5502 u22 22),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u107 Z2235 107),(R Z7668 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z479,(R (R Z4796 u60 60) u124 124),Z479,Z479⟩,⟨Z1466,Z5806,Z1466,Z1466⟩,Z2435,Z3299⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R Z5054 u60 60) u124 124),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47)⟩,⟨Z1774,(R Z6774 u16 16),Z1774,Z1774⟩,(R u113 Z2616 113),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1857,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1857,Z1857⟩,(R u49 Z2682 49)⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5379 u60 60) u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u104 Z2091 104),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u104 Z2091 104),(R u104 Z2091 104)⟩,Z2847⟩,⟨⟨(R u87 Z332 87),(R (R Z4578 u60 60) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1327,(R (R Z5644 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u45 Z2300 45),(R (R Z7778 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z585,(R (R Z4902 u60 60) u124 124),Z585,Z585⟩,⟨(R u15 Z1582 15),(R (R Z5854 u60 60) u124 124),(R u15 Z1582 15),(R u15 Z1582 15)⟩,(R u113 Z2509 113),Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z5150 u78 78),Z932,Z932⟩,⟨Z1913,(R (R (R Z7059 u16 16) u30 30) u94 94),Z1913,Z1913⟩,Z2734⟩,⟨⟨Z193,Z3874,Z193,Z193⟩,⟨(R Z1144 u88 88),(R (R Z5415 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7424 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2898 49)⟩,⟨⟨Z384,(R (R Z4700 u60 60) u124 124),Z384,Z384⟩,⟨(R Z1356 u94 94),Z5738,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2322 109),Z3201⟩,⟨⟨Z606,(R (R (R Z4963 u22 22) u60 60) u124 124),Z606,Z606⟩,⟨Z1657,(R (R Z5872 u60 60) u124 124),Z1657,Z1657⟩,(R u49 Z2528 49),Z3417⟩⟩,⟨⟨⟨Z87,Z3712,Z87,Z87⟩,⟨Z996,(R Z5168 u78 78),Z996,Z996⟩,⟨(R u104 Z1981 104),(R (R Z7237 u64 64) u88 88),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2776⟩,⟨⟨(R u65 Z237 65),(R (R Z4040 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5478 u22 22) u60 60) u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2210 43),(R (R Z7535 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2979⟩,⟨⟨Z455,(R Z4759 u78 78),Z455,Z455⟩,⟨(R u27 Z1416 27),(R (R Z5776 u60 60) u124 124),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u45 Z2338 45),Z3246⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z5031,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6581 u30 30) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2576 49),Z3467⟩⟩,⟨⟨⟨Z146,Z3761,Z146,Z146⟩,⟨Z1019,(R Z5185 u78 78),Z1019,Z1019⟩,⟨Z2041,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2041,Z2041⟩,(R Z2811 u23 23)⟩,⟨⟨Z289,(R (R Z4304 u60 60) u124 124),Z289,Z289⟩,⟨Z1286,(R (R (R Z5506 u22 22) u60 60) u124 124),Z1286,Z1286⟩,⟨(R u107 Z2240 107),(R (R Z7703 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z489,(R (R (R Z4810 u22 22) u60 60) u124 124),Z489,Z489⟩,⟨(R Z1490 u30 30),(R (R Z5815 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z3306⟩,⟨⟨Z820,(R Z5079 u78 78),Z820,Z820⟩,⟨Z1780,(R Z6781 u88 88),Z1780,Z1780⟩,Z2634,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u22 22),(R (R (R Z5124 u60 60) u78 78) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1863 u40 40),(R Z6900 u64 64),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u49 Z2699 49)⟩,⟨⟨Z181,Z3825,Z181,Z181⟩,⟨(R u87 Z1072 87),Z5392,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u104 Z2095 104),(R Z7379 u16 16),(R u104 Z2095 104),(R u104 Z2095 104)⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨Z353,(R (R Z4611 u60 60) u124 124),Z353,Z353⟩,⟨Z1335,(R (R Z5650 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u45 Z2309 45),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z589 u11 11),(R Z4910 u78 78),(R Z589 u11 11),(R Z589 u11 11)⟩,⟨(R u27 (R u15 Z1591 15) 27),Z5858,(R u27 (R u15 Z1591 15) 27),(R u27 (R u15 Z1591 15) 27)⟩,(R u113 Z2513 113),Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u23 23),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,(R (R Z7117 u64 64) u88 88),Z1939,Z1939⟩,(R Z2756 u22 22)⟩,⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1185 87),(R Z5435 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2175,(R (R Z7444 u30 30) u94 94),Z2175,Z2175⟩,(R u113 Z2928 113)⟩,⟨⟨(R u104 Z392 104),(R (R Z4724 u60 60) u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u27 Z1362 27),Z5742,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2326 109),(R Z3208 u94 94)⟩,⟨⟨Z611,(R (R Z4988 u60 60) u124 124),Z611,Z611⟩,⟨(R (R Z1672 u88 88) u94 94),Z6012,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R u49 Z2532 49),Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1000,(R Z5172 u78 78),Z1000,Z1000⟩,⟨Z1988,(R Z7256 u64 64),Z1988,Z1988⟩,Z2780⟩,⟨⟨Z251,(R (R Z4110 u60 60) u124 124),Z251,Z251⟩,⟨Z1219,(R Z5486 u22 22),Z1219,Z1219⟩,⟨(R u43 Z2217 43),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2991⟩,⟨⟨Z466,(R (R (R Z4765 u60 60) u78 78) u124 124),Z466,Z466⟩,⟨Z1425,Z5785,Z1425,Z1425⟩,(R u109 Z2358 109),Z3260⟩,⟨⟨Z676,(R (R Z5039 u60 60) u124 124),Z676,Z676⟩,⟨Z1745,(R (R (R Z6600 u30 30) u64 64) u94 94),Z1745,Z1745⟩,(R u49 Z2591 49),Z3493⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨Z1029,(R Z5189 u78 78),Z1029,Z1029⟩,⟨(R u104 Z2079 104),(R (R Z7335 u16 16) u88 88),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2818⟩,⟨⟨Z296,(R (R (R Z4360 u22 22) u60 60) u124 124),Z296,Z296⟩,⟨(R Z1304 u91 91),(R (R Z5605 u60 60) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2244 43),(R (R Z7739 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨Z501,Z4857,Z501,Z501⟩,⟨Z1507,(R (R Z5832 u60 60) u124 124),Z1507,Z1507⟩,(R u104 Z2479 104),(R Z3315 u124 124)⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R Z5084 u78 78),(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨(R u43 Z1792 43),(R Z6794 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2651,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z829 u78 78),(R (R Z5091 u22 22) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1828 107),(R Z6821 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2670⟩,⟨⟨Z164,Z3795,Z164,Z164⟩,⟨(R Z1037 u88 88),Z5347,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z2084 104),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2830⟩,⟨⟨(R u15 Z302 15),(R (R Z4541 u60 60) u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1311,Z5623,Z1311,Z1311⟩,⟨(R u107 Z2269 107),Z7763,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z510 u78 78),(R (R Z4873 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1516 u94 94),(R (R Z5840 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2491 49),Z3322⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R Z5143 u78 78),Z923,Z923⟩,⟨(R u104 Z1882 104),(R Z6975 u88 88),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u113 Z2714 113)⟩,⟨⟨Z186,Z3842,Z186,Z186⟩,⟨Z1093,Z5404,Z1093,Z1093⟩,⟨(R u104 Z2100 104),(R Z7392 u16 16),(R u104 Z2100 104),(R u104 Z2100 104)⟩,(R u104 Z2874 104)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4682 u60 60) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1343,(R (R Z5722 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u109 Z2314 109),(R Z7811 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z596,(R (R (R Z4918 u60 60) u78 78) u124 124),Z596,Z596⟩,⟨(R (R Z1621 u79 79) u91 91),(R (R Z5863 u60 60) u124 124),(R (R Z1621 u79 79) u91 91),(R (R Z1621 u79 79) u91 91)⟩,(R u113 Z2519 113),Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z5161 u78 78),Z989,Z989⟩,⟨(R Z1964 u40 40),(R (R (R Z7179 u16 16) u30 30) u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2768⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),(R Z5442 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2197,(R Z7482 u64 64),Z2197,Z2197⟩,Z2946⟩,⟨⟨(R u1 Z414 1),(R (R Z4748 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 (R Z1383 u11 11) 27),(R (R Z5747 u60 60) u124 124),(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,(R u45 Z2331 45),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z616,(R (R Z5009 u60 60) u124 124),Z616,Z616⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z6356 u88 88),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,(R u113 Z2553 113),Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,(R Z5177 u78 78),Z1005,Z1005⟩,⟨(R (R Z2018 u40 40) u47 47),(R (R (R Z7264 u30 30) u64 64) u94 94),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,Z2786⟩,⟨⟨(R Z270 u22 22),(R Z4165 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5495 u22 22),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u107 Z2228 107),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z476,Z4791,Z476,Z476⟩,⟨Z1456,(R (R Z5799 u60 60) u124 124),Z1456,Z1456⟩,(R u109 (R u107 Z2409 107) 109),Z3293⟩,⟨⟨(R Z696 u30 30),(R (R Z5048 u60 60) u124 124),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1768,(R Z6763 u64 64),Z1768,Z1768⟩,(R u113 Z2612 113),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5096 u22 22) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1841,(R Z6847 u64 64),Z1841,Z1841⟩,(R Z2678 u124 124)⟩,⟨⟨Z172,Z3811,Z172,Z172⟩,⟨Z1042,Z5369,Z1042,Z1042⟩,⟨(R u104 Z2088 104),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z2840⟩,⟨⟨(R u15 Z318 15),Z4573,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1321,Z5636,Z1321,Z1321⟩,⟨(R u107 Z2275 107),(R (R Z7774 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R (R Z4895 u60 60) u124 124),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨Z1576,(R (R Z5850 u60 60) u124 124),Z1576,Z1576⟩,(R u113 Z2506 113),Z3337⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,(R Z5147 u78 78),Z929,Z929⟩,⟨(R u45 Z1892 45),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2725 113)⟩,⟨⟨Z190,Z3866,Z190,Z190⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7401,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u104 Z2883 104)⟩,⟨⟨Z380,(R (R Z4697 u60 60) u124 124),Z380,Z380⟩,⟨Z1353,Z5732,Z1353,Z1353⟩,(R u109 Z2319 109),Z3185⟩,⟨⟨Z603,Z4947,Z603,Z603⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5868,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2525 49),Z3401⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,(R Z5165 u78 78),Z993,Z993⟩,⟨(R u104 Z1970 104),(R (R Z7193 u30 30) u94 94),(R u104 Z1970 104),(R u104 Z1970 104)⟩,Z2773⟩,⟨⟨(R u65 Z231 65),(R (R Z3962 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1194 87),(R (R (R Z5470 u22 22) u60 60) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2204,Z7526,Z2204,Z2204⟩,Z2965⟩,⟨⟨(R u65 Z440 65),(R Z4755 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z5758 u60 60) u124 124),Z1413,Z1413⟩,(R u45 Z2335 45),Z3239⟩,⟨⟨(R u45 Z628 45),Z5023,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6476 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2557 113),Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,(R Z5181 u78 78),Z1009,Z1009⟩,⟨(R u104 Z2029 104),(R Z7300 u16 16),(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z2795⟩,⟨⟨Z276,Z4296,Z276,Z276⟩,⟨Z1254,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1254,Z1254⟩,⟨(R u107 Z2237 107),(R (R Z7681 u64 64) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨Z484,(R Z4802 u22 22),Z484,Z484⟩,⟨Z1477,(R (R Z5808 u60 60) u124 124),Z1477,Z1477⟩,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3300⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R (R Z5055 u60 60) u124 124),(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1775,(R Z6776 u16 16),Z1775,Z1775⟩,(R u113 Z2617 113),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5101 u22 22) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1858 u40 40),(R Z6862 u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u49 Z2687 49)⟩,⟨⟨Z177,Z3818,Z177,Z177⟩,⟨(R Z1068 u23 23),Z5384,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z2092 104),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u104 Z2092 104),(R u104 Z2092 104)⟩,Z2853⟩,⟨⟨(R u87 Z336 87),(R (R Z4580 u60 60) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1328 u30 30),Z5646,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2301 45),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z586 u11 11) u16 16),(R Z4905 u78 78),(R (R Z586 u11 11) u16 16),(R (R Z586 u11 11) u16 16)⟩,⟨(R u27 (R u15 Z1584 15) 27),Z5855,(R u27 (R u15 Z1584 15) 27),(R u27 (R u15 Z1584 15) 27)⟩,(R u113 Z2510 113),Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,(R Z5151 u78 78),Z933,Z933⟩,⟨(R u109 Z1918 109),(R Z7060 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2736⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5416 u60 60) u124 124),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7429 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u104 Z386 104),Z4704,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1357,Z5739,Z1357,Z1357⟩,(R u109 Z2323 109),Z3205⟩,⟨⟨Z608,(R Z4965 u22 22),Z608,Z608⟩,⟨Z1658,Z5972,Z1658,Z1658⟩,(R u49 Z2529 49),Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3713,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R (R (R Z5169 u60 60) u78 78) u124 124),Z997,Z997⟩,⟨(R u104 Z1982 104),(R (R Z7239 u30 30) u94 94),(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2777⟩,⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5481 u22 22),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2212 43),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2982⟩,⟨⟨Z459,(R Z4760 u78 78),Z459,Z459⟩,⟨(R u27 Z1418 27),Z5779,(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u45 Z2339 45),Z3252⟩,⟨⟨(R u109 Z663 109),(R (R Z5033 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,(R (R Z6585 u30 30) u94 94),Z1731,Z1731⟩,(R u49 Z2579 49),Z3488⟩⟩,⟨⟨⟨Z148,Z3762,Z148,Z148⟩,⟨Z1023,(R Z5186 u78 78),Z1023,Z1023⟩,⟨Z2048,(R (R Z7319 u16 16) u64 64),Z2048,Z2048⟩,(R Z2812 u23 23)⟩,⟨⟨Z292,(R Z4318 u22 22),Z292,Z292⟩,⟨Z1287,(R (R (R Z5507 u22 22) u60 60) u124 124),Z1287,Z1287⟩,⟨(R u107 Z2241 107),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z495,(R Z4811 u22 22),Z495,Z495⟩,⟨(R Z1491 u30 30),(R (R Z5820 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3310⟩,⟨⟨Z821,(R Z5080 u78 78),Z821,Z821⟩,⟨Z1782,Z6783,Z1782,Z1782⟩,Z2647,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z908 u22 22),(R Z5125 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u104 Z1875 104),(R Z6905 u88 88),(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u49 Z2700 49)⟩,⟨⟨Z182,Z3826,Z182,Z182⟩,⟨Z1076,(R (R Z5394 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u104 Z2096 104),(R Z7380 u16 16),(R u104 Z2096 104),(R u104 Z2096 104)⟩,Z2867⟩,⟨⟨Z354,(R (R Z4612 u60 60) u124 124),Z354,Z354⟩,⟨Z1336,(R (R Z5651 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u45 Z2310 45),(R (R Z7791 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3153⟩,⟨⟨(R (R Z590 u11 11) u16 16),(R Z4911 u78 78),(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,⟨(R u87 Z1600 87),Z5859,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2514 113),Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z968 87),(R Z5155 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1943,(R (R Z7137 u30 30) u94 94),Z1943,Z1943⟩,(R Z2757 u22 22)⟩,⟨⟨(R u1 Z206 1),Z3879,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),(R Z5436 u22 22),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2176,Z7448,Z2176,Z2176⟩,(R u113 Z2930 113)⟩,⟨⟨(R u104 Z394 104),(R (R Z4728 u60 60) u124 124),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u27 Z1365 27),Z5743,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 Z2327 109),(R Z3209 u94 94)⟩,⟨⟨Z612,Z4989,Z612,Z612⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z6289 u16 16) u64 64),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,(R u113 Z2549 113),Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,(R Z5173 u78 78),Z1001,Z1001⟩,⟨Z1994,(R (R Z7257 u30 30) u94 94),Z1994,Z1994⟩,Z2781⟩,⟨⟨Z258,(R (R Z4111 u60 60) u124 124),Z258,Z258⟩,⟨Z1220,(R Z5487 u22 22),Z1220,Z1220⟩,⟨(R u43 Z2222 43),(R Z7647 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2992⟩,⟨⟨Z469,(R Z4766 u78 78),Z469,Z469⟩,⟨Z1427,(R (R Z5786 u60 60) u124 124),Z1427,Z1427⟩,(R u109 Z2360 109),Z3261⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5042,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1746,(R Z6715 u16 16),Z1746,Z1746⟩,(R u113 Z2602 113),Z3495⟩⟩,⟨⟨⟨Z160,Z3769,Z160,Z160⟩,⟨Z1030,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1030,Z1030⟩,⟨(R u104 Z2080 104),(R (R Z7338 u16 16) u88 88),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u87 Z2820 87)⟩,⟨⟨(R Z297 u78 78),(R (R Z4457 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1306 u91 91),Z5606,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2246 43),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z505,Z4858,Z505,Z505⟩,⟨Z1510,(R (R Z5835 u60 60) u124 124),Z1510,Z1510⟩,Z2480,(R Z3316 u124 124)⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R (R (R Z5085 u60 60) u78 78) u124 124),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨(R u43 Z1804 43),Z6796,(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R Z2653 u60 60),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5093 u22 22) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R Z6824 u88 88),Z1833,Z1833⟩,(R Z2675 u124 124)⟩,⟨⟨Z165,Z3799,Z165,Z165⟩,⟨(R Z1038 u88 88),(R (R Z5349 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z2085 104),(R Z7358 u16 16),(R u104 Z2085 104),(R u104 Z2085 104)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u15 Z305 15),(R (R Z4542 u60 60) u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1315,(R (R Z5629 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u107 Z2270 107),(R Z7765 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z511 u78 78),(R (R Z4880 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,Z5841,Z1572,Z1572⟩,(R u49 Z2495 49),Z3323⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R Z5144 u78 78),Z924,Z924⟩,⟨Z1883,(R Z6980 u88 88),Z1883,Z1883⟩,(R u113 Z2718 113)⟩,⟨⟨Z187,Z3847,Z187,Z187⟩,⟨Z1127,(R (R Z5405 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u104 Z2101 104),(R (R Z7394 u16 16) u64 64),(R u104 Z2101 104),(R u104 Z2101 104)⟩,Z2877⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4684 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1347,Z5727,Z1347,Z1347⟩,⟨(R u109 Z2315 109),(R Z7826 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z597,(R Z4919 u78 78),Z597,Z597⟩,⟨Z1625,Z5865,Z1625,Z1625⟩,(R u113 Z2520 113),Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R (R (R Z5162 u60 60) u78 78) u124 124),Z990,Z990⟩,⟨(R Z1965 u40 40),(R Z7185 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2769⟩,⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1191 87),(R Z5456 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2201,(R Z7502 u88 88),Z2201,Z2201⟩,Z2952⟩,⟨⟨(R Z429 u11 11),Z4749,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z5748,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,(R u45 Z2332 45),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z617,Z5011,Z617,Z617⟩,⟨Z1678,Z6384,Z1678,Z1678⟩,(R u113 Z2554 113),Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1006,(R Z5178 u78 78),Z1006,Z1006⟩,⟨(R (R Z2020 u40 40) u47 47),(R Z7271 u64 64),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,Z2787⟩,⟨⟨(R Z271 u22 22),(R Z4167 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R (R Z5496 u22 22) u60 60) u124 124),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u107 Z2229 107),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2998 u124 124)⟩,⟨⟨Z477,Z4793,Z477,Z477⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5804 u60 60) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u109 (R u107 Z2419 107) 109),Z3294⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5051 u60 60) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1771,(R (R Z6767 u16 16) u88 88),Z1771,Z1771⟩,(R u113 Z2613 113),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5097 u22 22) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R (R Z6848 u30 30) u94 94),Z1847,Z1847⟩,(R Z2679 u124 124)⟩,⟨⟨Z173,Z3813,Z173,Z173⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5370 u60 60) u124 124),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z2089 104),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u104 Z2089 104),(R u104 Z2089 104)⟩,Z2841⟩,⟨⟨(R Z323 u23 23),Z4575,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1322,(R (R Z5640 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u107 Z2277 107),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z565,(R (R Z4898 u60 60) u124 124),Z565,Z565⟩,⟨(R u27 (R u15 Z1578 15) 27),(R (R Z5851 u60 60) u124 124),(R u27 (R u15 Z1578 15) 27),(R u27 (R u15 Z1578 15) 27)⟩,(R u113 Z2507 113),Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,(R Z5148 u78 78),Z930,Z930⟩,⟨(R u45 Z1899 45),(R Z7033 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2726 113)⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨(R (R Z1142 u88 88) u94 94),Z5411,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7406,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2888 u88 88)⟩,⟨⟨Z381,(R (R Z4698 u60 60) u124 124),Z381,Z381⟩,⟨(R Z1354 u94 94),(R (R Z5735 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2320 109),Z3189⟩,⟨⟨Z604,(R (R Z4949 u60 60) u124 124),Z604,Z604⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5869 u60 60) u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2526 49),Z3403⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z994,(R Z5166 u78 78),Z994,Z994⟩,⟨(R u104 Z1972 104),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2774⟩,⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5473 u22 22),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2205,(R Z7530 u64 64),Z2205,Z2205⟩,(R Z2968 u60 60)⟩,⟨⟨(R u65 Z446 65),(R Z4757 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1414 27),(R (R Z5765 u60 60) u124 124),(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u45 Z2336 45),Z3241⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z5024,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6569 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2558 113),Z3464⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1017,(R Z5183 u78 78),Z1017,Z1017⟩,⟨(R u104 Z2032 104),(R Z7305 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R Z2809 u23 23)⟩,⟨⟨Z283,Z4299,Z283,Z283⟩,⟨(R u27 Z1255 27),(R Z5504 u22 22),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 Z2238 107),(R (R Z7688 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z485,(R Z4805 u22 22),Z485,Z485⟩,⟨Z1480,(R (R Z5811 u60 60) u124 124),Z1480,Z1480⟩,(R (R (R Z2457 u16 16) u40 40) u47 47),Z3304⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R Z5075 u78 78),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47)⟩,⟨Z1778,(R (R Z6778 u16 16) u64 64),Z1778,Z1778⟩,Z2626,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z904 u22 22),(R Z5116 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1859 u40 40),(R Z6877 u64 64),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u49 Z2688 49)⟩,⟨⟨Z178,Z3820,Z178,Z178⟩,⟨(R u87 Z1070 87),Z5385,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u104 Z2093 104),(R Z7372 u16 16),(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u87 Z345 87),Z4600,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1329 u30 30),(R (R Z5647 u60 60) u124 124),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2306 45),(R (R Z7787 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z587 u11 11) u16 16),(R (R Z4906 u22 22) u78 78),(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,⟨(R u27 Z1585 27),Z5856,(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2511 113),Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R Z5152 u78 78),Z934,Z934⟩,⟨(R u109 Z1925 109),(R Z7065 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2746⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),(R Z5432 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7433 u64 64) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u104 Z388 104),(R (R Z4710 u60 60) u124 124),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1358 u94 94),(R (R Z5740 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2324 109),(R Z3206 u94 94)⟩,⟨⟨Z609,Z4981,Z609,Z609⟩,⟨Z1661,Z5976,Z1661,Z1661⟩,(R u49 Z2530 49),Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,(R Z5170 u78 78),Z998,Z998⟩,⟨(R u104 Z1983 104),(R (R Z7248 u30 30) u94 94),(R u104 Z1983 104),(R u104 Z1983 104)⟩,Z2778⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5484 u22 22),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2213 43),(R (R Z7601 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2989⟩,⟨⟨Z460,(R Z4763 u78 78),Z460,Z460⟩,⟨(R u27 Z1419 27),(R (R Z5780 u60 60) u124 124),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u109 Z2356 109),Z3255⟩,⟨⟨(R u109 Z664 109),Z5036,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1742,(R (R (R Z6597 u30 30) u64 64) u94 94),Z1742,Z1742⟩,(R u49 Z2588 49),Z3489⟩⟩,⟨⟨⟨Z152,Z3763,Z152,Z152⟩,⟨Z1024,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1024,Z1024⟩,⟨(R u104 Z2076 104),(R (R Z7333 u16 16) u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2815⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4357 u22 22) u60 60) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1301 u91 91),(R Z5508 u22 22),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2242,(R (R Z7733 u30 30) u94 94),Z2242,Z2242⟩,(R u107 Z3042 107)⟩,⟨⟨Z499,(R (R Z4835 u60 60) u124 124),Z499,Z499⟩,⟨Z1504,(R (R Z5825 u60 60) u124 124),Z1504,Z1504⟩,(R u104 Z2476 104),(R Z3311 u124 124)⟩,⟨⟨Z822,(R Z5081 u78 78),Z822,Z822⟩,⟨Z1784,Z6788,Z1784,Z1784⟩,(R Z2649 u60 60),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z920,(R Z5126 u78 78),Z920,Z920⟩,⟨(R u104 Z1876 104),(R (R Z6920 u16 16) u88 88),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u113 Z2708 113)⟩,⟨⟨Z183,Z3829,Z183,Z183⟩,⟨Z1077,Z5397,Z1077,Z1077⟩,⟨(R u104 Z2097 104),(R Z7388 u16 16),(R u104 Z2097 104),(R u104 Z2097 104)⟩,Z2868⟩,⟨⟨Z356,(R (R Z4638 u60 60) u124 124),Z356,Z356⟩,⟨Z1337,Z5713,Z1337,Z1337⟩,⟨(R u45 Z2311 45),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3158⟩,⟨⟨Z592,(R Z4913 u78 78),Z592,Z592⟩,⟨Z1602,(R (R Z5860 u60 60) u124 124),Z1602,Z1602⟩,(R u113 Z2515 113),Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z969 87),(R Z5156 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1950,(R (R Z7141 u30 30) u94 94),Z1950,Z1950⟩,(R Z2759 u22 22)⟩,⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1187 87),(R Z5438 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2177,(R Z7452 u64 64),Z2177,Z2177⟩,(R u113 Z2934 113)⟩,⟨⟨(R u104 Z397 104),(R Z4733 u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u27 Z1367 27),(R (R Z5744 u60 60) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u109 Z2328 109),(R Z3210 u94 94)⟩,⟨⟨Z613,Z4990,Z613,Z613⟩,⟨(R Z1674 u94 94),Z6296,(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u113 Z2550 113),Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,(R Z5174 u78 78),Z1002,Z1002⟩,⟨Z1996,(R (R Z7261 u30 30) u94 94),Z1996,Z1996⟩,Z2783⟩,⟨⟨Z262,(R (R Z4112 u60 60) u124 124),Z262,Z262⟩,⟨Z1221,(R Z5490 u22 22),Z1221,Z1221⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),(R Z7648 u88 88),(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,(R Z2993 u124 124)⟩,⟨⟨Z471,(R Z4767 u78 78),Z471,Z471⟩,⟨Z1450,(R (R Z5787 u60 60) u124 124),Z1450,Z1450⟩,(R u109 Z2361 109),Z3262⟩,⟨⟨(R Z693 u16 16),Z5043,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R Z6730 u64 64),Z1754,Z1754⟩,(R u113 Z2603 113),Z3496⟩⟩,⟨⟨⟨Z161,Z3773,Z161,Z161⟩,⟨Z1031,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1031,Z1031⟩,⟨(R u104 Z2081 104),(R (R Z7339 u16 16) u88 88),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z298 u78 78),(R (R Z4458 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1307,Z5611,Z1307,Z1307⟩,⟨(R u43 Z2247 43),Z7749,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z506 u78 78),Z4864,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5836 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u104 Z2481 104),Z3317⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R Z5086 u78 78),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨(R u107 Z1815 107),Z6801,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2654 u60 60),Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5094 u22 22) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,(R (R Z6828 u64 64) u88 88),Z1837,Z1837⟩,(R Z2676 u124 124)⟩,⟨⟨Z166,Z3800,Z166,Z166⟩,⟨(R Z1040 u88 88),Z5364,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z2086 104),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u15 Z309 15),(R (R Z4543 u60 60) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1316,Z5630,Z1316,Z1316⟩,⟨(R u107 Z2272 107),(R (R Z7772 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z542 107),(R (R Z4886 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1573 27),Z5842,(R u27 Z1573 27),(R u27 Z1573 27)⟩,(R u49 Z2497 49),Z3325⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z926,(R (R (R Z5145 u60 60) u78 78) u124 124),Z926,Z926⟩,⟨Z1887,(R (R Z6981 u64 64) u88 88),Z1887,Z1887⟩,(R u113 Z2719 113)⟩,⟨⟨Z188,Z3854,Z188,Z188⟩,⟨Z1128,Z5408,Z1128,Z1128⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7397 u16 16) u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u104 Z2878 104)⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4689,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1348,(R (R Z5729 u60 60) u124 124),Z1348,Z1348⟩,(R u109 Z2316 109),(R Z3183 u30 30)⟩,⟨⟨Z599,(R Z4920 u78 78),Z599,Z599⟩,⟨Z1630,(R (R Z5866 u60 60) u124 124),Z1630,Z1630⟩,(R u113 Z2521 113),Z3395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,(R Z5163 u78 78),Z991,Z991⟩,⟨(R Z1967 u40 40),(R Z7186 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2770⟩,⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),(R Z5458 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2202,(R Z7507 u88 88),Z2202,Z2202⟩,Z2963⟩,⟨⟨(R u65 Z434 65),(R Z4752 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 (R Z1385 u11 11) 27),(R (R Z5750 u60 60) u124 124),(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,(R u45 Z2333 45),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z618,Z5015,Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2555 113),Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1007,(R Z5179 u78 78),Z1007,Z1007⟩,⟨(R (R Z2021 u40 40) u47 47),(R (R Z7295 u16 16) u88 88),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,Z2790⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1226 u23 23),(R (R (R Z5500 u22 22) u60 60) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2230 107),(R (R Z7666 u64 64) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2999⟩,⟨⟨Z478,Z4794,Z478,Z478⟩,⟨(R (R Z1463 u91 91) u124 124),Z5805,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R u109 (R u107 Z2420 107) 109),Z3298⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),Z5053,(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨Z1772,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2614 113),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5098 u22 22) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R (R Z6852 u30 30) u94 94),Z1853,Z1853⟩,(R Z2680 u124 124)⟩,⟨⟨Z175,Z3816,Z175,Z175⟩,⟨(R (R Z1064 u22 22) u23 23),Z5378,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u104 Z2090 104),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u104 Z2090 104),(R u104 Z2090 104)⟩,Z2844⟩,⟨⟨(R u87 Z329 87),Z4576,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1323,Z5643,Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R (R Z7777 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z579,(R (R Z4901 u60 60) u124 124),Z579,Z579⟩,⟨(R u27 Z1579 27),Z5853,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2508 113),Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,(R Z5149 u78 78),Z931,Z931⟩,⟨(R u45 Z1904 45),(R (R Z7056 u16 16) u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2731⟩,⟨⟨Z192,Z3873,Z192,Z192⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5412 u60 60) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7410 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2893⟩,⟨⟨(R u104 Z383 104),(R (R Z4699 u60 60) u124 124),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1355 u94 94),Z5736,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2321 109),Z3195⟩,⟨⟨Z605,(R Z4955 u22 22),Z605,Z605⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5870 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2527 49),Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z995,(R Z5167 u78 78),Z995,Z995⟩,⟨(R u104 Z1973 104),(R Z7236 u88 88),(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2775⟩,⟨⟨(R u65 Z233 65),(R (R Z4038 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5477 u22 22),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2206,(R (R Z7532 u30 30) u94 94),Z2206,Z2206⟩,Z2978⟩,⟨⟨(R u65 Z449 65),(R Z4758 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1415 27),(R (R Z5771 u60 60) u124 124),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u45 Z2337 45),Z3242⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R (R Z5026 u60 60) u124 124),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6573 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2574,Z3465⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1018,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1018,Z1018⟩,⟨Z2038,(R (R Z7306 u16 16) u64 64),Z2038,Z2038⟩,(R Z2810 u23 23)⟩,⟨⟨Z285,(R (R Z4302 u60 60) u124 124),Z285,Z285⟩,⟨Z1279,(R Z5505 u22 22),Z1279,Z1279⟩,⟨(R u107 Z2239 107),(R (R Z7697 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z488,(R Z4809 u22 22),Z488,Z488⟩,⟨(R Z1489 u30 30),(R (R Z5814 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3305⟩,⟨⟨(R (R u15 (R Z750 u11 11) 15) u47 47),(R Z5077 u78 78),(R (R u15 (R Z750 u11 11) 15) u47 47),(R (R u15 (R Z750 u11 11) 15) u47 47)⟩,⟨Z1779,Z6779,Z1779,Z1779⟩,Z2628,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z905 u22 22),(R Z5117 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1862 u40 40),(R Z6885 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u49 Z2694 49)⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,⟨(R u87 Z1071 87),(R (R Z5387 u60 60) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u104 Z2094 104),(R (R Z7376 u16 16) u64 64),(R u104 Z2094 104),(R u104 Z2094 104)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R Z348 u79 79),(R (R Z4609 u60 60) u124 124),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R Z1330 u30 30),Z5648,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2308 45),(R (R Z7789 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z588 u11 11) u16 16),(R Z4908 u78 78),(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,⟨(R u15 Z1588 15),(R (R Z5857 u60 60) u124 124),(R u15 Z1588 15),(R u15 Z1588 15)⟩,(R u113 Z2512 113),Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z5153 u78 78),Z936,Z936⟩,⟨(R u109 Z1931 109),(R (R Z7067 u16 16) u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2748⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5434 u22 22),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2155,(R (R Z7435 u30 30) u94 94),Z2155,Z2155⟩,(R u113 Z2924 113)⟩,⟨⟨Z390,(R (R Z4712 u60 60) u124 124),Z390,Z390⟩,⟨(R Z1359 u94 94),Z5741,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2325 109),(R Z3207 u94 94)⟩,⟨⟨Z610,Z4983,Z610,Z610⟩,⟨Z1670,(R Z5984 u88 88),Z1670,Z1670⟩,(R u49 Z2531 49),Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,(R Z5171 u78 78),Z999,Z999⟩,⟨(R u104 Z1985 104),Z7255,(R u104 Z1985 104),(R u104 Z1985 104)⟩,Z2779⟩,⟨⟨Z249,(R (R Z4109 u60 60) u124 124),Z249,Z249⟩,⟨Z1218,(R (R (R Z5485 u22 22) u60 60) u124 124),Z1218,Z1218⟩,⟨(R u43 Z2216 43),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2990⟩,⟨⟨Z465,(R Z4764 u78 78),Z465,Z465⟩,⟨(R u27 Z1421 27),(R (R Z5783 u60 60) u124 124),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u109 Z2357 109),Z3258⟩,⟨⟨(R (R Z665 u78 78) u79 79),Z5037,(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨Z1743,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1743,Z1743⟩,(R u49 Z2590 49),Z3491⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨Z1025,(R Z5188 u78 78),Z1025,Z1025⟩,⟨(R u104 Z2077 104),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u87 Z2817 87)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4358 u22 22) u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1302 u91 91),Z5603,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2243 43),(R (R Z7737 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z500,(R (R Z4856 u60 60) u124 124),Z500,Z500⟩,⟨Z1506,(R (R Z5829 u60 60) u124 124),Z1506,Z1506⟩,Z2477,(R Z3313 u124 124)⟩,⟨⟨Z823,(R Z5083 u78 78),Z823,Z823⟩,⟨(R u43 Z1789 43),(R Z6792 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2650 u60 60),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,(R Z5138 u78 78),Z921,Z921⟩,⟨Z1879,(R Z6928 u16 16),Z1879,Z1879⟩,(R u113 Z2712 113)⟩,⟨⟨Z184,Z3830,Z184,Z184⟩,⟨(R u87 Z1082 87),(R (R Z5400 u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u104 Z2098 104),(R Z7389 u16 16),(R u104 Z2098 104),(R u104 Z2098 104)⟩,(R u104 Z2869 104)⟩,⟨⟨Z359,(R (R Z4640 u60 60) u124 124),Z359,Z359⟩,⟨Z1341,(R (R Z5714 u60 60) u124 124),Z1341,Z1341⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R (R Z7795 u30 30) u64 64) u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R Z3179 u64 64)⟩,⟨⟨Z593,(R Z4916 u78 78),Z593,Z593⟩,⟨(R u87 Z1607 87),(R (R Z5861 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2516 113),Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z981 87),(R Z5158 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1953,(R (R (R Z7144 u30 30) u64 64) u94 94),Z1953,Z1953⟩,Z2762⟩,⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1188 87),(R Z5439 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2178,(R (R Z7459 u30 30) u94 94),Z2178,Z2178⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z400 u88 88),Z4738,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1369 27),Z5745,(R u27 Z1369 27),(R u27 Z1369 27)⟩,Z2329,Z3211⟩,⟨⟨Z614,Z5006,Z614,Z614⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6304 u88 88),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,(R u113 Z2551 113),Z3454⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1003,Z1003⟩,⟨Z2012,(R (R Z7262 u30 30) u94 94),Z2012,Z2012⟩,Z2784⟩,⟨⟨Z265,(R (R Z4130 u22 22) u78 78),Z265,Z265⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R (R Z5491 u22 22) u60 60) u124 124),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u107 Z2226 107),(R (R Z7651 u64 64) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2994 u124 124)⟩,⟨⟨Z472,Z4788,Z472,Z472⟩,⟨Z1451,(R (R Z5793 u60 60) u124 124),Z1451,Z1451⟩,(R u109 Z2363 109),Z3263⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5044 u60 60) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1755,(R Z6732 u16 16),Z1755,Z1755⟩,(R u113 Z2604 113),Z3498⟩⟩,⟨⟨⟨Z162,Z3793,Z162,Z162⟩,⟨Z1035,(R Z5192 u78 78),Z1035,Z1035⟩,⟨(R u104 Z2082 104),(R (R Z7340 u16 16) u88 88),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z299 u78 78),(R (R Z4459 u60 60) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1309,(R (R Z5614 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u43 Z2249 43),Z7759,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z507 u78 78),(R (R Z4865 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1514 u94 94),Z5838,(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2484,Z3318⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z5087 u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R u107 Z1818 107),(R Z6805 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2661,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32013 ok32013)
