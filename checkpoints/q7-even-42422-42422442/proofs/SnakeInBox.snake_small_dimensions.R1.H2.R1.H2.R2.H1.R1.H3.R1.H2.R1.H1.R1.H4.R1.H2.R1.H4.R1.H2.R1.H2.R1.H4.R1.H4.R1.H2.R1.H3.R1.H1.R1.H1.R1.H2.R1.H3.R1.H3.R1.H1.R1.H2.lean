import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529118) (lf 720654014831771656) (lf 57349)) (node (lf 1946378251) (lf 100067101294627) (lf 1071984262045859944) (lf 1946378251)) (node (lf 69823216705567) (lf 10603528222) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510288921) (lf 1004379691844468744) (lf 6510288921) (lf 6510288921))) (node (node (lf 22541666230281) (lf 3260709) (lf 7674638245168773726220) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 1144019869408149568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512007) (lf 864791188308672552) (lf 13490512007) (lf 13490512007)) (node (lf 12986944728738600517712) (lf 950352989393338382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794823) (lf 3473749) (lf 1071946882005975076) (lf 43432789794823)) (node (lf 1369155863667154984) (lf 954846689523630104) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 112713566560397) (lf 1008922876307046484) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040680) (lf 1004393987374891044) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 12013723795) (lf 13087408144) (lf 936838887815708708) (lf 12013723795)) (node (lf 34638307581975) (lf 327708) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085524113) (lf 9371783757939645825076) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194289) (lf 1071972721602969648) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1335435) (lf 1843393) (lf 1098966279136378888) (lf 1335435)) (node (lf 10551960965571011592206) (lf 13087719478) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9371810785588751548574) (lf 102265185058846) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 680011) (lf 950363984107126792) (lf 680011) (lf 680011))) (node (node (lf 900799099506311300) (lf 3260721) (lf 738678309348737038) (lf 900799099506311300)) (node (lf 22542605918217) (lf 9663905808) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 954868679756480552) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 122606285127700) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3490145) (lf 93469226663978) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 1008889885857480728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 109963377180726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 1071979317867429924) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 13087637532) (lf 936839987327336486) (lf 99516071190661)) (node (lf 35737953558553) (lf 123156845821980) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728659) (lf 8265096208204882935862) (lf 1728659) (lf 1728659)) (node (lf 7852679253) (lf 122609505796152) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 8560081958509419560968) (lf 9463472261)) (node (lf 106113677910161) (lf 15033983072) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 9371765731446508404766) (lf 565315) (lf 565315)) (node (lf 2056403) (lf 1004392886252634124) (lf 2056403) (lf 2056403))) (node (node (lf 11476787339) (lf 3309885) (lf 738678309751390228) (lf 11476787339)) (node (lf 57727649128457) (lf 837764098355052560) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 1144037459110920232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 122605479493652) (lf 7047258149) (lf 7047258149))) (node (node (lf 88520417992845) (lf 3309933) (lf 127554087092280) (lf 88520417992845)) (node (lf 3825639475) (lf 123155503644696) (lf 3825639475) (lf 3825639475)) (node (lf 44535523155985) (lf 112163071557696) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503584177088541573222) (lf 1099000915765919782) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3691241495) (lf 123158389325852) (lf 1098975073886732336) (lf 3691241495)) (node (lf 105015911276715) (lf 900818886352863260) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003002018649834406036) (lf 9372026955618059157562) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023667) (lf 1071979319612260414) (lf 2023667) (lf 2023667)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 6493893502061884063756) (lf 2617368583)) (node (lf 1351843) (lf 1008913531129298998) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 1409064) (lf 117111478853765) (lf 117111478853765)) (node (lf 761885) (lf 1004417075508805644) (lf 761885) (lf 761885))) (node (node (lf 112711552835723) (lf 3490121) (lf 792714902036152340) (lf 112711552835723)) (node (lf 97318390292645) (lf 9371783738148436525072) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 900819992575541302) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927751) (lf 104464342736958) (lf 7449927751) (lf 7449927751))) (node (node (lf 114909770817673) (lf 3375485) (lf 1071984265401319528) (lf 114909770817673)) (node (lf 134702322573461) (lf 8855274908481676066840) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192721) (lf 116562057658446) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 1098994318964588586) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84628054252196339615170568) (lf 954870333990141982) (lf 1098976173398360114) (lf 84628054252196339615170568)) (node (lf 483381) (lf 927847081589604380) (lf 483381) (lf 483381)) (node (lf 2023641) (lf 8855355999663247949896) (lf 2023641) (lf 2023641)) (node (lf 1007731) (lf 127558314983528) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 155659) (lf 17114816759) (lf 6493920521460625080328) (lf 155659)) (node (lf 10671579283) (lf 123156846370912) (lf 10671579283) (lf 10671579283)) (node (lf 11732696719070832541726) (lf 864777994169024542) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1777877) (lf 116009215262728) (lf 1777877) (lf 1777877))) (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 936825693676175372) (lf 79790579942186610048679940)) (node (lf 10847144912192706764834) (lf 1144024269602144328) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8486430125394151096454) (lf 1144014369366392872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101206689) (lf 950357387439915022) (lf 15101206689) (lf 15101206689))) (node (node (lf 113809185431691) (lf 3408215) (lf 801732003874881574) (lf 113809185431691)) (node (lf 106114751766673) (lf 711652306692849688) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793800333) (lf 100067638165556) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789404873) (lf 950357388916310052) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46731190509587) (lf 13087473688) (lf 1098968476816965668) (lf 46731190509587)) (node (lf 105015642841255) (lf 105557411561500) (lf 105015642841255) (lf 105015642841255)) (node (lf 8265082710607389065360) (lf 8265096207105371308084) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 122607492333618) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 7674584199774221926408) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 12885426211) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 113260301500446) (lf 1581121) (lf 1581121)) (node (lf 1007643) (lf 1004417075240370184) (lf 1007643) (lf 1007643))) (node (node (lf 1138699) (lf 3309875) (lf 855771899660582926) (lf 1138699)) (node (lf 57727649128487) (lf 1008885487810871312) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 918844280247222312) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 1004396185324437524) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3195235) (lf 936845490254381104) (lf 26939175854089)) (node (lf 133602945179827) (lf 927836091439497240) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967695) (lf 123157516910646) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 1004399485067329574) (lf 15772246187) (lf 15772246187))) (node (node (lf 810731505810817156) (lf 107214463729692) (lf 8560226090190170095654) (lf 810731505810817156)) (node (lf 35737953443865) (lf 12482723868) (lf 35737953443865) (lf 35737953443865)) (node (lf 64327135043605) (lf 7600923351756606799930) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662549) (lf 14966161464) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 936823494652919816) (lf 10000375941)) (node (lf 123705863905425) (lf 819754099167117364) (lf 123705863905425) (lf 123705863905425)) (node (lf 1663171) (lf 7600896314765679738910) (lf 1663171) (lf 1663171)) (node (lf 2056347) (lf 1004396184787566604) (lf 2056347) (lf 2056347))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 87970862792724) (lf 7453250302387237781643)) (node (lf 1342130966965346338) (lf 105562780467216) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1663051) (lf 12886310976) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 116009483894820) (lf 7852564517) (lf 7852564517))) (node (node (lf 97316511015049) (lf 3375473) (lf 936853186835775550) (lf 97316511015049)) (node (lf 3557187605) (lf 7084360455804573614104) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192783) (lf 131954281152576) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 116009885696042) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893319) (lf 107212987236382) (lf 8560172052492199690288) (lf 10268893319)) (node (lf 138001528610987) (lf 864791188308672540) (lf 138001528610987) (lf 138001528610987)) (node (lf 974937) (lf 7600977398250670227520) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 1044951125180874820) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 738678309214519308) (lf 11208302727)) (node (lf 1351717) (lf 918841538850160698) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 12885426216) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160135106764) (lf 122604942622732) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 112711552835717) (lf 3375437) (lf 1098959680723943444) (lf 112711552835717)) (node (lf 792728653582860428) (lf 8265006115321614434320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162629) (lf 900822191598796858) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 116011631378500) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 1099009161700474990) (lf 7674566190327676371080)) (node (lf 134152566751380) (lf 7822284261949826400280) (lf 134152566751380) (lf 134152566751380)) (node (lf 114912858316945) (lf 123159530176596) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 116010288349232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954929289) (lf 327715) (lf 936856480001851448) (lf 88520954929289)) (node (lf 532509) (lf 1144024264971190300) (lf 532509) (lf 532509)) (node (lf 1728663) (lf 9371954905720602493000) (lf 1728663) (lf 1728663)) (node (lf 17114816747) (lf 1099005867393450088) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1204357) (lf 17114718399) (lf 747685508200841224) (lf 1204357)) (node (lf 12550627467) (lf 139649520787582) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117047) (lf 1008893184392364062) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272217) (lf 950350789967396872) (lf 15101272217) (lf 15101272217))) (node (node (lf 110510650499207) (lf 3195179) (lf 7674728317161321299980) (lf 110510650499207)) (node (lf 127005875298439) (lf 1080980471888609364) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 927843783054671912) (lf 57729796874309) (lf 57729796874309)) (node (lf 942181) (lf 950373880114577422) (lf 942181) (lf 942181))) (node (node (lf 113810124955787) (lf 3391835) (lf 1044926383753330726) (lf 113810124955787)) (node (lf 105564995944592) (lf 6862900447727854010392) (lf 105564995944592) (lf 105564995944592)) (node (lf 990906280989769868) (lf 112162266251316) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15638241481) (lf 1004407181514620964) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190509573) (lf 878307490654584856) (lf 1044925280752042020) (lf 46731190509573)) (node (lf 1107989974220161190) (lf 116553870016540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8855446076609772716176) (lf 7379535399074901999670) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8255332403) (lf 1044951123972915250) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 747672308692598792) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 13423108168) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362543153) (lf 139648580960286) (lf 4362543153) (lf 4362543153)) (node (lf 1810635) (lf 122604674187272) (lf 1810635) (lf 1810635))) (node (node (lf 2885804043) (lf 3211577) (lf 1098966279539032078) (lf 2885804043)) (node (lf 31339370061861) (lf 9664004112) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906181) (lf 1144026463994478632) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 116008409301012) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3342691) (lf 1098975076840013872) (lf 44531361882121)) (node (lf 133603213631667) (lf 98966247473176) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 109963645616186) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194637) (lf 1004407181648838694) (lf 7584194637) (lf 7584194637))) (node (node (lf 954862087049461892) (lf 107214866432028) (lf 7674638261661448142890) (lf 954862087049461892)) (node (lf 1531963) (lf 13825064988) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 7600959380553625829434) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547829) (lf 134155384815672) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 855758703239348232) (lf 13221666949)) (node (lf 1008894837821472912) (lf 1008913530995081268) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734143692805) (lf 9371783745845017919518) (lf 46734143692805) (lf 46734143692805)) (node (lf 6510321741) (lf 1004400582834143244) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143965709) (lf 3547567) (lf 87970863218708) (lf 42333143965709)) (node (lf 102815948431499) (lf 131951059927056) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302214667) (lf 15033794656) (lf 5302214667) (lf 5302214667)) (node (lf 15638241445) (lf 116009886548010) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559503) (lf 3482023) (lf 1098982773421408318) (lf 114910844559503)) (node (lf 7852204085) (lf 7084369463003828371480) (lf 7852204085) (lf 7852204085)) (node (lf 62127843418185) (lf 116561655005256) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 1004410480452206634) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671546503) (lf 878300893987373086) (lf 936845486764720176) (lf 10671546503)) (node (lf 1126004372998078634) (lf 1008906378532012060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778263) (lf 8265069192104676802624) (lf 778263) (lf 778263)) (node (lf 16577781943) (lf 1071979320014913604) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 855771899526365196) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 1144016568389681187) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 14227767336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1040479) (lf 1099000914021089292) (lf 1040479) (lf 1040479))) (node (node (lf 918828891447050372) (lf 3359055) (lf 747687708834709540) (lf 918828891447050372)) (node (lf 95119165653132) (lf 94568200765464) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928551661581) (lf 1080966176693944378) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 127557510103144) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 8560036937906308562980) (lf 7674638256168252833928)) (node (lf 34638441930803) (lf 10603446300) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085573265) (lf 139653010145376) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 950367285326413872) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 720660063086346376) (lf 107214597963816) (lf 1098992666072973368) (lf 720660063086346376)) (node (lf 35738356244535) (lf 1144026463994478620) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023623) (lf 8855446074954330406990) (lf 2023623) (lf 2023623)) (node (lf 1144052310303654074) (lf 134155384815724) (lf 1144052310303654074) (lf 1144052310303654074))))) (node (node (node (node (lf 1204359) (lf 2089153) (lf 936836692550746120) (lf 1204359)) (node (lf 1946329101) (lf 13087703092) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866527) (lf 819749700785061918) (lf 140200551866527) (lf 140200551866527)) (node (lf 761931) (lf 1004399483054063624) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3326251) (lf 1044912086612508684) (lf 110511187370117)) (node (lf 1035927981061849222) (lf 684626310882066448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 1144016568389681192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942147) (lf 122605076840462) (lf 942147) (lf 942147))) (node (node (lf 927820697673220230) (lf 3375457) (lf 801734202898137130) (lf 927820697673220230)) (node (lf 1466419) (lf 9371657641756916432920) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 131953475846196) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1044951123033391140) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 1144021517937393688) (lf 8560081975002093977638) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 1409052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679955) (lf 7527136373262611120182) (lf 679955) (lf 679955)) (node (lf 16577880243) (lf 116011227922488) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 7674611221371986198536) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 13825761358) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575585) (lf 9371756724247253647390) (lf 12953575585) (lf 12953575585)) (node (lf 1827019) (lf 950340894631034892) (lf 1827019) (lf 1827019))) (node (node (lf 10403029131) (lf 3178813) (lf 8560226076996030562318) (lf 10403029131)) (node (lf 57728185999397) (lf 954842291477217296) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013001) (lf 1144027563506122792) (lf 119311039013001) (lf 119311039013001)) (node (lf 8929278100447367282850) (lf 950367283447365652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605750796) (lf 3342697) (lf 1098976176351641650) (lf 10035389090457605750796)) (node (lf 8929043885775664726162) (lf 109961363914776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 123157785346106) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 116009617686566) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080579607) (lf 113260637044764) (lf 855780690384846896) (lf 2080579607)) (node (lf 3959775259) (lf 17046683676) (lf 3959775259) (lf 3959775259)) (node (lf 121510330671253) (lf 9371864826031473524794) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1044957721847988286) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 8781587002582412951560) (lf 1006706695)) (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 8265042151815214858270) (lf 117111747322053) (lf 117111747322053)) (node (lf 761941) (lf 1004407179904008204) (lf 761941) (lf 761941))) (node (node (lf 9887797112474035109892) (lf 3293509) (lf 738671706507608084) (lf 9887797112474035109892)) (node (lf 837764100167843978) (lf 8264952072126085890064) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980235) (lf 918833291573428276) (lf 13758980235) (lf 13758980235)) (node (lf 1099005867796758692) (lf 116010423418930) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 97317584773261) (lf 3252619) (lf 1044949473497514064) (lf 97317584773261)) (node (lf 7852171301) (lf 7527109335172172431384) (lf 7852171301) (lf 7852171301)) (node (lf 62127843418129) (lf 113263388508236) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144045712696983758) (lf 1044957720505810986) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1253401) (lf 878304192522305566) (lf 8781695110963702595632) (lf 1253401)) (node (lf 9224227823600260169882) (lf 918836583665713180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038938879508502) (lf 9371900858127027437632) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007257) (lf 122609506025552) (lf 2007257) (lf 2007257)))) (node (node (node (lf 1122313) (lf 3522847) (lf 738667308461096972) (lf 1122313)) (node (lf 125905692565637) (lf 927847087293972544) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528711) (lf 900818886352863272) (lf 4899528711) (lf 4899528711)) (node (lf 2089183) (lf 950349690858405902) (lf 2089183) (lf 2089183))) (node (node (lf 17043571204103) (lf 3539279) (lf 855774099891798052) (lf 17043571204103)) (node (lf 62126769446953) (lf 837753097467166744) (lf 62126769446953) (lf 62126769446953)) (node (lf 100344827939109294114947084) (lf 1144024268058640456) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 130856850292846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82814444134824463330082835) (lf 107214597963811) (lf 8560081973902582349860) (lf 82814444134824463330082835)) (node (lf 34638441930775) (lf 927828389891653660) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912724066449) (lf 8264961099116549947444) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194345) (lf 1044951123838697520) (lf 16175194345) (lf 16175194345))) (node (node (lf 972865490711134344) (lf 131954482479144) (lf 1044949470007853136) (lf 972865490711134344)) (node (lf 69823350956087) (lf 1144030862041055260) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288981) (lf 116007872749580) (lf 6510288981) (lf 6510288981)) (node (lf 958557) (lf 6493884492663606050824) (lf 958557) (lf 958557)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902398014) (lf 6493893499862860808200) (lf 90117)) (node (lf 3959660571) (lf 102266124582947) (lf 3959660571) (lf 3959660571)) (node (lf 69823216672799) (lf 810734797835272222) (lf 69823216672799) (lf 69823216672799)) (node (lf 5973286937) (lf 950337595827666952) (lf 5973286937) (lf 5973286937))) (node (node (lf 40133852274697) (lf 3309861) (lf 8560081960708442816524) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 1144021520621748288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843527) (lf 927841584031383592) (lf 15503843527) (lf 15503843527)) (node (lf 1585320401457348696) (lf 1004396184921784334) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9961376916589078724614) (lf 3490133) (lf 1098968479770247204) (lf 9961376916589078724614)) (node (lf 1369155862660448272) (lf 1008889885857382424) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 121510062301381) (lf 1080987067414872160) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 950352990869733412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 89620398440472) (lf 1044925280483213348) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 98959536488476) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178546321) (lf 7822284277342989189172) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507191877809) (lf 1098994319367241776) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1597579) (lf 139654084690112) (lf 6125057697579801018376) (lf 1597579)) (node (lf 10551960982613777399830) (lf 12482723875) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1144019871287689374) (lf 105563719991326) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1007699) (lf 1004407179635572744) (lf 1007699) (lf 1007699))) (node (node (lf 900803497552822404) (lf 3309873) (lf 747685508603494414) (lf 900803497552822404)) (node (lf 57727112241189) (lf 837748699420655632) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 1008911876090232872) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 950349691261059092) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3514795) (lf 96767761121328) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 1143997876691861528) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465358) (lf 112162400469046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 1098994318561935396) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 1335324) (lf 1044926379994841126) (lf 117108257235077)) (node (lf 31339772715033) (lf 131952938975260) (lf 31339772715033) (lf 31339772715033)) (node (lf 1744981) (lf 9371954895824997842998) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 127557509644344) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 792708308456046600) (lf 10000343173)) (node (lf 123705863954577) (lf 16107724912) (lf 123705863954577) (lf 123705863954577)) (node (lf 614467) (lf 7084387480700872769566) (lf 614467) (lf 614467)) (node (lf 1728667) (lf 950350790235832332) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3162431) (lf 747685509006147604) (lf 13624270987)) (node (lf 57728185999369) (lf 98965710602256) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262138234951729288) (lf 12081004596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 1071972719723921428) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015053) (lf 3342701) (lf 10738303032) (lf 97316511015053)) (node (lf 31339638579237) (lf 131951596797976) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412361) (lf 113262583201856) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 950356289807319082) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691175943) (lf 131954482479132) (lf 7674701315354766327856) (lf 3691175943)) (node (lf 105015911276699) (lf 1008905279020367900) (lf 105015911276699) (lf 105015911276699)) (node (lf 9002984002601856041108) (lf 7600959383852160712768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089207) (lf 1098994320306765886) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 7674485122781442850828) (lf 4764852231)) (node (lf 1368227) (lf 1144021519950659638) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 12080021544) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305045) (lf 1044951121422778380) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743109) (lf 3539273) (lf 7674638249566820237332) (lf 95117487743109)) (node (lf 97318390292621) (lf 7379562399781945344016) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 918834391085056054) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 116011228725310) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559497) (lf 3391869) (lf 1099005863165591656) (lf 114910844559497)) (node (lf 134702322458773) (lf 9371783742546483036184) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858317001) (lf 123159127523406) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 1099000916034355242) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573028832560988168) (lf 1008913529518686238) (lf 936853181466918968) (lf 10330573028832560988168)) (node (lf 483357) (lf 1008911876090232860) (lf 483357) (lf 483357)) (node (lf 1777815) (lf 8265069196502723313736) (lf 1777815) (lf 1777815)) (node (lf 1007675) (lf 1071984268823871592) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816751) (lf 7674512142180183867400) (lf 77978150488493595035746308)) (node (lf 10671579275) (lf 123158389948512) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 918821190502776862) (lf 106115691405495) (lf 106115691405495)) (node (lf 14564368537) (lf 122606285029384) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 1044912086343680012) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 1008918479804039244) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 864793387331960872) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 116008006647822) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 87420906365063) (lf 3424599) (lf 91270202982438) (lf 87420906365063)) (node (lf 132504104607917) (lf 774706007527112728) (lf 132504104607917) (lf 132504104607917)) (node (lf 990906280989769924) (lf 102266661453876) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15638257865) (lf 116009483042852) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004497941) (lf 878301993096364056) (lf 8560226089090658467876) (lf 29139004497941)) (node (lf 105015642841239) (lf 109955994943516) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855378520966094717072) (lf 9371954894725486215220) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16174948529) (lf 950363986925699122) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8560027915313891016712) (lf 1089541)) (node (lf 88521357615247) (lf 12886237248) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592313) (lf 116558836432926) (lf 4362592313) (lf 4362592313)) (node (lf 104576584825608356753915930) (lf 1044951121154342920) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1006739467) (lf 3359031) (lf 882793497424855054) (lf 1006739467)) (node (lf 31338833174537) (lf 711647908646338576) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013061) (lf 1008916274136809512) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892547) (lf 950356288330924052) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3228003) (lf 1044931881311469616) (lf 44531361898505)) (node (lf 102816485367955) (lf 954857689203769368) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717199) (lf 131953610063926) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126030764498567338) (lf 950357389050527782) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 954846693886673028) (lf 100066497314844) (lf 936839989206581286) (lf 954846693886673028)) (node (lf 94298575369917379513745432) (lf 12885426204) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 102762974726248130400632900) (lf 7822284280641524072506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662517) (lf 130856044576824) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074117765) (lf 3326223) (lf 1044909887320424456) (lf 11074117765)) (node (lf 123708011454617) (lf 837768497676632116) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 7822257243650597011486) (lf 1613893) (lf 1613893)) (node (lf 9224371956932425629850) (lf 950356287794053132) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1155085) (lf 3375425) (lf 855771900063236116) (lf 1155085)) (node (lf 1342130965958639626) (lf 112159850332176) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5302231115) (lf 13423181896) (lf 5302231115) (lf 5302231115)) (node (lf 6778560549) (lf 122606553661476) (lf 6778560549) (lf 6778560549))) (node (node (lf 114908697059465) (lf 3408241) (lf 1044939577892864062) (lf 114908697059465)) (node (lf 7852171315) (lf 8264952076524132401176) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412305) (lf 139650862661696) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773485263) (lf 950363986388828202) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175639) (lf 107213927727134) (lf 882802291236175920) (lf 12282175639)) (node (lf 102816351084699) (lf 900819985864507420) (lf 102816351084699) (lf 102816351084699)) (node (lf 729111) (lf 8265060184905422045248) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 116011630952516) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 747685508469276684) (lf 13355786375)) (node (lf 10773132748219717271556) (lf 1080966172666970147) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670172896167502018) (lf 13422362664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826911) (lf 1071972719187050508) (lf 1826911) (lf 1826911))) (node (node (lf 774698310208405636) (lf 3391821) (lf 7674728321559367811092) (lf 774698310208405636)) (node (lf 96768634470564) (lf 8855301925681393827856) (lf 96768634470564) (lf 96768634470564)) (node (lf 44535388872717) (lf 918836590108311610) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 122608701145156) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 6494001601647080685604) (lf 7674638247921714299016)) (node (lf 1098977826827436180) (lf 9371810764144247308312) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709085573321) (lf 131955623329876) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 122607358115888) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88520954912905) (lf 1335336) (lf 107759387836472) (lf 88520954912905)) (node (lf 434205) (lf 927853678659469340) (lf 434205) (lf 434205)) (node (lf 1827015) (lf 8265069198701746569292) (lf 1827015) (lf 1827015)) (node (lf 17114816699) (lf 130856044576876) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 792721504474628104) (lf 1335429)) (node (lf 837756402512576650) (lf 139651064365182) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117023) (lf 1144001175226744862) (lf 140200686117023) (lf 140200686117023)) (node (lf 1777865) (lf 950352988990685192) (lf 1777865) (lf 1777865))) (node (node (lf 110511187370119) (lf 3244331) (lf 8560226075896518934540) (lf 110511187370119)) (node (lf 100066766635142) (lf 1144030866671910996) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535120437257) (lf 954865381221548072) (lf 44535120437257) (lf 44535120437257)) (node (lf 876647) (lf 1004417075643023374) (lf 876647) (lf 876647))) (node (node (lf 113810124955783) (lf 3440987) (lf 91270203408422) (lf 113810124955783)) (node (lf 131953275011216) (lf 7379409281792660979736) (lf 131953275011216) (lf 131953275011216)) (node (lf 990904631520952460) (lf 113261777895476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175145161) (lf 950367284521107492) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801187861) (lf 900827138058944536) (lf 9003056033251550101540) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 123151745089564) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728595) (lf 7527109351664846848054) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 116010422992946) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 7674593206973476683784) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 13423370312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047669808) (lf 6715425577628246376478) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056413) (lf 1071979315988381704) (lf 2056413) (lf 2056413))) (node (node (lf 5033287691) (lf 3227961) (lf 7674638246268285353998) (lf 5033287691)) (node (lf 26940786647049) (lf 837748699420753936) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 954876376337989672) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925283) (lf 122605479067668) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398541) (lf 3178857) (lf 97867272749106) (lf 44533509398541)) (node (lf 133603213598867) (lf 100065759117336) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297806) (lf 112162668904506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429734148749317144652) (lf 950367284655325222) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 954862087250813060) (lf 107215269134364) (lf 936842188229836842) (lf 954862087250813060)) (node (lf 4228341811) (lf 14227767324) (lf 4228341811) (lf 4228341811)) (node (lf 119311307415701) (lf 8855337977568157040698) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443416757) (lf 950367286265937982) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 7674728314962298044424) (lf 13221798021)) (node (lf 1008911880453079192) (lf 1080962877555081268) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926681079912863791333380) (lf 7527136360068471586846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794717) (lf 116007872430092) (lf 794717) (lf 794717))) (node (node (lf 9887580933094851559428) (lf 3178821) (lf 1071944682177413140) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 139647641436176) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291179273090748661770) (lf 16107536496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443547845) (lf 122606956314666) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520417976457) (lf 3506545) (lf 936856485370658884) (lf 88520417976457)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 123158724870216) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080995317913796814) (lf 950373881993625642) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282224791) (lf 819744752982736926) (lf 8781587024572645507120) (lf 12282224791)) (node (lf 1126004372998078618) (lf 1144014369366392860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 974919) (lf 8855365002464456196160) (lf 974919) (lf 974919)) (node (lf 2023669) (lf 1098994320709419076) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 936836692819181580) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 1144016568389754938) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 15033172008) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778271) (lf 950340894765252622) (lf 778271) (lf 778271))) (node (node (lf 1171471) (lf 3408207) (lf 792723705108496420) (lf 1171471)) (node (lf 96768634421388) (lf 10200776728) (lf 96768634421388) (lf 96768634421388)) (node (lf 100344827939109294114947140) (lf 1144016571477246010) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 127558315409512) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3506559) (lf 8781397866791225835556) (lf 1204243)) (node (lf 31339772796967) (lf 819741997224149020) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595473) (lf 139654083887216) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 1004410480854859824) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7969714099905612644488) (lf 107215269134376) (lf 127550597431352) (lf 7969714099905612644488)) (node (lf 35738356244511) (lf 1008919572671741980) (lf 35738356244511) (lf 35738356244511)) (node (lf 1630359) (lf 9371954909019137376334) (lf 1630359) (lf 1630359)) (node (lf 1007733) (lf 5239505895649074839560) (lf 1007733) (lf 1007733))))) (node (node (node (node (lf 1335431) (lf 17114603713) (lf 1044923083607834632) (lf 1335431)) (node (lf 10478164980977407000588) (lf 12214255651) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551833759) (lf 837764099294576670) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007709) (lf 950357387037261832) (lf 1007709) (lf 1007709))) (node (node (lf 110511187435657) (lf 3178801) (lf 8781695091172493295628) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 83572547584016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 900825483422728232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106994141370981130044981282) (lf 1071979316391034894) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927828394321764490) (lf 3408225) (lf 93469226237994) (lf 927828394321764490)) (node (lf 32439284441139) (lf 10200875032) (lf 32439284441139) (lf 32439284441139)) (node (lf 43435743043599) (lf 139650057355316) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742763) (lf 1044957720103157796) (lf 7315742763) (lf 7315742763))) (node (node (lf 99516071190675) (lf 107212987154460) (lf 792724801130463270) (lf 99516071190675)) (node (lf 31339772813353) (lf 105564659515420) (lf 31339772813353) (lf 31339772813353)) (node (lf 1745107) (lf 7600923349557583544374) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 122608297689144) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 792708304966385672) (lf 2483200005)) (node (lf 88521357598865) (lf 13826023502) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953460897) (lf 6863008537417445982238) (lf 12953460897) (lf 12953460897)) (node (lf 2056415) (lf 1004384090159480844) (lf 2056415) (lf 2056415))) (node (node (lf 11476770955) (lf 3195197) (lf 936826795067047950) (lf 11476770955)) (node (lf 57727112224777) (lf 1008885487810969616) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 1080980466318344232) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876069) (lf 950373880517230612) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605750792) (lf 3178861) (lf 104464342564920) (lf 10035389090457605750792)) (node (lf 8929061900174174208146) (lf 112160387203096) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523156041) (lf 131953878499386) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 122606687453222) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1677910023) (lf 116559171977244) (lf 936845484885475376) (lf 1677910023)) (node (lf 8254873643) (lf 819754091852234780) (lf 8254873643) (lf 8254873643)) (node (lf 134704470204565) (lf 8855364999165921312826) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800691) (lf 116011228299326) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 9002947931467330224136) (lf 2617319431)) (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 8265060166213724373022) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820701) (lf 950367282910494732) (lf 6241820701) (lf 6241820701))) (node (node (lf 9887797112474236461060) (lf 3342661) (lf 8560027921910960783380) (lf 9887797112474236461060)) (node (lf 1053944578930204834) (lf 6863008529720864587792) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772278987) (lf 1008905284121002036) (lf 15772278987) (lf 15772278987)) (node (lf 1892455) (lf 122607493185586) (lf 1892455) (lf 1892455))) (node (node (lf 114909770817677) (lf 3449251) (lf 114359947591760) (lf 114909770817677)) (node (lf 7852171285) (lf 7600896311467144855576) (lf 7852171285) (lf 7852171285)) (node (lf 62128917192777) (lf 116561923440716) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 116009886122026) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 878307491057238046) (lf 9003056039848619868208) (lf 31337759285257)) (node (lf 4362559517) (lf 954865381221548060) (lf 4362559517) (lf 4362559517)) (node (lf 1777875) (lf 8855446067257749012544) (lf 1777875) (lf 1777875)) (node (lf 1908953) (lf 1071979320820219984) (lf 1908953) (lf 1908953)))) (node (node (node (lf 13745036271623) (lf 3178789) (lf 8560036924712169029644) (lf 13745036271623)) (node (lf 810742502000967812) (lf 954870336271843392) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217785703672605851654) (lf 1080962874132037672) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1826975) (lf 1004392886386851854) (lf 1826975) (lf 1826975))) (node (node (lf 43431850270727) (lf 3375445) (lf 936838893184614436) (lf 43431850270727)) (node (lf 62125695639569) (lf 900803493189877784) (lf 62125695639569) (lf 62125695639569)) (node (lf 100344827939109294114897932) (lf 954875282731991116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 134154579869812) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 107215269134371) (lf 792723701618835492) (lf 10134659219)) (node (lf 65425170178103) (lf 1008893184392282140) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085556881) (lf 9371765743541136310324) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074449) (lf 1044957720908464176) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972865490711117960) (lf 139651063988264) (lf 8781695128555888640080) (lf 972865490711117960)) (node (lf 69823350956063) (lf 1080987063388209180) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973385289) (lf 116010288668720) (lf 5973385289) (lf 5973385289)) (node (lf 893021) (lf 630578718380752904) (lf 893021) (lf 893021)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544365527102) (lf 7674485120582419595272) (lf 90119)) (node (lf 2080595987) (lf 109962706837576) (lf 2080595987) (lf 2080595987)) (node (lf 11732417495893935570974) (lf 819741997224230942) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15101272277) (lf 1004380791356112904) (lf 15101272277) (lf 15101272277))) (node (node (lf 40134926016521) (lf 3326245) (lf 8560090967907697573900) (lf 40134926016521)) (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 954863182198259752) (lf 13893165191) (lf 13893165191)) (node (lf 1585320401457348688) (lf 950356287928270862) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9961593089371192508422) (lf 3539285) (lf 765703206855852070) (lf 9961593089371192508422)) (node (lf 1369155863667154960) (lf 1080947480969052184) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 114912724033677) (lf 1144037462198173792) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 1004396186398179364) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 107212584484888) (lf 90167201693732) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 100059182333980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353681) (lf 8265006135112823734324) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 1099000916437008432) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 1335443) (lf 3187075) (lf 6493992579054663139336) (lf 1335443)) (node (lf 10551960982613777399822) (lf 12483584058) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287656606) (lf 109961766567966) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1007691) (lf 950367282642059272) (lf 1007691) (lf 1007691))) (node (node (lf 900803498022609030) (lf 3162419) (lf 792721504877281294) (lf 900803498022609030)) (node (lf 31339370061863) (lf 864770297587531792) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035271) (lf 1080969471201902632) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 950350790772703252) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854093) (lf 3539297) (lf 855780696961564720) (lf 26939175854093)) (node (lf 102816619602099) (lf 11543969816) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929432590) (lf 113261912113206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 950352991003951142) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136316053) (lf 548892) (lf 1071947978161717286) (lf 117110136316053)) (node (lf 35737953542185) (lf 12080021532) (lf 35737953542185) (lf 35737953542185)) (node (lf 48933972254741) (lf 7379562422871689527354) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 127558314950712) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 9002803816279254106120) (lf 11074084997)) (node (lf 123708011454623) (lf 17046986878) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 7379535385880762466334) (lf 1614019) (lf 1614019)) (node (lf 2056395) (lf 1004393985764278284) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3211583) (lf 765699907515662356) (lf 11476885643)) (node (lf 1400875) (lf 100065222246416) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 12215222326) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 1071979316793688084) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059469) (lf 3162479) (lf 130852622024760) (lf 114908697059469)) (node (lf 31339638579221) (lf 139648178307096) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434569) (lf 116561118134336) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 1004399485335765034) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268893331) (lf 139651063988252) (lf 8560145030894435418160) (lf 10268893331)) (node (lf 138001528610995) (lf 1144013269854748700) (lf 138001528610995) (lf 138001528610995)) (node (lf 9003002017000365523092) (lf 7822320312737077985344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023655) (lf 1099000917376532542) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 8559928838321111941132) (lf 9597689991)) (node (lf 1400995) (lf 864793393975787578) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 12214255656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 1044957718492545036) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787525) (lf 3162443) (lf 8560081965106489327636) (lf 112709673787525)) (node (lf 95119232770189) (lf 7527136352371890192400) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 1080963977670688822) (lf 59928551710789) (lf 59928551710789)) (node (lf 6912794663) (lf 104464342835262) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844690577) (lf 3416479) (lf 130852622024812) (lf 114910844690577)) (node (lf 99517749035156) (lf 7527136356769936703512) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709085573325) (lf 131955220676686) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 950357389721616432) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954929301) (lf 1080971123556745246) (lf 1044939574134423608) (lf 88520954929301)) (node (lf 4362510365) (lf 1144019866924613660) (lf 4362510365) (lf 4362510365)) (node (lf 1728711) (lf 8855365006862502707272) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 1071984269629177960) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1106053) (lf 17114783983) (lf 8781316786604770230280) (lf 1106053)) (node (lf 12550660251) (lf 131952939393136) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 927828389891735582) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272265) (lf 950349690455752712) (lf 15101272265) (lf 15101272265))) (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 76973062160396) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 1080976073842098252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 900822184887795752) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 122605076414478) (lf 843877) (lf 843877))) (node (node (lf 113809185431687) (lf 3490135) (lf 855775199403425830) (lf 113809185431687)) (node (lf 132503030833297) (lf 86871619387416) (lf 132503030833297) (lf 132503030833297)) (node (lf 8117504253868195217548) (lf 105565196386356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145189) (lf 122606552809508) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190542357) (lf 837753097467224088) (lf 936838889694953508) (lf 46731190542357)) (node (lf 135802505322675) (lf 112155286634524) (lf 135802505322675) (lf 135802505322675)) (node (lf 8855446076609906966672) (lf 9372026952319524274228) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367650955440) (lf 950367285460631602) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 872488965) (lf 3285391) (lf 8781388844198808289288) (lf 872488965)) (node (lf 88521357582479) (lf 12885450816) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592305) (lf 123155906297886) (lf 4362592305) (lf 4362592305)) (node (lf 1827037) (lf 1044957718224109576) (lf 1827037) (lf 1827037))) (node (node (lf 2885787659) (lf 3424567) (lf 936836692953399310) (lf 2885787659)) (node (lf 57728185999399) (lf 86871082516496) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 1008918473160097832) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892515) (lf 1004399483859370004) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398543) (lf 3260771) (lf 96767761547312) (lf 44533509398543)) (node (lf 133603213615283) (lf 1008900884732313624) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532684431) (lf 139650191573046) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194667) (lf 116009617260582) (lf 7584194667) (lf 7584194667))) (node (node (lf 954862087250813074) (lf 100060054863900) (lf 1044926380263669798) (lf 954862087250813074)) (node (lf 11511056563710617616424) (lf 13422362652) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 102762089264516544363790356) (lf 8265006138411358617658) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706483601589) (lf 130856849883192) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 1071931485487300616) (lf 13221601413)) (node (lf 123708011454609) (lf 878307492533633076) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 8264979101420431556638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 1004399483322499084) (lf 1810525) (lf 1810525))) (node (node (lf 15944059559947) (lf 3440961) (lf 936836693356052500) (lf 15944059559947)) (node (lf 10994736881380117200906) (lf 116557896908816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7181279307) (lf 13825835086) (lf 7181279307) (lf 7181279307)) (node (lf 16443580645) (lf 116009618112550) (lf 16443580645) (lf 16443580645))) (node (node (lf 97317584773263) (lf 3441009) (lf 104464342941758) (lf 97317584773263)) (node (lf 3825639461) (lf 9371756720948718764056) (lf 3825639461) (lf 3825639461)) (node (lf 62127843434513) (lf 112163608428616) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773452495) (lf 1004407181917274154) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671546515) (lf 10940039198) (lf 9002893910262034235440) (lf 10671546515)) (node (lf 138001260109995) (lf 918834384642424860) (lf 138001260109995) (lf 138001260109995)) (node (lf 680007) (lf 8855355995265201438784) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 122608700719172) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 792721504743063564) (lf 10134610055)) (node (lf 10773348927599102173218) (lf 1080966172667043898) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7822338331541218279556) (lf 13690830888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 794719) (lf 1071979316256817164) (lf 794719) (lf 794719))) (node (node (lf 918813498284261508) (lf 3440973) (lf 8781587009179482718228) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 8855446040869469945872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 954865387127341114) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 116012436684880) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 747687701855387684) (lf 7674638256168252850316)) (node (lf 134152566636692) (lf 9371954879332323426328) (lf 134152566636692) (lf 134152566636692)) (node (lf 132505178595529) (lf 139652204838996) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 950363986791481392) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307280490633) (lf 548904) (lf 1044949469739221048) (lf 119307280490633)) (node (lf 1423172670513905692) (lf 954875276826345500) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 2023647) (lf 8855365009061525962828) (lf 2023647) (lf 2023647)) (node (lf 16846315707) (lf 130856849883244) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1597573) (lf 2089201) (lf 87970057486344) (lf 1597573)) (node (lf 1946378261) (lf 12080021539) (lf 1946378261) (lf 1946378261)) (node (lf 105015911309471) (lf 11544018974) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564270233) (lf 1004396184519131144) (lf 14564270233) (lf 14564270233))) (node (node (lf 84122371432581) (lf 3260715) (lf 936825695555420172) (lf 84122371432581)) (node (lf 126456052375714) (lf 1080987068958376032) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729259970569) (lf 1008908577555300392) (lf 57729259970569) (lf 57729259970569)) (node (lf 942183) (lf 1044951121556996110) (lf 942183) (lf 942183))) (node (node (lf 711647915559436422) (lf 3490139) (lf 1071947981517602854) (lf 711647915559436422)) (node (lf 1080969475564863632) (lf 8264852997332330070040) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990906280989720716) (lf 116560312827956) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1080992019110461640) (lf 950373881590972452) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83417800140907063963435012) (lf 918841536568459288) (lf 792724797640802342) (lf 83417800140907063963435012)) (node (lf 1107986125593821334) (lf 131948911853596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 696403) (lf 7822257256844736544822) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 1071972721737187378) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8560036922513145774088) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 13691543628) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691323553) (lf 6862999530218191224862) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810587) (lf 1098994316682887176) (lf 1810587) (lf 1810587))) (node (node (lf 5033517067) (lf 3277113) (lf 8560081961807954444302) (lf 5033517067)) (node (lf 57727649128485) (lf 918813493921382416) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 1008919572671741992) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 950363984912433172) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398537) (lf 3211625) (lf 855781796473192498) (lf 44533509398537)) (node (lf 6863008549520194945170) (lf 102264782405656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125265038) (lf 113262180548666) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1044951123167608870) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 109964249595932) (lf 801737494453698608) (lf 1237015)) (node (lf 4228341803) (lf 15033171996) (lf 4228341803) (lf 4228341803)) (node (lf 134704738771093) (lf 7600977394952135344186) (lf 134704738771093) (lf 134704738771093)) (node (lf 134705544077493) (lf 1004417078864248894) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 8560226073697495678984) (lf 7231862348606289805445)) (node (lf 1008911880453079184) (lf 1144013272338382900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115941660810297348) (lf 7600923336363444011038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321693) (lf 122604942196748) (lf 6510321693) (lf 6510321693))) (node (node (lf 9887797105876965343236) (lf 3227973) (lf 1098966279941685268) (lf 9887797105876965343236)) (node (lf 129204227498123) (lf 6862999522521609830416) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893214411) (lf 17047060606) (lf 13893214411) (lf 13893214411)) (node (lf 16443547813) (lf 116010289201200) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316510998665) (lf 3424627) (lf 1044942876427747396) (lf 97316510998665)) (node (lf 64325255864357) (lf 7084387477402337886232) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 131954818023496) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374734) (lf 1004417077522071594) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282159239) (lf 878301993499017246) (lf 9002947953457562779696) (lf 12282159239)) (node (lf 1126004372998013082) (lf 864793387331960860) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 581655) (lf 9371873836529263165504) (lf 581655) (lf 581655)) (node (lf 2023657) (lf 1044951125986181200) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13356032135) (lf 3473695) (lf 1044923083876270092) (lf 13356032135)) (node (lf 99517413499013) (lf 900827140743299136) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 16107044904) (lf 1630279) (lf 1630279)) (node (lf 1843423) (lf 116009215311886) (lf 1843423) (lf 1843423))) (node (node (lf 17043571204107) (lf 3440975) (lf 801730904363253796) (lf 17043571204107)) (node (lf 1450033) (lf 810731499300290584) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 927851485944463432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 14161281132) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3539327) (lf 792723698129174564) (lf 3422724115)) (node (lf 65424767508531) (lf 900806791724777500) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709085556937) (lf 6863008549512073887796) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488242360368) (lf 950373882396278832) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 972865490711134356) (lf 116561319460904) (lf 882809987817570366) (lf 972865490711134356)) (node (lf 69823350956091) (lf 1144027563506122780) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023575) (lf 9371954912317672259668) (lf 2023575) (lf 2023575)) (node (lf 1007725) (lf 720652915320127496) (lf 1007725) (lf 1007725))))) (node (node (node (node (lf 1597575) (lf 1974497) (lf 87970057912328) (lf 1597575)) (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 98966650126366) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 761883) (lf 116007603994632) (lf 761883) (lf 761883))) (node (node (lf 684626317392527492) (lf 3211569) (lf 9003056020057410568204) (lf 684626317392527492)) (node (lf 26940786663461) (lf 79167521783824) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 918839882200645672) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 1098994317085540366) (lf 1892581) (lf 1892581))) (node (node (lf 927828394321764486) (lf 3440993) (lf 855777398426681386) (lf 927828394321764486)) (node (lf 92484965266054652776169490) (lf 837753097467265048) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028197556239) (lf 102266795671606) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960523) (lf 116009483468836) (lf 7449960523) (lf 7449960523))) (node (node (lf 117108257235091) (lf 13086556188) (lf 9002803832771928522790) (lf 117108257235091)) (node (lf 31339772813337) (lf 112161729380380) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 116011630624824) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 7231916385199915925512) (lf 4630683653)) (node (lf 106113677910169) (lf 14228676692) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624206496) (lf 7822239229252087496734) (lf 106115624206496) (lf 106115624206496)) (node (lf 1826971) (lf 116009215295500) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3244349) (lf 8781587005880947834894) (lf 13624254603)) (node (lf 31339370061833) (lf 1143993478645350416) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769540) (lf 1144030862041055272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726437) (lf 1044951121959649300) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457605734408) (lf 3195245) (lf 107762877497400) (lf 10035389090457605734408)) (node (lf 8929061901273685835922) (lf 113259898847256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412365) (lf 139650460008506) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 1071972720931880998) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691192343) (lf 116561319460892) (lf 1044931877552980016) (lf 3691192343)) (node (lf 34638576115755) (lf 837768490630152220) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406084) (lf 9371873833230728282170) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 122608298065982) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 9003056017858387312648) (lf 4764803079)) (node (lf 352291) (lf 918841538581725238) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 8265096195010743402526) (lf 112713432342661) (lf 112713432342661)) (node (lf 761933) (lf 1004410478438940684) (lf 761933) (lf 761933))) (node (node (lf 95117487743115) (lf 3293511) (lf 9002749779680795328532) (lf 95117487743115)) (node (lf 1053936882281627786) (lf 7084387473004291375120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 1080962878159061044) (lf 13893197963) (lf 13893197963)) (node (lf 7449944167) (lf 14161281080) (lf 7449944167) (lf 7449944167))) (node (node (lf 114910844559501) (lf 3187075) (lf 1071971071261786192) (lf 114910844559501)) (node (lf 99517816152213) (lf 7822257240352062128152) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 123158993305676) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 122606955888682) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573011789929414664) (lf 900827138461597726) (lf 1071953475720282160) (lf 10330573011789929414664)) (node (lf 532539) (lf 1144016568389681180) (lf 532539) (lf 532539)) (node (lf 1827033) (lf 7600977402648716738632) (lf 1827033) (lf 1827033)) (node (lf 135256306680024) (lf 1098994321514725456) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 40133852209159) (lf 3195173) (lf 8560054939110678544396) (lf 40133852209159)) (node (lf 1026919682631049378) (lf 1008911880586788928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893181639) (lf 1144013269854748712) (lf 13893181639) (lf 13893181639)) (node (lf 1843297) (lf 950350790370050062) (lf 1843297) (lf 1843297))) (node (node (lf 43432789811215) (lf 3391829) (lf 1044925284241702948) (lf 43432789811215)) (node (lf 62126769446929) (lf 918817891967795224) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724082885) (lf 1080976072298594380) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 134155385176180) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403094675) (lf 79167521841168) (lf 801730897383931940) (lf 10403094675)) (node (lf 34638307680295) (lf 1080950779503951900) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178579089) (lf 7084387492795500675124) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074417) (lf 116010288775216) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080612379) (lf 1409187) (lf 1071971067906326608) (lf 2080612379)) (node (lf 34638576148511) (lf 1144037459110920220) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973385241) (lf 116010422886450) (lf 5973385241) (lf 5973385241)) (node (lf 1711434936395595868) (lf 7674476113383164837896) (lf 1711434936395595868) (lf 1711434936395595868)))))) (node (node (node (node (node (lf 155655) (lf 14093884494345342271550) (lf 720657313366704136) (lf 155655)) (node (lf 3959676955) (lf 109964250415176) (lf 3959676955) (lf 3959676955)) (node (lf 11732696719620923932726) (lf 837756396002148382) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14564368585) (lf 950340894362599432) (lf 14564368585) (lf 14564368585))) (node (node (lf 40134926082057) (lf 3162407) (lf 882782497342423052) (lf 40134926082057)) (node (lf 10846928731713944436742) (lf 1080973874818842696) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503777927) (lf 1008906378532012072) (lf 15503777927) (lf 15503777927)) (node (lf 1585320401457315920) (lf 1004399483456716814) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 87420906365067) (lf 3359063) (lf 792724804620124198) (lf 87420906365067)) (node (lf 11216124835161333628944) (lf 1143997876691763224) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 121510062301325) (lf 1144046258291196016) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145191) (lf 1004399484933111844) (lf 16175145191) (lf 16175145191))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 1071946878650089508) (lf 46730922074131)) (node (lf 93696104703966975552176150) (lf 102258474024988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8855446076609906966728) (lf 9371846808334429126708) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175145137) (lf 116010422566962) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1597587) (lf 3219847) (lf 738665109437841416) (lf 1597587)) (node (lf 10551960982613777367054) (lf 13087752250) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1144019321196298398) (lf 112160789856286) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 614427) (lf 950373879711924232) (lf 614427) (lf 614427))) (node (node (lf 900803498022609028) (lf 3227955) (lf 87970460139534) (lf 900803498022609028)) (node (lf 26940786663433) (lf 927820693310242832) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 1144019866924613672) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 950352989795991572) (lf 1925351) (lf 1925351))) (node (node (lf 44531361898509) (lf 3162467) (lf 882802294725836848) (lf 44531361898509)) (node (lf 100617462112403) (lf 837764098891923480) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858267791) (lf 116560447045686) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 1004396186532397094) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136283269) (lf 1597468) (lf 1098969576328593446) (lf 117110136283269)) (node (lf 31339638497305) (lf 12214255644) (lf 31339638497305) (lf 31339638497305)) (node (lf 51132995510293) (lf 7527136375461634375738) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724904574675183108148) (lf 14160855096) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 7674647250169005228040) (lf 13221568645)) (node (lf 106113677861009) (lf 17047249022) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630403) (lf 7527109338470707314718) (lf 1630403) (lf 1630403)) (node (lf 1663131) (lf 950352989259120652) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 3244351) (lf 801728704534691860) (lf 13624500363)) (node (lf 1342104577679573002) (lf 102264245534736) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8560262142083443753096) (lf 12483657786) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 1098994317488193556) (lf 7852564549) (lf 7852564549))) (node (node (lf 88520417992841) (lf 3285391) (lf 134151156957240) (lf 88520417992841)) (node (lf 3557187621) (lf 6715425574329711493144) (lf 3557187621) (lf 3557187621)) (node (lf 44535523123217) (lf 123158187999296) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192058063) (lf 950357389318963242) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 86864103235614) (lf 7674728336952530599984) (lf 10671562903)) (node (lf 105015911211163) (lf 837769590141796380) (lf 105015911211163) (lf 105015911211163)) (node (lf 729159) (lf 8855337980866691924032) (lf 729159) (lf 729159)) (node (lf 2023607) (lf 950373883738456132) (lf 2023607) (lf 2023607)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 8559955859918876213260) (lf 10134560903)) (node (lf 1466531) (lf 878307492936286266) (lf 1466531) (lf 1466531)) (node (lf 125907840311429) (lf 12482723880) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 116007872856076) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3342667) (lf 801722101290909716) (lf 112711552868493)) (node (lf 97318390243469) (lf 7600923328666862616592) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1144014372453990454) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927463) (lf 122608298491966) (lf 16040927463) (lf 16040927463))) (node (node (lf 6493974569610265067656) (lf 3506557) (lf 134151156957292) (lf 6493974569610265067656)) (node (lf 134152566751396) (lf 7600923333064909127704) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178595533) (lf 139651802185806) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 1004400585250062384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84122774184073) (lf 1144021518340046878) (lf 104460852903992) (lf 84122774184073)) (node (lf 532533) (lf 1008916274136809500) (lf 532533) (lf 532533)) (node (lf 2023635) (lf 8855446071655795523656) (lf 2023635) (lf 2023635)) (node (lf 17114816755) (lf 1099005866588143720) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1138821) (lf 17114783935) (lf 738678308946083848) (lf 1138821)) (node (lf 12550627475) (lf 131954482970736) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 954849988058611742) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843417) (lf 1004392885984198664) (lf 1843417) (lf 1843417))) (node (node (lf 84122371432583) (lf 3162411) (lf 8560145011103226118156) (lf 84122371432583)) (node (lf 10847144912192639614982) (lf 1144026468625399884) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 918836583665713192) (lf 40136939708425) (lf 40136939708425)) (node (lf 876645) (lf 1004407180038225934) (lf 876645) (lf 876645))) (node (node (lf 113810124972175) (lf 3359067) (lf 936839992696242214) (lf 113810124972175)) (node (lf 132504104607889) (lf 6715326495137909162008) (lf 132504104607889) (lf 132504104607889)) (node (lf 936861435992506508) (lf 109963242962996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789388489) (lf 950363985986175012) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801155093) (lf 878304192119652376) (lf 9002947946860493013028) (lf 46732801155093)) (node (lf 855784546461073558) (lf 113254932480028) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8855446076609906933904) (lf 7084387493895012302902) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986896947) (lf 950373882530496562) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 6494001586253917896712) (lf 1409359877)) (node (lf 105014166282383) (lf 13087801408) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356228145) (lf 131951999451166) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810643) (lf 116007604420616) (lf 1810643) (lf 1810643))) (node (node (lf 5033271307) (lf 3178809) (lf 1044923084010487822) (lf 5033271307)) (node (lf 57727112241161) (lf 6862900443329807499280) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 1080976068271767592) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 950357387842568212) (lf 1990891) (lf 1990891))) (node (node (lf 26939175837705) (lf 3309923) (lf 1071953479075741744) (lf 26939175837705)) (node (lf 102816619585683) (lf 1080958478770372632) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297862) (lf 105565599039546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194661) (lf 122606687027238) (lf 7584194661) (lf 7584194661))) (node (node (lf 7822230218758660702340) (lf 107214597963804) (lf 9003056034351061729318) (lf 7822230218758660702340)) (node (lf 11511056563710483300376) (lf 13690830876) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 102762974726248130400632852) (lf 7527172404258653405242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 134154579509304) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074183301) (lf 3408145) (lf 7674701293364533772296) (lf 11074183301)) (node (lf 864779649745617040) (lf 900818892459933748) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042054213) (lf 8855274911780210950174) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321749) (lf 950357387305697292) (lf 6510321749) (lf 6510321749))) (node (node (lf 15944059559941) (lf 3473729) (lf 1044923084413141012) (lf 15944059559941)) (node (lf 10994736881380117200906) (lf 123154966773776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7181295691) (lf 14228488276) (lf 7181295691) (lf 7181295691)) (node (lf 15638241477) (lf 122606687879206) (lf 15638241477) (lf 15638241477))) (node (node (lf 114909770817679) (lf 3457393) (lf 1071961175657136190) (lf 114909770817679)) (node (lf 3825639445) (lf 6863008534118911098904) (lf 3825639445) (lf 3825639445)) (node (lf 53331750395977) (lf 113263120072776) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 950367284923760682) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282159251) (lf 13087522846) (lf 8560226095687728234544) (lf 12282159251)) (node (lf 855786745484361882) (lf 927841584031383580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 974931) (lf 9371864829330008408128) (lf 974931) (lf 974931)) (node (lf 17114783927) (lf 1071972722945146948) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 87970325921804) (lf 11208351879)) (node (lf 10773348921001831055364) (lf 1080971125435793466) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8412634141899923931268) (lf 13825065000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778319) (lf 1098994316951322636) (lf 778319) (lf 778319))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 9003056024455457079316) (lf 7527046280383705464964)) (node (lf 96768634470540) (lf 83565568294936) (lf 96768634470540) (lf 96768634470540)) (node (lf 51132458639373) (lf 1008908582655885370) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577847527) (lf 122609506451536) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 7674593222366639472676) (lf 7674638256168252850312)) (node (lf 1499191) (lf 86864103194652) (lf 1499191) (lf 1499191)) (node (lf 114912858284177) (lf 131956428636256) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 1004407182319927344) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307817394313) (lf 1597480) (lf 114356457701432) (lf 119307817394313)) (node (lf 1564735) (lf 1008918473160097820) (lf 1564735) (lf 1564735)) (node (lf 1826967) (lf 8855446073854818779212) (lf 1826967) (lf 1826967)) (node (lf 16846250171) (lf 134154579509356) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1138823) (lf 2089185) (lf 855771899257929736) (lf 1138823)) (node (lf 1946378253) (lf 12080930868) (lf 1946378253) (lf 1946378253)) (node (lf 140200551866551) (lf 810742501530304542) (lf 140200551866551) (lf 140200551866551)) (node (lf 1777817) (lf 950356287525617672) (lf 1777817) (lf 1777817))) (node (node (lf 110510650499205) (lf 3309867) (lf 8781587004781436207116) (lf 110510650499205)) (node (lf 126455045701766) (lf 1144046259834699888) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874249) (lf 1080966172666970152) (lf 57729796874249) (lf 57729796874249)) (node (lf 942187) (lf 1044957718626762766) (lf 942187) (lf 942187))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 1098969579281874982) (lf 7600770206283894702214)) (node (lf 131954281685136) (lf 8855148807692109463576) (lf 131954281685136) (lf 131954281685136)) (node (lf 1695823) (lf 123157382692916) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1004417077119418404) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371454885892) (lf 1080971123154092056) (lf 7674638259462424887334) (lf 83418980840616371454885892)) (node (lf 1107989974220062870) (lf 139646432772124) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942163) (lf 8264979114614571089974) (lf 942163) (lf 942163)) (node (lf 16443662515) (lf 1098994319501459506) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 8781397851398063046664) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 13691805772) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575601) (lf 8264952079822667284510) (lf 12953575601) (lf 12953575601)) (node (lf 1827027) (lf 1004380791624548364) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3359035) (lf 7674728318260832927758) (lf 9597722763)) (node (lf 31338833158153) (lf 927820693310341136) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 1080977167783411752) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990819) (lf 1004407180440879124) (lf 1990819) (lf 1990819))) (node (node (lf 10035389073414974177288) (lf 3228009) (lf 97867273175090) (lf 10035389073414974177288)) (node (lf 8929061901273753084066) (lf 105563317338136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 116560715481146) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574827) (lf 1044957720237375526) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1677910035) (lf 112163272884252) (lf 8560090987698906873904) (lf 1677910035)) (node (lf 3959840811) (lf 16107044892) (lf 3959840811) (lf 3959840811)) (node (lf 134705007206597) (lf 8855355991966666555450) (lf 134705007206597) (lf 134705007206597)) (node (lf 1103514964915290292) (lf 1044951124778221630) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1105927) (lf 3391763) (lf 936823496532164616) (lf 1105927)) (node (lf 1008911880453030032) (lf 1144021519816441908) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115943859833552900) (lf 9371810767442782191646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241820749) (lf 950363984375562252) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797112474236461066) (lf 3260741) (lf 6567779561946705330196) (lf 9887797112474236461066)) (node (lf 129205167022219) (lf 7084360451406527102992) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772262603) (lf 900818893063913524) (lf 15772262603) (lf 15772262603)) (node (lf 15369543845) (lf 122607358967856) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 3277173) (lf 107762877825092) (lf 114908697043081)) (node (lf 3557072917) (lf 7379535382582227583000) (lf 3557072917) (lf 3557072917)) (node (lf 53331750395921) (lf 139651399532616) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788341966) (lf 1044951123436044330) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 6715326495144419672198) (lf 837759151492251678) (lf 1044931877821808688) (lf 6715326495144419672198)) (node (lf 1126002723126591642) (lf 900822184887795740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 974871) (lf 8855392024062220468288) (lf 974871) (lf 974871)) (node (lf 2007273) (lf 116012436258896) (lf 2007273) (lf 2007273)))) (node (node (node (lf 7305658333200028598407) (lf 3490079) (lf 87970326347788) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 918841539252813888) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 17046683688) (lf 5302198343) (lf 5302198343)) (node (lf 1827023) (lf 122606285078542) (lf 1827023) (lf 1827023))) (node (node (lf 43431850270731) (lf 3457359) (lf 90170691354660) (lf 43431850270731)) (node (lf 35737416572945) (lf 819738698689249304) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827885064449117683724) (lf 954873083708735560) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 14966587500) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 1597475) (lf 7674638258362913259556) (lf 3422740499)) (node (lf 34638441930791) (lf 918821190502694940) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 7600878312461798129716) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 1004417077924724784) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 972861642219094152) (lf 123158389325864) (lf 936856481880997956) (lf 972861642219094152)) (node (lf 35738356211743) (lf 1080980466318344220) (lf 35738356211743) (lf 35738356211743)) (node (lf 9076798002143725928598) (lf 9372026976508780085344) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 958573) (lf 6051162634893771505672) (lf 958573) (lf 958573))))) (node (node (node (node (lf 1204363) (lf 1974465) (lf 1071944681372106760) (lf 1204363)) (node (lf 34636696838159) (lf 12214362166) (lf 34636696838159) (lf 34636696838159)) (node (lf 1144019871287689398) (lf 100066161770526) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 778315) (lf 122604673761288) (lf 778315) (lf 778315))) (node (node (lf 7379382255801213173892) (lf 3244337) (lf 720657313769357326) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 94567663894544) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485861384) (lf 927847081589604392) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925349) (lf 116009215361044) (lf 1925349) (lf 1925349))) (node (node (lf 927828394254614662) (lf 3473761) (lf 936842191719497770) (lf 927828394254614662)) (node (lf 92487031319406406334308386) (lf 864774695634141208) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929465414) (lf 105565330604086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 122606553235492) (lf 7449960491) (lf 7449960491))) (node (node (lf 117110136283283) (lf 11543273500) (lf 801731996895559718) (lf 117110136283283)) (node (lf 35737953558569) (lf 116559775957020) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990867) (lf 9371810780636921724982) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 116012436029496) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 7674638242969750470664) (lf 4630814725)) (node (lf 123705863954585) (lf 15033720928) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 8264961087021922041886) (lf 1597507) (lf 1597507)) (node (lf 1728715) (lf 122606285062156) (lf 1728715) (lf 1728715))) (node (node (lf 10403045515) (lf 3277117) (lf 1044913186124136462) (lf 10403045515)) (node (lf 57728186064937) (lf 819749699845537808) (lf 57728186064937) (lf 57728186064937)) (node (lf 7969930299079227113608) (lf 1080987063388209192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 116008409726996) (lf 7047258181) (lf 7047258181))) (node (node (lf 79724190736521) (lf 3244397) (lf 114359947362360) (lf 79724190736521)) (node (lf 1482805) (lf 116558433779736) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 109964048269376) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 1098994318696153126) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691175955) (lf 123156241842204) (lf 96764271460400) (lf 3691175955)) (node (lf 94905178124557991190806554) (lf 864790088797028380) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8117540287063797563540) (lf 9371954898024021098554) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 1071972722542493758) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 720654015100207116) (lf 1543626759)) (node (lf 417827) (lf 954870335600754742) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 9371954882630858309662) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241755165) (lf 950373879980359692) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787531) (lf 3424585) (lf 6567833605142233874452) (lf 112709673787531)) (node (lf 1053944578863022218) (lf 7527109330774125920272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772246155) (lf 1144013272942362676) (lf 15772246155) (lf 15772246155)) (node (lf 7047274535) (lf 14966587448) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773257) (lf 3219847) (lf 127554087125096) (lf 97317584773257)) (node (lf 134702322573477) (lf 8264979098121896673304) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843385361) (lf 139651667968076) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 1071972721200316458) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988180) (lf 918841536971112478) (lf 936846584397103154) (lf 10330573028832560988180)) (node (lf 3959857181) (lf 918839882200645660) (lf 3959857181) (lf 3959857181)) (node (lf 1777863) (lf 8265060189303468556360) (lf 1777863) (lf 1777863)) (node (lf 1040507) (lf 127557509677160) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13745036271621) (lf 3227941) (lf 792710503989641228) (lf 13745036271621)) (node (lf 1026915284114751620) (lf 1080971125838446656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 837769590141796392) (lf 15503794375) (lf 15503794375)) (node (lf 12986944728738600517712) (lf 1004393985898496014) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794827) (lf 3424597) (lf 90170691780644) (lf 43432789794827)) (node (lf 1369129474381381648) (lf 927825091356753944) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912724082829) (lf 1144026467081896012) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 950350791846445092) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 79169333821456) (lf 9002812838871671652388) (lf 12013707411)) (node (lf 34638307680279) (lf 1144001175226662940) (lf 34638307680279) (lf 34638307680279)) (node (lf 132506252353737) (lf 8264979113515059462196) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 122607358541872) (lf 16175194321) (lf 16175194321))) (node (node (lf 1946378259) (lf 1597612) (lf 1098992666073202768) (lf 1946378259)) (node (lf 69823216705591) (lf 1144046255204073500) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288969) (lf 950336496316022792) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 8559919828922833928200) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p37186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11042d48454a5e31ffc20f52ef84ce1a9c357829b00320cf2976d059209e481e38f9206a5d721f495d8300a5d3099c00b801f05361aa419e52e784b21b241ac826ca5cb02ac09280d2a5c7223c44382c9058e1a4c002828aa5c3181c2fb52df84fa40a412c827325bb1b1482b429980ea0a6296dc6f70bed49060289240a5b31dac180493792b224da96bc211041e00a296ac25d076a10b494652d380ae00a2968c25d110e223c145800505954b3e2188300a59b224c4459254a5971abc3a852c98dc60a22963c12505fd4b1610783d2a54f1b9c3bc92a6a5871e5c82d52bf845e406295cc6dd25671d9438052af92b224fa956c4410d8e16a422b48a592ba229294fc1e3106b20d443352958c8a14424abc47320a522e62228472905b01d42fb427d84fa4a52415c6e70e29209e05892c12009209695d893c8f4f235c41689570f4d1a4617d8c688a2b1c6c12e92b884fb1a4428a827d05ca4acc7fe929f25864abc28a903f06c60d7c8059049208e086401a843104be05d41f688b9117622f441288271056229444e885b24d20c041d18194a53f0ec428a869104fa4acc172903f04c24afc060875705be416435392c12066096c37192c306be41248238431054a4a7c95652c39ffa415c95792b520a6143c2788d10a58301bc14b52bf9ffa4abc28a903f200a05ac09280ab15860d8c8059049043200d421880d3060a20fe41f92bb92be227294fc36f06e640cc94bc293052a005c35382de84ff1bb482a427d8d221b549578515207e098413e827f06c60d7c007804b201641248238ffd043210c412f929f07da22e44129297114a40cc1b99268a53f09841d882d88d231b549578515207e098481c825d0d2209f413f836306be012c8059049208e3ff421883b725191a4681c825d0daa4abc28a903f04c2415c959871b05de4aec025929f0502223c449836306be2094415900b2092411c44d893b114e05d4218830524d20c8c180812106de0dcc34882bf20661ccc82a84e30dda03b495ec01705314aee81c86d50a2a09841db82ef208e012c1af8280a57302b42788733127649ae412926a928714b42fb48339066250a956d2ad06014ade4ae8886a56b098402986d705014abe957905b06a24122957c33f04c21b54140804f255e402a959d057207e1dac958c7d720a94abe1a79048a55b227c144888b9056222a498c69b106624c2955c44700e214b43788488a5531c6c16452a790221d42952c88712ba226a951c6b900520a4435c80290fa207541cb52a1803e0b4419d529f85924a7638d9056a537222494cc95f112149c6130929704fe1a7434f9270a52f003400782970d4e0b7294ad28720b54a46452882511720fb2934c17506391456934851520164a447fe929384322e62948d269250e416c947c6d525130984944528d843202b41f682c724f222e2945c26104fd4a26025827ea50f1fdc82b5285888a014c36b846ea507111402986d708e149de93b9018a50318242e1527992ba223a93bc14d0629145628a905684f7098413d5271852e49be00b82dc8a2b49dc027926904c249bc141450f8a2a18c4287526984c20b9c17090571ffa40e4934927120a61b5c93c8280a4ff1364288527d845e093a93cd27120a61b5c82b82e71ffa0b8481c92690e360cfc93b900b24f2411c1af926ca4f72504422c917108949e601a8219088a02b412e83b702ea0b344478825107a216406c819709c6168c239527786c649b2938c2e71ffa0b8481c80ad20ae1c6c12e86c309e200e49389277208e0edc166888f104a20f406c82190fee402c1b1905aa4ef00e4220835d06be402c82d82190b52036422b9275908249ce4ac88d4a4e30b9c7fe905705c240e49348261050249be36a926d8fee416a935c88f059549a6056871b04ba0984008802b00a609d402790532016110436184f10432036441e8841104a20ac44788d5059a115c1d883b70b52411c82d92678f2e0cea932c26100a61b5c13f5263862a498621a9018a4bf24fc92ec95910fd496e362803b04e524ae415892b0d35496639282dca4af198c302868aa4ab0974030828a823b25ac437411b8236005c08e50db86b20d6c86d5253818e192a928c0c30c95493e3c58316a49b0aa414e902aa44b19dc91244b1896212842fb524b8e4a1d4a7b9cf731ee217da72bce571cb217da924c3c1067a1abc16f52478cf2109478852458fde1fb435c5243a43608e4263c20b0051130626385df0981490622285bb0da611ca390c7230e42192a91fc61503ed48f630a81f8a477246c91cc96511f948de10580c8a46b196c2d6821b11fe21b64ad886ca467195410d8681246321ac917c965123548b626584f4a457137429b48098cf217dc404864aa45306940fb45d18bae174440152278cee11f426a85630a61489623e8534a44711f433a856b0a614886817903b055a41023abc72505bd1d563ab86a70ea9217e437896b10bd487e30b81f8a43b19cc10387e5044a0f4640181fb90ee248c4b941f183f6178c0f843cf87a219241e7521b839a082411c52198ce607f49095217841a08ca90ac4410ab61554229521387ee483a908c66d0bf2193c341520f8382088a906d05920ae1d8481f520b8cda15843008686a41319443368557017b180433f40b9817202f4325520784ba0ed4164520582fe0ce2901c25904dd) (ReplayFast.packedGroup 6 0xc5481c4173a4d60d540b9826704fa40a412c82d905b6007c06086af067a4924802836f20660184143431586aa10dc935927d10f6257444780ef1ffa05cc13e902904b202b418a92870f02416c82c85b10e3e402c166821907ba2e6a18ac355086e49ac93e887b12ba223c13e902902e6096418a9019029a401434788bf206641641c492ef10221bcc3a840ef84ce05cc07792fd2072415c93580ef059e49f443d895d111e09f481482590e36498c05482caa4c705cc931835524de1c6c93580ef059e49f443d895d111e09f481482592579498e38d827d20521b1493580ef059e49f443f8959127e21ec4ae888f06aa05cc12c84e30e661d6c21b9277200a02c416683dd07c62e6a077d26b06aa05cc824827d205209641d883c120720d3493e887b10fe25744ac888f127e415c362871b059a02a40589005028603bc27187330eb6498a937c0ef200949ae1aa904904fa40a414f82b920660a3c82a40ef82864afc077435586aa49aa936c6130bed49ae8278173209210ac66452618de61c94937829a86ab10ec80c43378c2e0b563e187dc859f412413e902906a60d5480585b120b50a3e13383890dda0a520b9d05724da1e5c13e902904b241241a682cf2072415c36282e31ffa00dc1398881128e217414781d904ce0b5419b842b07d2413c1e0817285ab1e5c13e902904b241241a682cf2072415c36282e31ffa00dc1398881128e217414781d904ce0ec41f181738b62402c16a819502e60cf22d8c2670b610cde82482cf207209f48148259069a415c36282e31ffa00dc139887f12b222f41f682192032402c21d83611a190b3e1679033209209f4814834d053e49f443d895d111e4b24347900504b20cdc16592b1015a41649358ffc866f09f4814825920920a7c1a6927d10f6257497183b1110e4b24349871f051241641b7881124c2107a167d04904fa40a416782b920aa415c3fb87d720b50b3e824827d20520d3414781d924fa21ec43e895d12be223c458833704ff099c13e902904b209fc14a801900de1aa4379833d200a41641d880b10e3e0b3a45fc71f25790cde824827d20520d341b78389075610ac827428f866e40e445f9033051e01bc13fc27f209209f4814834d24fa21ec4ae888f04ce0a5c14986f307124bb2829c6ed258109fe824826704fa40a415c827f052d0a3e8028337207202c445f9033209209f48148259069a0a3c829927d10f6257444782cb0e3e41644abc6f312ad49f613e902904b249f2829c27d2052096482783b5058e224c4ac887f24f90a3e824827d20520d3445f9033051e0cdc81c826704b20ae482a86ed12ae413c1da82c71126256443f92df007e414c82b84450d9e1fdc96186b8917f0cdc81c904904fa40a414f92c9117e40141a6868f80c20964347828b0d1a1a4c136930925791a3e12c8887111225744af887b112209b434792bca59309f4814829f04b2413c1bb834d261e257443d927da5ba09b246ccc6518c60c9463348bfa4c2236480c482780da17da3a1c947117d16c60bf836124cd0a3e19b9039209209f481482590e2e16c47fe90570d8a0d344139033053e09b443d895d110e223c147904f256241643a192bd200a050c930927d082a093c80c527da03208bc93e8422a57b02c41654743866e40e441390330b623ff43a19056a4fb1d2c08d474384fa40a412c90490d8a0d3414f826d10f62574443888f051e413c4a2871724fa0ec480c8159086a1d0a958c6e325a11d0e38b8317083e1d6c3ff874320b21b8c3a0527d84fa40a412c90490d8a0d3414f930304d949ae0a1925b8f0210dc18b428f86ee0a3a413d04904fa40a41a690570d8a0cdc81c8259104e09cc92d802b201605fc3fb905b06c206a24abc26707120a52413c71704fa40a412c887b12ba223c41382cd0762255a413c6a704ce209a4abc71704fa40a412c82cd076a255c82745b18e2e0cdc81c904904fa40a412c8037015a0d342d892de92af0e2497748d9829a49f22d8d26b10f511ce33185c0866f4124133827d2052096417190571ffa0d34362803704e621fc4408959128e24fc42e88d9257a402c10c847305aa0cf419b801f0022009c0b9836d05be1d5c0cb869f0e2e41642d185b10e661d7495845b189c613c44ab44738f2e49b216ac36f05c63ff4805821904fa40a412c90570d8a00dc824834d04e621fc4ac884110f6257444382672592003c01180a905aa4a8406c836d09c613c482986d308e611bc35c85b10db611fc26286ed262640ca964c36f05c63ff4824827d2052096482b86c5006e0d34139887b12ba221c43e895f1162099c3ab90590fee416c964904f08564c3415c92b0a61b0eb482452c986de09f4814904904b20e24819829f25914af682b930d06c249b2924c26707120cf492486a925794c4e12c829f05114c360bf905705c63ff446c826724ce49b246cc27d20520964362803720920d341398883122e236443f8959117a0ec41e0904f08560fb43fb821920b6402c1b0817f035206b4028930ca623030416e530f910e223c147530da0a6168c985c44109e2115a95fc00d257e0452984d27910f54c1e48b88d8a60b4adc43d530390f6257444782c8a60308645cf52ff854640ca97ec0bb05b10a3e1da82c9058e1a4c002828ea5f7142432552f98dd21ae297bc48100514bd605680d8a5e7)) (q (ReplayFast.packedGroup 6 0x7f44a248df8eea253446f49039206259a9bec6d10e294dee0e581f6a47719b491d5379820e042c0145377838e4caa341c66d0d054dd626a86650aca142a9b9c32506c94dc633981b90445238e2a1936890df21bc21948d192b6237a433c86709362344471496992d619c44b48802914f2564453536f8fca19c41ff87bf10054db632a87e50406100481cd0390b9617241e852ed8cf611f42b792ec81cb039401445ad8b2a16b29b5c65b031a41229b4c477093941fe068907ea69b197c9a6494d92b625329b3c26106cd20be0058917105d223e20b888ea6cb19540fe93138ce64c4a92cc26524b14d8e0dc81dea6c30a74891535f84221364325535d864a0d9a907c6730806483a9adc595030a16ba481c92312052156468885491e325ac47845bd8b3616f29acc0d10a8204e23a0c59b0e81253e4a8894ea6af06f4986488f864a223a997c5fd265d4d560e3867b047608c40fc81f5020e4d52910d199058648829aac19b268121b60de8387055e078a2e0c59b0b810f4633883d090c7218c436821aa6a7069c0cf8028a6a319ec0e9820d04714d3e2f985f107254d36068821aa6971354325532d8c8e144a490c9231242482a1c8c66d0ca61f7c9964313862610f21c7c38f0bea0e4295dc1b920910f461e882229123224495d82fea693182c0fa53478c6618d41e952498cf649229a2c52902354ac631a862d25614d0e04d923ca68302540478028a67f165422685aa915725ac455533d88ee241e4b589070bb14cee3e487cd0d714ce63149256a66f0d1c87b533592e223de4a888f6a6671cc406884f8a663020c0f1532f831a077a4a2c67308062512996c80324fa1a0a995c67b0832485a2e0c1a50b814ca619283688cff17fc2ad867ea64f0c941ca53258b3e192a991c6ed0e294c8605c8028a63f1f7c92b492d916a1a6c4a3892ca63b17540ee531b8106077298ac67b26294c6633d840f2632019411b53198cf6103c95f8865041200a24a2c7df128a483a98bc5ff0aba1a0298ac40d242d48ee32a923a88e7166c2395313a47606e4492822310f3234443c530f8cca15ec34548ad92b622b2986c6550c0248ec0ef9303923a4bf64ad8862a5871f143e086b8928b07ec92b486f928a25a23f4d2c310dd1f9e3f487e70d714bc62cf87e70f394a062cd9280a5df19e43f5841910254bb60878530a5d7166c33385c0a5d3166c2e045bd88b216f2892d13b08624492971c59b0b794b7e4918920866b05fc19a485f90be077a053c4810bed0296052800d014d4b763d587b10d714b6e19283cea5a30c941e952c98c2e07d281cc67120714b0e4b58918a57f19ec20792b183a608ca81cc683123225ac437896920714a9e30b8b9aa53b082c0838230a09317f42ca9048a50f1f7c908925724fb246493bc96b12d149be3e381d324d70c941c952638ce21efc1fc8802a4af19c43df84031005492620a81d3242d48ee3008682a45f11f4262496392ca258a906c0d10e6241da819c617206523fe4ad88fea0b716542fc85af209f48ec90850498b5e077c47ec8fd12ca218281cc2230bae200a819c23d038e07d2714d22f12c52e6e0e581f490ef248c43b486b92ca21aa4a2c96b1195223e0e587cf0725221e0e3921689bf137c325487f8cea495a432c20b046509be01f826e8e83199c22c85be885f1c943a8429984c61bdc14c44098f8a4b6a18ac6b30d4e01a414b42d9809203c2167c6c50e6505ce491886481df412413e902901de40fc158817304ff0bac6304173859e401413f903302e60b6443d895d128a221c824827d205203bc81f82b104ce096418a80c1209e0b7c3ab920d0e2e4164371840905121d04214836f25e10b3e13f903302e60b3c16c887b12ba221c824827d205203bc81f82b104b21a3c030903905160c5437186df209e416482a8725254d09fe0b982d910f62574447826704fa40a412c827f209e0e2497792e9085e0b7c8029039117e41643798294885f01bc149427f862a40e4217836f05b221ec4ae888f04fd10be824827d205203bc81f82b1085e05cc16782d906ab21f44af88b107590c5682480ef207e10bc13e902905621024802835501763ff409282d9062a0bfa1aac173209209f481480ef207e0ac41338354881305cc824827d205203bc81f82b104ce03041aac757241a4bac16c4315a57621f20b9c27d205203bc81f9049069a05cc82783b105620c54819837711b10c5618a903906aa1c94824827d205203bc81f82b105b221f44af889d02e6413c21782ff02420c043ad83b110f6257446182671c521bcc92587510ffe101c1b7829b001a005c0378075200a14c409284d501da3ff21aac27d205203bc81f82d910fa257c44e904902e6413c21782b1241a0c0218ad04901de40fc0b9904f085e0ec413e90290562099c12c831505b221ec43e895d12be223c46192e3113a0b1c164903306020bfc05480b10e2e1bcc3ad8121200a01bc3a8829b022a1ffc1b7821d08110c5613e90290762096482c871f0592224c4ac887f05b3412413e902901de40fc158834d24f905ce1d883c1209209f4814834d01de40fc81c82b124fa21ec4ae888f253a09f4814903904b20b22077d04904fa40a41a6827d205203bc7fe803724d60d5412c817307620f0481c826b015a21ec4ae888f253a0b320b9d26b24fa21ec4ae888702e6) (q (ReplayFast.packedGroup 6 0x513e29b814f0a5d513696f8684a897132c46454498f821e72a23c5f503e951163238510a8871b4c23854418c9e17e42a7844d27a950fe0868028a7af4f5c2d7543d86621e72a1dc7bf279950e636b88b8a86f456488782a321f550d647b891ea867071c0fc54318baa1482a17c3fd040e4e72a16c73b0a4a148c2ea942b8c4e0882a14c86b04354e8698193a0a84f112c2e1540781a2501aa12c6e70ea5508e39a8800a84310049b8490392061ff246ec671037a1efc46e897310014cd628f93351001507e0dc80fd03ba4bf447a48fd91fa16baa0ec8d109354c7624f849d0b524c72a0dc4f9283318943fe54178cb2063c3d285aea82b191428954138d12095aa08c7cf0836204a451c82f1145503e47b8874814f01b4053540d8fbe4f8a9adc79f26b5502e3ef8800a813011c020850ea80f197c43588e70436189c27a54058f960ca43ce54038c4a2002a00c62910054ffe23084bea673047493b9339241d4ff635c84db0e8a14ba9fdc7190d7a1c0c39988ef91de24d29fcc3cd0c954fde1068238a783073c9e053f58182496247ac87311ea416a9f9c72f0ff94f8e20193e324ad4fc62ea849aa7df1c8429584e0a7db11f429853eb89b214329f4c4770a414f9e4858934a7cb135c325523383aa48ca9f1c97310ee089a9f0c1b903fa08829efc6550d0607f49eec919023a08829edd27d0d054f662d693d7a472246c34153d58b5a48e448d8680a7a705f411853d1892a1dc29e7c1cd00514f363ef8802a79708dc9e4c231041a107a9e3c7310ee54e369c684c2a78b1ee49e1c6fb0fb94f061938182a77f1b4c23750eb889a43aa9dec4d50a5d4eee23b8524a773132c29053b78c4e14829dac1cd03054ece379829aa7631c843a945c58b8a4ebe942836ca75b20bc48653ab81de09f41b353a98d9e11ba47ec8fd03b94e9e3988770a74b047448c8686a747132c28f53a18caa4e6a9c8c325071d4e362f887dca7074b8c97481a708dd4c663ee844b0df6126298bd2bd01a94c3626a8530a6171cec28f52bd90522102954c7c70fb94a8623e84bca52f01940358530a51b0e8c9c652698146010c02385c2a4c3010c02385bea49b0754923c06b0bed490e23192e2a46b06142e15233839e00a290ec6090fae12d4971486d874621b282dc66f272125ae305938292cb074c98c495f8cda4c324aec25d2519256e33d924292b3165491a49558cda48ca4a8c64f20b5251e33d9246927b100490e49398cda4c5a137c6cb04dd24be13292969253096c95e49278d864c2a491c26524c1245e153924c922b0084950491384be49a2488c25d255108963398224850f096c14346878cda1a1a190c25f06410c7e12f831e8647097c191431d84be0c72145c25b05150a2612d82888597097416542c784ba0b1a166c25d05990b2612e82c888a7110422944558882115222bc44108ad09b612c826c84e7096413945218cde14822d7c5950b5d16ae2ca85aa8d0b19b434248038ce2200a114c673045108863398220844f19cc11348058ce22012400c6711001149633785248a3f19bc28f45238cde148a138c25904e109ae12c826a9213248c48448dd92462372429c92310a5238649188e090532564414485b92b2216a41cc959107122ce4ac88b29217257c48548bb92be22ea43ec95f10f923be4af893c91d72544477485192a221423c9c95b0f2517664ad85d891cb2594472417992ca05e2473c96511d523264b588e6916f25ac45b4831919220c2487c8c91271236e46488da88f7245c23d483b922e20ea45ac947116921764a3885c8d37257434d44d392ba134a461c95d118521264ae88488f2725543c9469b924e1a6a486c92f0d35242e494869a8c57244c3154909922a18aa473c90f0c552396488862a8bb3242c2ec48dd921a176242bc9090bb1134e47284d29063239c269447b91ba11ea0bcc85702f1002e418800a905320a4005539f8dbe0a3612d828c8cff19b433f539d8382088e3398222a7371804340c66d0d0116f630386670b794e660e38232900f19c440352138ce6484a987c675261d219633d8864866b099c19a48878cf6221a956c03d255922fe12e88bea623099498852c184c64b02933c26724cd4e5e379924aa45719dc915475784ca1d5a141c26105050a06130828088d711142354471888a11c23cec59f0f39060e2d081828537098c14d468b8cea1a2a14bc263052d0a5613182948527098c14945c58b3617122dfc59b0b7d170e2cd85c289c31124270446d888a11b2237c44508dd14c633b85308913111c24442df84ca0b7a16dc26505b50b7613282dc8a6719dc299452f8cee14ba29ac6770a6914de33b8536902719e4409502984fa40a2823c0ef208d0cee133833a867b099c19e433984ce0ce2902c26724094d5e0e5921e846f19ec11b42318cf608c290bc67b242d08ce33d8232846b19ec11a53518c1a4d5a978c41526a11f263e492f0a0a7098c829527185c249c290dc67b24354e5630987130fb908e633d8238a72711fc2fb53918442189c290538f899613ca9c6c1bd017b180433681e3260602f29c5c4d50a214a7e94f8924a713010404e53878cee11f42fb53858f3e1f729c1c1f503f206749a0529d8cf64a729c0c4a90bed41261d181bd20914dfe2d48f82a6af19d433285750d154abe33683a326ad235695788d4929b) (ReplayFast.packedGroup 6 0x74c2078241046d50d62a4873b2a5220042e485d30d0250d428f552992e225cc47b92df0a3e171c34055278c1602540d181f2aa4b17fc2ad949c85b70b6c16f80bb05e5548e3e381cb2a431f740fb951f808e1b3c25a846eaa3b4594897876b22c103c6172804b01e1546e0a981610a19546616f82e8aa2f545c8c19171055640aaa8bd517053e0adc81a5517a0960a848d154fd929e247a817d02f056a0aa41609022a05f53f415d82a3205d53f6a7e9024aa2b406c88882a121f9544e02180a2aa230db40bf833caa1f050c0ae8530aa1b003c00f81aaaa17003400c81aaaa1307ac04e55078036007499d550590aa2492a81c23d04655406068813ca9ff1c9416d54fd855e45aaa7dc01f036153e697181b0a9ef01240d854f58a4653ce30c8680a9d717cc0e681d129d614c2a78c6510d0153be32885550d0153b608994eb822200a2a74c04d29cf02dc07654e5817603b2a71c04f00a616faa70c6ab0d621d4aa6fc69f0ea5537614d87cd0de6204aa6dd4910d05528ea51891aa85350a443846258c4a147aa6ad2e329aa4ba2a6cc20d04a1535e97492e302fe535602881a8a9a718cc31a83d4a8f3100ca3c920ea9a3102414d521ba436533c11c895b0c8e121429854cf8be6074429884dd00514e863038740a6f3012402685bea65f52fc9bc84c7a97e08dc11a81d1098d280605b8118899b1564500447ba7424cba02ec62109961334483890d00ba11eaa66c6010d05532e3fb84f897831c0c4878884891b12345e054c98fca5272a63c6450a1553161068234a8f751ec9ce54c3890a043429854b1a9860d24a5854c3a18e0d5c87a54c18f7e0e42a5fc209039a08caa5ec7a512a14f5e32793d6a9770d2c1c253b584124ed2005c0cf0015339e0de8ce6a973010407654b78f360ce29e7c1d1279d4c2e2a884cb08ee4c2a42fc18d0bfa07f442f533d8cde4cf2a5ac1fd26e152ce03c84bea9630d1c86052bb8cb24aea42fc1c110be4e72a0fc477283d52be92e8840a95b05ec0eb4283809e1b5414154aba956307c2008d1ca9570ffc2018c20a95306e442f9370a94f014445c541f8106507a25bc4b7094a17da6c6c6eb0dd217da6c3cd870ab63632a52c64f0b5d528e47384f8a93f193c2fc949ea94314e4297549f8f7e52760d9868083bf06f40ef549b889a16b2a4cc4031a4d525e3cb9204a92b003c16e548381620b1a9f3c2d30d714a6694c889c9a07417c800812f214933ae2b08684918b23146674ce78316257a66bc18b292923166648821118925a62018cc4836725a448c41ad836600440d64c198aae03444aa4b2b831a257a560d4350a492afe3098713097923166648b2b1732231455f8ac1031a196c40f8d032422246c1f5923919ba0f8c2d78cf10f3e526a55fcb99118a332455f8ac1903e2cba55fc18d103e340ca4b8ce4918b23144108cc8819b2324434400b81a2033422988db001503ae02580ea9407030401449318ab633e203dc93100f6002a462cccf118a2c92500c73109f1231666b8b2b173228046688cc92476246c55f8241199248ec48d8abf0cb6063491c85af0b5a1b1c220891d25fa246493b836f07c6505c3d08c1914062b0440c8cd90fbe520c46281dc98331f1c20781d307260c946614c17a7ce1c1255fc65b031a48e42d7879f07c6505c60d949b182d280666b8b2b173233446648c191992206432d818d2476246c91c85af0f4216b4363844110d6246493b866d0b2a527410d80390fe623240578ceb14022afc67394990bae06dc0dd8801105e1ce439b890ca93b196c0c6923b123648e42d787a107c616b43638441123249dc3148ceb14022afc6739499118b175c1c888010e721cdc48588c5080952660c6923b123a4bf40ee948381023182675c18d292d30660c68241292e306266bcccf173208741288b2b164a52641b78cc90876206466b948307d633aaa41c3e319dd33ae0dc818d0cb6165409081fd0ce648ec4af89191236247408e886b24724bf4110821b0b5a077407980cb015600b403c816b19b251bc3ef88c909ce33ac06a857910825274a414cd987c633ca66bccd106de06e40c6865b0b2a04840fe8673199248ec4af89191236247408e886b24724bf4110821b0b5e16b40ee80f3019600e405583510f3e01e40b5949b19be1f7c46484e719b203542bc884119ae527645980870759526e3e39471064a1f741b48367009e1b44945549999922064a4c894d198952660c68d0519ce525e9578c60a92b0e740ef549381760b72a48d3391231523e2b38532a91b01a49c4548b8892192aa44d2df2421521e0da8392a90b112c2865483a8de33a2a40c92510aa04eaa3fc64f0d0151f63a4852ea8f71fa4908547983f6201aa3bc6e70d9a1ae2a3ac3fd040e246408e939ca8e71ca406382dca8e3178c2f0840b24d551be10384010fca40e2a36c90d260e114aa35c32528d31fac1e9542b81fa50ac29154678c4e13e2a32c0fd026d508607e82209a03081ca104b2da516003414b4b2b965a2cac3008d00965b17f42fc8b2ca8c70204946546191b622123a5c74d0e961ae2907c1fd241d517e0fe8222891312242fb545d80ca0462a2dc1c1263e1efc2ec896ea86350c41105359a6b21d8427c5231a4621a0aa2cc1c90141515e3f58812a8ab072c0fc545388fa14baa28c62509f15066398941909e5)))) (q (q (ReplayFast.packedGroup 6 0xf54ab08e37076a228a55cc6770cea19ec1298255013605840af8e551cc239342188ca3193e150c64d471781ea2ae47268ed3181639c43fc8e011c9218f431d85ed0cf217bc33d85dd1caa10c460681f706ba06941eb8e510e2e03dc1db8439180e32646498393250e31fa606ce551c9218f431d85ed0cf217bc33d8c0d06ba0f5c7288717076e301c64c8b1d1916180421c94db072631fa606c63d0c7619e433a867b1c76094c0ed843916122c8c59083d528de2c72605ce011c9218f431d85ef0bba0d7c1b181f71caa0f5c7288e3b03b60edc58e4ab981ea3b4c33c86750bde19ec2ee8e690fee39c421d882306c60c340fb8250953b07dc129493d9cd20d7c3fb8e708e2f392431e863b0cea0f5c55c8e5081eb18f431d867505ce03d438b893d153a0f5c7b38ab9876e325249ec2e70e2e03d4769893d153a19dc31e863b07ae3d9c1db88a319222acc0ad80e71eee14f46474a9d9efe0d7c3fb8f84927b0b9c38b8ed30cee19ec743814102351c5e7698717127a2a746074aab8c7a18ec6594a9d98162aac31e863b181a2ae40738a9d03fa19543ef946f20722acc1f783d4957319dc31e863b0bda19d42ee8ab9156a55843288ca90b12163438987dd06be51bc1eb8ab2995319dc33d8c8982363a4a606c677156e056c0a08e991d263a343b68431196e207c64f4ab98bd617740a9815b02823a64749876d0a8614f46548ab9195d302e33b867919722af40ad80e7028232246584aab8cee19ec6068aab02b6039c0a08c0b191314f47494c0f927a1c5c76986770bd619d42ee8cb51576054c0ad80e7028232b4749853b0a7e32ac65f8ab98e26131249ec71701ea3b4c33b86750cf604844e38ab9040e322420087e5044a21e44ba893d196a201439d8cbd197d24f61038401044a047448c81210cee19d433d893d0b92303c3438561196e32f640f82549913081c33b86790cea330465c854b1c2a322465e8919023a0ed41124cbd8cf219d46608b8f197a1a1c3008b231d071ecca914e158cf219d466086771972152c10385ef0bba0ff4a178875023a214448c813700f22e3c65e8e150c0248a45914e158cf219d46608677274a32e25c7c5f928fd2ae633b863d0c7619e433a862d0bba2ae46608cb91932152c1eb83d5064a0d741af83ef19124ba40e08b8f19792ae631e863b0cea2ae464a83d7064a321c0e0940c957318f431d8ab907de0f546334ab98cee18f431d8ab90bae1efc113811d1232303c6488c8319670c941eb4c0f8b92152c3434ab98cee2ae4648854b0ca606ce3ef81b30d092ae631e863b0c5a17741eb832506ba0d7c9748ab8971f17e4a3f87e9044d2ae63ef83910b9617e49f18c84938f19ec60047179da61c5c0a9897f956222ce33b867b180203f463748a38cee19ec60380fd19211c5e07a80b11da619dc33c88a3085222cc0908edb05fe1c5c349871b0e3e227c7f6888b24aa3cec4bec6f30eb122ce76980f5114610a4058833f0cea19ec55881291c3e38c438d82cb112622cc12881d9075d228e33a867b04a618f431d85ef0bba07dc1b1835d07ae03dc21887419f521fdc7d840f797120f8c64540f59da6557470a80f51eba17bc2ee8f6303ed03d670a8f5d04ea19dc33a867b02a607ac12a8c0f01c203d4ab18e8281eb19dc33d874101ea2aac07f8ab681eb19dc33d80f501ee30323a0c4291d5219dc33a867b0c5a17743a080a100ae01a4793825b156204b47aa858f0a0a1d6c7a885bf0602110401e889f138e20a45c7818919651d0675486770cf617743a08f59155625fc55b8a9d12fa2ae408081890322228c17f4f598cee19ec0968f550aee12ec2578f591ea21dac220803d138e32da607c1531bca3a0c6078f55025a5582607c6750cf6095433b881f0b19271e07e80fb138e2dbc60783010312228a70ad55f1c2a3aa2ab1c065022d558633b867515762adc29e8ab49c2b3d7433a867b04a60944214812102a6056c07381411c2a3d547418059005e1db4183889f1072022c2458493250a3d42aafcf5d1ec70d8c3fb8f62aabb4a647a282e71c914a6617082e51c993bf633c86750cf6557276dd29905fd3b4e71f82e505ce3b4c77b8ed71dbe10c476d8ef91dae3b7c218955e9db71c6c3b08301113649e416483b71db60d7c3fb8efcaabf1c6c33c86750cf6556c180889b24f20b24aaecc77180231cc9b68b80aab719dc33c875b0ea9556637992c0aaaf00dc13555558cee19ec060806f023d554eaa98fa51ed60ad47865553aaa63dec15c8f06aaa70ac415f8f1aaaa30ad415d903aaa9f184c30b80a2a95b079ca56554d8062480aaa5c07500de14c2aa4c6c52a8e497c3995547806e480aaa2c4af25094a6694c82caaa87018436f954186064a94145553f8d1a1a4c399553d815a0b2a873d53d21ce0d5c8be553d86920d1c86c495f83160e9c4af553b8c22092498753a581fa152c9d28224aa7311dc2a18520a9cf184412581f49bdb1e5c19c4de5808204fca734de19bca37842a18dec9bbb15546ee4ddf8a7e15146ef4ddd8a92156c6ee4de58a7a153c6f2551380ce079ca8947478e8e120c29755378cce13542b384630a1554d623a87350a6d54ce25a86cf008e11c2a91c617034a4baca9185c2a71b184c9c654658a825192a98c5ff0a861a0205fc17d017e00a2a97c5ff0d0d54b603794dcaa57) (q (ReplayFast.packedGroup 6 0xe542124e6d8c76398460482d304ee09842f685dd1cda1e74734ce691ce30a5c00e86b89cdb17b42ee8325052a39a637687dc9cc331a460483b101ea0cfc31e863b0bda19e42f7867b06be0d8c1eb83d305c210941b783952aaa19d433d8e611ece3b5c7568e8702ea0c7412a8035043202ac45481211ccb21140694e6188623acc72ec219170139463ef90389c9b1ae40148ca785220e52604ce4d191619d46518679194e19ec604936d1711393633d8c6707b62dbc33a867917262e5c724c65328dd391633c867b07e60fd46094e418cf219ec71bcd2f184610046a54abd8cf217bc2ee8abd164627ec9a081f69c67016c6564e31891611bc70ac69f05bd32c603489478de60a5a2c4c37705110b3e05882ca82ef19e433d842281eb05dc16780f5067e251c018826b10fa22742c44c898cf219d441145898cf219d42c482ff060610a43ad88228b1319dc33d81210252046c74d955b19120c0207ac17705ea03d42c482ea995f19dc33d8e149783048408d4589859e05dc17a894701ea0cfc1798caf10fa22742c449c78cee19ec032811e8b13162409083032ab638cc0a98ef88b1319dc33a858906021d6caad8e331fda1dac3b68fe51fb612ec2c746c98cee19e43aa4589885a19ec33b811b08520cfc33c8caf086221ec7cd92b708461094169836f1f5a303c3aa87590eb61b6c18182891c890b3e0bb8947067e19dc33d89c70d9238dc167858902362f022c4c1210b120c0c3b08e309783251c0bb89c7067e1b2471b82cf1c8216246588bc1060210c4657887b256e38ec7464caf84b209bc135826d25ce00ec3608cae8b1304840ab858906052f060bb833f128e271c3648e37059e2f047204e45916639fa720ce051c621d8445983029783251c0bb833f0d9232c41808bc1060532c633b86750eb61d843b285890b1e12ec7f04bc182ee271c71b88b3178232262188e8c978319dc33d811b0282555476742cf867e1b2433b867b059e16241818121025204d464445898ece1d847ec42cf867e00c413588851066220c41d930701761b24167848b178216246588121028a0c0c045876100b23a62658c6770cea16343ad830108621e147d24589806219dc33d84e301ce14142c4830301161d8402b80591961162601886770cea19ec094858904aa094421481d9060202343b080571963045c74c45899dee3bac3628452859f19dc33a867b0b12138c073858f0eb60c0421482551dee1c6416745898cee19d42c48cb10b0d38de0bb82f501ea0baa65ac71f059532c63ad812106052f0636087650dba2f041364c0d824203b2364c259113e497436449c782ee0bd407a82f282ef251c07a833f0bd617b433c86750bde19ec2ee8cb502ee32c443d8885256e20cc4e382e31cd2395c3628c0d1c8a303c7368719086e10941c4836506ce208c73486390c5a1d6c3c587331cc2144427492411cb9303617186770cf219ec6068e3700c238ec7368c0b0eaa3994185939f06de109271dc0611959303617186770cf219ec060811b023e0c241868057084a1d541b78e6d0dc60a324e3c33f128e05dc658887b24f232d433b867b1c7639647a68c0d1f8222fc4e38e8e9c7710dc654c6790cf632a4212417781ea05dc1754e15827e046a0bbccb502ee251a65fc069005105de7b786790cf605dc1b7878f084905de33d8c010cf205dc63b478f88723b5a0bbc33f1efe1b14136887b114a3dbc33c867b197e10a421183b107823d9c18f831d0f1e1e440bb820507a132fe19f8f7f0d8a09b444088b5075a3daa65ac63d0c760fbc65a83d3064a32f633c867b19733194600840318ed0ff61fe8d3c996b19e433d8cb398ce31dc2008c0099630964364c26f04d609b4018803b0d821b24657c6c51fc238c47608ff11f9a16eca994cab80c20a2a606c6770cf22aae3c08754938f050c08d494781ea39044e3894705d525fe77e8c66928f25fc4a385ef0bba05640aa81f91819251e78286770cf219ec08d8cab1cf6251c5558423191e0ed4788497f8cee19ec1758309023625fc73d4cad8dc60a2a655c6770cf6046c64f8e7a99532aac2114c9f8cee19e433d8c311ace03f45694c938e3e3b6a4a3c63d0c7619e433d8947084a0f54648c67b2955323e33b867b184234d407e8ac6981b19d433d82531d95271e07a89c71c812ae603086df0515271e1718f071e3e02ec33b867b138e302c790876115723c043718c0d1cf6046c08f812100ae5502606c6770cea0184aa08121025204b47078f1709761e142c74ab998163c8433b95551cf622cc6378ab91561271e60695551cf6303c1718f071e3e3c6c3b588b318ea2ac44e3878c981f19dc33c897c981b3c7c1718f071e361dac33b867b181a39ec08d81411d9530367808f1b1e0e22ccaa1497d8e4a25f255cc5191571302e33b86790e4a1b9c3ac4ab99e2e271e0ad8eca81eb03d4451c67918ed03d607a82e511460ec476985eb0bda19e42f7867b0bba271c2008e570872108a49ec0c10ead228e07a929905ca3b4c633863b0c7a24f41e988a3081631a42188e54914719e433d843908491c5e0fe8655043503d607a87171da619d433d8ab91146094418482ee91473b4c07a87170c5a2ae433b86390cea091c4518e6105de0c2c2c6858f095e144a451cab905de14e472486770c7a18ec31c867b0c5a10d4288811b1cb2) (ReplayFast.packedGroup 6 0xc2c74d8e7687fb0a4433c8675104619dc33d8309023610ec73b429185220ff441b8c8f08763b9a647c291106e0ff431e863b0cf219d464f83d51e8219dc33d8c8f07ba308c6a180fd1591327e19f85eb0bda17bc2ee82e105c63c447de8e570d8a00dc1398c890f161e04442875b1f6a3f0441984ed11b31c64399483787fa0a4433c867b11b218e441b8c9f186234b41fb8d4a993f324461183f9183d32461fd84031a3d20de33b8309193e20dc2018d2501fa2b1241bc6770cf20c2c3aa8309193e19ec41b48d98cee19e433d851d1c820c241858c8f193e1d542008837985230bc39d843b1df1147633c867b0a3a34f41fd8c208a3b19e433d83f307ea30c21fec29101ea0cfc31e863b0bda17bc73483d50a3a3dbc7a283fd076a02c464782c71d6e0e4c775889506ba3bdc7208ed70e863ab469b824707da063459a451d852239a431e863b07aa03d42f685ef0cf623641fe8eb707260e5c775835d06be3bdc7208c910a3a323c1f1840116e1147621e851d106e3c0477e81531e61324633c8f5487fb19e433d8c9118620ff469648d9852203d47938eb70bda17bc1af839311b139a61488f370c72099407a85ed0cea17bc33d85dd1d6e0e4c1cb827706ba0d7c77b8329181e1e3c28e8c890fba1c1c7a68297062a3a640fb8e93166e2eac6118e4126c9147633c8f550fbe19d43c786530cf610f428e866b9cd22dc228ec6530cee19ac33d83e3191e34d46108d37048e07f42ca9211166a24640c688c90a3a3b127aacd3d1e770f8c5dc4f3781ea0a447aa88d91eb23cbe79b8fa91e5e1fdc1548fb10fae3e9279bc2bf054a3cec3eb8f369eb303d475b8f6b25323ca47bf83770fee2e9c7c2821906c63ab27aaceb70c7a18ec497829505260f4c376806906be3bf47988f6b05863862798c2bf0582387a46ccf6f1f360a9415e82bf11b23cc2754cb71177239a6a378ba88f1f2ed43a0c3e31a7118e631e863b25a10a463c78ca90cf619e421182d3084a0c9407a87411d520a441b2836905c23b5c3eb82bf1de50a4633d8679084a108c19285ef0bda0e54654826505a603d431c85eb0c5a17747348eb706ce0b8c644830d0f161e1c3d987ab0f621444a538e71097a0a447598f519ea20b0c15b8f1a9ea338b415c8e0e9d67010c0504e0b85720adc7054ea98bde17b41ca8c0f01ea19e433a8ea91d3639a47a08eb69cd3099431d85ed0bba09dc1b194051cd13aa633a85ef0cf617741b2836905c2322474d87d704a622a63c6816103ed1d0633d86790f1e1094211832507620dbc654833f1f123b7c3a083651d660b9417089131caa3dac45480ab024a399601a82191cc91d0607a8e9b1d523adc1b187409e830c34411478f8f1e10e476f478f81ea1e3c15f82bd054a10e47058ece9e773cec3fb8f409e9b1bb47384f018cee19e43bc87549dfb3f843fb8fe89c17382c4598ef28f1f10dc3c74eb7aaa63c0477e8f6b053e0adc75b4f01aaa63c1c78682a5057a3c044598e0e9dfb0a7415882b31e5e22cc70f4eb7aaa63ca44598e18964701a414b48d9852a0a4c37680691c5922ee0348292916701a4451c6ed052d20de60782ee81eb03d446c8837164622cc5588eb7114610e433b86790eaa032c3bf816c914703d446c883716463adc4598ab111763d340658f5102ce2e0477c88a307de19dc33a867b180231cc6378efd02024d9439f8c6716363b5caa0840b011e0a4c7674f5191b220dc4598ab107de19d433d8247180231cc5c0936516353d3621c86770cf21d6c3aa8f4c9d6f236441b86770cf210e475b875518ea3d3677c8f178cee19e445e8c769d6f03d4065883711b210e459188b3156210a43ad86770cf63b5c183889f111632f408f89c700de05c47058ecf0efe38cc77c4cbd81820bba459c6770cf60484459811b11752c8e41b88d90cee19ec184843502362ac44598e7692ff049418348bd8e7631ba45dc4391ced20de46c842901ea18f431d86790cea19ec4bf83b107a60c9465e88bb106e22f478b8eb71982304c9b28b22917b18ec31e897f07a60c9465e83b111b210a407a833f07da22f492e95571e220d7c793cfbd0fee3f1275bc1d90cee19ec10c8ee71d6e091c1ae81eb02363c447118e8f006e3c7e0918059011122ee19f887d1176555c1f68f1104320d7475b4f178c7618f44bf83d3064a19ec6008c651e0b25345c04ef78c5a17741ae835f25d139b609082509c771d941804aab8916161a4fbd3051c7523666348e6d13ee03d4065833f15560ba476d88d91c8b3dbc2188f9a91b319ec7228c0107ee2362775c42d08563daa76dc6790cf60f042114ed388563b7a555caab1d523a6a555c9f701ea19dc33c8ecb1cc22aac77c4e619dee1c64644875b1cc139b67368c689b8b17fc6e24ec1a95e034a736ce6d1d3627dc07a80cb05e63aa61868c889d3719d433d82549cdb27dc07a85ed0bde3b2c76f842b08623b9c76b8c09072a32a46078ef719123be43ad87191cc31e2caa484ed1ddd302633c867b084927de604863d0c7627dc65483d4957b3b5c2188ede93ef39846348c0904ea098433a867b0c5a177417082d11cda39fc1ae832b064a0f049748e9304a6095474c81d9024200a455e89f113ee272494389f49d3319d42f7867b0bba094c12a808f03ed3a4e76b842d1dcd39fe31e863b0bda19e42f7867b07a6))) (q (ReplayFast.packedGroup 6 0x523613a82f2a8ff11f4780546b8a6614dc23e85908b8b4ba430385c4a8a309841b25447a6c64c0ca66522f8c1a15ac917540da81a448aa0bd12d0d1247429f7d3ef2285186e30d9450a81b1a248dd53ef8d1247ba7f5cf7d1fbe1d947f553e3888e16742fb53d581ba038c01453c786564e960e28182a613176c2f481f4a60b1784a2352e7839201da970c26704c60e52968c4c5097e4a6636788b8a51f019402080a09d1b3a3474585f6937b165432b88e4937726ec4de8028935726bc4d5802893ab0db41b287970679274e4e989d500514a1e2b793ec87e30fd41f88bd2a3f715c434585df0bc614c43238230a3db195ca4d4e7184c639c27a6c2631e9944961549542a0731954a6d4cd7837a335a817c1c127c53c5e78b8c749bc337746f04ddf8a92377a7f8c0432a111e4e15c95508b33105ca3541798b3205e22cbc5970f25134e22184d29063110c4184fa18cf23e822ddc6d30b753fb63ef92629fd3071ca814fe580ce52b2078c0bb01e13f6e022827a84df17f4a0b425984b209ba493c039124d3f662fc864f27a93f060e38fc085070d8c14147c9865a1f22312c73b0c4a20127e6c7df07f640e27e2c67f0ab6247c4a787769f8308f498a4fbd8b364b827dcc54308ee147a7dac64b01864fba7d8c55709f63ca45c74fad841a08c27d4c23b038e07e494e93409f4b132ca9c4fa18b3a111c30b8f9b8f8617da7c4d125085610b48914f858f7e54927bfc6050cc64b8a7aec4490d62111c35585711eb93dee2bc8f269eef47b48e782a523513d9e0f385f69ec747e48e7876123f53d763a8852e9eb31d4429b4f5181e601e40b34f4594863d0639d8a469e37160c7934917a05e3c6c48b9171056640d279bc5d704453cc604080bc9e5f0f1c3254f2991d6247a793c445088e026c30a84be9e3740bc82091790542466255fc445088e2afa786c6090b7d3c1e30b859d088e1f1c0e585f69e030424775c4dd0a61240e32c89030b5d3b4e2ac93c68b7716ec2384e9ba47649f49b74e5781ea395c6304e9783fa40e2749c65503fa394273dc6850fd20892730c61b0c524c4a72bc9691d6d32be6448cae965b0034007811e957b1bb43688b2c92d3391421d8abd12d23b9a711ce2305b925a607a86790cf6305466a8969080218e46634e5586ba0f4a722c0f50842332255ec42101ea10dc66444219c8a2af4210842901ea3c0494784291c8a2af407a84211caa398473d8e1e9c8b10a474d80f50842054c72b8c611c1e38147224e8f84ce09941eb4e578842056472b4e878e561ae273fc0612a8139ee0aa83109cd30554a464e5980d20272657ccaf1d25395e2148e9a9c8b554c025928b0daa3ca2711c69f2515382e0ac82549c0b1b44944483782a609522eec4bb014510862108e0b0bba39dc41b8ee6953b4c24aab4837885220da2eece0b084210a454e8e051d2e1774722863d0c7619e433d8e2306ba05dc1eb95551cd21092711ce9701ea3962702ce8d08623a1a54ec4291d36382c21080f5029a057c7478e8d1c0a2a7473d82b718c1382e21084291da63bac74d814d08563a32654c71f059132263768294981310941e94a9d8c7a18ec74d815f0bba0d740bb83d724e239fa454c6d11e2110866548e571c4603cc21045dd8cea17bc33d85dd153910862148f0d19123a6c07a8c091e36322474d85ed0cf219d42f7867b0bba3ca41af8363072a10841298f07115130266448e9b01ea19d42f7867b0bba30241c48f1b1e4e1e340b08e0b1e5317b42ee87dc9e4f19e433d8f0708453c6e3c286d102d63c46022928a9e1b03d475b8c609e0f18ec31e83d7181e39fa72cce0f18c1395e711842901ea18f431d8e9b02be395c0bb83d71cfe49c464487871cb13b6e19284249cb3318470fcf511c3e3c3272ac0f518c1388e7118e5908563952711ce231dd6388c7224e3f9c7e220a765c4ed1739388e2148e231d3538fe41d80889c3f387c15d8fa49c4705940af8121067e38fc13480371d963b6c7da8f9b1c463ee47a88059092e555c77cc08b1076220a76dc5eb0bba131407a842b1f42387c7d2849719953b2e2148e618cf219d43c388229c7f10a40af80f519123c043c38c611c7e3d447864e3f8cea17bc33d85dd1c170d8c54e4ca9957a38fc21486790cf63b7c2158ee719523b6c2118e7f24e2303c7658ef91c163982780c5ed0cf219d42ee88230f0e1f72716c6790cea1e2c4114caf995e38b41598f1a995f0ad46574efd89961f7ca1a4ecf81c200a2707cecf1c1e3c1c15b8e189c1f0af41588e0e9d9f3dac78682b31c3d3b1625d80a09d83229c18f4ead806e02ac74ccec104e53a5e0a38e9a90bf0e8c42f43fd87fa3b5a749cf071c320aec7bd45158d861452720c6ed00d20a6a28ec51d1c8139a62f685ef072e0e5472bcedb195132be1608e0e993f1bcc14a4c8f8e762ec21fececf054a3b7a148c06f052503d664780f505220ff464f8f2f01e9323e07a829107fa327c7948c8f07fa0a447438caf197a271a64fc6770cf6327c743811b25821bb47bd8f6b058638640a38ed6993f327c72b8e970dda0a5c0348e8d057a381272bc2bf1d19327e33b867b02364b043768c9f028e3bcc15f8ede993f327c7988e2c993f0b0415e8fa4991f38641558f6a906f17b433c85ef0cf610946548edb2aaa0e521fec29107fa19ec33b830d0236) (q (ReplayFast.packedGroup 6 0x512e3378651289559160be81a8a9e7166c2cf87b6a6b31574a7945258f9e204a291c5250a46174ca0151fb821e47ec12186310c6a14c42f982308c33152c34389192c8a186247cc4cb0a8203f432f80d103fa088447c887110ea239c4289358a1d3125422950d9a1d20d6486c564787d22e629aad35504123ea2a54c18d2951584e1b6960da4ca170ab01cb2303f1559e11e81cb247a02644b25565871e1aa43e59566a9eb07541c945d187f617429dbc1cb0f8e4b822e8d277023a1742343c8f1023a580a2e3c87529ea23dc2e385248c331a1434386192c8d490e32986848c3b4edc48c861c8f5f1ebc3049242a3f7090c8fd54a58bf25292107c20f2c2550f62fc960ca51f1f2ca1e51ed8bf647b2394c13f251d187e394956480bb187c02e531d8c064c727e6c6531f99533e0e694cea8b719c4a2d48fd8bfa23f2b28c65312713cc61d38f30ac9f135c39550458fee4112b26c35f0f2e1edab25c2fb0dfa04ec24e80f3284711d42e994230a6d59263298601123a4bf448d89630ffa58c41ad9362ac87088407e8d66ac571bcc2175555838258aa30ec0fd0a96590c343861d0c32171c112940f2aa9591e2e588f8ac8b187434248f981fa23e4291542b81fa152cb21868507de2464409811d11e21cd4a1546298a964eda2e8c225044e18a42e856438a961a149db8918ac831f74b1fc7850a1d58f62bb8510a0b71c2c23f84bc8a43152c07e85ff127211dc48c852111e2416ab1dc11d24ee201440386291e6d58e636a87b6ac6f1bf47e256358fd21a12981d30303b958ce1978392ac630d443fe5063a0c604bc859562f8b42167c19c54ad873e10ca312c8070ba618926e9c4830a61371e26a94ac9b87370c6e98dc69b87156c6e156278102589ab16c56128c50f4630081b908061efca6d8e610c3a0f42b15c7bf07a1513630492eaa88f1804a23531f8ca64c7c2b0944d12e558a6043928cac4f0e8c0f156258f421e8c48653b791e2047407e8227044a17549db56238372089ab10c6012b31587e79484f6ac3b17c429a561b836a07daa3fc56f28fd1c3e38787090d71586626c80c8a9171674a4556178ac21a1ab0ad61515c615846e356158aba156c5755613865e4e92a28c26728a15846049923eac1f1354299560d8c9e16aab05c4d50ace1442b04c07903ed523e26a948eaa6f166c33b84d50ace1d1ca9b534b8cee4d2ab03c4650b7d581624186f8a85b03f4a1656018be201daa15d6010a9650aab01c0fd285658062ea8524abff0bec0429040abfb24ac46351b1876a46c2ac3c4d50ac6514aa79c0830275148643a811d11ee2464a798520aa6f54dcac353258d7249149925431899603f4a1855fb844250ac30e88f112324e6aa7ac875023a23dc48c94f4abf315cca3e541d8a865074a984dd38ab6374a82ad05523160a848d452318caa48c438b4dc38a92370a990c5e903924c82afbc4830bed57d61ef8d2eabe707140cd81f2abe306342d755ef843213daaf6c3ef102557ae27389bc9ba7150c6e955e9809e06c22ddc0510b7557862ad95e0abcf156c34355e58bbe14c2af1c6d708e1578648c952ea77f16843254b5d8b7e4efc9744b5996ba2d629e3c19b278d0fde0e083f7044d569630a81a32b49577ea7e8774abbb06449d655db854e38caaecc8112291575e1338265079d567e2bc959eabab0c341794d8587d63612ae9c049035523e647c8879044157461f18da6ab9f15149b455cd89b614ba986c569261936ce1f18d2e9b6336c42ad85431b7536c66d885491b65572e0e08228904f01c441355c98f5a5012989c6532625571e184843ca88f194ca2355c580ca00a2a0cc65d2831570e2be817092b303442268958a78f083c9e355c182c60c5a711c04b01760b9471155bf8ad23c02adec08f27aa05b2ad6c3e92b591a8e3518028ab77157409e55b98fea2392adbc3e3166956d62be816cab6713542b4851099cb1cc467255b185a20f5aad7c6cb04e556b61ee8ba8ab570fdc5d355a980de0452ad3d37901d9560e27995830ff95696230926126f2538c02a55a381ce143aad0c4fd0c95567e0738170ab3b1594345559b8c221a2a231c4631efd5076a0e891cab33194c341559787d20f745de5595831a2cc25fdc73117f54ee629e93b8ab271e0418b55919f3e3da40968e8aab1f1f449c9558d85fa35baac5c7cf082e515aac4c47d0ade4b42270c72909c148b62a0922cab0f491432555858e6a515a239c60508e54bde22392f6a837239c4b1941aab07112c3cf8f7e9db70f5c76d83d4ab03121c37c557f8ade4892abec69f2a3155ee04381e2aaf3012ca81557786ae4622abac63f0a6d47ce14d84830de614da8d6d19123e60a7c8d64f598d56111c35884491eb155ce05b8065022955c61cb838f0f960ceaa1cc05328712d762268b5caadf1764315556d809e0a02a88d51106cd55ae0bf833aaad30a4c14a80730811559e14b80730725559606382deaac712047de44fb84c2099417444f789ee186427d5561869246d21dfc2070fc60efa9d4c4ad2751557e0bf83d2aabb17842f18392aaab03f429055538d5e0b7aaa8c06501395526aa49142a5131b541739288aa9343440ed901caa870e2419e5541837250821c6c38d071617daa91d529100d50fe084943eaa130b441ea55038daa0a02a56c4850a6d526e33b847d1f79) (ReplayFast.packedGroup 6 0x71c9a187bf140a5a3c9e9975122ee043c5068db114120f8466e4a0d99b62e82504c7df0ca6549467a4a058fbe28245068a052ea7194ca924cf58a9233d2ba8d68f27a659c2ba7ccd517323344663936f12e64b7c91d8b2499b733bc1ef8cdaae9b1cec9d154f18a921ceca785489a91225caba5c29f23795d26323850aae8f5b843ee5745834a170aba1d6b1065e5ae2ba0c32527220e4c3e89602ae7f0694b7f573d8f6611ca312d27711e21cec2a68624ae774af4069484d8a822132b9cc8e909f15cde7da9456ae6b06e447c569389962324b4956e983fa5ba49a6531b8c064c6a9fec5f10f824ff2b2ac82d2ca945f68be829d23695cce3e385f6ae63159c28745af8cb216bab44c7972d115cbe319872aae5b444415c90f0a2ef45dc8dd91a1053a46028bbd72d22ee0a948b7572d853e0ac48cb572ba07640c414e9026ae530ffc6635337a66e44cab93c6a90fa20cec1c949319262341a874c03321d15c9600e802703ae4f8ab91d1a3056a46522d7c5fb0b5d5c8611089190b961a028efc31b0736477ab8fc5790a215c7615990f0a95307f42fe94a8ae371804b8cc1bd2c4d54de3339536ae2f0a5414882930d56003426357158aae518ab89c50527515c462988758ae1f182c97152f3807a4bcab86c36f067952b61b88912a8c30bdca564875834a11ca291c87912ea21d447b80fd0e76148a12cd46104b101fe88390f30542404a03dc07f00f55c2e12b8255038e4fdab84d3cf0bed5c1e3e78396a9e353c45c754c98f7e5322b82d4031ef95c0e3b0876b1fc5500e3fb8f829f73500c7dc5701831a16b20ddc05903760772af8c30928cb090421e53f987964fe2a18c65b2be121360689431109a5192b7fc7b328995bf617a843cadf7196c0c6821aadf3151c9f4522d8cbe034491656f7a6a64ba27e6c1fd1f995bd630b81f6ade7071c11d8facade3185c9aa56ef8f661702b76cd8d0e295bae09c8684add350c443455bb810656eab73c207262553a628294e8adcb14a43aa566f8daa59bc1e794d306be1e5c95a9664adc71b54b3756e18bee12a40fc56df84ce098c1c756dd87c62e02874c6bf21d1495610687eb08320f528c6c695051942e68c682e7212924a695b927924aa1a4c49450b7a16e45bc1579054a16f09a415d9054a00b42e48028495216d5b6e0e2819b25915b66192840b27220f3c1b396d7a4e210f2b6ad26525c55b4e09181dcada3072c1cb81f903ea01a47594dcd95ca0bec6e656cfa0da048c80956cda4ea0362b23c1c9248d4676156919c9d331b1474c43bd877a0df468e441d8396071c20e5321838a4c82668ccd11042591c664526f882a49bab65c6e91b1a12c4b64c60908e149b638a87c724d955de087952a83c30e8c04081e0a7a7071c0fc8fa902924f4a105c20b0461436686c835b2aed5b1e1ac917cad8b0d2c8bf56c382fe4814205833aad83024c04c950980524b5ca84537784764ddab5fc6b9248a1eac1969448aa8f1b14aa356bd838e08fc7d649498e7615343ef8ed312924e8e478927727465aee2e98800ad731f1c1c956b78c020e42b5ac1cb07255676332959cad67155434256b1a54e4d5c02181b0ad5f1a7437687b70fb95ab6b3c8236ad5706c40fb56a9a7ca1ae2935c7c724d55a9e03a8296a9e359a448c54018b92500291ec1c9012648f2a0ec5ff08ee50725aed26116b9512e07080e90051149629e94f1289624621ccc5250f9e55641cc546d888251b21edc3db19914b369668928ad4b01a425d80a51d664b240e58e40ad4720443aa4e878b3a167c31f86411d0d5a86b5090c906a24352b50c34f06b6451ab4fc6cf08e10b3e38d82cead3b12b423547a78b521e9c979569b87660edc88e56998e360b3292fc6ed05320a6c03985f693ef497c139427193ee09c29e4d3c908495a5e093906cad2b005c007809c91b31d8446c48998ebe2362446c6c104e10a2e14f8270800b223444c828b000a0b2a0efc3a103bd4cc63019330ad2723ec8f6569180ca2802b47c1c703f23ea40a595a5841208c2985c32527220e4c37a92c08b9f1cc426586610e761f7c338847726164cd447985cf11ce239410b84f8a86323c408e81fd286147ee2b891faa7d7026c30a866708b24e842bc95a5097e067497b80df27d551660fa945903e15a360ba8194ad1711fc261568986c24812b43c4db0a6d084e0be8212ad0b193c328865517d94f760fe93dd0d0930de1f58c36ad07195438b886b12361a12b40d56925cd32be6579568acff0fac68b4e7b83fa39eab3ec247013607c2a51c4cb0a7a1cc4a518684acb7594c09cd5050271595eb2b965aacf70bbc13d56798c2e07e40fa8065008602fa351c2610d460a02b3bc0452ceb1b4414056738b42166c0d85671838e4a74118816f04124d02b37c3632ad959b6179804f05020bbc34f952d81820b7aa6ec5cb0baa12728f0c20d0fd64bbc9fa83d4a3135374a9681d10471170630585c0832f08640cb4589854a16228bfd18922fe0d348f0518986820d1c8c4566b9dda3bbc325519f86360e6c8cf566991e249dc2915259a4b2599e00b8296accb3c343db5663806a0864069566181560352b2fc069014559768ba9183055245b2b2dd0f321ee0afc87e565984322e72b2bd657056a0ac48a05657a2560ae4891565588121222950c5632541594e32885570d09))))) (q (q (q (ReplayFast.packedGroup 6 0x3d044e0839114760054013899b07ca10844e48987143a27840d5818d139628d42be89dd0a8643324e5c9e714761ac4355874f144a27924e4c44508923dec783935713ba18b403c89c90bfe150ca98850d123a15f446889e5130b1bf49b444219342039c4e543e593420e441f289a113360e4400a8027048e261c50e860113c206ac1f5818d27ae27443cf932887cb266c33e89db04a63c1c21083e513a10e467a0867d147600540138023003a27041c889d3199a27144d584030f7e1f7ca4e85ff1309274e1c881fd1e82291c4a28a20872319f44e08f41134228ec00a8027004600744cd89e713a61efc1c889db1e1a207c4f24f0d8e76502c4b992df247619fc4c38f7b13b90e463df83f91e1a3dec4ee85ff07213d064d08f41139d3c364cd8987143a06f41d08b2b13c128762228015004e182433392e3143a262e3338f0c844707f49b28223273a06d47d0898a9e83205433e89c1103228eca70958b145e269c5108a4324321524b1a49a194762684508924914423cec4d38f4115063f044cc8a131eab4abc4fd4f418f7e1f7c5178fc1131248ec48c927710023d045d04f3b87d2269a4c2c9b50c023dec4c249a18d621aac4d08f3b0f861d4c9774f3b934209046d8c67d104526862228cf3048233242228cf307d226824c9d23b132535964c9898b1332295e48c92771fd9284e0c58a1314ad0e1e18c83868b8f06e407e854b0b8e57ea343c65503fa152c07e85c70d0e5c826aac023003a354e08c92f09a9f1a248764d059e822a5a67ac23b038e4d0a679c57d2b45337e1f189a699bb063451e4cdbad3644d2509c445030a06345098a92999b150c2a489b5146a270a665d17f2d8e0d448bf4ba1903e290a4e0c6530cc22702522c243261d28fe4108a2e932754c434289930a72152455f89969473071c7d04a358b062afa518c7e50e762012512c73b21a528763d981a8942718243d985c294231f0c977881529c1283e3d988e2941b5384ac548e38c165d123f1c6ab003a0a5a2e5c7c70cf6074c9f144138c8218ec2fb439b8c5a18bc6c643858bfe238a18dc6d52c99080e1708f10836710e4410840d0f1e207c101840d081e104c1f781b31e760fbc209840f081a080c40f81b3141a0fbc209840f081a080c40f81b306360f8c550431b87de104c207840d0406207c0d987e30ca615841f18ba7141e1efc9b796b7293a25bc57985cb115a071c96481a5174a2e0418d839b070906ce3298ac71a3a34f469d85610f7e06ca507cbb3293e2e9a506c3e3176d23ae0928ff489eb23ac27a4a0b94162c6c0418c6a941702040428b38941306949a44a058f4a5292101c203081a20843c749ff87c62ed24fec3e31a7527ae1f18d3c866b34f41ef8d1a861f0e740c590c88407080c206830f166a0f8c579430f882610347aa8601061e0fbca60430f881e103468e83e3174d080e18781c704824d0c4f5840d081e104c1f78203148a28745128a3113461efc3f285fb0cb652741018821147d080e12081c72592061419a830f268627ac206840f08260fbcb788a21144e291c51989a70f7e1f942fd865b293a29048fd953b040628ea19ac9eb0b46071c120840d081e104c1f789fd0c2e4b2418781f9066a02544ff8a052d1e20845048ba707be3422504ca09174a345c68d865b0bf25322504d1df07be2e02502c027036127fe0e381f91176025468e8a271a16319cb4793d3073645dc8dd91a12cea0aa47bb49fd804a004c4f585a3038e09040d892c893d727f412081c7253a1034207841307de0c3c4ff85ff13d6349c6b68d370f7e1f94a4e8655176527ae1878241038e4a74206840f0cf6166ca93860b03ea07e4ab481a5033a0cd404786a3140a25ac50e8a2513d6285c8ef919f06360e6c0b1917c940b289c4d383df143127fe9a18a31146625ac6a849fd8482071c94e8821147e29044b58d688407196c2ca866f144e291c51b87df04065a4a187ca0513fa071c120934313fe0c3c5038d4f0a923552503c55b0a8635924ffc241038e4d0c4fe8931140e14e42069671141227fc66585431a6a2ec41ef96f11a25282609f921e940f28c42a18a3893fb14e40e382412686104c8fd810f0462191c10485310a66177c22384831f521acc5188a3f0ea2153c1878a3502da039c4fe4a058a72090450291fb021e28fc52084372ce128160e38241268620846a98d630a8a207c6b749ff8a72071c1209343253a1034184816d021e27fc50384fb140a2904519953b0a7628da502c617048214e4184816d081a071c50281f4940f0c2408781c7081a28e451d8d630c22539c502d3552cd927fe29c8171012a4d0c49889ff1472353c4b5854f1ab2281428749ff8a7205c404a934313fe150c518896b140b578cabe847093ff14e429e85430a1e3532498ca330a8628ea13dc27b1262104c206974e926327f413d8c61103209044ff932f164a0e8c0de893119aa1efcb949315298a178c2f9810f0fbe33345cc8cd10c0248ec5958919123a333c93b92fd1002078c39d8079010e334c665858327fd24c66688b2519aa1804a60427b903e071c1b782410c2e07e445d809518c2281413d8930940b185c4fe89ff26a924c60e382412686206496486171f820dbc19a8821140a34145088a1319e624c466f968f23bd28160e393430f7e5ca43ef8a051416283cba98a06940b) (ReplayFast.packedGroup 6 0x3c6c519418b8a7a062c51042058a7a062c1f7843f14420fe4102443f8a7a1944a628887131203cc3008681123223c4b348fa50e76088e23d8a32840b0904517418b8cf6111400a80272492172c93792f11e0e053c3048613143206a44c489a7147a28cc0c590ea81ff077c51b8cdf144e045c2cb8a430b8e273c09088190f8628eca70958b28ae0fbc398853d0ca2132c21f86852946246448d811d11ce088c2798a2f12ee288401c83f72426040407f82052e75171e5218a47043e28ea2cbc81f089d148615f82b92049113e79d8a2e822f077c51d8981089e045c2908815148d14862a589cf0c3a0fec40f8a2e8843194426595292746200448c85c90d0104de4928855026d045e2cb867d0b1a00740118117147626042a58cdf0a4236c43e187eb084242ec2e389e5151a1944a1545c78a96171c30e861907de56122e3c73113bd165e33e858d003a008c08b8a3b13021ac435588190e9e165c07e89df13ca087c4f345978a963d1485e452194d2276453780fd0e6242ea227c1df0722113c33e85210b2e284441145978046007431445218a4219f4227858d0ca628ec4c0854b002a1ac401186ab0b2e20643a780ed0b8e2a344ca8a8f27361cec48c9669212e10ec09291d28b8f290c329821f294603444e245978b2e113c51d8a7714fe087c5088a828b2f148433e842904ad1486227867d14723f04411444f903e28bc51d8cdf1302207c22786530a96205434289191aaa49dc2cb85211aca171c531971513f5189630984c28b8f152c3298685123249dc7f68a208a432054106867b0c2e071c9f187b90a41165e5478fed14b914860e38023003a046411c83ef279a291a227ca6707d226c210fc6511df9077e10f81df13010dfe4cd8fc11365077e51d821f0cfa077c1bf844f0b2e171c12a8521138a1a1c40f8d048a43087c227867d06fe171c12a881f1476148430c45c786fe273a2cbc81904a90f963df83e4889f28ec1bf8421003a087c01181170d5639dc783829b2146273c510854b214e0ddc30e442181fa273a1bfc391043e28ec011801d038e0dfc08c8fac86ff28e45238a391f82152c33e89c10d0a246493b867b0c2e071c9f187b90b9611143ef880310020fbc39d970b132603cc498837f0842498c4d98a7b131606941f58a4c884300540138023003a10821bfc54b002a009c011801d06fe10864d583e914b10dfe2fc85950fbe19f44e08685123249dc400873f0e7a200c478891d0c2e19bc21f926312f629d423b9539120e13441bf81bf038610847ec941d030a5822210c44f08a220bc9d696250b2d077e4c485c7043e00741c884210046354c3008a3b0a9619f44e08681123a4bf448c8015004e28740d5821f003a027c33786250eb6163c4bc81bd147a16540ef89b508ee020c998890706ea411a0efc1bd123a4bf448d9239123249dc0c694312636077c53a87f3103226445444979802a009c011801d14b626ac52f8083031a402a312c015004e06ac00e809f0cfa008c3128d2b14b626ac52f8083031a401c40f82568c4b18042a5867d13821a0448e92fd123219bc00a8027004600740de8625137626d44e1859508ee205448387bf138918960de86010c4a06345428a9126620e8440f8a7a8c4b06f498d81df150e207c53a45c78842180451d854b0cfa184c49885cb13821a0448e92fd0b8e34ac0de962713f1171e3008a3b0a9619f421086130b96171c4e08681123648e448c9277043e095c40c8429143a087466f89970c4a1cec300843f002a009c011801d0fbe502c4c894350f7a1eec4d5897914be101426794310f4657f24cbca93138a298c0c68f54932734ac54b926314fd18a620681192989171e21086130b9624c41c886011476152c33e8015004e008c00e89c1143a1a040d5891d25fa171c31489ab2e362672314c18d14be5c6c4fa45c794762844a708f4521a5148639d8a4288430e4410f867d147600540138023003a045c4e08a1d04a206ac2108613126214844cd89e1031a272c75087c3141a5c92290c6010a9619f44e08681123204742228015004e008c00e80fd0b8e06e431494212156427c39a83ef03fa26ec4e185a90e7642c44e287d328ad1086300854b0d02246408e8015004e06ac33e8251003a027c21081b9284214840fe89b4884327744cd89e1010610824c8c73b0f7e2002498c577157d10860c6900687cb1cec7dc421f843e0e4666f8a26843f269c1c8821f0842072c30b87c70d560f94205824728aa2c8c1cb44219e0e18b40e58617088a1124953951b03ed0f961c88f4107ca087c783862d1ef6111422481850842143406589312d05108633e857d1045087e51d867d13423d044e083e5134e264c48d9239123210841298015004e28740d58391148e087c2a4893108f728d4521421f843e1cec5d0421fac7659a410f8a3d131217e4a18847b0f3e0d449948a18884300547a08027143a06ac51d86b10d5610842be874f134e291c521873b21a633744c44421802a3d040138a1d035619f41f289c114761ac435589910e9e27244c9891b123a21ac97e84210a9243348ae873b14262662210c99708422a424e4cccd138a270c39d915c9323287433e89c1134e264c48d891d10d64bf44c88421147926464cc8fcd103e2642210c5f903fa06e4b7d818d27be077406580f300f205a21f2c67d1342)) (q (ReplayFast.packedGroup 6 0x20ec14f859b009a1c147a983431eae54ccb4f8e13091600c402d808d136228be0ec8889945e3a9a382c04d0b365c4c2828f5708da1b7c346c48b0e090d0e7ad86df0ed21c0201dc28b00750006000828b8d8a3d6a000c001111221f42f385e9050a0e5c1a1803b851600ac018803b1c263a9c51b8ed08003179c2f48285072e0d0c7a58377053e166c52088a510f600049cf828d1eae1a34145803f00623d3ca998e1280030a7c2cd800100b60a2c4468e130d963d5ca998f4e86870cfc1a1962f1e8d29067a583770bce17a41428397053e190c320859f0b420d341ea833d1e8e0ecc18e831f000e463251ec0410b3a168405b95c4946f166c2d08a3383d606aa517c59b0b42574a513ceab03b6385a1a9c2a100620d4c0ed8e3f0515288621a814d045e095440e831694331e2c2c849ef89e23f1a4f0c69d0d3e1d424e8c4ed1f95007600e80230229273e2fd933e934f422484684e9210d2626b628cca93031a242c847cb885e0bc22e8d0d9069e0d341a890dc8b2f0a1c94d891085971c7c16543f78f8e1f0c21242cb9c664a6c16543f387923cba1dec7cb25f103b60bf81aa813f0834a3440158b2e005440b809e802b027c52180ff002a1124358844700461aac00e875113ca278429781151302159451b8f3b145e091407689a6813f290c07f84490d62111c3558a41013e0ef451783f30ea22794523852f01e6043c2b789cf14661744af043f3877a28bc04f8a43148203fc224844707e6273c08792ed0a6e14c451987350a7215a452e952f146e247c4a789ee87e70ef4517809f1486290407f8449088e2624519855b07ee28dc2b48a190a62269c51380f307e618721fbca431482027c1de8a2f131228cc2ad952f123e253c48c811d01fe112422383dd0e62289c4e883f70a6e1cd44f7c7710ee6111c07f84490a6e1cc4408842d14890fde07f80f30a520fdcac58a2093a303fc2228449088e14c4297915b23ee1cd40a38771092a415a4c4c0ff089226221dec09f148203fc22483bd139e27444c4c56f250e3c9c07989890c0206e49ef89a693a30ef44e7809f0d561ac452080ff0892111c51985ff10321d444f28a470a5e05440a78569146e1944a6d946f1442289c227c40b08790ef604f80ff08921ac435a8027088e008c355801d021e0904a9581b30a622794a62829b067a0b7c52e83bc813f290c07f8449088e27bc04f8a370b222964297409f889e297c35586b1148627bc52d80f314c61d445238a41130228cc4e8892510aa269c48e92fd11a2246c91c891924ee158400a8027003a299c5348989013e28740418a3d035606344fc900d0eca4c72534c0ff0cee3c1c7e08a2126de289a533c13b26b201e423d898894c720642274a5f889e008c00e811514b720644f24a598e62296a4f7ca43130227bc52089811486158407f8445088e184c52f80f3134e270452c96eb124a034442a8a370276158ca594a5f9482260452180ff244e28dcb29891f129e03fc22484470a6e489c39a8ed3146d03b6076920c943303fc22484470a62043c4e786ab0d622904297875101e6111428589a70c6a199c51e85f907d64f7c50c81c10b32288252ec0ff0892111cafc856914861cc451b4a5b8e6a260452085610ca6296448f894f0ee627be17d89ee94b31a145204a4d945e290c17e8980948b11148fa844901fe111c2989287146612548288161229928fe01b8e98947710648f04197806a065a51cc0b7197928d632a93dc944b00b478f42258bf2089221fc603087d284e32897149423072cb834a0d8bfa5c024e4c6cb139105160a294e893f704fcab949f98bfa50c24fac6c725e5279e022965e93cb3d6407f49e19eba03fa270c0c709c11ebe33387ae80bb110c02e49dfadbe4a8a005c441001527762a6942c93b719447d849d381ce57524e8c5ff2bcd272e3009362939300fc22b49bb8aae596a4dacb4d031a2f124d9c7ed251d26c60ed808c93431c6c05688d311b649e442382cd07c603621d7c3e9075d26762a9855f0e65266e20f81b3084d224638f88910591266640896e49327460c157916c80ff01fc4cc899321e1266615382a52e55265e230845d0cd12656333960693270ac488547a78d8e1e9a4bdc97b1326488415f82bd2069264e4bd9031232a0b048d1497b92f6264c15382a92095264e4bd903b055e46f24bdc2a5055a0aac82049798fae25de4bc89772cba0a94156917892f325e4b9182b1057246624bcd16d22d60afc8b84977853a0a8cba542338cf6192c2f482329263099400780230182131a443d15b09e2454a401c6c52a991d3ea8e874f0ec21d948af474fa25a1d7489545dd82da17740b34687909220f2340c1d32ae118a618092a50511188e3fb9168877b453489b9121077a444a30ec6551cf5186699585f525dd172e206810f2989171e073857d19e61e34a99816a8a4702ac080931688f7185c11e94328323196c0678191043510fe2a3941e872345dc6304225831a4f5a111d70b298908160fe822483bf1534291418b8d12402a07fc0ff1e7628fc52041178c1e291207fc0ff022e0e445088a46822f0e440ef811701fe28dc51d853d0ca2132c102818b0f7e548c3df82050a7a1944337873b087e18040de8681293a2464311890708ee088a21fc43f0bfe14f43288681123223c47d280f32de6262221fc9891486) (q (ReplayFast.packedGroup 6 0x18a20d7c0011e06012c0448f431e9210c42cd85a11c26096c0d78ea703b60d3c5a4425b8b3616842f485db2d55046e2cf85a106763d1c08d82851c8e0a2c70980011e06012c0448f432cea3d5c160825a8603166c2f285db09861314282943885170004781804b2cee00047819503000d0a1604480011e06032c1428e13008a59ea142c59f0b420cec7a3811b00f2000478185e90bb63d241418ea703ee08640ed8af48507166c2d095e884b73d5c03c80011e0617942ed92b51e9e130c24a8c7882370004781834906963a9cb718f6081133d6c1428f490236384c0008f0304b60b9c723802d0bd2176cb718ea703ee0d3c10c81db15ea2bbc1af82ab05863d1c7928f572d1a414c42e8e811086048c044425b8236384c0008f030bd2176c14582831d4e4a2472382191e9207dc0ed825b15dd0a2e7b0828b00023c0c02785e70bb64a2c36887dc85170004781859b1d4e49947a785a905163d5c70293011c8d0a2e75380011e0649947a785a90236384c2cd85e50bb61bec24a84c319ed096e15582c31e4a2af47ab411b823601940008f03008a052404e825b261228847a58ea704c228f47238f490c8619042f385e907aa0864520950306be3d1c1c9837107662f1a12dc11b00ca05247f88ed082370004781811b2dc6290208dce811e920004781804504c2190c31f859d0b3616842f385e91d4e046c1738e4701923d6c0558035043200a402b80691e4a096c520950306be0e547a3837302ea2e144d68829055a21047ab80d92a6613c47a742858fee3d8208dc0011e06179c2ed8f111152023636a87dc811302acb31403b8b5213c467d40019e920004792803b1e8610c41588089011a21f444e82ff1e86046c8298e80823704840928129025a391c7098f53008201a4762408d80763d0c158834d051609b2044c03b1e860ac4218834d1eae1b04136887d113a4b647ad403b811a00ec0448f5f0c7e179408d842b1da23d2c51087810a6206560b283168237179431f803b04d23324178950f0112564c7af403b80023c940448f5f1962384c15b8031069a09a432186410b3e16843c0875510223d2c1ea842b04d6220445a808d0076332419e82f106de0eac0ec81db111102260008f250c7e179439a8089043a02340ca905325823d5c36d82b904e23d4c297876302360524142427182a2493a0cac08d069a000479281951eae1bb43c38b23052e0c5c709800d00ae048401882b704d6220c41d8ed1011605940ac848b1ea60d0c2498f4e832b179431f87350a6e3a0404686dd1da2065492783171ea61d6c28c82710e323d6a0cac6dd0572057c0b282850ec63d4a044c089032a384c15b8c77032a384c15b873500023c9432085e7102610dc1808f57191250446004301832a384c15b86dd050a1d6c3b183171ea60594768419581121cd41a680011e4a09a432085e700d22c8c45d86ed1eae0ae463b881328220e241888c0281131cd432186410b3e168404680891e960f54215803b067a0dbc18081951eae0ae46344301869a0004792863f0bca14dc8298f570d820ae41aa826c84ff22d41d640898e6a18fc2f28089069a00047928269032a3d5c15c86dd04fe1cec18080691176318c1c4831186ca3b440af8ff086030ae4142c6c1069a384c018888d110a243c380427f9eae0ae4637427185721b041a68cb70f163d4c7ad8c6104da0c344428ab71066243c4ce8702832b000479286ed0f0e2c8c70982b7117a31d2044c0890a6d023621d8ed080773d2c21585e70bd23d1c1c983b306e2363a003c5e70bb61f72000c34d05160004003803b01132884768403b853e09a413f4007832a391c044800702a63b42003ced1032a391c0448041053e00ec0468f4f007e001c1b98f470b3e0dbc2d0833d076221f444e8883260e22043a188b5146e3a9c1388f4308620c041f683af031a115c3988f5a84e30a7c01d808d1e9e00fc74082711ebe496c0004089853e00ec0468f4f007e3a041388f5f00c200040ca8e47110620ec7098285011204ac0948f531da23d0c21a8783062d022614f8353145e0222142c29f0b361684090835301123a9c0ec95d2800f0654723803b10f6229495b829f000e384c02d8286800f0a241438695000e01841908e811e8e099c51e41958076220445a829f04d2032c382819506de0c420caced10e0a09a40ca85a10b3e0a147a3833906da010c2cd8a32832b09a401d8883108a02347a7803f0e0a220442e82851e8e1d0c2cf85a113622894753836f04320cf41d883ed0742065400480d909e23d6a512c269053e00ec3828881116a032c188ced1075a10a42188f4302be0bc418849b18b361684021836103610a1614286430c82166c2d085e70bd20c641b9839507ae26c47538043035607ac76849b18b42061410c89d517751c1601d808d1e9e00fc441883b108a000414f8e1300b61c140458ed11c26124c7a98705019600fc134859b0d1a05945108acd1d021134b30468d85d23182046c885121e220c41d8001053e166c2d0808d1c8e00dc4d8868d144a384a346c59b2a663d5c36f8a430d1a0d0e31f859b0c5e0d0a521c59b095e510c520cf610fee3d6a512c05b0e0a0d4c0448ea703b206aa382c1230e0926c6000829f008e01447098ea700b6076c1a98a250e0b04bc7408ed114423d0a1a1c51108d90236442890f1106) (ReplayFast.packedGroup 6 0x4392826505ea0d941b694ff064a248c1d780898b3e1674a3b403b811200ec3bf80d905ea032c16282e905162e8c10c82c681b30224134803b01b20b1417a80cb067e0d7c17783530efe061a1d7c97718c10a2e3ad80d905160b1c1af83539d8e1fdc75f42c784d200ec04480ad067e3a8c22b887b24f23afcb4c82cf076a39cc4cc8eb485170a2c17a80cb058a0ba4949428b81960b1417a82ef01b20d7c3ad82690076022419f818784ce02b4162825d0b364b5410c8431173e33240c38fc30b5249947d941878b3608645cf899f006a0bd406586430c7e16742d0843913320a2c98480c92cc62a7c578884102ce061c02292d3105109a601d8089058a3ac413480cb04320b1c3bf8ba2858f0bd41774269858a0bd406582ef0eb603641348eb10076022419f859b1e164b5410c835f1f322e7c4cc83b31d1650e494181250af22a7a134c03b011209a4758875b015a0cfc96a82191f3226647458125147e3e9a134c2690076022416282f501960ba43bf8ba304323ac20d7c037006a3a8a01dc08900763aec065862f015a0b1417a863f05de3afc288871b09da1db45ce8cfd0ef23a7c75e86bd0e6624ec93c9699076a1a4c1ed403b8432032c31782c505ea0bbc31f8511173a036419f859b035e0b1c1af943906223f547ee803b1f8d0c4627589d0858f00d4056859b058e04cc27584ed2cc63c747e58fdf108254cc92e8e2f056609aa163c59b1faa3f5c78a8a3f09e204bc7e395331c4d06be065862f058a0bd4177863f0a222e740d78fa709da3e7a0d7c2bf18c103660d782c505ea3abc10c80d91f1e032c31f862f1f260bbc2888eca81b306bc19f8eaf01124b547c580ad01b2598c41e92791f260b3c74485290efe5a8a144c2a91701036609081251d123b64117934481130b1c0d780ad058a190c32085930b3602246fe8f951d5e0f5c65a803504321c1444b83b90776211406c84e328723e341b484e709de13c43cf890912ce1ff2044c2c7015a166c1af80891d623eac7d78035043232d444b884501b2138c18894391f39022604482891d863cf410c82a517010a2604482c708620d7c05682c50b3632d444b9279108a226c21a82891d4a3cfc79a8035043200ec1a980d885130b1c21880ad196a49e444d84351126222c2c48275058a0cfc2cf85a10dc60a94aed8289192632b41b781210266015c19e83b112ba3af41d78ec51d75162604480ad25263b0c7588ea5196a10c437188931992222c74f85890d2710e475a43b39f5e16a47ce42c7858a0bd406582e9058e4a4c75142c781120cfc0d782c7015a3e547958f09196a0a7454e42c7806e0b1c43d845704d60a7479642c7815a167c2d092b724f232d47d58f3d056254f4163869307625c341444089835e02242188eb11f0e10c47d58219006a10c405682c505ea032c2cd8cb5112e211406c84e307660d7ca1c8faf06223e721d9c2e9173102260d780ad07661bb40448ec31d7a32d493c889b086a3ac2044c0ad067e4b543c183b1107632d404492791f22226c21a8f869077167c2d0883a8f070cfc4ae43b3835e0cfc1d987830762257241dcf952a863efa3c1c0ad01123e5465a8897108a598c0978b231c35022610c833f25aa00d405682c50b3e166c2d0833d07123e647df8cb51126225c93c925d108a226c22b966301b210d4787812f09c63edc1af8e2128723f0c0448fb2876706bc2cf85a11d5e1e0c19e83b307120ed475a4783835e3abc1928294876702b47618cb524f2226c449925d035e3abc162833f0b363ac422b84351d463af41af8ec7076600eca998eb8835f0edc32180cb0c820b1418c83d70e0a3ac4218836905ea3a7c3cf859b035e0bbc67688c512a2092c6774705867e08645c380ad058e257444b82f71cc91b0611782528d2b216cb46435386a63cca314c2a91e31115e01b82b104d510d615f8e3a876710c42f485db03ee0ecc4ae8e06876704bc15e8b1d1122076c761403b8112112c06586d10c7e166c31782f50a2600ec71784f107664a2c67d804f0b52381a1d9c0cb05dd00ee06582f505de032c317844b0c7e144c2cd928b18c2013c15e8eb100763e9a1d7c0010c861904703835d07ae386c1db8c66862316a42cd82191765096e0ec825a8517049473a411b8242049405080651ce5022645480450196000417780890fee032c317844b0c7e144c00086430c82166c2f385e91d7e3e9c1ae83d711663e4c1ca8f39076e0dcc6ca8d93089a13ac6c884bb1fad022631780cb089618fc289859b0bb606142d4808904322fb42758fd702c61e2425d80a513025162044c5a9007213c44d0892680030004781811b01120d8c520408981123d0c145831100023c0c08d80891e86190c3208f5b0fee3d841af8f4907ae1f5c7ab8355857e03da1a9c4e328710c460008f0302360c441af8a408623046c19f8ea708523d247a3835306220dc41d9929112250d4e08d83690c82190c1eb8f471e9202247a185e70bd23b441f184390fae3d2c1c98f5706e20afc63f432183b62bba188ced108723d2a145c4311e910a1615283731901096e0a39550835f0bbc664411b80023c0c2cd85a12bd216842cf86410c86046c1eb833906de0f5420583891e4a06bc72380891e863d242188ea7069e08645df41af81123d0c7a48431054a00047818f5b035e59dc7ab876b0dbe)))) (q (q (ReplayFast.packedGroup 6 0x586a3c1c1ad01da0d9a382c0b905b1027e20c809e8e030d7ca8146e58d8600e422946e38182046236ec6dd025a04d480046dda02604ac8524629a25240640979072811717dc31485f7011605440a1863f0d7b18bc288408b829a17dc0a8808b1dda13b477a469396061554582408b8bee1a4c0a6814302a2052435e805100560484045884101b6086474f408b829a050c0a881490d7a00ac2cd94390242497441c8e090dba11ac34e92c101151b762cd9439098a414c045cecd01163b2235ec59b25a20d0a045c05b0542022c901848b0d7611aa349c14d02a217dc77685f70c52050c0a8863f0c5e14340a484bf029a3824774849309d63532314c143029a38f22cec1431401162630485f689df199c9c544578c2612fa21ac88720e50f6e0738510858f5b8c16343bb87760f8c3f58d0b07d60eee1dd83e117490eee3f58ba887735b2c38a43539c521ff2190c6cf0d9a4b8a188c24703964d0a183c65512710b1e95a86d52cc90a76027967484d33cdc9e6425b86a20d3c4a84187862227bc7eb41038d8a27dc3994059845e053c12a403b80b200ec17a80cb05e63182044c6cf2d3900ee0818059011200ec0008c6104ee09d40c38ebd1fbe0864b818268830f022402c810300760004630827504ee061c13482191d863afc12d86dd0d7a036447792b284d309942cf859d0b3616842f385e917222e5440a881f103a2e5c5c48b93085a0f742fc94c1170e2e1416882d3064a393212dc59b1d863afc75c86dd28724a0c271848b27f5061e17a876b1fd5046e75f8fef0b523f2a081c0cb05120164044825b0206061c1888219172a046c7e5829d0bd2176c7178fa703ee0c8208dc4f10ec23f3a081c059019618bc31f82890a262e3408d82190206381a12dc25b01960a2402c811b030e0c4410c8269053b166c5c884f1089a3f5c25d8b8a82370114065862f0c7e0a24289805901122e3410c8ec31d7e3ae474f86c301b200e449f894124e62114229848b02362ad406a8147015639ca12dc0cb0c5e18fc144851300b2096c7038e251c5e08642788b8c84b7032c14481030622096c134c7851f8d096e0658289062213c43c28fd68207032c317863f0512144c02c8089171a08647618ebf02063ae436180d8820700b4097893b12824adc42295db01aa3a9405586ed258239ca02cc059054e0a7417a80cb0c7e166c317825b1d46040c7068f1d2a66144c78984f105e6596212dc05905520a94065863f0c5e3ac47d38fa304320a2428983071f3901661348059019618fc2cd862f04b650e494182890a223cd425782c11c21096e02c8f3904d23a9401a80891e7a032c19f863f0c5e3ccc28986c309e2036449f894124e6216c42292ad1e7e08641af92e501b62e747958e7d025e09d4b468e1104b63b32134c0591dfe0ac479640d98ec21c64278873280b3016406c86ed04d23c6415f8f0a84d30ac415a8fa281b3016459180d91c1a0af478540d985620acc70e40598076000413480d904ca032c31f862f04320164b3382c71c5e387415f8e2b0512144c712830789e22eba163c59d0b42011465f425f8fee3f9a02cc2bd05820b1c10c803501960d7c7c38fa304be05d482982891d1601647ce42c7858e3eba02cc0ab00b24b9422092bc858f1fdc7d342898c7e166c3179439250612b428842698dda09a415e82c11f4509a637682691c560afc70e42698dda09a47ef82bf1f4d09a601d8001008a16742d0826500d200a406086ed04d23a5415f8e8a84d300ec000869d008a4a2c2ce85a104ca01a401482d1125e1bb406c808905ea176c09282691fc61d8410c8aa1176e1e340b085831736279a134c1250dda036404482f50ed608645508bb70f1a05842c1930913cd036606c86ed1d7a0afc75840d99646381c15e8eb08113022406c8eb0811300ec000826901124fd417a81af81960bca081c29d0c51022613482190112040c0d78e791cfa0acc3798b231c0506be134803b00020bd4065833f0156049417982891dfe28fc79c4103811209a40d7803b00020bd4065833f058e4b94420925d2aae040c77f42c785ea39f4081c2f30511022606c873504d206bc01d800104ca1c94044829d067e09ac43e889d1106211443d92b71092040c74540899cf24b94420888b01123c64143c2a9157102260448f1d0fee3c8a081c0ab024a018465592e501aa0c0c9638287020604143729219099614fca07851e85131bcc92c426980760004132872504d203647d18eb10b3e167410c8b9904ee1ae437982891e5909a62cf859d0dce1b4435c40d981b200ec000872504ca167c2ce82690de61ae413b86d5193e4ca4a7f426981b200ec000872504ca167c2ce82690d7209dc368835318c109a606c803b0002099419f859d0b421b9c1a983b9076209a47528f35058e10c410c803511821d0c42288a125ca39f406093f504ea3ce4014876b00ca0c1c0978e1084d30ee437383530db60364630835300760004132859d0b4209d4168802904d201945c082191d7a3afc70384310ed61af40978307113e24dc38043b98dce0d4c01d8001127a0ee4134ce5d1ce63af41348ebe87730d4c7528f351cfa3ce4218803504321dac972883f12fd0ece1bb8c6486a70a9415f8f3481b30bd406582f301b10b1e7528431051708641f64269824a1dac89241879d7e13c475c40d98076) (q (ReplayFast.packedGroup 6 0x3fc33b948a913318d41eb427b84f6331244ac2911176059a2f0c5df0bc21be23a1c4490e85221631886350191220622384490a5e03fa43ec32b258920cea4a928a8caf195c4e747f596b22d5a3a1c4470e8603fa3e5c013004a06aca2847478f961d1c87047cbaac21d1e1a7834121bd1d0e2b985308e5b004c01281b083db07b4b398f668deb154422684f68d6b06cc446468f89aa1d1a05fc0bf0c9516d63e3839688230af48c243ed87da41e41598ffa87db0ac415e8ff6876710246c68976875b06e44af4393801e53ea165c5e90bce0e4a146c2f5026a04a4831426da2be455c248915a819f1bb45919356819b104450840bd817a5cb488540bd817a450414f90fc817b0a8c15690f6816b403c151901080c3033c05a80611362206421b892f0616033406580bd1702086413692db18ce23041da90c506ba0bc2136cc7718ea31943df826d281502f605e80cd0616206463a806103b226c417a882118e60a2c63a873518ee282c45e9587128231b2145c5612902482a05ec819016a01840ec89b1019a048c63b89ed13d2049c079830b18ea10dc497833f06120bd421488210fbe31cc90586010ca6246448d891d123e49dc4b188d1129e02f414587770ffa1bec3cf901d014a184c3ee85f50f8e08dc65c428b917a1f7c3ae873118da489c26a8c6b04ff508c24e40bd8ca6502c3b985d70f7e1ef43dd872f0e5a02f449683ac819b0c2c40c8c7500c226c417a80cd13d227b463b882118e615849058919124a247c93b8855129e502c09e87730eea1ef43dd80830e5e1cb460b41398ac204e4905426d904225cc4908c72819b033c05a89b1103210dc497833f05ea10a413683b12bae0f3c1928cb9019a5314079827f240e2254410874318e60fb42b086552dd509fe88d83b3220909b606780b500c2206421b892f196622a400a94bf03a65b7c11b886504fe09b43ea9053072d09b600a8cb304da0a2c024802902265b7445e8c98851741dc3ae907484ff259413a804105e109b639a826b2a921d748a081db2035033eb6e80ce84d74344869875d219d033e17182e1016a01844d88819086e24bc19f830b0852033c8a190f720de1b14aab887b1102220c44288a50e864c1c41983ed05161fdc06890c9228e0d84899826b06de31d41c7831d0f9606dc8a2936b0eba22644939141227e44f425685ba84d7451c1b0913304ca32e445480cd262a24c488581b503a20df49b589f126a63212067c2e305c2099405a89b1103210dc497833f04da0a345c08219019e4304135888104fe0dbc1bb80cd218509b621b833f20ee41a4362826d110209fc1b78377019a41aa146cc6705c202d421b892f067e0a349c882cb2aae220413f89e706e20ddc3fb910906c2445a165c3b321e10a3616882e305c2099405a89b1103210dc497833f06120c2c3e580cd06de31d492495a904fe2204aab90ff2142440409381230eba43ec80796a521f909fe19f842904fd0336b8b8cb8816b01840ec89b1103210dc49780f5067e0c24185842922763b8c35a83b1016a0b84171914d21f241c4aa38881116a1d0c14587f7219645441d6836106de44d41b9910d2ad20a4c2da950a816b0ec489d81d9067e44741e78325016a41c4066901711764434146955121521a3c87c895d06ba432a146c043051903360568123026242a48a482912dca4434165914e816b3b9477081d901960b9c87c914d0d8a09b443d888124f21bd43a19699202e0fb410080b503b61fec3fa80cd04351bd60208e692aa2443449490a88d6b2e041f18c66851b41c472e90ca80c3206421b892f061201844f796df16360a3430a86b519660054ab346b583965d02146c4372dbe0a3421b8cb307570054446428d839651c49c896d10dea580a030c30b18ea0c2c184843710321ad4214892f067e44ec1d588af116221f48a680610ed2452c3eb87f722a101866329149051a453c0308ab0851b2c6c3ae914b26ae12ec30b87d52da10186b7290a900c2443465890170246200c83882e721f1018695b892900c20a3488e86db085d1ad635a881918ee3c1460046b590320dbc4f78b1b086e52fc89d836f1f82071c11b8291221a0dcc89a8267067a1ad44d649ef963632e47e088a893cf45341bb911292474e44ac583250de6248a4e8c409164526c61848ab0935b10dc446499d933e26b44ce96a1002237b24d6c99f2d865a24350956d126d24264cf8909126e16c449c49099212267e4d68341133e0d341a890f52dc644e24d6d133266e0d241a590c92dc6451a4cfd133069e431a4ced6a12a0624e24ccc1112455260635492ca925f24bc631497f879e52dc1ea494181a22e0249cc93921ee0d5c8644939869a0d3c8604937926e0d641a890f6926f451c1a69102925f0fac5c04923852a0a5c3e794f48f971bcc3e5490991de5a8493380110e0123be027956b118b1a8414048c199b65a6c1da91188d0352fc0e982370d025c9c96048a998ca319c1ff8c769143091c04a81f0913f0724b08479d865a1e7244ec6670c124b8a44bc897056e0af48bc4897a37a0acc8c148918c1e1a2a446c23d038e5ab49cc4207980231941038c66911348e44fc420787c622245c38207103225145cb488991122e1c1ee8b8891130f8c1f48c8a910f15549d34137826e2e3a421c63128d520fe2d487fc907703cc51a4839830a) (ReplayFast.packedGroup 6 0x19c447288f312da5aec28f4e2983525914aaf4e278e76358a710c40f28c9384e75b8a9e9c1b09049244e07a9ae53540e796b89c0b091c184844e92e30c3407395b491ef100caaa41df83be1ceca1089dd0bae23dc4b8940a9c07352439d8d429bfb0fa46974d53a48a354a6fac185031a51344a04da1836657c26cad4090216028a6c8d3f1263518862a286030f7e1882494c53f1251188639d84770c41363e430931a9b1704a424e4a59881e5b7c33d8a589b130fa46864d7987d2352a6b6c3e9166d35ae919949a8e8703fc087874313c935a69759284939f1cec4e74d65861a039cae14d618cb6197c6ad4d55ab7a05ba6a9d3e707a9108629e842099db1504b7447a7807a1e9a06fc0df19d924be33c892e91df0f9cacb43d98fd60f623f6c35d11dd1b9627886e48f3b1fb43ce4a0d8cb62832666c60b19990e4617983909aa3575cb604d4d8c2a5b8269bc6a92d5d349e34e96ca9a2b1f149fe4d058bde4c822e3c30d0b8d340e03c90b691d7340cb67812911d533f697b84c499f71fb4ae444638f6a118a67bc35d08e5265619593b49243069c4ca41fb83f62482677c2c3112d083e0ce820e99db15f493f4cdd89963372675c10f2afd337e0da81dc98f34b0c63c4cb38c2e1ecc0d2973f141e07c49828cb287b715f41ed4cdd8a764fa266dc3eb1b15332e1f58cca999f166c9269268999b068c4ca4ccb9af225346c54cb787d63072437c3f910dd32d630487b32ded295e52b9652995b18243d981a5195a283a659d51f0fb932b6b9f9520995701c429686e2994f166c3d7866719334914b544c938f8a4b0c92293e48fdf4d2c3f79245258657da642c4610b852b062a48ac10d0932063d9938306424aa263cc70b0fb931c62a7962898d714c407f4c5d889648d262dc45f0b85297e3988a5e98b315e482d4c3d81ce041c26c82d1246d30ae2f1823094eb29d43454ab5956a0d9a60bc32525b60e3caae82cb05a6102473847d185a60b4435c80290fa2329a601c1a104ea0d924e9c57d061a274c679878d0e264a0a5f6ca9f072d2eee4a68b3296970fac5a54ba38c5e18fc2894ba18f8e185cb204b9f802a00a25ced38504492e2ea6d8d1c96b310a41fc8c91183d2d5e10c813c96931f1cb5a4a258f8e072c5124b3f8f7e51e258aca9f07292bd60408c6495e306145cd4abf8392023c0fc4abd98b647b462c4abb988a11346234ab98abe4c7255bc56509aa552c14b84830de64ef255ad35b06c92a7e2fb84092d4d26d60c989b48def1c544bb4413a5ae072c19293c7072a00a459182d10dee104c1eb4a9d83aa48cc96b95b0925b072c3e3926b12592a5e079820492b317ec4ac441b80f204da1ccc41b07312a4e332856527150e660e9839925e10f6620c820d07b12a4617588b505dd122600c81c509112a3e2fe8b14896f12dcb2a4a698d5229a2544c2fd05f22ac2543c40925812a1603c96f495070bf417c8aba94f729bc60e4a758c6a08c2537c193297929a6357875294cf1c2c3a94a63821e4c32460c5451181248e3348fb4882f105c4914a5f8aaa1dca520c6612b71279e20c8222935b35144a0c9411765261630a809b2b1125064d68a4112823f04615881914be279c4c24a5f94822504523c1cb081649aa4f3c9e71ad928de39888ac930b29044a08819130a20847e08a3718b926164a08a410396102c93589850496291a52ed4e505d5296e0d088a094b33c1c4464a43a8ce4d32519c2d31e99250641089408b9f14fc2e74a138d5a1acc3a9494192822eca4ddc0d11375250659f8a431466356c6b48a591282103466795f1159a349c5098c7080bb1b8402e4a59948625044e489ac948f0fac6c449c983a64bc4206930a92832cfc4e488191ad225046b64a458c8a191c1e949c9935a35a44e48a43976629061f18d36946b09041848a34946f36844a68df4946b103c21e4a339042138c6b4895d176528c6a3a9616945f026cacf4a258c2e1f740fb88b3072d284632a8cea940318cc322850c93ef01946e349f18ad2143a4f7d1770d1927b604d871493d309d4919495d87c625745d9498583965d0a4aecd3712ba26124b0c0e929190bb607382ec811b1b44046438580f20e124aec96112ba072c205926b13590e1637e838492bb25747e08c2b13cf19540fe94991ca125864b08bb287330c943f5839892c325844c249cf8a9259a24b0cd3712c22cfc4d689c988165b7c192838f079e51c493581b5064a48ec48e92fd0c02005466782d305a248cc13a836706ca4b740c2805100861bb40ee968b18e2021c6a849ad87d634524b0cd5b12c226b24d8c7c3102526b64c28bb281cb037c072498587d235124b0cd2712c22eca4b7c5370be64fda4b0cb3f12c225724b2c50505e5258691d891924ee19543df87df10021cd440f8d6b13223584ac38d510ab658a4638495d903235b22e5c2410b9525064ae8941187925761e88c2a928352649b2492f88321fac10685f30be21794b9b93f6925b58ccb58486fa4c60e8443742a3854640c246ec4e107e51a069248680915b1f7c3df81c10806495c4b6896f12c622b43fe96312975188699a862111b924a639d87df0cba1cc426593a311d22584ac14921880228c2460c603010e261245ec6652695096612c89c89163565c45848b5809659d2458cd7d07c62efa276c4ed134d22be0d982369153))) (q (ReplayFast.packedGroup 6 0x32d2005c00b027248ec48e92fd0c0206cc66995f1108504e65a1800b801627f409c8ad305f631da09cc9fd10da002c511923b123a4bf448d88e710d6246493b8f550c0219541c3856105f61f7c63287bf037a2644a058c6f0e6a1d844558185031a08646fa8941027231b2455c1dd025e282c10d95870c4e13e46364387a476246493b8f55158a1efca058767156206f491d8919115619541d192af251a0614153838706d1288e93783e3158e0bec63349fd80160bd41208f5690db002c7a18a9b05f62c6a13dc185031a0db43d989408017002c13d8b432476247497e86011087210c6958ad12e3231d2421d26f13f909ee005827b2476246493b88431a0e57c420683e31b81210e4218d2b28760fbcaf88cd29087090451a924907c633c213dcb2f2be210341f18b60801709ec0058a228b8b034452141398c12509c27b400b80162cf432a81391a5a2b4cb168c76827348ec48c92771eaa1f7c4368acb0f7e2644a0587350caa58b40de85612476247497e891b11ce21ac3008c6f02720774505958718da03443988a4282733d540c28219031a37d409c89410b8a03cc4214acb95ea1584206923b124a215448e92fd0c020a2ca8080f31a464fdc6fa8cde90db2b143df8ab12476247c4a7891d25fa24644558601255e06146fa836915960c642aa873110da1dda59ece2113d6180432a8b3d1d3658b46334e2187c6347259ecac71e9e2b12511c27b001656dc206865515362ccc5a2856114221efc3ef89191236249493b88e710aa26444008b3d0e6a38844b780f31445388626484d526662cea511c9bb02762cecac38a0a836f0a4414981d127ed002e33d840f03a649bc71083e30f8e0e5c5638561144648ec4928855123a4bf4468891b2472180479e8c6712820204506818d044a0a2c09e86c703ba3d040dd81b70015388693795b684f738840d995f104f53d0e0d995f116493886120867b081e54acabb81d31c1a3884b5c8a35257e4ac43e381510292050c3218647072e318454386130a2237841f180ef1e862c9a7abc1b308793d563cf87b3044a25027a9c5f90c022c02247c595031a2834483848f03b9039626a85692b66530c0724f4fa7b64dba6cecd9d07d22f426cbc94d1b2d36566b289710afa365262bcb7f07d2315a7a6c1cb24d530fe2a58dc896a730fca5a8b529e9718d49964f49a53a1d0c9a04f478c022bca349c69315f937162fc8dc494cb1cd4af6947a87b3099c13283d914c93d161328a0312b53d0e0438ce89e83021c2ad86fd26393cf62cd8609153d3cee3d9860925513cde3d594048fcf00543f34c5d8c124c6444e449f893e31740ee4f2f834a182c47192eb089648b46d34f278b2a19644724f25857e0a948884f23834e32163038c8498b7181c62d490187d2347a27ac9010c4e13d278fc0d10e621bd278ec3a32af53c6e6ff803b1c2d38ee0178e3a99f31f1c0e583948c431f7c3104ce199f225346704cbfa5c232fc06d4f19a372479c3b591e49e2b1f7c4024f139f0217da788cd9907463272787c5fd031a0772786c3e917513c2e1f48ba49547198cb77422195ba0fa4551420583fa081411083ef290d237ea428a0c91831bf446f88c09e133dd470b81311c95380e7018d4a9e0b404c89582bb21e53c0e03681d69ad703cc8174d01a8fe35aa0fdc1fb1a010fd61f483f49dff0fa45d74efd87d22eda45ec8bd023d3be609681331fe53b9609890609dc70fec5b84df18a6a14cc2ef86310d1537be1f48b809bcf0fa45d64ddf837218049ef4c718ca231c253ec1d71f7926fe53e89be9bbb04fcb48453b9bc2379c6f7853b1be131ae6ee8dde94fb0fa453e4449839a5692223c447089231aa770c3e91ba120963098e5c868712d402387150686544c69343058bd207da06cc6c30ec2049406c882506093b4e3688e7d99121bb445180751cf93b46368926c9d9749cc8744aed8ef62bb2401c5f52c01016e401805b1df103ae05d82e501d53b1617380ea9d87122c2c84aed8dce2bb2564cac907d22a8275dc067248d3ad602295029bb718d4ba4490f808a243c25d858f0142376c6e34ea78c664a52751c63328293a8631a94449d33071c11c4e8b994a0fa45ca4e818a024bea73fcd4707d22ed273ec07324d939ee30980a490571b9c3aa875113c21c8c9f6882a9cf31354aa5459d80de16722c4c59b0b1139de39294249c4f13c471341ef83de07a42fb4de39bc62eda739c017001e028a732c26125ba55e272ec67b2e1139669e782388f3724f4392861f2e210f361e6879b067939360228e5881b748cc1ca40d781ae000c06d4e478142029430b96468b17122c2c54e3f891611ba08ac121022938ee0ed968c8e5301942ce95870e5138ce17194929bb701946ed490f8976243a181c76d025a39fc18188252a7d2f262569284921f1dec5e4470380de1b8a36fc04102ae3b12002c6df0e06243c0024e2780725b342294ddb829602825e4c6e726f92bb6294924a95072a0cac68ddb05f6328a541caed15062ba25e3c0412aa10fc65e483f117ba0fe45e34bc997aa2f941ff8bc89bd72eac1facba907ea2ee26f1cbab05fa2a82647cc8f1771377e6ef8de30aa237aa625ce271ae12aee55d8c4a9b9b373464e4bfb97f62fba715c7270fe1147e265851e9b23132c39d851f8a7e147a479c0830c06234497e8d908a3f) (q (ReplayFast.packedGroup 6 0x19fc2ad86fd2bbd04fe40c881f027d08d61f58d7483c70114351413f8366002c23d90330086185c09f812103c63f0411e81c70cf63fa4a5f82370c6a190c079806529a2028411a81b1048201e42448387243a02f463d44899422158449288552dfa04ea11ac00b047a071c11b80f310ca11ec03c90330086061409081e31f8219ec32a8a09046a10f44a082f50bf248444a889bb123624943cf923910aa54442d6813b04c23b1422585390ac222342878a8c85db1d748e94241adc64ad402794f8827f04fc0058fc1153508d62cf87c10a56391a09fc00b03c608f40e38655027e0bb45048241128104fe005833f047a071c457867b0016185c0f1823d038e123c55f8743253a40cc23d8043027e06744b586a30d4a1ab4132823485db11ec7e0823d038e33d4176823704620fbc1048f4914aa292c5278a4914a61f947c242ed8cf6071c30b823d157e40cc23d80432ce653443a1929d027e285c4b5413f88f604fc0a4814b021e1d0c0e3823d19ea40cc0218fc10cf619f439681b12cf2122417686690a1e11c4941969f0d3e25dca96868c846b27b411a44898c2e1aa43e0848885db04fc0a4814b008659cc1768de10d6638ac30f864a8d670bbc7ed89ee85db1444287861f25065a7c17683ae8d031f149c9452b8c2e1eac3e09746848317e411e81c714125b6c819847b0086185c33e8cf51e922afc14982670d4a1ab413082650d6611c44f68ab50ea248e448d8b8f0a7208d411886350c8e14cc285853a846b052409f89770d19078e52c800b87d2002c120852b2476078c300823483c719f40f1800b04ae492412083e92be90906120800b9032002a145c0151aa500ae04082fb0515002e1f5802b0016346a202c2d112fd00ae340890107d6207c015852b0016195468c8561080a103433d861983a617163e38618805714ac00589410caa34642b0802b080b3424a318c628057158450b8a15002a48ec48d9239141a08940c6840d0762247c4a7892510aa247497e88d111ce21ac48c9277043a19541f4836f03a64bc4b5c87c701e60cbc1cb89cf00de344c088802900561fdc2e2856108821e843d18601080a1ce439b890b28da24d40418ab926b21bf495c44058fbe502c40287710bae10140ee8ecb118d24061f581e300162b0a340c3eb00161a0230ccf3d072d078e1f5800b1b1220640f14235923a4bf411a41e383c6002c2e5c3eb1b1109060058d8883c7207c0f1423599ae347a0f1cdb10482002c29586012476246448e92fd03c608342068e0d0b964c5411a81b501e6186466b8d1901e6346c4e78d128c3348ec48c8d2b0c32257c69689cf190518666bd89cf1aed078e295800b03c6002c30c923b123a4bf43008cd70d030f8c6854619801634241ef8d1c8a57002c119448faad20a542cd884287330fac5a6423387d62cc20f1c241081e1a0209cc3e92ba1002e09c8815178e320409c925505a2027c19687eb00160e64106841923120ec41f483d918b248ec48f894f0cf619f40f1825713ce1864995806d0dc632ac29587350bc606d42f485290466347c480848f0f66199c49185c326a629fc53b8a4d14bd248e22293cf08d21d2a480d23b123a4bf448d92390c020fa40c68a0d16560774225807908ae5854aec8377221d078e6408bc70272002c1cc8c591202248c1d883e907b21f0c977873503c618243d9923b123e253c4f98ca5187a32749e1888693e3170c22595ee83c706f491d891f129e247497e860107d24abc1d1818503c65bfc6a48d4114be0b04443492380162f1c6408c5902720fa41cc925505a61f0c97789011a8a06f40c692af0c0248ec48e92fd031a077403c8b2b123648e4506844b044a1e7c39a891f129e0fa465289231e22221ca2086fb271a326a491d23b123648e4506844b0c02247497e818d03ba1cd40738923173a1b9c4f8875292470fa4652923b123648e45068225123e253c2ef861314c6370c64d87f727a1123e33e892309c6257209ccc810cfa002c09c825718b2123c91d891d25fa0fa4564971b18d1123e924890082732f1c09c8c8124de3164005848f07d248ec48e92fd18da06f43d986090e8618045158d4b18d230f4a6092af074635041f7818503c631c497480791a7e4d1ca6985830e26321419582d119f931b69378d1e891f24041f48d45031a4abc63441399902316400583e9091e28ac937923b123249dc30083e91a3e1d0c6a58d4929821efc3ef899107de502c6a18735021e04e2247cc8124de316491d891d25fa246c91c89190c02002c3368901037a49dc1f48d4b1a9235143ef87bf1322123ca058d431a7e1cd46754c3d8c121ecc2cd820d0cf630f4a2687af0cce2484636935310da121c72e4cb5828e095a649d28505e5320600583e91b6531b63d9859b0cce1ebc436879d193131660058d6c978f002c1f48cc8967b00549a94af5a5fa5c6a568d2092a0a2b2a183c3072a0a56ea565c5572a012a6e1f18ac68017207c40c867d0015290e29f974c946b1d6c7014a23888e533a505c447243527f61f495aa8a7731ac29d499d99621ca24b7c61318b1242609f8bc691573bdc72b47d184ca1f423f7c6770fdd21b62f38c928a4703f4291484b867e2672244c5a1091107b602181ec819f033c64448438f8a34da418c60919010e1e19f890883a320c44254139a7ee25bc0e8863109ba) (ReplayFast.packedGroup 6 0x5b6c40c800b07be30c40058c2f048e2afc52d85f90835110e13382611569106e3df87df001619544e680150052110c1f7949d2a4a152420d8c248887002c21e83091829106ea3f8c28880f250406d82cb1032002c586818d080e4abc20d8c1281db03b41b6441b8bf2002c65c94c0880f036c16583df8016307a165c9410bf2002c32a832508165b7c1e7926b1e9a1a0c48d9239156a0f7c2058325059618e43e3939128e23b4c5ce43df930e2c2c1ecc2d113d10e161f7936516690de6b718eb503e1036e40f80da846b0fac68541bb8016307206dc81901b504060058aac81b704040dd80db06f208d41f58d80846b25042fc9039046a009c1f58ad486f306ec080800b066b0fac61a40db837604044a080db2422247497e8b35031a272c12d8d0a84ff1ef449540db8016484448d9239162209bc61a40278c2e091c55f93b72d621f1c953801f0022009c0bf80db10860a5a0ddc10103764db419a41bb80160f7c60e4101928204041f18ac7048e5b6c52d8d3d0bf206449089039123224744688d3b24ee091c68e93b706224d5c0dd8d3118ce005403c9341287e13742ad86fd0fbe09fa0ddc24706224d5c6988c67070a34d20c8c00b184104064a0800b02020f8c908891d25fa246c91c886b1232047454d85f90b2a19543368cc7061206446288b6303fa06e49f0818d044a2834b7d81dd01e61fcc0658079119205ac27385691b7106464a08a9b02020f8c6639211123a4bf448d92391232047428b85f90b2a195433687df166a0634506837903fa4f8491888c9037602ac01c84e703210de60059211123648e43e58b35141a112c0c6891d25fa19dc2fc89d906f2138c55d861308fa51fc2b78457012e12f46038079012200a43858711255e07742d08c3b036a49b21bcc00b2422246c91c8b35141a112c62385692b450dc6ac3896f0ea106fe11287a32422246c91c8a0d031a1f7c48f894f123a4bf4435891924ee17e42ca86550cda2324b7d8039015e0354420883d24e6134c90a84530e6e502c3b885d7092a0772080c94115360f8c0df8101001617e42ca837118a22d8c0fe82250fe614921b8c5f90b2a002c10f87df189e07f429241bf8016484448d92390bf219b40df8b5b1b7a31246dd818d141a07f43ef85552bd62552080c10102f30f8c699410192820f8c66381010016484448d923910d6246408e83e918a22d8c5388a7303fa4d949f081b9031a2834b7d8b2b0072148cb308179107a0dc40c4c8c3080d04060059211123648e44358919023a0cfc0808b6114da29ac627818d044a28340fe920f27c206e438b87a10072148cb3081791d822102080c7df01ce0c24908891f129e247497e891b12c648e4435891924ee17e432a873b0a9253c4a1a940b01e602cc22184cf0bae1ef43dd8361020206341128a0d165607743fb80790ee205ac16184950af23232080c00b131a2c44080890d108a062438b8fd9007203521b0c7a327e506fe2fc800b2422246448d891d023a48e497e83e316b631240c68a0d27c248c405581bb0072064606a86870209044648f8684801706fc09f83e9001620545408110801722341bc81210016071c09f867b0cfa064424787c313ce4bbc2c48cab24a906461bc888d0322002c090813f0cfa279c1f183e907b20d8409f88ae86c31f0c97781c71f424f1c04f925514760cb41b094ed0e96068413a83818f620db21b0c61724961b8c37380650fba0d84b7a43798cfa002c09f83e306f237f40e3867b0caa0fa40c887c3102a4ddc4f392ef0b122bac07987350a5a11d45608ae686f3002c30b81c707c604fc33e83e91bfa06447d087c3102a10649bb89e70fd60f649778379159a29bc56b93c7013e495451d8d5105a648fc0d0836129da299c3ee4379827e0fa46e2867d00160f8c6fe8617038e19ec32a88231f421f0c9bb89e707b24bbc571961501e61cd4955868307d617dc48c8ad70b42167c47893bb15ce1d2ca768223811a1ec40d0836c83871aac3588751110106fe3ff8191827e0fa45158110826f153ca974111822204fc2e541118fca002c3a1848f022204fc6bc41118016185c09f81c70cf619541f481110b36069465687b3141e5bbcb9f87ab0d025bd462d87b90f820db422292650c6218cc31a84af2586345409b8d5305a60fbc3958735100e25cc96f9653187e1a1209bc3e3027e002c1f48da71b52594c7948f2e822322343ef926f041a002c9e3813f038e19f41f480151a8a347c2fc94890f7e530440083ef0e6a088c07981371a86044c088802903425bd40db804506ca0db4664832d0f62354c3e287072c0904de09f83e91a8a484448d92390016071c2a5873f0e7a04dc2a5813f07d23514908891b247221ac48c85f924de347ca6087bf145a28a40c88d3f0e2606fca1e94a50896086420d938c837f0fa469f93950f821f1438983ef24de35145168a29002a08343ad87a30f421a6c49986ff0fee33246a98c69036e09dc8d6419191e20fbc2ca926f267a5be40e181bf06f20e0431384d1032220bcb1281b7234d04de3cf94a5043206145428136915f0fa46a28a6f1a1922361f4813f1b651f96005813f15921d0e30b874326a906260c495dc8f5706943d98a0f2e7e4eba39cc86528ba08da359c5550a9229e49f58dc88d5b099c9b3468d8faa4e02295ca5d05e5123e09f8db08913)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f7c32a86fb0c120fa42aa8731043e1ddc698827f093e0bfc03e889b1092041405980ab09f1089605780db07c6064474183851a66002c33e822504a22b1c21e8b3518ce0bd40408ad0844b02bc3d98f23103e1ab474187c7044a263c5b08d01043e2d6a112c601247606e49ef80f31a761ecc304821f044a1cd4abf8d3484ff021c24f41d19b0225346ba40db87d60f8c685881f015e5cfc40c800b01b602bc32a87b32dfe16f444e818508960f8c13f81d106521804203432996c625345a741d18016036c05787b30b7a5bfc0c2889d08960f8c13f86ad0c12248450e87af0cfa04841288f3b0f8e0e1421e9323071e0e5c1ae8329246607443f886a70e29074626c80af0b7a25a40c2844b0cce166c05c864b018a0bc45938ce903a233c213fcb11189e31140e8d20b0ac223cc48e40cd8cf2072c06687cf153d036e40c881f13d6036c0e8936d046909a63048e0683a3036c9b68d3b015e5bfc0c287b30b7a195406d936d09c634c42ff867f0ab648c448c891d11a206ec62e87c7080d06ee93b85ff0fbe07f432a866d0baa17342e9847708f24f7c46488010156041438e81d081b7036c057866700160f8c55781bb2dde0cd20ddc00b189e02bc58886012476246448e927711a20d841f58c350f6616f4622855b0c121ecc49080f513b2275c3e38c5d08ea11dc2c48c492b7e48ca0c4ceb71c260ecc37b40db99b2036c9b68cc681b7002c1f18c1a815f2504537881f103206ec06d81891a32036c057894103fa0f942b085f90caa1a0c4928855123a234448c92771a3634443ef84d507be343c0d78c62837702bc06d818903fa20646898d1903be346a0c4c1bb01b7207c40c827f0312036c134837a87cb15842fc86550d06246c47383e486f735cc32a89410bf202bc341891b148e239c48c811d03fa15841bd8d2d03824f7ca1080f31ace489c6af83e581a21cc430d841a86f702bc0fe89410bf219543418919023a0f942b0891b123a23444738595001619b469681c128f64f7c6ab80f31e3e357c26a844306f61cd41c18cb88887158417a8c77010a1bf4244953509390e0e17d848886f7135407988d11b8e14dc8f984750bb20e0c1bd9195234a1d946c543e59a5a0704b2142698312036c13f8941015e07f43ef86550bf21a0c48d8a4729b634ac20d85950cda23942648919023a23c44ee927704d234941f28d211a460f7eac392270e6a03cc1ef8800883717e432a86831236258c068873113b620fc60c43e5815e15843ef8655128217e4341892510aa2474468891924ee002c0d78cb884ff062406d800b128202bc523827f184a17e432a86831236239c48c92770016307c6188c2f0fbe1efc2b08991100230a439a841b08fa561c29b8c2701e626ec17d8c0084ff02bc2ae8655001625042fc86831236291c4928855123a2344473891924ee23c460f8c31185e0f94614827f0837002c32a84c909aa4ccc613427f8fbe30040d7c0852c95036e1f18d0b01b606240d78655128217e413f8819080f2e2c69e427f928217e432a8683123204749b6942f04fd06be4a0881907c606bc193c43703961f1c30b8b49072e0c9c2d892a90876033a193c43b254d06be66381cb0f8e07f432a85f90d06246c91c844312c6246493b811d0cda34f43ef82691e4e0fbc5a48397064e06141ae81af24610c9e5a4832701ea3c1c0e596f5144a01a43cf835f287a1ff42728d3305e625847674361a9560f620c4c9410bf202bc0c4921106c2101c5988655128217e433e800b015e04841289211123648e4102836110322d14a6d8b32880f06244a085f9015e48441b095b687bf175c9ef4361923a4bf448d886b123204740fe818d03724f84b6996fa8313036c0058c1d103219544a085f90cfa002c057812104a21a0c48d9239040a06244a0800b0bf202bc586818d0caa1a0c48c92770cfa0484128836100c210f41f78c3107b350ec60f436180160b2e9578c1e8313002c60a40db80160f8c61040af87d602bc0808ac2815f207c4a08a6f015e20644a082cb020217e406acd1b20723422057c36f01b620644a082cb2422246c91c8919023a07f408083b10bf2165432a866d07d2009c05789b5169a48c44a885ad26ca4f843f9803911ca139cb308189107902be908891d25fa234448d85f92b2a48c44a88655247217e42d680390d8e07f42ca866d0fbe239427380af01aa210493984531a322cc47a08c6285972504080800b14f506fe0d081bf03e10816192840b27224b6cb6b8ab4837f0114021836c8203207c4a080db037e206456981010caa17e4908820520722b12112c91f129e246493b940b278a221a0dfc2cb01b606fc1238655128217e49088205123207f440c822506c20c2421e83ef28f634b21b0c9410bf2484448c82470caa0814112881919a909fe40c8d2c844b49dc08e81fd207209a41f795c7198906fe4a082cb2422036c40c85f90caa08140df8d2b29b635ca0dfc94103fa206400581bf1a5a51ec5a2818d255e32e20dfd2111236258c91c886b123204740fe85f90b2a195433690390fbe287c50d8b3306c223240dc822527c25bec50687a10fee00e427381bf2cc2146c267884104fe241a102c91b2472110c48c811d10320c94205947127221f1c1e78205156a49ac079808d03aa279414b86a707b220ca165c0db12820b2c20382470c2e) (ReplayFast.packedGroup 6 0x7f42cd800b1c0a0cbc066801d041f182c702820f039610eca2a85c50f8e18ec6a896d0803b00744f2432f9c0a072c305859b060e03342e287c7064218b433b8397058e384c5588c7718de077c63a4321860e17143e3862d0c7618f43ee839707aa0c8451943078662559217fc77f12fa552c4a342dd903e2064024c0d50cfa002c024825101b60b6422782f500c20fac32a8b311a322b0ca6685610102249409b885516ad08ce170966e8093012406ac3eb05b207f406a8601168e25145a64049861202bc06d82d905ba061402487a90fae5b8c119865507d60e6463e813719de511a119c6550fbe0bfc4b392df247608ca024c40b04d218cc714804f00920bca16ec0db061202bc16c844f06f60b743d4830706270fac68d43078caa1f7c17f896725be48ecacc9243168617fc2aa8b3927422cea17fc79f0ffa0fac68c87311a22199c07382e5858e0bca16ec7c70c12102c18489b304d2170c3ee934729a64ad4367832f122a0b4c17980e313bd03969e381a50c161704471836d06d218cc222827501ca227c13f42d9814e02bc16c81a50c161eccb0942d9815e036c05381d1834a1ecc65996ef06da0da421c843b066a534a053c81f0cfa002c053825103a22c940fe931307de0c4a0e8c1d105b220641b042d98cfa002c053825103a207f406d82d905ba01e405787b30c1219f400582510caa10f409b80a5030a09ec9748c5b0406534a16cc1fd10320b6416ec3ef26250b6621e806105b20204569894d15890b6605787b305af40843fb901c84ff575ca84423593f6055c22393d483af18040dc929f299906ee03b8b9e826f18040dc9303299903961ae8d690b85029e05383ef103207440fe931306c1029e05787b30c12036c09b8309060e074406d8819026e0c2405787b30c120bfc1b6818518c2069c195832d0b3625a4ab482f50d5a002c32a843b017a1bec3ea80e528e60f341e5864b0cce09fc053869f0e220b747199311002e39cc0b481d70a721624342968308ea08d4670891d0bfe234424c849d09e2021cb1b8b2e814f002c304972518c2166cab486b90e2a0b5c0dd80a726a509fe353839b05ba005c0eb41bb80161824b9281850caa1c2c35c82d726a60b64048956302d206d429c8685123a4bf45928601288e077415582b721e10396304859b2ad2318405e87d50016534c971832101ca06ec38a8f031a4d06ee2cd84a1014e29f2072c60925c611140c2859b00161bec3ea81bb0b7a1c5469380e5036a3f946308ce10bfe5664918891d019623440b4853904fe317423b8b2883771114237951f27521c2c0b492450e0904de05787b30d5a036c40c860903a2166c0058655087a06ec1bd8137268e0da41b392e3030a069c93286d701ea0b4416982e526a64b0c3ce87dd0d721bec693870b036a01b47f2816b0a721a1448c811d28be32e413f836197762d1213fc6550d0a247497e88d10c024abc13f8d20826f0dec0dd87b30d5a18242cd800b065a0cac45583cd079655a41b082ff28e60db43258667075e1bec3ea838f070a1a7c38882dd1ce6005c05d81d702d61624630823519c214e423a85ff026e2474468849d010e2c921c7c7b306da069c35686090b360504060943f029e4d4c1c880a71bc10e1633386090b3655a400587d5070a0b7435c801703ae0e6a1c2c1a7030a195435382d70e2a4d4c16c92f701223ef40b581b518c208d429c8685123a4bf45928601288e4abc0ee82ab057a33948cd43618c12166c455956903760f2c19583cd065a0dec3d986ad05a20b4c19a836d030a069c1b087af13c20e149718631071e0504179438f93c207f4005838f12ee32e49898b1a871f1c4417980cb02b65a0c2998de0870b1ebc304859b0b721b3c22f8c930c961f740ad81412c3a13821bdc9e5029e070a1b0c6090052354c96184870fba1624373870b00da0d8444e92e30c620bcc29b80cb1bc25a0a1b0c46f01ce0bca19ac2d307960cb43d986ad0c120d7413b82e5289a170c649844518f2354a0ddc7b30d5a18242cd94d3079e4b8c974832d065622ac1ae956905d606ec36783ae837718242cd94d325d2061497180510242002c19a87c50fba1bec693870b18c206d40eb806d1fca11bc67084e30bfe56649188919123a032c46892fd02d614e462e827f03762d1219ac44529a6491435c83d50c8e1cac3aa943f088a1d5494380e508dd0ca63d687c8860f4d1cb6a836685ff0d74b06423599c6253467f41d1903e0742112c325071e1f8c96d82d305a20c9467d821f06ca0d9c0d3819f0f6a277a10fd2db05a218e4aeb827504ee48cc60b41d1815e036c0c8c40b064a0e3c31c859b0f663cec769836681b7206403e40b38aaa221ca7e924280fb0f8c03e80b3001630841f581d0816701f41f180db015e002c0598cb3141e207c123844b043e08944a68c47189e064455742259b7237040c88ae0843f364c6958adb032315543988a1101a2587a059c81f00fa0f8c06d800b0caa02cc6238c5118762c4462787df0f7e18042aa94ab293902ce1f1807d03fa0ca498980b31a790416473818513e102ce00594aa80fb0f8c11a83e31a7a089406d83e3032202bc74183851a66002c33e807d04a22b1c21e80d1166a34c417a830680fb036c0578d33103e3a0c59a81211e761ecc69d923b123e253c48e92fd11a2246c47386010372)) (q (ReplayFast.packedGroup 6 0x32210ec26104ca575c21b82ea83c306f40f0420f8e6259220dbc73106a653ba09fd24525ae00a41e983331aa503b60de88fc81cb0f3460e839d188103360248cb680c30db40bf83668057246c91c8ba504de2bca00ec81f1042007401580ec803b018400e802b019a102c22f40cd98e60334600401d80563194072801d0056018409f82451802253463b413f9036039601580e503b2007412880ed80c204fc63940e580560074072824b16350396015801d00c203b401580e5180103b611e813f16410396330802b043a07f440c839b1972394463b4061970200ae410825b01ca103c0e9881f005604fc00e867b0b8a11144a080ed159e087c0c680810876103c0e987c7072e5ae411e867b0466385c0309009153e1fb43ed902505724102076c67b081e074c2e289410f8e0e5c09f823d13924bc45a581ad25820cd40c688430876020473d900881cb00ac12d80e5003a096c015813f041e2b3c21d813f1a5208f409f840d036e207c22295d729b219ec00a8b4101020e8c030919523723da4052969506fa08948da80ed0f8a1c2c23f897704ea2092076c32d2bae354c65387b104ee2584076425b803a0944015825b04f61d042058f4d2cfd09ee12d802b1032134a12dc01d04a2185c01580db015e074412d81cb08160c1c19085c50c5a0b1c21d8eb684b70074128843b103e00ac06d80af003a10e40e8859b0c2e007416c84051d6e0cbc1cc89770f5e333433387d725d25c3c2de81e5077108ce03483151c9a5a549c49518844b3574a5c907e843f04fc11e8b40841f04fcb3f41afa38246748ed402b904200aa030c43b207500ae00e8061041e081440f8bb504a2103c33d81d3154217144a087df2d720c643e383971ea6484448c891d124a49dc468885515e62edc040802b0ac203cc11c86430c8e2a7c30980a5175a411c0d7858e841f207c00e8061040a10ec221823d15422dc410787c70c2e072c1128439043e0e5a112c4011751083e30b81cb08163d345db8ba5176a1f1c1cb820f0ac2490c48c811d11e227745d886770b8a096c4a0421f9ede3db454f420f9ed63da454f420590322ee206ac40b060e0894192821f156a2502030c82100c22ed440f83ae80c3007411e8819103e08ca00ec0d5003a01842278b811042117a0d9c1b9041e21ca00ec8210366035400e924901cb04fc3a0401d903e06cc23780e501aa20640d98205003a1984185808104f60fac68b8049183909ee2058307044a49acb6c821f128206d43cf827b11f90c2e2058b0d019a2d0211bcd71009230c2107d2fd1e1d081e5b68049163108165678049155906ce410881f040a06cc40c80d507562a8420781d30f8e0e5c11b92bf0c8e21945da80810c02194c341892510aa01bcaac80f308864b0408c813b09065282102c1b301aa2a845da844f0616492420586010ca6566448d9239176e081c11282051281081e3298b710ac206e47988ba48367039457940d5904203540308819040e10f40d98061087a10341cd4207903203540728207001632e4107860126ca304c16ed4c11809083e00582dd1611081e5c080d581ca03546948ba700160b7460f40d5903e0c4c10380d51032039419383a3041e44ec6b883ff1a710c9e1f18b5e862703545da420781aa2064072881f176a2d041d1820f2276081ca628acf2cfe020480a9551008a010c13d90c8841f11141d184372245081e6b884031859035640c80e5103e081c005820f2476035448e8af51559083e00582dd1619081e1f28af281cb083c030882101ca296440c844f08be2e4c5c38b971c922dba0d9c1b3040d083e410831301ca206452c881f003a083c06d8457088a0c9a1d5cbb5070f194c7544313976a039440f881914b20074107844306260c9e07a83271daa4a9c9ab80430f8e072c30b8a9f162a391c6a6835d12ed0c4e267865316e251bc1c38bc4841f102c227820f125903960728d29093e0394b3f881909b20c4c616899b08f640cc0e38617046e3fa439c81130c863acc9c387d30d5a0eaa26ccfc109a734a4616831383fa25146b840e5893e02bc65980db10320c4c269843d01ca34244cf8939292e24da269c13f07de134c749884b1865134e4258d7a862704fc189894d196d134634696ec899f0e1c5de449f903e2064119801513461ad2119cbb915422dc45da8ba7263e2eda072c23301ca0b6224cc2ad220d123e62f80af16fd11e66268d971b7d11be06d874088bf036c1f18c9488af0fac1f18d7e856b3c1415a900f058243f2217c5310a66120c2174447812e059c0b8856f16590f2e1e58b92888b2b3c17d8d6e88872edc17d8aa088372e5c5b78b83170a2e5451b8b8c880b084400f8404880f0a5414986a900320ce21f2c653154258b45db43df96e22ee45d383d115e50f3658c8c4119ce30e21e5cb9715de2dbc1e88b84875f194c5508ba7176e58b4579439b99823044643894d17250e6645d8cae86c3332c61b433587d62b62011c02306690b66305833105b10cd600b800f003e09fa197c361066a0cba1c8ca0717590ad678282b50566406a1c7c5490ac22a9a1c2d4d7258a53521b0d5a705e50cd633393471bda00442954331a56a5b8ca8185bf002237b49a3432f8c16199c19785c3034614aa197c52b009a0bca16cc60b256a5c3c2e193470346231490240cd81b602bc16e860b05b2) (q (ReplayFast.packedGroup 6 0x3a5a10fc0f3186218741f58d8683a304040c1801d061210f42058617157e208410f81d11769087e0d28819003a0c24214821d03da27044e289b706fe26a44d78a37138507b60d1819d00524f5413741d18202060c0d1819d003a0c2421e840b0c2e2afc40c80e709f6089c5dc801d061228bc21e83ef0ca61f7c1638ba70fbe35aa0c1c01d0612208440c8617157e10f42058183015e0744b6d8d7114b62504080818507de0c9c4b692390452087433481ed157a0c9c4b9887712da1f7c338865b0b2a07f447284c9152e279401493d525ae087a114c97310ee039c27d822701e634a461681fd2b95089e073827b02cd07460c180af003a0c2421e840b103220841b0418390422ed400e83091032185c55f843d03065b6c52d89410c9e2ee420583ef1042074410e866903da089c29c8de1038650fc6aa41ed81ea4d0c4c285e901fe23749ea82ee83a3007418488190c2e2afc21e81832db6296c4a0864f177217e420583ef01ce28bc27d82270a7207b40e18d5500520424185418392820074184843d081604040c283ef103220840c18bfd16f62f0c5e88659064e1e94456896d17f648e451785af17cd060e4a085f90c9e165400e8309087a102c080818507de2064410818303a219a412d8229044e07b4a1d945b12da48e42d68a050919096e30b9343038a0904a7b82f283a300741848819020206144a081830bf2193c39683930b2a10f42058617157e0fbc41080e7145e089c29c817102da0bbc4e3811f05a6074423a81ed28b608a20f6cd2b0ab62f2a0e8c1c303da4ef44f092c2830717e43278bc517fe281491c891b29de19fc5f88a2f17d1040600e8309087a206441081010c1207440c1807d08ae03d4b7f87b30b860da41b6928505b2166c3e38f3b071612c20c1c18303a20074184843d103220845da83ef0367194c0d9418383060746080801d061210f41f788191042102c0e8825b176a0c3e5a08237064e25cc43b94b51859096e08081d1003a0c2421e840b07de2064410825b061e029e0538321046d0c3e024830f06432c34189c33524750c3e024820718820c3c61c41e3962e2c4c7c28b0e83a30074184860903a207c40fa8abf03c6026c0e2821d046a324c2e1837905e5096e00e8309087a102c08083ef10322084189865306423d1c12d4321a7425134b7f87d70ca60c843ef832f044a533419ad27d07b10cbe5828af71f0a2bea190c65317a62c1c5e28bff16fe53341ce8e612c9245043b5912286270074184843d08160404304881903a222840f881f5157e078c04d88bb038a08745ae82350c9a0bbc649841b05a2170c351897883af0074184843d07de206441081d70e8200741848821103210f4125c3ef176a075e4a080db03ad06ce335824a8203040441081b30f1d0b661f18478836700740d9810112820c2421e881901b60fbc0ebc24b0c9e19aa0d9c101030700741848819087a4a9c213410192820074184843d07de2064410840b030606cc0eb8101176a30b416c832712e621dc9078b528203206400e812102023d4cb42825b97722dc43ef8ba707a21efc349949c83af06cc00e83091042060c334821d087a102c4a083ef1032185cb6d967d259207c49848abf0be608d40eb8bb51ae219c41f787df064e30b40fe80f512da3c9c26483f305dd075e09081012d0a2ee40eb8227928217e43ef949d0f7e2e9a0ebc5391bc2070c7809340836700741848821030619a410e843d0366075a112c3d1174d075e205881904b6089a0dac81907bd06ce00e8309087a185c0f881f5157e071411a82ef05a20f241e388a92681060e00e8309087a102c1f78819030608940da801d01ce0c2444a89411042075c5da8c2d03662d04a54818d07360aac86142d996da368c42f8cc083672ed45a081b32969075e4a08659003a0c24410812102020f2c57994cd1232047411481d71ea2588a114c9410cb2123c3ef82d883af075c1d18ba6836b08940c1801d0612039c27d843d08160fbc40c88210242185cb6d8a5b259207c49828abf036a01e413d80f30296070c9a092d7287e0b4493f82e90c660f5c1af87dd0df6250432c8229091e1f7c16c8c2c845325041898bb503fa08a4439887911a225d41908327a87634a2190cde91be637dc2fd95ce8627250432c81010bf22ee41858d2b29e22f3a185c7df0f7e0e44a4e427b81ce27949a092d705a25862112c183003a0c2421e840b07de206441082251282123c32c87df04f60b6605782c796fa2dcc7c28b74844b0074184882103c610f420583ef10320b1c07989410cb2089c0578af3044a5332163c1e3003a039c184816d0a7200741848819087a20842058227128202bc0158b8e84f70d845bd425b903202bc1ef422786c22ed20f1c01d0612039c30b81f103ea2afc17781c505a2078c1794183803a0c2407384fb087a25041f788191042184c223959f0af2024404d81c302da4b5c079825b04f650fcac3832b03061cd41b481b50f3e1f5c950844b058e089c24786590fbe20144b69239287a2a3c2d542c78cb221c443c923912ea50f42d585c90bfa4f345b6427b823e09be16882ee84b7039c04882ef14720b4c08f8371256a0bca128c0ff0ade2202125cbdd160e5b9c5bf424580c20d9c9ea831905d20b141df423da1ce0d341a7834121ad08ce3618e26844b1fa4b11421f85a2) (ReplayFast.packedGroup 6 0xbbe00a953685db00549ea42eb802a48ca172c01525ad0b7600a94ea85b3005426342cb802a1d2a163c015267509ee00a924484df00544ad4269802a1ae212dc5db0bd207e212cc2bb21ed09468df91d7055a466a126c34d06a2463a122c2450ba1092e62983e916ed091e2458714805300542f785e900da4b5c9288028848b079449b42378c2e1f7211acf7126fe3aaa02dc2e724c900c601882a100b5009601280130042006c4c193b71355089e11283e91345089600e8a2a843f13ec057421d85d602ba00ec01d015d083e46692fd119649dc08e937128024d8a103c69d29bd081631994c683db00541328a0283c736245d241d7a06e469415b917283ab410c24a91ca83a3012443841cf8fbe21ba0e1c2ef015d06deb428684836b36ac6d2844d1b4d06ce17880ae83471ec4046836c833b17e432781b683231f1c92640af99a22e640058c1517320fa466480af198a2e640fe83e9199220644a28cd481b70bd406d80e4831f128c25985f68307060c0c4853f1dc22fca0c4cdcb07d22fba0c1c5490d6615541f48bea820b15242aa8d58820309949f340ff9bde31a207ac0f5239e475c3af91d881eb03d43b4876323b903d617691d081cb3d8c3b3876d2401036e3b2876f23f903360b286891431030e681905525fe40a2057c0c3015e033206ac7df0841033e89182c12029030e40f80c3019a00741f58cc2819b00745cc40c3818619ec20786188187064406d80c2817f180c78e40a78afa1e3200ec81f0039009e333970e803b00746d08026809348e443596fb2bd62832015c1fd285252d2013c02b00920074013824d0e82029a015c01d004e09340248c2d004e007412680491ade029c0fe80bf004e00741268049103200ac33080cf0fbe03546ae8191019a25046258d630b2a147a067c027003a093402488191ae1033600e840b064a4b6c9c8934f148a58aca2740bf804e007412680a72cfe012605380af01b62064015801d004e091c02480bf019a06446138c2f0f6648ec48d86090aaa1cc40828c1f255e3002066c0a7103200740138247019902fe0538819003a009c12380be814f029c00e8027049a2ed2053c0a7018720641c340a7804e030c329801d1032029a061c01d004e2064015824715e62ee45b887df0c0256645db8baf041e2e92015c0270186033c015801d049a1d02015c819003a009c015837b0612039c27d80e5081649ac96d81d5039e0b444b0802881cb206401380cf0186007412684d281ab07f447b8d28819f030c015802701b602bc40c96ff0f6606442de8185003a091c024824d030632e41658b0c81870074013824d176a20641c38653003a009c40c802b014f091c1bd8af30c02566448d92390c02035405340bf80922c32053cb71044a2ee2015c01d004e2064126802b01860eaa015c02b0cce007401382470612039c05f80a710320074013824d06c2029c40c802b003a009c126824700920394067860101fe007418480e709f6091c21c80f481ff32e416e40f58c12166c07a87d706620e644bb40f58f5e199c50e86090b364bac44e94d5070a4ad40bd863b07664912067c01d048e2c32053c8190056199c00e8027048e0c24073824d014e02fe205830705ca09a2053c3df176900ae00e8027049a091c01580af2cfd00ae4a0802b24222f0c5c98b0316f61e941d3818f257500ae015894080fb1ecc44e4027803a0c2440c843d014e109c07f80270202208405f81d70f661ab4067807d0e81033e5da8f3b034e067c07a8189019e005c06e8cbd0bb90626418864d1d51033e3e392f70e163ef491986b10ea2094205fc01d0612206421e80a7084e03fc07a80270202208407384fb017e1e3c06d80ce817f1f1c2cd8609034e1ecc50e86670f5e3cec44e85bd0e2a333c35386a91b1a05c40b387f103aa13f405f40cf9042092a053c0a7019e0074184843d0816009c1f7881910420c3a053c01d0612033c21e840b01fe009c1f788191042029a0c1c655009208dc3ef831303c503fe013801d061210f41f78819104203fc06181b3176903fe00e8309087a102c40c8821019e0d84067801d061210f4205802707de206441080490642039602480e5040d033e4108bb5004e0074184843d081606d2061c07d08ad009e0808027033a06942cd85a301fe185c00e8abf06122064410843d084e1f1c9db81cb28aa0c4411a966d02da030c27186670f5e15a412087550312259444e85b1162a3c5c7e882591e41030e00e83090b0e19dc58a87ed05e5009e40c80ff004e01f44108740804f20845da802701fe040410287df003a296cb6d80f51282185c55f8309087a0fbc40c8821084e1f1c9db81cb28aa3c1c1888079046a00a406785391aaa0bcca1f87ed162a030c35e853a819f03d478381cb276e1f1c30b85f90c9e2afc0c28b8f293a246448d891d0ba622dc91c88d1294a1e7c3ee86fb019e12741ca8bd716ea0d74122402781fe0074184843d1032009c21340ff8c2e007455f8101061210f440c88210816060c0d2819d0346074407f8cdb0386087433081ed1516278c5288a61146e2a520e1c617157e039c27d826f044e15a451c811e81ff069400e8309087a102c30b8abf07de206410e81ed01fe070c4f2856f04b6087a137c4fb038609bc014425b8fbe08a461787df045219541ec897325be19fc61242298caa)))) (q (q (ReplayFast.packedGroup 6 0x3dc44fa821911ae236c42e8847032e0664004966301022e42290ce6f00763e0a0cac2350b3625042ed85e509be12fc26187890329147e3fb8e668a3b00ec72982bf054a398c7208e428a37399c10c8ebe89bf0a0c001801d0b3608d46ad84fb1cce00ec0c384df1ef913ee27084f109f31fdc7e944e18fee39ba11ac2830236122c3fb823489bf058c92742359fa639bc01c86e509e200ec4d08235093b0b8400042838bb60a0c02285e7011a0a02203cec7043239ba141c01d0bb6179426187d70506101c2cd84d91e1612746c14407803a176c2f284c30fae0a0c203845f09b31364763834f1f5d13661a8835b1d61101e14185db0bca12fc2f4923f09b21a2420344d984a6160412744d3976e0be45d544cf8ef61c24743419585c200040ca84c9891608ce71e8ef51dd23a7c05682190465000e31f862f0006144a203c3e900163612075ca830016378a001c4c90aea15dc2bc84e3091609842d085e9070e03ac049923d2dea007412a8e2300020b9c32186410b3616842f285e70bd2176ca7b836306ba0f5c07b80031ee638940198f9c80071b0c00140f79efa3e9c7178033857a03da001c71b080e24ec49f927924e6114c0018033059a0edc70d44078e360074399940315122a0c203800b05f62e22075c01d099215d42bb8579091617942ed825701d63bd426187f70fae3bea075c2571dd2138c130859b0b42011448781ab1de23a7c35f803d08a6234c93c8ba301d628f477a8001059e39d2264c63f0c5e142a263c94116d20fa45804061891e01840bf8989074d12c61618520891f0db42e883a6871f123c1c7854d17e5127e90b8931061d12767748e9f0b523bea247c38f155112368a191130556407223dc7f7228d06ee2f485e50b4206ea23cc5df0bc601da237d3bf173d117e7858bbe83a307f40e894b488af14f49c7444f89c20872223c6512d6511169788cb524910e462f5839082035b7c0804393844e0e4a221c3f117550b6e16d821c817f06f405f40a7861a029a1a2c3451c7500fe01f95ae883f098c20f438b84ca0e2a133c2670f2e09a2002c2a9000910f62a288c08517575c145432f8bda0cba21dcc8f073110e613d84df04d110de3198898841f083c219442982420292213c3e907522bca07bc43101ed104e79c87f71e7d097e320863f04be104a1e8c06503d90a361e8828d20be04cc852428d825a5a5a093c6dd225242b4094901881eb03d413e828d024e400a1f8c3e91dc62ee20f1c42907ce078a07ac0f507e110863d68874863f49e4452831d063e002434b82cc883f02dc0378b9e881f0b941eb428d881e0a3413e441b9bfe380432544139fc23f7c32543058bb60c12207c28d1df10e2e373838a881b072c3e3861717d9102e3e38236880f2ba40058aa486871b3c1a144059a96347c4a68c228807147477343898712101a051c48b01451006aa792a887ff0ac482040d597ca2f7c5f180d517c1049e09681271ff103d609580f487e3418c09a8ee487b3225c1ec82bb22e90f66160889687a344a4839812521590f361e68dd10a9a2ba21e6c5610a922b9a1e5c3e917a50efe1f48b0687731f0ca2b43b388ea4ee21d3c01d03c5063e00e80fe822f2ef41f48d7c81eb0a3483181232101037e00e80df022e208a072c9952782107a06dc0f501b61dac07240df831e15f418680e702d60f3411d83b30dae0efc130867b01be39cc94180a3061e199c03583d9039b135c190858881bf039c18683b3256a070c0c7857d02d60f3411d82430dae112c00e867b08b212cc25184b507721cd40e682d101be18bc32683d10f3e20543cd83a707960fc45da8f530d06246448d927724723c542d58bf887a30984392839287970fa400583e31b5907360c7857d061a039c0b583b308b202440e186d7077e09845cf83ff03990efe025804502d5063e083810b04c20ecc0298b9f031e199c94186d701ce0c3495a83ff038607369ca83bf0e4a0c820c7c2610cf610042d08209039a0c341ec83b301ce191426b92b50dae070ca96887d278e08bc1e883cb065e063a200c2610216041c5cf805307650ffe1b1831b27690f96827943c87bf02343d88366815f4b6c16882ea802b0054057413f827e02ba1c3c387015d0f6e4b080ae87b30f6c05743d392ca02ba011c023015d09fe13f80ae87a3365405743cd92e202ba145c28b015d0f2e6b280ae878f300c057435386a602ba19ac335015d0cc619880ae877f274c05743bd952202ba1dcc5c7015d0ece67980ae875f42e405742ed85da02ba13ac275015d0b9e17380ae81d303a405742e185c202ba171c2e3015d0b4e16980ae81c30384057430d861a02ba179c2f3015d09e613c80ae84ef09dc05742e985d202ba06ec0dd015d038e07180ae85a30b4405743aba99627e21d3c1d32b1d0e765fb83e91bad0e6e91c88de81cf039c05743999dfa00746a4420b84162e7a1c9c3210fb90e462ef85f30be22c521c5c72504d104063e382eb072d005600a8100827f005409f4387802a512a1c2c01529d909fe00a827e86ff00547a2437d802a32fa1bdc0151cc90de600a8e5c86e3005472c4361802a32621a9c0150fa10cd600a84128663005454e432f802a21b2193c0150fdd0c8600a92c2862700541de4311802a3452187c015279d0c2e00a8d0486130054b5f4307802a1c3a178c0152649) (q (ReplayFast.packedGroup 6 0x93c1b4805b083e1bb411c89571d0d016e32186410b3e16842f285e70bd201dc117839707aa0cf2003c0030066388c2cd943904c216841c380e70a0a001400e84e30dae190c2f48301147a01a4049922700be016c12b824f103a001a02dc6430c8218fc317966b1d9a39d476a8ef51dba0a9418140338006166ca1c863f0bce18bc2ed971f05121444257857500665b8c3ee4033800a00742f4923f00650016001801d0b3650e431f862f00b6001202fc5e50bce08d2019c2570b36000ca1c85e50bb613142bb80530b4206ac76a8edd1c123bc474f8ef503b61dac5a14007ad4608e2002d71f2c7a0c5a001c283000a0d8c003803328060a0c00283630066017c321862f00060afc15e82a504be104c3768b2301531fdc71a400380660a0c00e800506c6000c2f380a9193a1cc49ca8ca481530a0c0028363006610c402fc7f71f5d00ce0038f7d050600147d3843106ba00cc2f385e9072a00741b185db0fba1c2c5918e2f057a31a2019c00705060074002835d1efa3e9c7c9843100660a1479c40338bca176c64488bb0985001e1418277003a00141ae8363009e000c24582610c8619042f385e905ce0b8400083d7000e00cc1ca802d1f4e3e4c7338f39076e0dcc6c98c7f030e0aac25d8e2e8067166c2d085e50bb61bb47438cb10efa0c5c64484bf02ca51540d5402d8fee3f4c0048e6e800f17942ed84bd0986058c00e924e800b0a0c00e80070bd2017c91f800506be0cfc3218641015200b4944800107ae3da47558f651c2e289c1db8b55163a0fa41cf8033068902a62f4805f247e001400180a905c23da47558f711efa392c51384f104322bf2054c6430506007400385e900be48fc2ed85e5097e00141af864100020f5c05484c902ca504a054cf691d563d947258a27076e086457c4063876e086401d405f800a0a0c003835f067e000c245801d00be0004170802d1ed23aac7b88f651efa392c10c803509e21b945c68bdf11ae0ea442e968c80bf122c1418007000a0d7c19f800304c2190c320859304ba0b141eb80a9251228f47b48eab1bf63dc47b28f7d1d0a05d401e8441076e1b0c05896991126229c939882912260c8c22a845300c6017c1ba87910b4e1694272956f042a00ea054c6410c860b141eb801d067e122c0e180a91c9e394c6fc8e391cb6399c1db803d00760fa410a8da7046613a427280f102be0882078c0790b265404520884e8077007401d40a98c86190416283d7003a0cfc05680a91d723f2c7ce8f8d043200d438d83b7059a2f545c3889307521a52054c6430c820b141eb801d067e00e4004851b1d7e3e9c7c983b700772f545c383a9073e5a34019c31f10b1002601c84f113421b92002c283000e0d7c19f848b04c2190c32085a1001200cc00083d7007628f40cb800509760a0c000801d06be000c05483b71f1a3e4c7448f8f1f0e13a4096843115c902a614182f5003a1904321835f07ae000c69784311f3a3e7cac88fa709d22b7a002c01d000a3af47588eaf076e03c2002c261147a02a407c8f8d1f223e4c79586bf0e361dac00240f9803a17942f385e90bb60edc07c8e9501e23a3207cc3b7003a520c44988a71116244c07c80f1050e3cb207ccfa306e63cd2054c01d04c228f402285a10bca01a47268b9f03b203e47e48fa31f223a54220803d08620edc0548adc81f3007407c8f8708620d5207cc01d0bca179c2f485db076e08840788f9d1d1a110401e80a881e310c415f8c8a815305d4054801d04ba520c44988a710b620a4489968d01f203ec1b783e9188636a49d98998807719043218283000e0d7c01983d70002002401d859b0bce17a47278e531c720edc218801d1b562f54645818d0a3a0afc5aa83951cc6024c451403380120a0c01d80070daa00b47298e391cce396c01e848b0b3e17942ed86c3006612f472f838b09d239ac22988d511b100ce00e84310976398c3b582bf1d162e242c1857f194638f4005825480130a0c01d86430c8218fc2f4862f247e00240168e531c72106c15e843103b6007458f40098c82190c141800706be0f5c00085e9247e00ec31f862f0012393c7298e3908360edc15e81db16390026141800104ea00743208643000e0d7c1eb85e9247e176c2f284bf09861b5400182610b42133c0048033016e107c5cf805701e2065415e843103322c7c0ed8ebe832b00747968f87054e0edc0ca8ab283330af42188ca50e623732078ce1b1c5e387470883b7054a0dcc2cb40338506001c2ed85e5097e17a491f86410c860d7c1eb800900660074a09403380020074320864307ae39d47048ed902520edc1104009803a056c70480331db9001e07880071f06007476385e9001238d491f8faf057a076c2188b1e832b322c17e8c96801303c40038fd3001200b40008f831fde1b0c763803d0916098451e8e9d059e224c93c92731136114c2748fdd09763f9c3b58faf057e4b3a078c2e70011001e00387f71ef9001e00387f7023500b600180f0800f002414182610b36168400e8e2304ee06540cb8acd005a066425d8006846b1be474341998c8218fc2cf85e50bb612f418387790e55065e04882ec832b00742cd85e50bb6130c25f84cf005a2b340ad87f71de900b601682f705f6375a016cca105fa32ea004c2830916137c11a81951e36148428f8521067e166c01d802d1d56) (ReplayFast.packedGroup 6 0xbac58a44078c265b22202c2632ad20bac54f43f5803a350a001c59b00064a0a1adc3f522060d6c86043f586b20d5c86a42ed973e0b9417682d101910f8600e93ca8137026c19c43d992f6063a1e6c2ab057a465a1d5c4c106710e7600e8404872f4d4419c439589aa514c19c43918cca22421c7c977031d0dd680090ab092a42ba1b8d5ad01fd0d5600e8f0d1a5d034e00e80d286a70074564433d815e0c941e48f3706620d4a057c0af24d50ce66f38338867719cca5a81d110e21fcc4444339803a34fa12bc01d04ad0cd61d4818e863f17941c843178cc223a447d83aa81d7063407540ff803a03fa183c041008a0bca182c01d106d0c0e00e8d1e8603072441642cd838a066c0fb42c5803a39fa160c01d17550abe15782a7058246a2157d1cf055e465a151d1e923de13c44d3428989aa374a143c3f51c6d0a0e14181b2850b1e04b51428381ce0962133d64f04d1097ea9996ff2a3d096e20c837084670b4c119809e84b3007418b4235891616ea119c6cd04cd08866b1853f1ab900b645888ef005906c60e48ebb03ed04d682e8135232500ee01d81b082370f6408d41b1aa2e06c4151902683630aec4c941a9a282096480a40d389a62e0205bc30f1f59009e0d480270361001e02080b7000d00e601c892724ea034a06fc25301be095a10ac2531271076e79b8268836b52bc1394199867a0ce41688275173d065e8fe91ab217646cc38f82ab259906561958b9e830f061c1598410830f46fc15b917a827350e49a89282826b0a848d7412d934e13ac27691ea8077545c15c803a8237412c3c9902681ff351c0058baa81fb1b0c278873324f6035a07dc2a1209903e600b80192aa60cea07bc2c7102503c61c783e907990316062925281d7034432f895923da113427a40cd80ea01ccb999568815b0984132821c815310c4a0b40a592a22572046c23d06ca0e9a045cdc901fa314a031c2af21e1017eb7a85f5046d016e318972e807b403c16190fc80770ab41619022806b0b6c019c725043900b61f083eb17a9001e0328b9e800b185c3e381cb2dea4edc192937319f2011403483348003166c000894105ce00042cd8003250618fc31785131ab6001c0168033000a0e7401a8305098e1a243989548806b18bc002859b00064a0c000863f0a26356c0038163014a033498440058b36000c9418001005a18fc31785131ab6001cae0804f0b36000c94180010c7e18bc2898d5b000e00140b2859b00064a0c000802d062d00ce2f485db0bca179c31b80030b364a0c000863f0c5e144c6ad8007005a164404585870a6e09842cf808d0596208a016c59b0c7e18bc2898d5b0f16001e0c38e5b1cce13a472f40058b36168412d81aa8003166c2d08001000a001c000859b00064a0c31f862f005a0d7c173851300661fdc737840700be3f4a019c01d0b36000c941835f064a1fdc7378faf080e3f4c278805a805b166c016831b000100b626c83a6800f00042cd80032506001c18d811a800f166c2d08005809e0d740d8400180020b9c24e8f931f4e399c2cd800325063f2c31f862f0a26190c32085e5058a0edc1eb801d036a10ac7dd8ef5019a28840c385311fae36bc6da84910a8a3f7c3c38db6800318fc317859b00064a0c1738513000e0014b7184e109f25b8c320864324e20f5c0168000800b49c400086410c860f5c31f862f0b36000c9418513000a00cc01e8e5a806700742cd8003250600cc02f8eb91f1a3e7401a803a80bf00742788bdf07ba2f62019c59b00064a0c1f482191d723abc1db81b4800b001436a833f29e500b601c84f100bd001e003863f0c5e166c001928305ce144c01996e30b36000c94186430c820b8400083d7005a114422684e100bf02b400e813925ea20f493c9699076e1fdc7cb4033adc6166c001928309f1001e31f862f0b36000c94182e70a26190c3208033000a1b5475a8203067e00041eb80071cb63ae47c68f9d006a018a01dc3b70075001e00e803d09e2179c2f4839500be3ac47c38219000d017e02d83e90432366475283731d5d016e5c68bdf073e2f3201ec01d0b36394c71c8e4f007a0edc0da83e9007500ce31f862f0b36000c94182e70a26190c320830505c200041eb80331cb6394c71c8e4f08360edc0ed87f480670b9c31f862f0b36000c9418513000a1e7c321864105c20f5c00085e70bd20e54019805b1d7238940ed8f9c80b70b84000801d09e200242cd805b171a2f7c5e68087073e387202dc3e91ac206346cc9049193900ce317801d060a18fc2cd80032506144c01984f115fa0fa45b240339f1a38947998f9d076e0aac58e40058c5e190c2cd80032506190431f851305c200041eb800509f61fdc2038f97000f0edc5ec40058b36146c7c9811b076e2f6a001c00500060074029859b2872190c320863f0b4218bc019850501ce001ca99805b00be06ac12b966b1d3e382476a8edd026a076c15e8a9880bf016c001859b000e54cc0198e23287209840738005256a007436b86430c8217a42ed830503f25b8c1ae825507ae03dca0180a901e21bb4743877901d5016e001859b000e54cc0198e23287209842d0838701ce141400292b5003a014c36b86430c8220749a887d700b60c141ae83d701ee500c054805f01e3104c15380fe80bf168420f86ed1d0e205c415405b8c86166c2d085e90356))) (q (ReplayFast.packedGroup 6 0x662078c18301e1160680283aa80c701e4031441b8d6e106a057d5d7015d096e106825a846708cc92a41d18ce60742072c20901c90d3e2fc834e893f099424f40bf801602fa24bc62f092d122e02685828807007420140a189160282262c48b0b1d11ae245846a88e3122c238446d891611b219cc4c5067112f625e8338897f12fc19c446188c20ce22b1c563067115b62b68338895b12b419c44af895e0ce222cc4590671117622e83388af315e419c456f8ade0ce204bc0970671129e25383388947128c19c44a189420ce228fc7130671146e384833888b7116c19c45118e160ce2254c4a9067113ee3888338894b129419c44b5896a0ce225dc4bb067112ae2558338897312e419c44b389660ce2048c0910671024e04983388133026419c44f58c0e0ce2240c481067111fe23f833889d7184c19c44e589ea0fa45e644d389a60fa457b44cf89d60fa457f445789ca0fa45e743cb89f60fa45f843bf877e133a1d0c3cb0a210ca628d83e913710bfe28f83e91349060e0c18c6a85db1b249d842cb85fe58aa15ad6210c0206f41d0929e844b1e1415a40bf8b7e02fc0d293c70c160fa42c0867d073a14942298303038208942cd8a0f2e7e32ccb7787c3102a0e643d589970b76095431881b10aaa20ec17640bf8b020fa41818453073a1fac194818f07d2115491d891d25fa246c473936507de089432a80bf255e0ce40c293a10b761ecc40a89b118b64a041cc82cb08961cc422b831c8b03171c1f4822503fa19542e4881508a239441f785bf0c121f1c19280af0b021ecc1ef934712424e0a2e4c67d0992105c2df45c787d2114a2dac2cd173d15ae5f684e11629074e33181d310610e6e2f2957483b7191426d81da83a7074c3e3860f0ad64e1c317863f1122514c9119559073516063898f3a842f0ce42c0835283af1cc429f84cb0cbe1f7c6c88a43042e5ce207dc1d701f640b4155918681f70a7c07d40cd819a0a5a2bfc57f067116a655185be8aeb15d419c40db8f1a036a07ac0f502d705ac1a9431986320e622cbc6790f9a17da260d0130c5204c483644978c7e000c2854493879a46ea1a4c4c10672124c24b8349207d125e24884972079124e26084930671164e2a983988927473c82084932391160e28288b88aef15dc8b782ab230115de15b82a12341154e37e818e89f3151418e43cf8a9a15641e783e909f114662ae8553031111e623c88030fb91386212832508450e6e117822d0b6900ae0c6865b296a00ac43880cb073510f621e818e8987071cb6d921f2592010c1c244b18ad60ce2124c24906a5125630a8338887709843688707061104feaeb813e87ff0fa42cb84cf2e6a13ea1e7c5590a9a2faa1dbc7d7076b063c08dc11b0962225c1ff902a87131bac373853481b7036c1cc436fa142440428c831c86a3189419c434f8c9e4f620eac1d523ad0d268e38495239d0c8e19c9225063b2ec41f483f4863310ec1f485928443130c19c4105820a0882167c4e107d22fca164c57706710a3617e85a884bb05b41468352841726c4264416782ce23ac1a941758bc60bac92f41398862450a08bc583067102c6224820a80af21fc09c402f85ce02c41d382e700ae00bc83d405784ea0b84173907d21321c6c02b831d0591015e17382e120fa42641db85c7210900be17382e120fa4264017908f076a015c84280b10b9209d43fb81172cde4272058c0b106a24272058d6e320ce0d3c8454057a13241f484783b506320b3c1e7811706960d2484e96e320cd00be17382e120fa426402b9085076e00bc449891080af0e2413a85c8805f229c12e87f7213a5b8c833834902ea244c191836f0d3222ec14882931ffe419402b802f016220a2167c3b7067e0b3c44988a70fee42741b1908b295a419a167cca9059e426caac90648b930b9c84c85c78e021fdc84e43738556063a1a8c35121150c7644988a7067e1fdc84e835f06c64214845906702ea0dcc18e441d8c2e10742fb45c588623e7a2e1d22f067106763f087a1033911f623e83388b7f0fac1d345bd8c1a0ce2053c97d014e1c0a274c4e907d22de2276c0451646274434e85250501136657e83e909b10a8e5fa83e909d904b609682a28b773bfc2634429891610a22d7c1a1173d05de11f959a803b00740bb4287803a0a1a2d5c01d1c15037e00e80de880700742014215803a08522d4c01d0d21022e00e808a81e300740784445803a111222fc01d08bd035600e80d481cb0074072424b803a092a08bc01d022d169e00e89be831300740c44183803a060a221c01d0885169600e8d9c8b2f007462b4593803a28d22c8c01d0d81161e00e8dea805b00740164059803a0162138c01d04e10fde00e83f6883b007420e453b803a4f2229bc01d181114ae00e8eda8a4b00747224523803a38b2290c01d1921095600e82548a3f0074516451d803a28a228dc01d14f1094e00e8252849f00741274511803a367a27dc01d1b9d13e600e8dc889eb00746cc44ed803a3752275c01d16cd13a600e8c5489cb00746cd44e1803a374226fc01d1bb1136600e8b6489a700745a844cf803a2daa264c01d1045108e00e8422898f00746a0449d803a351a22ac01d166d114e00e8c22884b00742124451803a352a220c87d04fd03ae2a980ea88370cb42074413922e063a031d5150576018a208c7c7064a) (q (ReplayFast.packedGroup 6 0x48c0c7804522b63bb489f82ad221e32c4034915d0eba0e6418680a1013a12cc06c412380fe0b9c8399019024642b489f814b22b20b0c0c7414ba0a60dcc88740fd82de43ec0a580fd203241cc09190ad031e0a8415d910f20a64562018c031221d048e079812302d103f607e816f02960bcc8ad907321f600dc3ad8259029242b412e8883108a1cc4b30425d82de43ec362814b20e600dc1398225869a44fa0b7c2e100fd03f60a580fd04ba0b840a580fd04ba0e643c38167a2b243ec0c782b9227d03f61cc816722520c341708787031e456487d80c1286e0aec03782912032045492480fc82cf0bd403f414b85c601fe0c7804b80fe012c0a582a7057a442a0a5c07f0096441c155912280ff01fc05281330732052c0b3821d03861b4411281570dbe05bc17d80671daa1342112c2a5014a1f5c11242a58096444c89682a5228508960998399009608943fb9130844b1db488782a5227d059e02583fc8297404c025814a8267012c0999013029740441529014826701fc05280ad043a0ef418386d10a4a04cc3bc851f0fb61f5438380a31d0e3aea099c0a500fe0ef4292821d0da20c1c0e180ad0ef2147c3ed87d50e0e5b6c7438ebb014217aa097d58b06a901fe02580a5029601fc7118167025e404c80e813315da0aa480f41339fea404c0b88133203104be0a580a5009601fc7118167044a441c835812f02e2444c576911505531d84131c7850731089615582a7224505e6260817082eb05d415082a721e505d6025971d220d052e0a5817902ea4d8487b419b817630320bcc14b02ea012c8854175809605d488382b121e105d6152829f21e5052e025816f02963b3476a82a51db905be3ed80a482970294b3b8525008a012c0b7817502962e6c1ae8cf88297029402296770da214940b781750296066c12386a90dd2363475d81e7030605e20cdc0a51c460114b3b852502de05d40a583d10f0a09720bac0a501461f5475d416f814a59dc2928e23008a1b4425d825d07a205d40bd816e82eb0294b3b80451c4612ec12e83d102ea06040bcc7d706d105d605296770a4a1b440b7c0a50a3e13420a5c19b038a07d2025c0a51166012a03ac47b2285012e05286ed258202940b3812700ea052c3c288b50da2012c3768399048e0bec275856f01ba1494131816f0faa05d20a5c0a500ea052c0bc81271daa3b5c3c28ed280eb0294376807521e6448c15b8b23202505e682980a480eb01d410e417582ea12da0b7ce09057a3b7203ac2f302de029482986ed19122c8c14b840305b6049c03980750d3e08949368e0905663b220b7c0a50dda2c8c829812702de0bec112839882df029482986ed1646049c16980e7044a0e640b785bb0d9a1cc40c382d682df1bb45918e710b3e383c73e4127824e05ba0a5c8b3014903f618a82de819f15cc1cc40a58296033c89591230586404c07e80a48297052c79291410552442a0a5d12b0932448a07ec0cf2cae0114034809d0142125476a80d99176072c27640a5819e44ac89182c320260ab48838069128e1d3c067912b22460b0c80982ad220e01a4b2b894701b6055c836912d225e1c641cc857d083a551489380fd09e208640c481790fee02fc05240cfacae18f425c82bf05521dac067910b00d210244a3839901b645140a581570afa1c64853906f2a8a44f407e83e901b11026b2b84b9057e033c02282a9221601a476e8edf013a028424a840909720afc154910b1646033a25cc63d2cae450421882bd054a406c8888069052e0114379874f01b645841cc84b90296055c2be90af20ea551406c915489731bcc06d80691de23bcc04e80a10972102620481cb117518f68a182bf22bd18ee073830d0afa094c0b8463988fa15bc25f46378a3e0e62316c5110b9518a623e856d28f918962de85750d15187626a81208c37011c236458f8b7a163a30cc21710fd18569bc81a724c2538c23080548c2701a4050460d8f0e0962303c78b04b118063e18337095207ba1c0d439070222e22fdc47d0ade14d223ac4750671126e24d85f5810e063a2f7c117075517b608b83988bd703745cf45e981ce05c22f1c2192121177640e8398820f041c5cf45db8da611c22ecc4810bed175e13b845b0db1175640a83988ba7039c28745cd8ada11f425e45cb88fe12f22e4c47d0a69163e10b868a8b1b13ac23e83388b170ce494c84be824311f429840a1824202822c2c1210b15160e0908ec2898b0484262409d824202721a9c1210b190466090811884ab048412a42598242096212bc12104ad093e090824e82e305c41a9416982d20d4a0b6c16d06a505be0b783528af315e41a9456f8ade0d4a04bc09706a5045e08b8352812302441a9409b81360d4a073c0e706a515f62be83528af715ec1a945698ad20d4a2b9c57306a515c62b88352829f053c1a9415b82b60d4a0b2c16506a505660ac8352828305041a9415182a20d4a0aec15d06a5050e0a18352829b05341a9415f82be0d4a20ec58506a5052e0a5835282c305841a9416382c60d4a0aac15506a5055e0ab83528487090c1a9410b82160d4a086c10d06a5043e0878352820f041c1a940dd81ba0d4a071c0e306a5054e0a98352811f023c1a9423b84760d4a04ac09506a504260848352828f051c1a9414982920d4a186c30d06a5066632e941a803b007420e418384ca) (ReplayFast.packedGroup 6 0x166c4908463041a002c3078665044e0a9c2b284d505ba0c9a0f0c00b057a0c540df83e9057e0c8c22582b3031a17f45068905106a0c0c0f0818e86870e1430e4323857a0ac4106800b0aea16f43168665040a142c74784d7061213ec2eb431588b23dfa15fc3e913590af615e83e90f6626b215ec79f001615d42de81bf07d2165440b87d7056606344fc85fd11f6241441a830308a206f43df867103ba241c03c84748577027419c42b384520aae1f48454855306fc0e082290016199431283910aca0a9e00583e908aa0c0c18e881707d218842284229801608fc0e0875b031e087e12c804a8437024c5cf40138042004c606821e8383177400541bfa4de0ac20cec75b04b106660d08275076e0db20c9c1c9011e487a09bd6db173e068404a81f08267026c153411d8392176205fc133031d002e1f4849d03320fa400584550c2e0fa424e80ff08a607f405f84c714de0e9c09b921112320474005845503260c0c1ce942f28f60d541f793c70fd6067412a808f012a09fa0cec1fd14de0e9c9088919023a0fa4181942f06aa51ec1f787eb102a0e644d88735043606740df81c084374f1c32a804304fe023c0498383031d06fe3e187eb278e0fbc29293090362086413f89510f3e06fa0e0c3e90606149471e956920d60ddc837419d94de0e9c9088919023a50bc1aa93c7123621ac11380cb0e2e06141c380672591064e1f4849d01fe114c09b9211123621ac00584550326032c1828af10e2d064e1f4849d01fe02fc2638a6f074e04dc908891b247217e432a800b08aa064c12a8b9b030a25442d683e30f3e112c1aa8ba1111e13220c9c09b011e02540c78193033a012c18681630732156c018419d82c2143a0c9c5a308e254cc3698400826f0fa407f849d24222464005845508a604dc12a8193033a114499c9357060506762fc81fd044e0fa440a935707320c0c1f58a3128f60e9c1aa83ef2be6487c3f5802303e207242d7419387d2002c30b8454826f0fa400584550c2e0fa424e80ff08a6002c22a80bf098e04dc32a819307d6039c1d3819d08a20e74a3787df04520d541f78f4c833b0fa424e80ff07d60e9c908891f129e114c0fe800b08aa20543e18399033a25441f1879f0fee0d5419b84170fd61bec1818a650ee1067600583e908aa20541cc82cd01fe12749088919023a114c0fe8655030a4decb7a8303031e0724a17947b06aa0fbc10c87eb136209fc39a827507da12220c9c57901ce143c1f483eb074e484448c811d08a607f4113844b08ba116c1a783e5030a1e7c9bd805f2dea0c0c1ce8511059a0724a17947b0fce2e7c1aa83ef004504de0c98495026d064e2d1855b0a860e6418e830d07d6039c1d3973105e60f6c36b8470826f064c2258136832714e42e941378a7217e41f4834f030a4dec18181c120724f7c22880f30c3a0c7440a8549073102fe00583e908aa127405f85390aae15542a7853d01360e6424a831d08fa147c19c40bf831e04dc03c83e9093a195407f8685123648e4435845303fa19b40058455017e26b42fc819d092a064c10d89510b5a139c3f989bc83270fa405f89ad0bf2114c0c2821926f60c0c81c81930baa11420cec6550d0a246c91c88e72882113432b82190fee13da09bc3e9093a195407f8685124a215409b825515960bd4025413787d2127432a8685123648e409b80bf135a17e40ce904701de09f48148347156a0e9a0cec3e9093a03fc0058455017e26b401884e301360c1430d9441089a178a09bc3e9093a195409b8399022e15cc18e941d089a066605f89ac826f0fa424e80ff08a602fc09b89ad03271954342891b10d61c5c0c988e70e62067427b86f50f4e066209bc6550d0a246c91c891903fa19b41f48219017e26b42ca85f912a216b427387f31191002e1f481d9058a002c32a923b04a6246408e818f0096114c6ef80f305520e6412c82ab098e1554018816302ba0acc09b82191fe90ace0ec82c50016094c91d8919023a063c1f484531bbe03cc15483990096096415584c70aaa06e40fe82f5123e253c48d923910d60acc4d68a0d2df62cac27882c30eed0ace16280bf817e0ac61f1835485570fa400584531bbe03cc07382ab00f2021c2bc816885570fa40058453075a0e9c0dc923b123a4bf432a81371e1e0614b7f89ac85530fa4005845303fa012c17a830d0f020204aa08ad1063a523c26342a78af217a2002c00506a9010629c829f00820c8a150c29f054e1574167948f0a31010629c8041054202840358534854f14e419142a58a960a7c40e82c48543157440e82ce853f0e64141c5390abe17242a6831c81b30f7406c42738aba0b3a12ec47f06710896373824681fb091c37586e7277900fe2ae82c4806344fc018887b24f209740c780fd001243ec88f82b9053e45648878cb120a6457445f90ac8063002487d803122a6089401f425d831e002487d9019056e44fa0b7c391099103661f182c08063002407e80d9043a1e1c01880fd00120a0a018c0d90d9e03f400490fb1dda3bbca8f9019043a06cc8ad804d1c7e1e1c73e82590061059e27583388247120475d833881b3059c004c07f1dde0b9c091800922b259dc06c875b0296143c21a85ba82970d0c12f40d98012456403f80698f0e0e62004c07f031e456c173907301fa447c034915300121bf428a406980fe))))) (q (q (q (ReplayFast.packedGroup 6 0x11443ce81df129a005418e8303043a11f40e584971da103ae04c821a81a317cc0f483388117534414c80930671010e005881d015e002c0c7804b0d1202bc0c7804b0732010c00580490b7a00ac1f480eb013207ac045847d0b520e0425e80d1023d022e02180af031e012c07581eb00f20e6401582fb00ba0fa41e790e3043242046f290b3011600ac02e831d109a171a08fc3990056063c17d80af1eea012c02180eb0016012433a84a90faa07ba075c3990086002c02485bd01d6050c1cc8043005602bc009800b009216f423e8339097e1b3c0b98269023e16a4a1c4173801601242de847d0672010c015805d0cea1ba437383890a5e18fc26e811d0229050e021800b009216f4166802b015e004c35086a90d5e10840a1847d01c612fc13a805106124dec4ea41438016010c1cc80490b7a03aa08fc043015e002c02485bd006603ac23e95cc81d700ac02e83e908a6131c18e8ced107223e2068c559098d02be005881d04b200aa024c05d07d20124229404380860aaa024c0430092002c40b860f0056017433a83e908aa0c0c0e587c70ad620740c7800b073209642af82fb00961a247ba40498016205c1f4894d08a1010e01581d90086138c02480eb07d2017422980490056010c068865f001607f40dc973d030a218c98d40498056010c068865f09c601740ec824f0016012418e88170a82132c018857f07320ffc26687df148623a2024c81d09620e642ac8030808700ac02e81d9049e002c1f4860f008616ec40e959d07320c74229800b0056205c1f481fd087e077c0c2818d2e7a137a021c02b00ba0764127800b07d20e5c263402b87d2010c263800b0bba002c024802b02e624a41f484508093010c6b0800b005619bc024824900ba0fa440b845308aa131c4d6845103fa132c19d85950bfa1f7c290862b07de0a1c19288ff015e09d455a40438016205c0058049049200ac40e8143034e0e642a280e70af6145c02e87550632425c10c8d4f033e5434a85811f02d6010c051419f80160124124802b103a050c0cf81a78732145c1f482f508aa0c6421e419f80165cf40c2807d089600ac0a18477103a0e642a28049049201740cf807907d2114c22a81b90c06219c0ee419f80fa112c005802b028611dc40e83990a8a039c2bd8049049201741f4816b01e6114c22a81b911ea180c468849a8287002c40e839900560124124805d02e6050c1aa83e908a611540fd8450828705cc0a1800b0cca16f4073881d0af600ac28b8049049201741f4819f0896117422c845308aa0c6422889ad167e283418188fb2c760fbc057419f897e280428683ab08fe191c26b84fb03173a3c18441438016039c2bd802b0a2e01240af850f096a205c005881d01db1d5406d402b8016012412483e908aa01741f4817300560c74229800b0ae20f8c1aa973d034e18142cd867507d2089c228894d06060c94208831f02123baa071c5bd08fa162a015c1730092017400583e908a60c744d681b90ae200ac079814727c221c4439923925fa2834787844b0bea01ee2de86388057002c40e83e900ba114c0fe845107c61f7c4a28355060601ec1f781d1098e199426a802a80f70c9496d8a45085d012600580490af60fa4263800b0092107410b857100f6002a024c05d00160fa443f818b08a6131c4d6804901da0e64071858f012e026c048863308aa0cec1f183ef08820d52071c551006101261f4800b10fe26b42ca805d08a607f4339818b098e089c6b08817103a11441cc87df1b220c74071816901e60424086813708aa012443893e081c70fa402e845303fa002c43f89ad0b2a062c6b08817103a0e6422884c70fbe364418e87310c1e1a2c31880e3028614c46f8847d105611b41364143828601fa0c5c391001503b640e800a80f7205c18e839907d203b202ec00b00ba0fa403d857b083a085c2b88399102e0c7426380ed8b9e114203dc05d00f6002c121887f057d01ee02e807b001616543078817103a020c18e839907d2131c0eb84508107090c3458631021e14c42f98a7480f7002c121857b0721017607683e9098e07040b9805d0016020c2de80ed07c60d5415f86630c2a062c0cf807b0c8a002c1f4822708a224a418e84b108fa0e14298407b8016198c2cd820d0e6203442ac867507d2192c2288929063a12c426e807a83175cf4005407b981a425202ec0ed0b76020c0e081bf07d20acc17f851d060606f40b984510f7e19c42fe818d01a2156432d85950e621f7c48187a10f46017431381ff04020c5c2669277120e23b4a0586e125fa1cdc03d8f0e80bb1f7c33885fd0cb61654b7d804910d221844b6885711923c3c02e940a82e7205c005408381da08a404180eb87d211544d680eb098d020e041879f0382157c0768229037e002c302866325d23dfc0c2844b07d2115418184c7037a501c6c7408381da070404183e9098e157c398800b0f6647fc3449166810703b411481bf1ac2020a076c1e1001605cc3308229037e03b4b9e808387d211544d6818d010503b60df82290cc207840b9818507c60d54153808387d2115418189ad010603b20b9c1c104520aa40f0818b030a063c3fb855f07d20bec37e80850eee254c0b988e129ba4c6c22a418b8016157c0c7842905f61bf404287f70eee254c429813d0432062a153c1c10016183c0f08229037e) (ReplayFast.packedGroup 6 0x63401480af0a4a000c1308255041a3a040e182d305a22e7c04885032b4102462928261012202fe1908eba8123024411780f48123071c1068e5503ed00260148009031e024440e80c6812300240488029015e149402986d7000609840c780a3017e031c3328397037e4d7c127820d2696192c26b850101ea04641908826818f095c02540bf8aea0172051c399031e0bec02986d708e2021482187b3208900260488029015e0b9c1708259103a014c36b8257001211c4333960b0f1606e40d340098f02593c13082c91d4200241eb878706be0cb4192826904ba0b5c2f0812b02620a4482f4091805202bc2928053000610a404e84af096a12cc03380650246024417382e11d420f541eb832504b2207412b880f0a7502460148429095e014c04e80650c3a12d400b807904c202441cc818f05f6028c12d83190eaa0a7c8e940a38146093c1cb40a39cda02940c7409184c220740488e6d017d024612b80b680530244068830d0052051c03f40298052039c029809101a20c340e182d10afa2074057826102e2028c5cf859110f9028e014809101a22074085863a805302bc073809101a22074186857d00a6070c01482d31d42149436b800304c2026c0c693c7026607b411d8071104e0ce4163851b062609a43cc85368053014c36b826108e2199c051818d278e06941e8802903ed028e05181710b22094c43e822d02160dfa051c06501450246057852500a61b5c0018261031e02442bc850309fa15ec11c84710c96083417280c704a61ecc043c2d7010e07ea063c0530dae06340e492288123039c029826101da05b40b58091103a3a840e180c705a2094c12d80de81db039c057852500a61b5c130830d05c2024475083d507ae06540b4832501da1994333847109020734129841901bd073602986d700060732076cea107ae0c94196826100a6065429286d700060d8424380ed039b0634b4040ed9d4205a407680df048614aa076d255102e094a068c09101ce02bc06881cd1d4202bc04881cd040605349e386d700a606340738525000609840e182d303da03b416388268407039c0b882e11d420f5c1ae81f0839b4f1c36b8053031a09842bc8503029e11c401481a503e503460c780d102a2053c02540d181ce3a840684107864217da068c091015e014c001826101a203b40e683d5081e0cac08384e0839b039c17082d103da05c443e80df045e22f2076c52500a61b5c0018261021601b4086852b05c20b4c0768d270611034604880e7015e149402986d700060984068810b00da01bc03881cd05c20b4c0b882c704a606fc2fb41cd831e0e640e183d507ae05341af81cc81a3166400180af031e0244073839900a6098406881c307aa103c0a6835f0526073624680090ebe204431140d181ce0b8416881ed02e20cac43e809f117a1642048c18f012205240a3804a818f039c057852500a61b5c001826101364f1c047847104fe2e7c0ca8667018e0fca048c525015e034407382390566052c02986d704c202440ca820305a2036c5cf881110f90656207961903290246292800300a61b5c130809100ce01ac2388667039a192a11cc16102c601fa068c18f01a205840b1804a81a30acc0738525029609840018053015e08e433382b101a203b2159c0e71d410ac62b4934b09aa4a5c172423981ce02bc02986d704c211c4a99857901220b9406880ed15261322068c0e704c2057c0a482e10a56586405b40af815e034407385791d4d034636b826104f602bc23f852500a6000c11c80d1103a146c75382e701c2036c377840702460de419c809d070e0954b6d40d184721b5c130827b015e11fc32486330a4a014c00182b1072e16f41978511024617dc06882ba85631fac26442a98ac215341674239815e1fac1648575099102be324863300a61b5c1308471031e08e4154881d05de0acc04281b904fa1ecc2e080ae85531b5c029847104721fac3d984c9031e0e6415480850abe4eac34482d68557411482142a981ce15ec75342398dae014c23887eb056208e41af835d08e6132211cc6490dae014c238818f00061fac130827b05620e6437e85250556080c16883c901a60aa403380650472349c10d91c485630ac4159c0e70afa3a9a155c6d700a611c415582b1ae7e10a2155c0e70556058c0e142ab81ce3a9a154c0a3173e2cf49d242a7892a16f412942878f160e62139c827022909b617b817284531de41cc402180420462005c00b1d5900e6005803881a7002c06940d580160352012c00b0049086e00584428433002c1a242018016161a0ffc00b147d035e00580d683fb002c5d341fb80162bca0f4c00b177107860058bfc83bf002c5d941dd80162dc20ebc7d70075074628f856d0b1907060368114804f05fc01341bf8b7a181423841bd8016117c1f382c08373151c13941a784ae00c20cfc25905e5063624a860b08e1050e0a18989053a1d1a0b9c00b0581050e8ed834b236d047e12c81c2815f1e2c02ec25700fd012686d90ef06ae464a005c00b0b7d010e30e831c80573dd47be875f1f01002e024800b0b7a010c33286250aea00ac02e824f015e03441f4845303fa20741cc881708a20ac40ef894d063a0c0c55b87c7264d02be1f4805d08a607f401580490016010c3328625049e15d440e8399015e19d41f18355102e1f5c3ea851109f6)) (q (ReplayFast.packedGroup 6 0x1cc057878b0b260b7c34f86a71c7e11c412396ff00920e9a057c0730006003c00f8105073202bc06e81b305a2063c37e812b074e012436793a90fae5134238412b81aa0db2024c33f0092499c11e4123a0ea43f48af90cf06ae07fa057c10504b202ba066c78b07a501ce06680730006048c28281b305a200a207dc31901f5048e066807300a20204001846d1c7e4ea42cd85b30d3a04142c18aab0cee037407882f2820b000c08280dd061a0bca066c0510a0616e42364073810201cc06680f5815e1e2c2c140cd80a201cc71f869d08da16cc9d480810006033418682f302ae0ed2066c59b155619dc078859b05e6055c066841281e30e640b1818f0dfa0334a8a4073846a014407880810006141427e83d303660994303857d02c6054429184c90fd601cc172846e80e713243e187eb04ca014403981bb08f20fcc9fc86cf077251241c5407380e6487c79e878281e3000c028808101e203d428281b304ca0b7c3ab869f0e4e11c42cd8123098a4d2c0be8213173e0e146e3412381e204163c580ae81eb38fc6068e15036502be00183d3015d03c6028800301e214140ae8e3f1c2a0872078c051046a020400182f303660bd40b1830d05be063c1cc869f0d4e1bf423882470b3616cc29180cd026a1e3c3fb87f92c6d020604085dc815f0bcc10e804d033502063ad8081015e09642bd40d58f66176a068c0c10177019408c40af81020bd429c8003089602bc0268051017615c40a8818f0dfa16ec398865d0eee252c473896309e65064265879f07ea11cc1f3846b01121aec05c40bb833a0202057c0810eb609640018e3f015e05cc1f386d30d764ea4040807502a2063c37e80b90fee458a05cd0992322002c85f40af9c7e1b4c23686630b364ea404082f50eb619d429c844b019605740a28585181a02e405784c70e6213dc473894b0aa61dda057c6050eb60f741aa87eb0fba17c44f0922a81031d6c00183d301021b3c179821d009a02ec606857100ea055c20993970e9d020671f804d05e501d60ad816505e5017e129803080b70cdc264405784aa00261f380fe80074ad403a805f05c20b9c004943900ae1b5c0298e3f09ea000c1308cb32dde1ecc02d80810991016e28f878100b60e4a040c5250c020cdc3e182cd0c1a04745cf814d110901d600494391546015a02fc0092872015c0d286d700a638fc27a8525000609846598aa30f663a0c0c7956900be09540e380af03ee1f0c3ea954509920c4406d873501aa0bdc12887f7035d017e00494390dae014c71f84f50006015c74185252ad206943d98369031e2a8c130809b2dea0b3402f81c90a3e12b45cf839901a603740b5810901e246ec1e680ee80af05cc02b8009031e50e43d980d10102095c03a40d18dae014c71f943907520e7c2698f3b0a3e132420b95ac8103015c00486d700a638fca1c85bb01020e6439880d104a6450a068c0090dae014ca1c8e3f00ae16ec04080d11792132400494390f661b5c0298e3f09ea0b52076c41906a903462dd80810732063c17c80d105c20f741aa92550991034606887ff099103461cc80d101d9027e04f835481db149413081e10f8646ec082847d021e288c2c440d18aaa46ea040c18f09ea0c3428f81171e76205404081e1077e0e8415a807903a20ce415182990a7a0aba040c1fb03fa0fe43df96b70589015e004818f0dae014c71f943904c2034440b973d030a20741cc80570c32090c04080ed098e13641e5824b05f2048a076c2610dae014c00494391c7e063c068881d0732015c040861904865cf40c288170f6605cc17c80ed0a7e03d426784e90546048e1fd820e81eb0024a1c881d0732063c02b82610dae014c71f80d1010205cc17c86190486085c40b80f503d22d6421988cb03ba4ce40fe40f588fa14940954081842e205c2928123010224a407a845507ea0e8c23e830302571f1c79d85890a220bac0ed81090a6103d629283a9073e133c269847d07ba1f1c79d83550b12144413d833080af0024a1c881d0732205c0c787b305f603d4076812300ae24a4040c4c70752136202bd439103a0e640c782fb01ea1ecc36b80531c7e13d4292800300ae11541fa8081074612c49d583030322027202bc6d700a638fca1c83a9073e133c26984b103a6093c02b412388a20ea41df40f5902e50e429c8559079e015c26384d90796093c0e781d309c903b69f787f723e21a248a340df84a6012a068c35f19ed02fe1868398815f1f7425085f68147475c048c7f723b50026004802981b20d52004c0530dae000c13080af005200240c6809105ce0b8405186310c6a10dc33394d306ba0c942388259278e1494ab480bf019206540758803036102fe51081f5038e14ac3148bc0814702441708009278e1b5c029818d005202bc292800304c24d7c5cf80d10392028c40e8255041a0f5c1af835d0b8207dc23880ea8147024412c8028812300241308053278e000c29280df173e1b5c0c68029012203b40e182d3017e028c190811c817f09840298b9f0dae06342928003017d03b60c7839905f64f1c068826100a62e7c28280f503d603ac12f80ec81eb1b5c029818d0a4a000c051811d09021f5419c40ed8abe1bf48e7409180124f1c04880d101bf038416881c281a31b5c029818d04c22e7c0e481f901d628242384091903a014c00493c70dae) (q (ReplayFast.packedGroup 6 0x95c12a81c700b208ac00d856709aa149c294820b0c66190430b88088037002c022825500b2004400d80210f161dfc75181c301ee0b4c1b84021808a0164005825704aa19ec00884c5009e1fac01192550232011c16995068037006c010404f808a0164008804f1d46082a027c93d023e002a023c495001604645d1811c808b2074005818f0d12087a01cc1270fae07240f3848f008a0282017cebb0141007e6c68246803b0f0c1aa400f80761f64202400b808e15f42bd84c9008e15e42be8399031e1bf4073801d02e6004400f800f07ce00bc0a8816306ea455487e90750d96002a017c18f003a003c052401f803a003c0c7817307ce0e9c1ee8355014a1fac023801101ce15e42be8399031e1bf400e800f0ad2138c170802f1e960f541eb80d706be0d744209273050a09ac8aa92ad22c5007602385790afa164c00e80470afa034a00ec01d09c6011c2bc800f02b605840a78165002207548419041216a472406b80ab108200e442d85a30fee476c18d91bd236e0d0410c83a706c6439200ec075008d005e0c98136801f003c0c780470af2058c0b2801d0fae07c4043400f803a011c00880e71d4615ec2b4857d0af20bcc0e186d11cee003c29282470d4e1aa437587d70fb60da410583c10c3e0b7c2898017003e18bc1c68182801f011c2be856901ce070c73b82f30da200740088ea30df615ec2bc83a71316034c12382810d4e1aa4007963905be082c1e08142803b014c14e80470afa15a407380111d46014c02f81c31cee013c36882610af2063c12386a70dd21bb43758047002201f407381c31d4615f42bd84c90416007416892ef01be4f1c5cf808f0326053c973401d8c3e0b7c289950d0c5e007202fc04f0da2098402380110af615f42bc816500020b8414e8225048e01f41ae86e90dd6017c20784c904161f6c2cb801d02f606aa029c0e705e6014c3eb83a7008e058c0b28011113a06b430b824503f1014e07380470afa15a40d98e7700223a8c2bd805280bf064ca85404780be048c1868047016e039c0b98399031e1bf409284e309f247e4849918b0e5e035c1f38037036902de073850f0d9e3a9c0238123061a017c0c78225048e04940de86ed0366149405b80b9102e03ea05cc123061a017c0738125044a014e26487d7136205cc1b383c12b59011e0238123061a017c073850f0d9e03f2023c5d309aa048c02f80e700a6052402385310bbe17c427785db0fb9014e029800309aa03d405c818f128e018a05cc0e702d219dc9de85df0be617940c78a8700c5014e091814d00a61aec36986d72c1e135407a8123061a0e6402f80e7031e251c0b986fd026a0f9c3fb80b880a7039c2778ea11d4e048c0a6828900be11c402981b3023605ca098c7d7091d049e3ed84d08247039c07840979f8a0b1202fc0e700be03c2014c4190051017e091815f02920e5c30e8127061a284c04b809b0292057c1cc828505b2017c095c2c50a920c72093c0e70a1e048c0af839701ce0c3425a845b0946132409281730f863a9c75081b302360f7437c81bd06aa105c45d41258006143a091c17302460eac22d800301ce3a9c75081b309d6097408d412381ce143c001845b03663a8475381730a22046e1ee83e706aa0e9c169818a822f0b4c1aa411388ba143a085c783091d03c6078850e81df15dc077410585a20d5207ac485021a14c2078c00305e503367ba8e91024a397a04ec189072a0b3a033c067038e0272062c255006102de0a581bc816b1bb412e404984aa049a01ec2d703520adc01e4011802201242bf8217095a12bc001818f04b2046a057c9fd03b90226924835481030c3c0e04073843a0f0416d40498092063a026c06f0825012602486070006004425784ad023501260268011095e12b40248003031e018ea8a8063016901360c78011095a12bc2558003009a01cc2cd8e1f255255a2039c04d009200442bc84af0956000c2478051294e1e0c34e945505290136008857900061b4c920804d1172122c006800f052e0a4c35386a90f6e06cc9b982de809b004408b84ad095e12ac00184610b6e166c0c783b51c3e057426481b30f661f4c1dd80c5080901260018165002212b425783b48023000c00880750006012430383d28093020407a4011815e000c0088049043a06cc0ae8505181901260088003009a06ca008c0730006004402486d308d61ecc49c83a68093000c039848e8023004400180cc8023004403980810006012402680890a0613f41e9846708ca0e640c782590dfa15a40a880b7074e17443db879529e629a429183f3041502de1b687d7215e048c055907481130124023800d0732000c0c786fd016e0224235869d052e545205bc0810b06000c0398049009a0bcc555801108d202dc26486090b3619dc1dc874d048e03c205bc3c1047a0e9c3d9836a8093004413280af00e602040018049173e041405b810b02261312082c003010201cc0088049020a04ac1d34105847a085419f92a71bda0d6a024c019009204c41958181074e085430b81f3020a02840ab82f2826352c41d380d506d5012624f83c12769004605780730092004416f869f1c7e11c4b7f802c820b004400c80a102c501260018049009a04143c582f2820b0124023800d015e000c0c782df0d3e1a9c123829700750126057800300920f4c71840498006) (ReplayFast.packedGroup 6 0x1c034803904c2001c004801503e21b4409b80f700564ef4021848503120e1c711800d023e02da01cc0070452005405682f300124ef424287d700c20e1a00ac227000e00ac01c8069008600240788205002a388cb2781d51169005600a80070bba002c01c8069037208740228117074e03d40e9404381ee19ec004800301e208742808509022e03d40b64039800e035a015c007045100560038636801b00541334007801600e42af854d0012010c005800d000e00e42b080090056376c001819d043900aeaad86e7001200ac0c880df031a06540278721092e0874510816e809f1994162402b8236204405c400d8072001c005855f09c615842a68009013a1994312839506520a0c5e080f7045e02e427d8511026d001e00580390abe15342b0800909c60414003804700560e54141811901762f040068481013a19942de8177097e11643eb810a8057001c015804780120492015c00b0072157c3738135022e037c003810504ca00240158113008d00ae005828d0abe11f4004861d022a01b4032819d0012002c7848179054e006a003c105022e099400580390abe002407482e31c460a34003802b0dce037c09a8c0b0c3a11f40408047031e20343eb9705055617dc1538174808f002c01c855f0012011c1a1402b80160a342af854d0ac20024271839500560a0c04e81190cea16f43ea8826800f002c01c855f0012001c1ca8ddd0505001e711811704ca002c01c855f00121b9c06f81350c3a001c4fd8047813e06ec0bf848e8073082c01c4045801201148c083590fae47c2022c0090fae093201cc00900160a348e887f70fae4752017c5bd09790066136818e8013002c004818f0032079c042804504da081c07480e104c6015c005800901d201140c78019024617740f38263010a09b40658539005a184c6ee8067004604f412888510ff604444ff4023810a09b410681508033002c0c780450032008c0fc802f0976014a017c0190016063c0228023010e19e410381f9092a004401782210be617c42f28a9f12f500be10380190016008c0fc84950012063c0228087015a13fc28380e901c200b425380eb00ce1684104880880470024005818f008a09b410380e90cee158c04286fd004600e48208f790c2e1f0c0174039808e185c3e180a11d763df43eb94028047021c00cc6890012081c005818f008a013c2ba802303920064308867504da141c03581f5031e1bf412096e304ee5c1401c80a280d7081c004800b031e011402785750046072403580e90c2618442b2867504da08744bb8201102e1f540f68f12841b04f40b8814b10a200841f788cf123e5184b2885a48417067400542078016181c00582070852063c02780c6840f063c00581e70aea06740634203844e2e7a029c75b00a5067e3ad819e80471d6c01140398eb600e200fc75b003d08063ad8e7680b71d6c02d41ff8eb6160a0fcc75b0989062e0c5835483a307441cc41f38eb60d4a0f8c68f073107b63ad831882df1d6c0b741e785920e620f0c5cd0731076e2f7839883ab0e6421d835483a70c241aa41cfa6ba0d520e6c41706a9070620d8354837f0cf41aa41bb84660d5207cc3b101f1034e3ad80d2806b0ec401a41b5888a0d520d7c43906a906b61dc835483571d6c1764015802a0d5209fc13f06a9066e1d88200832b0a2c1aa4193925e0d520c8c75b13c106363ad8980831358fc1cc4183a4aa0d520c0d26f06a905f63ad96a282f75af41aa4171a7ee0d520b6c2f106a905ae295835482d33a3c1aa41638762187a0abd3c706a905467d68354829f0b941aa414ba5e20d520a2d2ef06a9050e1d885b0826f09ec1aa41358eb6492a099c75b272d049e1d887568247159c1cc411f86660d5208ec21106a9046e3f5835481ff1e041cc40fd8e920e6207dc745073103de106835481eb1c1c1cc40e78eb61d4a06fc75b0ea1035e386839881730f541aa40b787ae0d52055c3c106a9029e1e28354814b0c941aa40878eb6132203ec3b1084501d61d8899a80bf10541aa40578c2e02b470c8e1705561f4c1da897b2af20c042da40538016002402780c70c2e0e6417d80ad01d2141c023808509f6129428887d709921f9c18597050035013e005881d0aea0e6404286fd05f657fc023c7d7055500b6182804a803719e47cd4009801600b41648009031e02142b3801b008e1b54136827103860344155404784e20bca016c00900160e64016828d04b20bcc36886d5031e1bf4051402d8012158c103801b0012002c016869f2a5a047a016c5750992158c00d800b178210641dc401b805a0bcc3c5802d00360bca016c047001209dc005802d103a015c1d3402d801609640058009009e09dc13c86a500a615d412a81c3005a1324168825a80a71a24262404f8012063c36a86d10016158c2b3839905f61bf4051800b0ace0962023c009031e1b4405280458f16006e12c800a8013002403f800b04b200243c5807e8013011400d80090991008607f825480131e2c0e1878500223d2c2b3801b0016011412a825700121f1c3e287c1002a266c74c80d1014e0f62004c01117460114005825704aa19ec0e382c90f161e14179802100120e9a010c61700160f6c11b83632dea06c4050401b8036002c0228255004210641b8402384b20c1c05040218016095c12a80111e963a6200dc0450016)))) (q (q (ReplayFast.packedGroup 6 0x21c002400b800a1564013400582e6003c003800b000a17542dd8a5703d1002e0fe81e30cfa0f74052800b039e0d943cf87b3030a25440ef400b800e00140c08255014a000c0c7831f00960a1c03480310a3200aa002c005017e01fa002c173004207ec0038005001e02fc11d85d504361094016800b07960a8c06780230a9e470c21891e2801708ec0ee800503fa003c32994db0bfe002a016c0070ca607a42dd853d0d0a0774a4881fc800b03640078021004e07ec00581e3000a3a0c0c2944103bd002e05f809b0c6e002c00183b4804f001c2dd402381360742010c0070b76003c2ea802100460364007867d03b2094c0a5810f0639008eb10891924ee008a010c00f0cfa588448c927711e203640ec82530baa008466e80f30296008e0fe8fed03d10086007867d2c42246447880d903b2094c05f85ed09d618dc010802300160ce412e800309020a6c209402380f20ad40fe40218cfa052c0da80f307660ce200cc81703d1003e2ee82c4801718dc0ed400984ea0152003c00f0012006407880ff0042006400485dd0016063c06281a7000e02140139409014227dc0114027801e002427190291ffa416482b9047006e1c641a381028047071c0078009024a06cc750850f00160344a0480a104623a640f5808d091e02ac06a80f8800f002400580190bba00840628007034e071c33d800f031e04940d98ea1072a1254013833901a208c40118e98804f002400781250a1e001c2f885e509462a7c0614023892a003c00481250366001c19c81eb011a123c05587d302c61af40f74021803200242ee800b0042583c162854b0639008600c80090bba002c010803f0729008600c800f001204940d980c1000e177400581b901a2046403881668033006400780468033003c0cf800a801f001c004800b001e00ec00c85dd051a00841a48003043a104c0998e79128d008600c85dd00160a340078007001200842af8553239d008600c85dd0cca00ec00380090b7a008400184971bb6172c9ba81aa804300642de803b001e038407480070012002c01980211bba14b401780ad08b60c840134021801e00ec01980190bba001c004861d01ce1bcc1c740198032002c01a81b9004603840078039015a03a42ea805d0176024c075818f038a00b4058826f03d6008407281e2806b008c00c8009000e003c01c803b001607c407d818f164609b4063838f04a2185c001837b01221fdc0f084912399009e33b8081147a250a011c007001e00e401d80230006140410e8413004e03f41654027801e008c001803b043a001c20980350de6303c01985010a120064056800901c203a400587590372204422d813f02da01bc07b8048804700640038009001600fc1d540198012001c007803b0016031400c8023004e000c13e8349025216041178030804f00d4209805f193d008e0048007001e00ec00c881101c203a4056800b018a0c3c0d3804100be008c0198073011a07ac1c7955907c1008e00c80090016031400781a701c203a4056830f00762044020805f01ee000c7118205016e008c1ae9689004d008e00180190012002c0628039000e003c0d380e101d202b4187803b1022010402f86171316008c1f08ddd00ca02840f040238012002c0628007001e069c07080e9015a0c3c00c803b1022010407b8e230006081405b831b0c2e032c11782370be212f4011818e8083185c01d800f000e002401a80750006125c2768cf90816050c4c5831a8033002400580c50072010407080e9001e02b4187803b000e00640b880f70086388caac838e8087002405c821d0006081200cc00f0012002c0cd80192385010607080e9001e02b418780090076002c07e880b0082049c0c7826d008a470a020c00f01c2001c005817101ee02e405d81191c46013201cc009001601040438039018a069c30b828d038e003c00491c31eea006c022826500761bc40748009008604d2022d1b10305010e2968a0a8073021c3e1800d01c203a400380090016157c2b082a908fa1874275858d0b4e28f401c4041807600f640880868077003c003800901b5003e007820b0bb9003e17380070012002c105818f0076095c007890900c616740f892c0801f002c01d82570012010c3e3820b01fe00c417380e101d2001cb07836f008239a40c781a91c3e00f415b8e09001d010e105800b0076095c07f80090062063c17380e9000e010cb0781b9008239a414a83ab0d3a101c05a40418416002c01d825701fe0024018818f05ce001c02080628087242414880628077010c10580ff0012002c022803b018a0a94150403b841603fc02180450baa071c1f081c7041603fc0048043008a583c30b818f0196002c010803b11760a5405a83dd0372008a01dc1c70baa03fc0c782e305ce001c01d83dd07ce07ac0b880f7074e089c247808d014e1ec407287d32c9e062cac08386808b063c173800705221ca401d4043841603fc07080e90f8e010c33d8045009e288420681010b42107a027c00b02960f740104045800e102c0e580e101d2487c96480890e52050c224837c8087072c10580ff0012002c2d580c50086487c4ce80408087063c17380070b5602f2020c2a5008100e61bc8272805713ac25e4015953e0f32003c0d9000d003633a8679010d001e00580070bba003400a825500fd00560038068801b) (q (ReplayFast.packedGroup 5 0x4534014804500d24592012c2c50cfa003c0b983dd0f8603b40a28735004e05cc01980392486013c48f86fb129e00b417a842d08620132010c14f173e042426e810501ba2214325401f89621a2c31881208033043c00c86470ae2579404140198ae2043c6158082802b04140b540138fba1f0c007400b8006123a003c03f031d001625880628003009c0328013000200143088675008200c440b8007002a0fc4005401580fa10941fb81cb07ce0e9c0ab84e10ad60f1c1ef86410c8606fc0b5400ba3861a247c440078082001c023831d000200141ee817b047e019400984c303c5001600281fa800f006400040058016063c1d4800100820194a06400180820b14017803d04aa095c0e38001000a01c403291bb1ed2001c2538066800b0104162802f007a095412b800100e20014003804b00d611f40e3867b0faa17dc0328f68800b01948dd4001831e0b1401780010df60b0c15c8005009640a2002c18f00020ae415682c300461bec01e8257074a0e9c0ec839f004a09540e3867b058a00bc02081eb0132024c00a806b0022129c5078053124a215409d80f304de007c0f780050735007e3e381fc802b185c0e3867b002a179c2f887c7011612f4001916e802b185c0e38cad00da12f4007802b07ba0122000c03d04ae063c30b83a5074e0e7c12a81c70cf60b140178041002a01e40f58073004232b40d18053124a215409d813d01e6032c00081ef003e01948e7401f803e12a2000cfd500020332010c02f0be21f1c3e183a100c2015c492891f10aa253c09d802101e61cd401d853508ad01ce03c8617005e01ac0038011094e283c0298925123e21544a7813b004203cc39a839b00cf006c0074015807a095c0c78617074a0e9c0ec839f004a09540e3867b058a00bc02081f7059a06840d28053123e253c0108735002a01ac003804b08fa0e141cd84fb2d0e041a00ac18f0cf601cc04280670be21794032801480e7019481f4071807a185c12b4001800204c2025c00700d6004423e8350807b063c032804a800b00f4002400d801a001200fc01f000901be04b800480b7016c0024007800e07fc002406d800e0e02035c005000e07ca009c007002501a60f6800480cf001c2c54065833a0012031c00701c5018600384e480bf04ac002405d81a6001202bc44700090156003844e80a7001c0db404f81660012026cf19000901260038192808f2524002404582fa0012021c0072481010617e8004807f0be4002403b8e76001201cc731000900de29f8004806b154400240338aaa0012018c559000900be2b08004805b1dcc002402b800e19a2011c6fd000900863ba8004801f) (ReplayFast.packedGroup 4 0xe48a1400d82e604e4896400982e600040138173001e0f7400c803900121cd440881bd039a02bc16280332486247c4a7802d0862479a004c01904a605cc1ee800f025e00940d6800900b205340a3814105e601740c78291092609f2004c02702e60f7400783e7074e055c30b812f004a046c32e8039002207ac0f281a10036080c00483630026017464486fb00ee01bc2404009804e05cc1ee800f02360f9c1d380250022069401581eb001a00240d6865d007200741da805b05ea0594021818f0756008c037401d82e60f9c1d3800d07ba1f5c1b380ab003a0084174805502b6192c2e28f748043059414780ef031d006e082811d01ba02dc1ae81b28023185c007812f02361f0c00681a30036004404a8275091e063c14981d68037072404796f48023009c113815700722e7c0a7810501ba22140e080c92dde18fc03681af038606cc36d816502be09f41498197025900260ab861702361f0c014839b005e056c0b2801102c202b400d81b10012008200dc1570c2e046c0f281a100361214010402f82ae185c08d87c30a6614d432384dd09b6120c24281690316088c5cf4029829a04240a3810d015a06645cf4025804e14e401a84eb004a026c02f86390b92000c0a6814105e500961298019804e05cc01c80250002090c8a180190856))) (q (ReplayFast.packedGroup 3 0x54c0ac8173000e009c0b98009000200c401a85bd006e00e482191bf031e061c1d480030c72133a000c00f0022009c0b98039001200040ac80a927dd00460138173001e032c01c8001001a05740aa83af23de415c15b818e801f05cc013803907ce0e9c00d800304c200441ee8009003200040c7800f102e004c0fd80171966047400a81df0c6611342c74013802605ca00dc02702e6004401c83e7074e0f740d98265020a00040c7801703f6004e1d491428023009c0b9803900124fbc218941700ca0924213818e801f009c01c800923ee1a248ab400982e6003c1ee83e7074e0734004818f00220e7c0fe4011804e) (q (ReplayFast.packedGroup 2 0xc43f8007063a007c23e81490672001431c87d700a2002a003c027000600e40064003804e05cc0048001006214e41248007001e0bcc00181fb066a04b2007c173004e00240008031006a0f9c1d383dd006e14e40af814d063a04842fd807b0b86191432387230d9e0e240c54007804e002400080310492) (ReplayFast.packedGroup 0 0x9c00480010a7200c401a80370b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37186 : (runProg 6 (evenMask 217) (s37186,get4 s37186 0) p37186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [40, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [24] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h118 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3232 u64 64),(R Z6732 u16 16),(R u1 Z3 1)⟩,⟨(R u45 Z627 45),(R Z4321 u22 22),(R Z7843 u118 118),(R u45 Z627 45)⟩,⟨Z1588,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1588,Z1588⟩,⟨(R u43 Z2249 43),Z5956,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z158,Z3493,Z6976,Z158⟩,⟨(R Z933 u84 84),Z4586,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1819 107),(R Z5353 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2457 u16 16),Z6118,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z318,Z3712,(R Z7304 u16 16),Z318⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z4915 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1976,(R Z5494 u22 22),Z1976,Z1976⟩,⟨(R Z2650 u60 60),Z6296,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3996 u23 23) u87 87),(R Z7447 u92 92),(R u65 Z446 65)⟩,⟨Z1377,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1377,Z1377⟩,⟨Z2093,Z5607,Z2093,Z2093⟩,⟨(R u128 Z2875 128),Z6482,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u124 Z3309 124) 128),(R Z6777 u16 16),(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R (R Z4376 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1621,(R (R Z5224 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u45 Z2306 45),Z5998,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3548,(R Z7053 u16 16),(R Z190 u84 84)⟩,⟨Z992,(R (R (R Z4754 u23 23) u78 78) u87 87),Z992,Z992⟩,⟨Z1866,(R Z5376 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2508 113),(R Z6172 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3762,(R (R Z7328 u16 16) u118 118),Z353⟩,⟨Z1278,(R Z4947 u84 84),Z1278,Z1278⟩,⟨Z2018,(R (R Z5523 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u113 Z2718 113),Z6340,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z499,(R (R Z4132 u22 22) u78 78),(R Z7525 u92 92),Z499⟩,⟨Z1419,(R (R Z5097 u22 22) u78 78),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5693,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u62 Z2952 62),(R Z6548 u92 92),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z6824,(R u65 Z62 65)⟩,⟨Z811,(R (R Z4404 u23 23) u87 87),Z811,Z811⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5257,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2323 109),Z6044,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3603,(R Z7173 u16 16),(R u65 Z232 65)⟩,⟨Z1008,(R Z4802 u22 22),Z1008,Z1008⟩,⟨Z1886,(R Z5411 u84 84),Z1886,Z1886⟩,⟨(R u49 Z2526 49),(R Z6220 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z381,Z3816,(R (R Z7357 u16 16) u92 92),Z381⟩,⟨(R u30 Z1308 30),(R (R Z4974 u23 23) u87 87),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2053,(R (R Z5543 u23 23) u87 87),Z2053,Z2053⟩,⟨(R Z2809 u23 23),Z6396,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4172 u78 78),(R Z7650 u92 92),(R u43 Z531 43)⟩,⟨Z1503,(R Z5118 u78 78),Z1503,Z1503⟩,⟨Z2204,Z5749,Z2204,Z2204⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6620,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,Z6889,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4496,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87),Z1772,Z1772⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6080,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z283,Z3658,(R Z7228 u92 92),Z283⟩,⟨Z1122,Z4858,Z1122,Z1122⟩,⟨Z1939,(R Z5445 u22 22),Z1939,Z1939⟩,⟨(R u49 Z2587 49),(R Z6261 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z397,Z3873,(R Z7389 u16 16),Z397⟩,⟨Z1343,Z5008,Z1343,Z1343⟩,⟨Z2069,(R (R Z5566 u23 23) u87 87),Z2069,Z2069⟩,⟨Z2844,Z6442,Z2844,Z2844⟩⟩,⟨⟨Z589,Z4232,(R Z7695 u92 92),Z589⟩,⟨(R u62 (R u30 Z1526 30) 62),(R Z5150 u78 78),(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u107 Z2229 107),Z5792,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z6676 u118 118),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3238 128),Z6752,(R u1 Z12 1)⟩,⟨(R u109 Z657 109),(R Z4350 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1598 u23 23),(R Z5198 u84 84),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5966 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z162,Z3500,(R Z6995 u92 92),Z162⟩,⟨(R Z958 u23 23),Z4620,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1833,(R Z5362 u84 84),Z1833,Z1833⟩,⟨(R u128 Z2481 128),Z6126,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z330,Z3718,(R Z7309 u16 16),Z330⟩,⟨Z1241,(R Z4921 u84 84),Z1241,Z1241⟩,⟨Z1987,(R (R Z5509 u23 23) u87 87),Z1987,Z1987⟩,⟨Z2660,Z6306,Z2660,Z2660⟩⟩,⟨⟨Z466,(R (R Z4068 u23 23) u87 87),(R Z7451 u92 92),Z466⟩,⟨Z1397,(R (R Z5078 u78 78) u84 84),Z1397,Z1397⟩,⟨Z2097,Z5638,Z2097,Z2097⟩,⟨Z2885,(R Z6496 u92 92),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z6787,(R u65 Z34 65)⟩,⟨Z750,(R (R Z4381 u23 23) u87 87),Z750,Z750⟩,⟨Z1625,(R (R Z5228 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u45 Z2311 45),Z6008,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z194,Z3560,(R Z7060 u16 16),Z194⟩,⟨Z996,(R Z4763 u78 78),Z996,Z996⟩,⟨Z1873,(R Z5382 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2512 113),Z6184,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3767,(R Z7337 u16 16),Z359⟩,⟨Z1284,(R Z4959 u22 22),Z1284,Z1284⟩,⟨Z2032,(R (R Z5527 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u113 Z2726 113),Z6356,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4140 u78 78),Z7552,(R Z506 u78 78)⟩,⟨Z1430,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1430,Z1430⟩,⟨Z2175,Z5710,Z2175,Z2175⟩,⟨(R u124 Z2975 124),(R (R Z6556 u92 92) u118 118),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R Z6842 u92 92),(R u65 Z66 65)⟩,⟨Z821,Z4422,Z821,Z821⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5261,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2327 109),Z6052,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z244,Z3613,(R (R Z7178 u16 16) u92 92),Z244⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4816 u23 23) u87 87),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1890,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2531 49),(R Z6234 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z385,Z3826,(R Z7371 u16 16),Z385⟩,⟨(R u30 Z1313 30),Z4981,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2057,(R (R Z5547 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2821,(R Z6410 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z547 107),(R Z4192 u84 84),Z7668,(R u107 Z547 107)⟩,⟨Z1507,(R Z5128 u78 78),Z1507,Z1507⟩,⟨(R u43 Z2213 43),Z5761,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),Z6634,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R Z6917 u16 16),(R u65 Z117 65)⟩,⟨Z883,Z4524,Z883,Z883⟩,⟨Z1777,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1777,Z1777⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6088 u118 118),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z292,Z3671,(R Z7255 u92 92),Z292⟩,⟨(R Z1142 u94 94),Z4863,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1955,(R Z5455 u22 22),Z1955,Z1955⟩,⟨(R u113 Z2603 113),(R Z6266 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z401,Z3880,(R Z7395 u16 16),Z401⟩,⟨(R (R Z1356 u92 92) u94 94),Z5015,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2079,(R (R Z5572 u23 23) u87 87),Z2079,Z2079⟩,⟨Z2852,(R Z6454 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z596,(R (R (R Z4257 u23 23) u84 84) u87 87),(R Z7748 u92 92),Z596⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z5164 u78 78),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u107 Z2234 107),Z5810,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3145 109),Z6684,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3246 128),(R Z6765 u16 16),(R u65 Z21 65)⟩,⟨(R u109 Z664 109),(R Z4366 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1605,(R Z5203 u84 84),Z1605,Z1605⟩,⟨(R u107 Z2275 107),Z5974,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z174,Z3519,Z7016,Z174⟩,⟨Z982,Z4680,Z982,Z982⟩,⟨Z1849,(R Z5366 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2492 49),Z6146,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z341,Z3735,(R Z7315 u16 16),Z341⟩,⟨(R (R Z1248 u84 84) u87 87),Z4926,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R Z1993 u118 118),(R (R Z5513 u23 23) u87 87),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u124 Z2668 124),Z6320,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z477,Z4084,(R Z7479 u118 118),Z477⟩,⟨(R Z1408 u92 92),(R (R Z5082 u78 78) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2101,Z5654,Z2101,Z2101⟩,⟨(R u49 Z2911 49),Z6514,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R Z6796 u92 92),(R u1 Z38 1)⟩,⟨Z772,(R (R Z4386 u23 23) u87 87),Z772,Z772⟩,⟨(R u30 Z1636 30),(R (R Z5234 u23 23) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2315 109),(R Z6016 u118 118),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3582,(R Z7066 u16 16),(R u1 Z206 1)⟩,⟨Z1000,(R (R (R Z4785 u23 23) u84 84) u87 87),Z1000,Z1000⟩,⟨Z1877,(R Z5396 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2516 113),(R Z6194 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3774,(R Z7341 u16 16),Z366⟩,⟨Z1293,(R (R Z4966 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2044,(R (R Z5533 u23 23) u87 87),Z2044,Z2044⟩,⟨(R u62 Z2748 62),Z6372,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4148 u78 78),Z7572,(R Z510 u78 78)⟩,⟨Z1466,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1466,Z1466⟩,⟨Z2195,Z5718,Z2195,Z2195⟩,⟨(R u124 Z2987 124),(R Z6564 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z6859 u118 118),(R u65 Z70 65)⟩,⟨(R Z825 u78 78),Z4452,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1746,Z5267,Z1746,Z1746⟩,⟨(R u45 Z2331 45),Z6060,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z262,Z3620,(R (R Z7184 u16 16) u118 118),Z262⟩,⟨Z1076,(R (R Z4822 u23 23) u87 87),Z1076,Z1076⟩,⟨(R u45 Z1905 45),(R (R (R Z5426 u22 22) u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2552 113),(R Z6242 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z389,Z3830,(R Z7375 u16 16),Z389⟩,⟨(R u30 Z1320 30),Z4992,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2061,(R (R Z5553 u23 23) u87 87),Z2061,Z2061⟩,⟨(R Z2835 u87 87),Z6424,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4204,(R Z7674 u118 118),(R u107 Z556 107)⟩,⟨(R Z1514 u94 94),(R Z5133 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2221 43),Z5769,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3045 107),Z6644,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R Z6924 u16 16),(R u65 Z127 65)⟩,⟨Z907,Z4549,Z907,Z907⟩,⟨Z1781,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1781,Z1781⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6096,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3680,(R Z7293 u16 16),(R Z298 u78 78)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z4906 u22 22) u78 78),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1962,(R Z5460 u22 22),Z1962,Z1962⟩,⟨(R u113 Z2613 113),(R Z6274 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z405,Z3884,Z7406,Z405⟩,⟨Z1361,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1361,Z1361⟩,⟨Z2084,(R (R Z5580 u23 23) u87 87),Z2084,Z2084⟩,⟨(R Z2861 u64 64),Z6466,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4268 u84 84),(R Z7757 u92 92),(R Z612 u92 92)⟩,⟨Z1573,(R Z5171 u78 78),Z1573,Z1573⟩,⟨(R u107 Z2238 107),Z5843,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3153 u126 126),(R Z6696 u118 118),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u124 Z3297 124) 128),(R Z6773 u16 16),(R u65 Z25 65)⟩,⟨(R u30 Z688 30),(R (R Z4372 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1614,(R Z5210 u22 22),Z1614,Z1614⟩,⟨(R u45 Z2299 45),Z5984,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3525,(R Z7027 u118 118),Z182⟩,⟨(R Z986 u84 84),(R Z4735 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1858,(R Z5372 u84 84),Z1858,Z1858⟩,⟨(R u49 Z2502 49),(R Z6156 u118 118),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3758,(R Z7321 u16 16),(R Z349 u87 87)⟩,⟨Z1254,Z4936,Z1254,Z1254⟩,⟨Z2006,(R (R Z5517 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u49 Z2682 49),Z6330,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z485,Z4120,Z7507,Z485⟩,⟨Z1412,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5664,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2934 113),(R Z6538 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z6812,(R u1 Z42 1)⟩,⟨Z776,(R (R Z4394 u23 23) u87 87),Z776,Z776⟩,⟨(R u128 Z1661 128),Z5246,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3598,Z7158,(R u65 Z225 65)⟩,⟨Z1004,(R Z4793 u84 84),Z1004,Z1004⟩,⟨Z1881,(R Z5402 u84 84),Z1881,Z1881⟩,⟨(R u113 Z2521 113),Z6206,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3800,(R Z7351 u16 16),(R Z377 u16 16)⟩,⟨Z1304,(R (R Z4970 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2049,(R (R Z5537 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2792,(R Z6386 u118 118),Z2792,Z2792⟩⟩,⟨⟨(R u43 Z519 43),(R Z4162 u78 78),(R Z7644 u92 92),(R u43 Z519 43)⟩,⟨(R u30 Z1474 30),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨Z2199,Z5731,Z2199,Z2199⟩,⟨Z2999,Z6612,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,Z6871,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z5280,Z1768,Z1768⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6072,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R Z272 u22 22),Z3639,(R Z7192 u92 92),(R Z272 u22 22)⟩,⟨(R Z1089 u87 87),Z4833,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1925 109),(R Z5435 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2574 u118 118),(R Z6250 u16 16),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z393,Z3854,(R Z7383 u16 16),Z393⟩,⟨(R u30 Z1325 30),Z5004,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2065,(R (R Z5559 u23 23) u87 87),Z2065,Z2065⟩,⟨(R Z2839 u87 87),Z6432,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z565,Z4212,Z7679,Z565⟩,⟨Z1518,(R Z5140 u78 78),Z1518,Z1518⟩,⟨(R u43 Z2225 43),Z5778,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6660 u118 118),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3467,(R Z6936 u92 92),Z141⟩,⟨Z928,Z4562,Z928,Z928⟩,⟨(R u43 Z1793 43),(R Z5343 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6110,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z305,Z3688,(R Z7299 u16 16),Z305⟩,⟨Z1219,(R Z4910 u78 78),Z1219,Z1219⟩,⟨Z1967,(R Z5480 u22 22),Z1967,Z1967⟩,⟨Z2626,(R Z6284 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z429,Z3926,Z7429,Z429⟩,⟨Z1366,(R Z5066 u78 78),Z1366,Z1366⟩,⟨Z2088,Z5593,Z2088,Z2088⟩,⟨(R u128 Z2871 128),Z6474,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4300 u84 84),(R Z7833 u118 118),(R Z616 u92 92)⟩,⟨Z1579,(R Z5182 u78 78),Z1579,Z1579⟩,⟨(R u43 Z2243 43),Z5879,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u30 Z3177 30) 62),Z6719,(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3234 u64 64),Z6736,(R u1 Z4 1)⟩,⟨(R u45 Z628 45),(R Z4325 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1591,(R Z5195 u84 84),Z1591,Z1591⟩,⟨(R u43 Z2251 43),Z5958,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z159,Z3495,Z6977,Z159⟩,⟨Z934,Z4588,Z934,Z934⟩,⟨(R u107 Z1827 107),(R Z5356 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6120,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),Z3713,(R Z7305 u16 16),(R Z321 u23 23)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z4916 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z1980,(R Z5499 u22 22),Z1980,Z1980⟩,⟨Z2651,Z6298,Z2651,Z2651⟩⟩,⟨⟨Z455,(R Z4050 u78 78),(R Z7448 u92 92),Z455⟩,⟨Z1378,(R (R Z5075 u78 78) u84 84),Z1378,Z1378⟩,⟨Z2094,Z5611,Z2094,Z2094⟩,⟨Z2876,Z6486,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R Z3314 u126 126) 128),Z6779,(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R (R Z4377 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1622 u87 87),(R (R Z5225 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2307 45),Z6000,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3550,(R Z7054 u16 16),(R Z191 u84 84)⟩,⟨Z993,(R Z4757 u78 78),Z993,Z993⟩,⟨Z1867,(R Z5377 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2509 113),Z6174,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3763,(R (R Z7333 u16 16) u92 92),Z354⟩,⟨Z1279,(R Z4951 u84 84),Z1279,Z1279⟩,⟨Z2020,(R (R Z5524 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u113 Z2719 113),Z6342,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7526 u92 92),Z500⟩,⟨Z1421,(R (R Z5098 u22 22) u78 78),Z1421,Z1421⟩,⟨Z2155,Z5701,Z2155,Z2155⟩,⟨(R u62 Z2963 62),(R Z6550 u92 92),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R Z6825 u118 118),(R u65 Z63 65)⟩,⟨Z812,(R (R Z4408 u23 23) u87 87),Z812,Z812⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5258,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3606,(R Z7174 u16 16),(R u65 Z233 65)⟩,⟨Z1009,(R (R Z4813 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1887,(R (R (R Z5418 u22 22) u23 23) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2528 49),Z6222,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z382,Z3817,(R (R (R Z7358 u16 16) u92 92) u118 118),Z382⟩,⟨Z1309,(R (R Z4975 u23 23) u87 87),Z1309,Z1309⟩,⟨Z2054,(R (R Z5544 u23 23) u87 87),Z2054,Z2054⟩,⟨Z2815,Z6402,Z2815,Z2815⟩⟩,⟨⟨(R u43 Z532 43),(R Z4176 u78 78),Z7661,(R u43 Z532 43)⟩,⟨Z1504,(R Z5122 u78 78),Z1504,Z1504⟩,⟨Z2205,Z5754,Z2205,Z2205⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6622,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z6895,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4512,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1774,Z1774⟩,⟨(R u109 Z2356 109),Z6082,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z285,Z3660,Z7232,Z285⟩,⟨Z1124,Z4859,Z1124,Z1124⟩,⟨Z1943,(R Z5446 u22 22),Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R Z6262 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z398,Z3874,(R Z7390 u16 16),Z398⟩,⟨Z1353,Z5011,Z1353,Z1353⟩,⟨Z2076,(R (R Z5567 u23 23) u87 87),Z2076,Z2076⟩,⟨Z2846,Z6444,Z2846,Z2846⟩⟩,⟨⟨(R Z590 u16 16),Z4236,(R Z7742 u92 92),(R Z590 u16 16)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R Z5152 u78 78),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,⟨(R u107 Z2230 107),Z5797,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6678,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3239 128),Z6758,(R u1 Z18 1)⟩,⟨(R u109 Z659 109),(R Z4352 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,(R Z5200 u84 84),Z1599,Z1599⟩,⟨(R u107 Z2272 107),(R Z5968 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z164,Z3501,(R Z6996 u92 92),Z164⟩,⟨(R Z959 u23 23),Z4632,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1837,(R Z5363 u84 84),Z1837,Z1837⟩,⟨Z2483,(R Z6130 u92 92),Z2483,Z2483⟩⟩,⟨⟨Z331,Z3719,(R (R Z7310 u16 16) u92 92),Z331⟩,⟨Z1242,(R Z4922 u22 22),Z1242,Z1242⟩,⟨(R Z1990 u118 118),(R (R Z5510 u23 23) u87 87),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u124 Z2662 124),(R Z6310 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z471,Z4076,Z7474,Z471⟩,⟨Z1398,(R (R Z5079 u78 78) u84 84),Z1398,Z1398⟩,⟨Z2098,Z5646,Z2098,Z2098⟩,⟨(R u128 Z2886 128),Z6502,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z6788,Z35⟩,⟨Z752,(R (R Z4382 u23 23) u87 87),Z752,Z752⟩,⟨(R u30 Z1626 30),(R (R Z5229 u23 23) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2312 45),Z6010,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,(R Z7061 u16 16),(R u1 Z195 1)⟩,⟨Z997,(R Z4768 u84 84),Z997,Z997⟩,⟨Z1874,(R Z5385 u84 84),Z1874,Z1874⟩,⟨(R u113 Z2513 113),Z6186,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3769,(R Z7338 u16 16),Z360⟩,⟨Z1286,(R Z4960 u22 22),Z1286,Z1286⟩,⟨Z2038,(R (R Z5528 u23 23) u87 87),Z2038,Z2038⟩,⟨(R Z2731 u118 118),Z6358,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4142 u78 78),(R Z7553 u118 118),(R Z507 u78 78)⟩,⟨Z1434,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1434,Z1434⟩,⟨Z2176,Z5711,Z2176,Z2176⟩,⟨(R u124 Z2976 124),(R Z6558 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R Z6843 u92 92),(R u65 Z67 65)⟩,⟨Z822,Z4426,Z822,Z822⟩,⟨Z1731,Z5262,Z1731,Z1731⟩,⟨(R u109 Z2328 109),Z6054,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z247,Z3614,(R Z7180 u16 16),Z247⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4818 u23 23) u87 87),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u45 Z1892 45),(R (R (R Z5422 u22 22) u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2532 49),(R Z6236 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z386,Z3827,(R Z7372 u16 16),Z386⟩,⟨(R u30 Z1314 30),Z4986,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2058,(R (R Z5550 u23 23) u87 87),Z2058,Z2058⟩,⟨Z2827,Z6418,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z548 107),(R Z4196 u22 22),(R Z7669 u118 118),(R u107 Z548 107)⟩,⟨Z1509,(R Z5129 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2214 43),Z5763,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R Z6638 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R Z6918 u16 16),(R u65 Z118 65)⟩,⟨(R Z904 u22 22),Z4537,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1778,(R (R (R Z5331 u23 23) u84 84) u87 87),Z1778,Z1778⟩,⟨Z2382,Z6090,Z2382,Z2382⟩⟩,⟨⟨(R Z294 u78 78),Z3672,Z7272,(R Z294 u78 78)⟩,⟨(R (R Z1143 u94 94) u118 118),Z4864,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1956,(R Z5456 u22 22),Z1956,Z1956⟩,⟨(R u113 Z2604 113),(R Z6268 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z402,Z3881,Z7399,Z402⟩,⟨(R Z1358 u94 94),Z5020,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2080,(R (R Z5573 u23 23) u87 87),Z2080,Z2080⟩,⟨Z2853,(R Z6456 u92 92),Z2853,Z2853⟩⟩,⟨⟨Z602,(R (R (R Z4258 u23 23) u84 84) u87 87),(R (R Z7750 u92 92) u118 118),Z602⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z5165 u78 78),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u107 Z2235 107),Z5818,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3147 109),(R Z6690 u118 118),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,(R Z6767 u16 16),(R u65 Z22 65)⟩,⟨(R Z665 u78 78),(R Z4368 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1608,(R Z5207 u84 84),Z1608,Z1608⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5978,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z176,Z3521,Z7022,Z176⟩,⟨(R (R Z983 u84 84) u87 87),Z4692,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1850,(R Z5367 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2495 49),Z6148,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z344,Z3737,(R (R Z7316 u16 16) u118 118),Z344⟩,⟨(R (R Z1250 u84 84) u87 87),Z4928,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R Z1994 u118 118),(R (R Z5514 u23 23) u87 87),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u124 Z2671 124),Z6322,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z478,Z4088,Z7481,Z478⟩,⟨(R Z1409 u92 92),(R (R Z5083 u78 78) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2102,Z5655,Z2102,Z2102⟩,⟨Z2916,(R Z6518 u118 118),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z6800,(R u1 Z39 1)⟩,⟨Z773,(R (R Z4388 u23 23) u87 87),Z773,Z773⟩,⟨(R (R Z1650 u16 16) u64 64),Z5235,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2316 109),Z6020,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3583,Z7112,(R u1 Z207 1)⟩,⟨Z1001,(R Z4788 u84 84),Z1001,Z1001⟩,⟨Z1878,(R Z5397 u84 84),Z1878,Z1878⟩,⟨(R u113 Z2517 113),(R Z6196 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z369,Z3793,(R (R Z7343 u16 16) u92 92),Z369⟩,⟨Z1299,(R (R Z4967 u23 23) u87 87),Z1299,Z1299⟩,⟨Z2046,(R (R Z5534 u23 23) u87 87),Z2046,Z2046⟩,⟨(R Z2757 u22 22),Z6374,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4152 u78 78),(R Z7619 u118 118),(R Z511 u78 78)⟩,⟨(R u30 Z1467 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2196,Z5721,Z2196,Z2196⟩,⟨(R u124 Z2988 124),Z6602,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,Z6863,(R u65 Z71 65)⟩,⟨(R Z826 u78 78),Z4454,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1754,Z5269,Z1754,Z1754⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6062 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z268 u22 22),Z3632,(R Z7185 u16 16),(R Z268 u22 22)⟩,⟨Z1077,(R (R Z4825 u23 23) u87 87),Z1077,Z1077⟩,⟨Z1913,(R (R (R Z5427 u22 22) u23 23) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2556 113),(R Z6244 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z390,Z3831,(R Z7377 u16 16),Z390⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨Z2062,(R (R Z5554 u23 23) u87 87),Z2062,Z2062⟩,⟨(R Z2836 u87 87),Z6426,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z557 107),Z4206,Z7675,(R u107 Z557 107)⟩,⟨(R Z1515 u94 94),(R Z5137 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2222 43),Z5770,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6646,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R Z6926 u16 16),(R u65 Z128 65)⟩,⟨(R Z908 u22 22),Z4551,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1782,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1782,Z1782⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6102,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z300,Z3682,(R Z7295 u16 16),Z300⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1964,(R Z5463 u22 22),Z1964,Z1964⟩,⟨(R u113 Z2614 113),(R Z6276 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3885,Z7408,Z406⟩,⟨Z1362,(R Z5061 u78 78),Z1362,Z1362⟩,⟨Z2085,(R (R Z5583 u23 23) u87 87),Z2085,Z2085⟩,⟨(R Z2864 u64 64),Z6468,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z613,(R Z4276 u84 84),(R (R Z7759 u92 92) u118 118),Z613⟩,⟨Z1575,(R Z5173 u78 78),Z1575,Z1575⟩,⟨(R u107 Z2239 107),Z5846,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u30 Z3165 30) 62),Z6713,(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3300 128),(R Z6774 u16 16),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),(R (R Z4373 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1617,(R Z5211 u22 22),Z1617,Z1617⟩,⟨(R u45 Z2300 45),Z5986,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z185,Z3545,Z7028,Z185⟩,⟨(R Z988 u87 87),(R (R Z4737 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1859,(R Z5373 u84 84),Z1859,Z1859⟩,⟨(R u49 Z2505 49),Z6160,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3759,(R (R Z7322 u16 16) u92 92),(R Z350 u87 87)⟩,⟨Z1255,(R (R (R Z4938 u23 23) u84 84) u87 87),Z1255,Z1255⟩,⟨Z2009,(R (R Z5520 u23 23) u87 87),Z2009,Z2009⟩,⟨(R u49 Z2688 49),Z6332,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z488,(R Z4124 u78 78),(R Z7508 u118 118),Z488⟩,⟨Z1415,(R (R Z5092 u22 22) u78 78),Z1415,Z1415⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5665,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),(R Z6540 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,(R Z6819 u92 92),(R u1 Z43 1)⟩,⟨Z808,(R (R Z4396 u23 23) u87 87),Z808,Z808⟩,⟨(R u128 Z1671 128),Z5247,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2320 109),Z6036,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3599,(R Z7159 u118 118),(R u65 Z226 65)⟩,⟨Z1005,(R Z4794 u84 84),Z1005,Z1005⟩,⟨Z1882,(R Z5404 u84 84),Z1882,Z1882⟩,⟨Z2522,Z6210,Z2522,Z2522⟩⟩,⟨⟨(R Z378 u16 16),Z3810,(R (R Z7354 u16 16) u92 92),(R Z378 u16 16)⟩,⟨Z1305,(R (R Z4971 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2050,(R (R Z5538 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2795,(R Z6388 u118 118),Z2795,Z2795⟩⟩,⟨⟨(R u43 Z521 43),(R Z4166 u78 78),(R Z7646 u92 92),(R u43 Z521 43)⟩,⟨(R u30 Z1475 30),(R Z5115 u78 78),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨Z2201,Z5734,Z2201,Z2201⟩,⟨(R u43 Z3011 43),(R Z6614 u118 118),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,Z6872,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4480,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5287,Z1769,Z1769⟩,⟨(R u45 Z2336 45),Z6074,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z273 u22 22),Z3641,Z7197,(R Z273 u22 22)⟩,⟨(R Z1090 u87 87),Z4838,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),(R Z5438 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2575,(R Z6252 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z394,Z3861,(R (R Z7384 u16 16) u118 118),Z394⟩,⟨(R u30 Z1326 30),Z5005,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2066,(R (R Z5560 u23 23) u87 87),Z2066,Z2066⟩,⟨Z2840,(R Z6434 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z579,Z4216,Z7680,Z579⟩,⟨(R u30 Z1522 30),(R Z5142 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2226 107),Z5779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6664,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨Z146,Z3488,Z6954,Z146⟩,⟨(R Z930 u84 84),Z4568,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1807,(R Z5348 u84 84),Z1807,Z1807⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6112,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z307,Z3707,(R Z7301 u16 16),Z307⟩,⟨Z1220,(R Z4912 u78 78),Z1220,Z1220⟩,⟨Z1969,(R Z5482 u22 22),Z1969,Z1969⟩,⟨Z2628,(R Z6286 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3934,(R Z7430 u118 118),(R u65 Z434 65)⟩,⟨Z1367,(R Z5068 u78 78),Z1367,Z1367⟩,⟨Z2090,Z5597,Z2090,Z2090⟩,⟨Z2872,Z6476,Z2872,Z2872⟩⟩,⟨⟨(R Z617 u92 92),(R Z4312 u84 84),Z7834,(R Z617 u92 92)⟩,⟨Z1582,(R Z5183 u78 78),Z1582,Z1582⟩,⟨(R u43 Z2244 43),Z5907,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 (R u30 Z3178 30) 62),(R Z6721 u92 92),(R u62 (R u30 Z3178 30) 62),(R u62 (R u30 Z3178 30) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3235 u64 64),Z6742,(R u1 Z8 1)⟩,⟨(R u45 Z631 45),(R Z4334 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1593 u23 23),(R Z5196 u84 84),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u107 Z2269 107),Z5960,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z160,Z3496,Z6987,Z160⟩,⟨Z936,Z4600,Z936,Z936⟩,⟨(R u107 Z1828 107),(R Z5357 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6122,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z323 u23 23),Z3715,(R Z7307 u16 16),(R Z323 u23 23)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4917 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z1982,(R Z5502 u22 22),Z1982,Z1982⟩,⟨(R Z2652 u60 60),Z6300,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z459,(R Z4052 u78 78),(R (R Z7449 u92 92) u118 118),Z459⟩,⟨Z1383,(R (R Z5076 u78 78) u84 84),Z1383,Z1383⟩,⟨Z2095,Z5612,Z2095,Z2095⟩,⟨(R u128 Z2883 128),Z6488,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z6781,(R u65 Z31 65)⟩,⟨(R Z748 u16 16),(R (R Z4378 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1623 u87 87),(R (R Z5226 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2309 45),Z6002,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3553,(R Z7056 u16 16),(R Z192 u84 84)⟩,⟨Z994,(R Z4758 u78 78),Z994,Z994⟩,⟨Z1869,(R Z5378 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2510 113),Z6178,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z356,Z3764,(R Z7335 u16 16),Z356⟩,⟨Z1281,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1281,Z1281⟩,⟨Z2021,(R (R Z5525 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u113 Z2720 113),Z6350,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z501,(R (R (R Z4135 u23 23) u78 78) u87 87),(R Z7528 u92 92),Z501⟩,⟨Z1424,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1424,Z1424⟩,⟨Z2170,Z5708,Z2170,Z2170⟩,⟨(R u62 Z2965 62),(R Z6552 u92 92),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z6827,(R u65 Z64 65)⟩,⟨Z813,(R (R Z4418 u23 23) u87 87),Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5259,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2325 109),Z6048,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3608,(R Z7175 u16 16),(R u65 Z237 65)⟩,⟨Z1042,(R (R Z4814 u23 23) u87 87),Z1042,Z1042⟩,⟨Z1888,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1888,Z1888⟩,⟨(R u49 Z2529 49),Z6224,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z383,Z3818,(R (R Z7359 u16 16) u92 92),Z383⟩,⟨Z1310,(R (R Z4978 u23 23) u87 87),Z1310,Z1310⟩,⟨Z2055,(R (R Z5545 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2816,Z6404,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z542 107),(R Z4188 u78 78),Z7662,(R u107 Z542 107)⟩,⟨Z1505,(R Z5126 u78 78),Z1505,Z1505⟩,⟨Z2206,Z5755,Z2206,Z2206⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6624,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,Z6896,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4514,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1775,Z1775⟩,⟨(R u109 Z2357 109),Z6084,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z286,Z3661,Z7233,Z286⟩,⟨Z1127,Z4860,Z1127,Z1127⟩,⟨Z1949,(R Z5450 u22 22),Z1949,Z1949⟩,⟨(R u49 Z2591 49),(R Z6263 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z399,Z3875,(R (R Z7392 u16 16) u118 118),Z399⟩,⟨(R (R Z1354 u92 92) u94 94),Z5013,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2077,(R (R Z5568 u23 23) u87 87),Z2077,Z2077⟩,⟨Z2847,Z6450,Z2847,Z2847⟩⟩,⟨⟨Z592,Z4240,(R Z7743 u92 92),Z592⟩,⟨(R u30 Z1531 30),(R Z5156 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2232 107),Z5798,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),Z6680,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3242 128),Z6761,(R u65 Z19 65)⟩,⟨(R u109 Z660 109),(R Z4354 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,(R Z5201 u84 84),Z1601,Z1601⟩,⟨(R u107 Z2273 107),Z5970,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z165,Z3506,(R (R Z6997 u92 92) u118 118),Z165⟩,⟨Z960,Z4636,Z960,Z960⟩,⟨Z1838,(R Z5364 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2490 49),(R Z6132 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z333,Z3722,(R Z7312 u16 16),Z333⟩,⟨Z1243,(R (R Z4923 u23 23) u87 87),Z1243,Z1243⟩,⟨Z1991,(R (R Z5511 u23 23) u87 87),Z1991,Z1991⟩,⟨(R u124 Z2665 124),(R Z6312 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z472,Z4077,(R Z7475 u118 118),Z472⟩,⟨Z1399,(R (R Z5080 u78 78) u84 84),Z1399,Z1399⟩,⟨Z2099,Z5649,Z2099,Z2099⟩,⟨(R Z2889 u118 118),Z6506,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,Z6790,(R u1 Z36 1)⟩,⟨Z755,(R (R Z4383 u23 23) u87 87),Z755,Z755⟩,⟨(R u30 Z1627 30),(R (R Z5230 u23 23) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R Z7062 u16 16),(R u1 Z200 1)⟩,⟨Z998,(R (R Z4770 u23 23) u87 87),Z998,Z998⟩,⟨Z1875,(R Z5392 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2514 113),Z6188,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z363,Z3771,(R (R Z7339 u16 16) u118 118),Z363⟩,⟨Z1287,(R Z4961 u22 22),Z1287,Z1287⟩,⟨Z2041,(R (R Z5531 u23 23) u87 87),Z2041,Z2041⟩,⟨(R u62 Z2736 62),(R Z6362 u92 92),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4143 u78 78),(R Z7557 u118 118),(R Z508 u78 78)⟩,⟨(R Z1435 u60 60),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2177,Z5712,Z2177,Z2177⟩,⟨Z2982,(R Z6560 u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R Z6845 u92 92),(R u65 Z68 65)⟩,⟨Z823,Z4432,Z823,Z823⟩,⟨Z1742,Z5263,Z1742,Z1742⟩,⟨Z2329,Z6056,Z2329,Z2329⟩⟩,⟨⟨Z249,Z3616,(R Z7182 u16 16),Z249⟩,⟨(R Z1067 u22 22),(R (R Z4820 u23 23) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u45 Z1898 45),(R (R (R Z5424 u22 22) u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2550 113),(R Z6238 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z387,Z3828,(R (R Z7373 u16 16) u118 118),Z387⟩,⟨(R u30 Z1318 30),Z4990,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2059,(R (R Z5551 u23 23) u87 87),Z2059,Z2059⟩,⟨Z2830,Z6420,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4198 u23 23) u87 87),Z7671,(R u107 Z551 107)⟩,⟨Z1510,(R Z5130 u78 78),Z1510,Z1510⟩,⟨(R u43 Z2216 43),Z5764,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R Z6640 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,(R Z6920 u16 16),(R u65 Z125 65)⟩,⟨(R Z905 u22 22),Z4539,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1779,(R (R (R Z5332 u23 23) u84 84) u87 87),Z1779,Z1779⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6092,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3674,Z7280,(R Z295 u78 78)⟩,⟨(R Z1144 u118 118),Z4894,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1959,(R Z5458 u22 22),Z1959,Z1959⟩,⟨(R u113 Z2605 113),(R Z6270 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z403,Z3882,(R Z7401 u92 92),Z403⟩,⟨(R (R Z1359 u92 92) u94 94),Z5050,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2081,(R (R Z5576 u23 23) u87 87),Z2081,Z2081⟩,⟨Z2856,Z6462,Z2856,Z2856⟩⟩,⟨⟨Z606,(R (R (R Z4259 u23 23) u84 84) u87 87),(R Z7754 u92 92),Z606⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5166 u78 78),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2236 107),Z5819,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3150 109),(R Z6692 u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u124 Z3295 124) 128),(R (R Z6769 u16 16) u92 92),(R u65 Z23 65)⟩,⟨(R u30 Z677 30),(R (R Z4369 u23 23) u87 87),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1610,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1610,Z1610⟩,⟨(R u107 Z2277 107),Z5980,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z178,Z3522,(R Z7023 u118 118),Z178⟩,⟨(R (R Z984 u84 84) u87 87),Z4696,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1853,(R Z5368 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2496 49),Z6150,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3739,(R Z7317 u16 16),(R Z347 u87 87)⟩,⟨(R Z1251 u87 87),Z4932,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z1995 u118 118),(R (R Z5515 u23 23) u87 87),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R Z2677 u84 84),Z6326,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z480,Z4092,(R Z7502 u92 92),Z480⟩,⟨(R Z1410 u92 92),(R (R Z5084 u78 78) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5657,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),Z6522,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z6801,(R u1 Z40 1)⟩,⟨Z774,(R (R Z4390 u23 23) u87 87),Z774,Z774⟩,⟨Z1659,Z5236,Z1659,Z1659⟩,⟨(R u109 Z2317 109),Z6022,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3585,Z7113,(R u1 Z213 1)⟩,⟨Z1002,(R Z4791 u84 84),Z1002,Z1002⟩,⟨Z1879,(R Z5398 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2518 113),Z6202,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z372,Z3794,(R Z7345 u16 16),Z372⟩,⟨Z1301,(R (R Z4968 u23 23) u87 87),Z1301,Z1301⟩,⟨Z2047,(R (R Z5535 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2787,Z6382,Z2787,Z2787⟩⟩,⟨⟨Z512,(R Z4156 u78 78),(R Z7633 u92 92),Z512⟩,⟨(R u30 Z1468 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨Z2197,Z5725,Z2197,Z2197⟩,⟨Z2992,Z6608,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z87,Z3399,Z6869,Z87⟩,⟨(R Z827 u78 78),Z4466,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1755,Z5270,Z1755,Z1755⟩,⟨(R u45 Z2333 45),(R Z6064 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z270 u22 22),Z3635,(R Z7186 u16 16),(R Z270 u22 22)⟩,⟨Z1078,Z4827,Z1078,Z1078⟩,⟨(R u109 Z1918 109),(R (R (R Z5430 u22 22) u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2557 113),(R Z6246 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z391,Z3837,(R Z7378 u16 16),Z391⟩,⟨Z1322,Z5002,Z1322,Z1322⟩,⟨Z2063,(R (R Z5555 u23 23) u87 87),Z2063,Z2063⟩,⟨(R Z2837 u87 87),Z6428,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4208,Z7676,(R u107 Z558 107)⟩,⟨(R Z1516 u94 94),(R Z5138 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2223 43),Z5773,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6654,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3464,(R Z6927 u16 16),(R u65 Z130 65)⟩,⟨Z926,Z4556,Z926,Z926⟩,⟨Z1784,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1784,Z1784⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6106 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z302,Z3683,(R Z7296 u16 16),Z302⟩,⟨Z1201,(R Z4908 u78 78),Z1201,Z1201⟩,⟨Z1965,(R Z5474 u22 22),Z1965,Z1965⟩,⟨(R u113 Z2616 113),(R (R Z6278 u16 16) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7424 u92 92),(R u1 Z414 1)⟩,⟨Z1364,(R Z5064 u78 78),Z1364,Z1364⟩,⟨Z2086,Z5587,Z2086,Z2086⟩,⟨(R Z2865 u64 64),Z6470,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4292 u84 84),(R Z7799 u118 118),(R Z614 u92 92)⟩,⟨Z1576,(R Z5177 u78 78),Z1576,Z1576⟩,⟨(R u107 Z2240 107),Z5856,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R Z6715 u16 16),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u124 Z3307 124) 128),(R (R Z6775 u16 16) u118 118),(R u65 Z27 65)⟩,⟨Z724,(R (R Z4374 u23 23) u87 87),Z724,Z724⟩,⟨(R Z1619 u87 87),(R (R Z5222 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2301 45),(R Z5990 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3546,Z7029,(R Z188 u84 84)⟩,⟨Z990,(R (R Z4752 u78 78) u84 84),Z990,Z990⟩,⟨Z1862,(R Z5374 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2506 113),Z6162,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3760,(R Z7324 u16 16),(R Z351 u87 87)⟩,⟨Z1275,(R Z4941 u84 84),Z1275,Z1275⟩,⟨Z2012,(R (R Z5521 u23 23) u87 87),Z2012,Z2012⟩,⟨(R u49 Z2693 49),(R Z6334 u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z489,(R (R Z4128 u78 78) u84 84),Z7510,Z489⟩,⟨Z1416,(R (R Z5094 u22 22) u78 78),Z1416,Z1416⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5667,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,(R Z6542 u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z6822,(R u1 Z44 1)⟩,⟨Z809,(R (R Z4400 u23 23) u87 87),Z809,Z809⟩,⟨(R (R Z1672 u92 92) u94 94),Z5252,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),(R Z6038 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3601,Z7160,(R u65 Z227 65)⟩,⟨Z1006,(R Z4798 u84 84),Z1006,Z1006⟩,⟨Z1884,(R Z5407 u84 84),Z1884,Z1884⟩,⟨(R u49 Z2523 49),Z6214,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3811,(R (R Z7355 u16 16) u92 92),(R Z379 u16 16)⟩,⟨Z1306,(R (R Z4972 u23 23) u87 87),Z1306,Z1306⟩,⟨Z2051,(R (R Z5541 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2801,Z6390,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z522 43),(R Z4168 u78 78),(R Z7647 u92 92),(R u43 Z522 43)⟩,⟨Z1477,(R Z5116 u78 78),Z1477,Z1477⟩,⟨Z2202,Z5737,Z2202,Z2202⟩,⟨(R u43 Z3016 43),(R Z6616 u118 118),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,Z6876,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4484,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z5298,Z1770,Z1770⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6076,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z276,Z3649,Z7200,Z276⟩,⟨(R Z1091 u87 87),Z4849,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),(R Z5439 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2576 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z395,Z3866,(R Z7385 u16 16),Z395⟩,⟨Z1341,Z5006,Z1341,Z1341⟩,⟨Z2067,(R (R Z5561 u23 23) u87 87),Z2067,Z2067⟩,⟨Z2841,(R Z6436 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R Z587 u16 16),Z4220,(R Z7682 u118 118),(R Z587 u16 16)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z5147 u78 78),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u107 Z2227 107),Z5789,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6666,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩,⟨⟨⟨Z150,Z3489,Z6966,Z150⟩,⟨(R Z931 u84 84),Z4570,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1815 107),(R Z5351 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2435,Z6114,Z2435,Z2435⟩⟩,⟨⟨Z309,Z3708,(R Z7302 u16 16),Z309⟩,⟨Z1221,(R Z4913 u78 78),Z1221,Z1221⟩,⟨Z1970,(R Z5484 u22 22),Z1970,Z1970⟩,⟨Z2647,(R Z6288 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z437 65),(R Z3985 u84 84),(R Z7434 u92 92),(R u65 Z437 65)⟩,⟨Z1371,(R Z5069 u78 78),Z1371,Z1371⟩,⟨Z2091,Z5598,Z2091,Z2091⟩,⟨Z2873,(R Z6478 u118 118),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4314 u22 22) u23 23) u87 87),(R Z7837 u118 118),(R u45 Z622 45)⟩,⟨Z1584,(R Z5186 u78 78),Z1584,Z1584⟩,⟨(R u43 Z2246 43),Z5911,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u62 Z3179 62) u64 64),Z6725,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3236 u64 64),(R Z6748 u16 16),(R u1 Z9 1)⟩,⟨(R u45 Z634 45),(R Z4336 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1594 u23 23),(R Z5197 u84 84),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2270 107),Z5962,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z161,Z3498,(R Z6994 u92 92),Z161⟩,⟨(R Z957 u23 23),Z4608,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1830 107),(R Z5358 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6124,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z328,Z3716,(R Z7308 u16 16),Z328⟩,⟨(R Z1227 u22 22),(R Z4920 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z1984,(R Z5505 u22 22),Z1984,Z1984⟩,⟨(R u124 Z2659 124),Z6304,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z463,Z4056,(R Z7450 u92 92),Z463⟩,⟨Z1384,(R (R Z5077 u78 78) u84 84),Z1384,Z1384⟩,⟨Z2096,Z5624,Z2096,Z2096⟩,⟨(R u128 Z2884 128),(R Z6494 u92 92),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,(R Z6783 u92 92),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),(R (R Z4380 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1624 u87 87),(R (R Z5227 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2310 45),Z6006,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3557,(R (R Z7058 u16 16) u92 92),(R Z193 u84 84)⟩,⟨Z995,(R Z4761 u78 78),Z995,Z995⟩,⟨Z1870,(R Z5381 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2511 113),Z6182,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z357,Z3765,(R Z7336 u16 16),Z357⟩,⟨Z1283,(R Z4955 u22 22),Z1283,Z1283⟩,⟨Z2029,(R (R Z5526 u23 23) u87 87),Z2029,Z2029⟩,⟨(R u113 Z2725 113),Z6352,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z505,(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z7529 u92 92),Z505⟩,⟨Z1427,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1427,Z1427⟩,⟨Z2173,Z5709,Z2173,Z2173⟩,⟨(R Z2970 u60 60),(R (R Z6554 u92 92) u118 118),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,Z6833,(R u65 Z65 65)⟩,⟨Z820,(R (R Z4420 u23 23) u87 87),Z820,Z820⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5260,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3609,(R Z7177 u16 16),(R u65 Z239 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4815 u23 23) u87 87),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1889,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2530 49),Z6226,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z384,Z3823,(R (R Z7360 u16 16) u92 92),Z384⟩,⟨(R u30 Z1312 30),Z4979,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2056,(R (R Z5546 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2819,Z6406,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z545 107),(R Z4189 u84 84),Z7667,(R u107 Z545 107)⟩,⟨Z1506,(R Z5127 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2212 43),Z5757,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6630,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,Z6912,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1776,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1776,Z1776⟩,⟨(R u109 Z2360 109),(R Z6086 u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z289,Z3670,(R Z7238 u92 92),Z289⟩,⟨Z1133,Z4861,Z1133,Z1133⟩,⟨Z1950,(R Z5453 u22 22),Z1950,Z1950⟩,⟨(R u113 Z2602 113),(R Z6264 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z400,Z3878,(R (R Z7393 u16 16) u118 118),Z400⟩,⟨(R (R Z1355 u92 92) u94 94),Z5014,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2078,(R (R Z5571 u23 23) u87 87),Z2078,Z2078⟩,⟨Z2850,Z6452,Z2850,Z2850⟩⟩,⟨⟨Z593,Z4252,(R (R Z7744 u92 92) u118 118),Z593⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z5160 u78 78),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u107 Z2233 107),Z5807,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3143 109),Z6682,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3244 128),(R Z6764 u16 16),(R u65 Z20 65)⟩,⟨(R u109 Z663 109),(R Z4356 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1604,(R Z5202 u84 84),Z1604,Z1604⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5972,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨Z172,Z3517,Z7011,Z172⟩,⟨(R Z962 u23 23),Z4648,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1841,(R Z5365 u84 84),Z1841,Z1841⟩,⟨(R u49 Z2491 49),Z6140,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z335,Z3733,(R Z7314 u16 16),Z335⟩,⟨Z1247,Z4925,Z1247,Z1247⟩,⟨(R Z1992 u118 118),(R (R Z5512 u23 23) u87 87),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2666,Z6318,Z2666,Z2666⟩⟩,⟨⟨Z475,Z4080,Z7477,Z475⟩,⟨(R Z1407 u92 92),(R (R Z5081 u78 78) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2100,Z5653,Z2100,Z2100⟩,⟨(R u49 Z2908 49),Z6510,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,Z6794,(R u1 Z37 1)⟩,⟨Z758,(R (R Z4384 u23 23) u87 87),Z758,Z758⟩,⟨Z1630,(R (R Z5231 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u109 Z2314 109),(R Z6014 u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3581,(R Z7063 u16 16),(R u1 Z201 1)⟩,⟨Z999,Z4773,Z999,Z999⟩,⟨Z1876,(R Z5393 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2515 113),Z6190,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z365,Z3773,(R Z7340 u16 16),Z365⟩,⟨Z1292,(R Z4962 u22 22),Z1292,Z1292⟩,⟨Z2043,(R (R Z5532 u23 23) u87 87),Z2043,Z2043⟩,⟨(R u62 Z2745 62),(R Z6364 u92 92),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z509,(R Z4144 u78 78),Z7559,Z509⟩,⟨(R Z1439 u60 60),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2178,Z5717,Z2178,Z2178⟩,⟨(R u124 Z2986 124),(R Z6562 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3393,Z6857,(R u65 Z69 65)⟩,⟨(R Z824 u78 78),Z4434,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1745,Z5264,Z1745,Z1745⟩,⟨(R u45 Z2330 45),Z6058,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z258,Z3617,(R Z7183 u16 16),Z258⟩,⟨(R Z1068 u23 23),(R (R Z4821 u23 23) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1904 45),(R (R (R Z5425 u22 22) u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2551 113),(R Z6240 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z388,Z3829,(R Z7374 u16 16),Z388⟩,⟨(R u30 Z1319 30),Z4991,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2060,(R (R Z5552 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2834,Z6422,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4200 u23 23) u87 87),Z7673,(R u107 Z554 107)⟩,⟨(R Z1513 u94 94),(R Z5131 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2217 43),Z5767,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3044 107),Z6642,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R (R Z6922 u16 16) u92 92),(R u65 Z126 65)⟩,⟨(R Z906 u22 22),Z4540,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1780,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1780,Z1780⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6094,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z296,Z3675,Z7285,Z296⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R Z4905 u78 78) u84 84),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1961,(R Z5459 u22 22),Z1961,Z1961⟩,⟨(R u113 Z2612 113),(R Z6272 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z404,Z3883,Z7405,Z404⟩,⟨Z1360,(R (R Z5057 u78 78) u84 84),Z1360,Z1360⟩,⟨Z2082,(R (R Z5577 u23 23) u87 87),Z2082,Z2082⟩,⟨Z2859,Z6464,Z2859,Z2859⟩⟩,⟨⟨Z609,(R (R (R Z4260 u23 23) u84 84) u87 87),(R (R Z7755 u92 92) u118 118),Z609⟩,⟨Z1572,(R Z5167 u78 78),Z1572,Z1572⟩,⟨(R u107 Z2237 107),Z5828,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3151 109),(R Z6694 u118 118),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u124 Z3296 124) 128),(R Z6771 u16 16),(R u65 Z24 65)⟩,⟨(R u30 Z679 30),(R (R Z4370 u23 23) u87 87),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1611,(R Z5209 u22 22),Z1611,Z1611⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5982,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z180,Z3524,Z7024,Z180⟩,⟨(R (R Z985 u84 84) u87 87),Z4720,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1856,(R Z5369 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2499 49),Z6152,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z348,Z3756,(R Z7318 u16 16),Z348⟩,⟨(R (R Z1252 u84 84) u87 87),Z4933,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z1996,(R (R Z5516 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2681,Z6328,Z2681,Z2681⟩⟩,⟨⟨Z484,Z4108,Z7506,Z484⟩,⟨(R Z1411 u92 92),(R (R Z5087 u78 78) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5658,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2928 113),Z6526,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,Z6803,(R u1 Z41 1)⟩,⟨Z775,(R (R Z4392 u23 23) u87 87),Z775,Z775⟩,⟨(R u128 Z1660 128),Z5242,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2318 109),Z6032,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z7152,(R u65 Z221 65)⟩,⟨Z1003,(R Z4792 u84 84),Z1003,Z1003⟩,⟨Z1880,(R Z5399 u84 84),Z1880,Z1880⟩,⟨(R u113 Z2519 113),Z6204,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3795,(R (R Z7349 u16 16) u118 118),(R Z375 u16 16)⟩,⟨Z1302,(R (R Z4969 u23 23) u87 87),Z1302,Z1302⟩,⟨Z2048,(R (R Z5536 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2789,Z6384,Z2789,Z2789⟩⟩,⟨⟨(R u43 Z516 43),(R Z4160 u78 78),Z7638,(R u43 Z516 43)⟩,⟨(R u30 Z1471 30),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2198,Z5728,Z2198,Z2198⟩,⟨(R Z2997 u126 126),Z6610,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z3403,(R Z6870 u118 118),Z88⟩,⟨(R Z829 u78 78),Z4468,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1756,Z5276,Z1756,Z1756⟩,⟨(R u45 Z2334 45),Z6070,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z271 u22 22),Z3637,Z7191,(R Z271 u22 22)⟩,⟨Z1088,Z4828,Z1088,Z1088⟩,⟨(R u109 Z1924 109),(R Z5434 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2558 113),(R Z6248 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z392,Z3847,(R (R Z7379 u16 16) u118 118),Z392⟩,⟨(R u30 Z1324 30),Z5003,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2064,(R (R Z5558 u23 23) u87 87),Z2064,Z2064⟩,⟨(R Z2838 u87 87),Z6430,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z559,Z4210,(R Z7678 u118 118),Z559⟩,⟨(R Z1517 u94 94),(R Z5139 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2224 43),Z5775,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6658 u118 118),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3465,(R (R Z6928 u16 16) u118 118),Z139⟩,⟨Z927,Z4560,Z927,Z927⟩,⟨(R u43 Z1789 43),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6108 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z304,Z3684,(R (R Z7297 u16 16) u92 92),Z304⟩,⟨Z1218,(R Z4909 u78 78),Z1218,Z1218⟩,⟨Z1966,(R Z5475 u22 22),Z1966,Z1966⟩,⟨(R u113 Z2617 113),(R (R Z6280 u16 16) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3918 u23 23) u87 87),Z7428,(R u1 Z420 1)⟩,⟨Z1365,(R Z5065 u78 78),Z1365,Z1365⟩,⟨Z2087,Z5591,Z2087,Z2087⟩,⟨(R Z2866 u64 64),Z6472,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4296 u84 84),(R Z7819 u118 118),(R Z615 u92 92)⟩,⟨Z1578,(R Z5179 u78 78),Z1578,Z1578⟩,⟨(R u107 Z2241 107),Z5865,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z6716,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 (R u124 Z3308 124) 128),(R Z6776 u16 16),(R u65 Z28 65)⟩,⟨Z741,(R (R Z4375 u23 23) u87 87),Z741,Z741⟩,⟨(R Z1620 u87 87),(R (R Z5223 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2303 45),(R Z5992 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z189,Z3547,(R Z7037 u16 16),Z189⟩,⟨Z991,(R (R Z4753 u22 22) u78 78),Z991,Z991⟩,⟨Z1863,(R Z5375 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2507 113),(R Z6170 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3761,(R Z7326 u16 16),(R Z352 u87 87)⟩,⟨Z1276,(R Z4942 u84 84),Z1276,Z1276⟩,⟨Z2017,(R (R Z5522 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z6336 u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z495,(R (R Z4131 u22 22) u78 78),(R Z7512 u92 92),Z495⟩,⟨Z1418,(R (R Z5096 u22 22) u78 78),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5671,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z6546 u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z6823,(R u1 Z45 1)⟩,⟨Z810,(R (R Z4402 u23 23) u87 87),Z810,Z810⟩,⟨Z1678,Z5253,Z1678,Z1678⟩,⟨(R u109 Z2322 109),(R Z6040 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3602,(R Z7163 u118 118),(R u65 Z231 65)⟩,⟨Z1007,(R Z4801 u22 22),Z1007,Z1007⟩,⟨Z1885,(R Z5408 u84 84),Z1885,Z1885⟩,⟨(R u49 Z2525 49),(R Z6218 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z380,Z3813,(R (R Z7356 u16 16) u92 92),Z380⟩,⟨Z1307,(R (R Z4973 u23 23) u87 87),Z1307,Z1307⟩,⟨Z2052,(R (R Z5542 u23 23) u87 87),Z2052,Z2052⟩,⟨Z2804,Z6394,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z528 43),(R Z4170 u78 78),(R (R Z7648 u92 92) u118 118),(R u43 Z528 43)⟩,⟨Z1492,(R Z5117 u78 78),Z1492,Z1492⟩,⟨Z2203,Z5746,Z2203,Z2203⟩,⟨(R u43 Z3018 43),Z6618,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,(R Z6885 u16 16),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4492,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨(R u45 Z2338 45),Z6078,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z277,Z3654,Z7227,Z277⟩,⟨(R Z1094 u87 87),Z4851,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1936 109),(R Z5442 u22 22),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2579 49),(R (R Z6256 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z396,Z3868,(R (R Z7388 u16 16) u118 118),Z396⟩,⟨Z1342,Z5007,Z1342,Z1342⟩,⟨Z2068,(R (R Z5565 u23 23) u87 87),Z2068,Z2068⟩,⟨Z2843,Z6438,Z2843,Z2843⟩⟩,⟨⟨(R Z588 u16 16),Z4224,(R Z7691 u92 92),(R Z588 u16 16)⟩,⟨(R u30 Z1525 30),(R Z5149 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2228 107),Z5791,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6674 u118 118),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨Z152,Z3491,(R Z6972 u92 92),Z152⟩,⟨(R Z932 u84 84),Z4576,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1818 107),(R Z5352 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2456 u64 64),Z6116,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z315,Z3710,(R (R Z7303 u16 16) u118 118),Z315⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4914 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z1973,(R Z5487 u22 22),Z1973,Z1973⟩,⟨(R Z2649 u60 60),Z6294,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3987 u84 84),Z7442,(R u65 Z440 65)⟩,⟨Z1372,(R Z5072 u78 78),Z1372,Z1372⟩,⟨Z2092,Z5603,Z2092,Z2092⟩,⟨(R u128 Z2874 128),(R Z6480 u118 118),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4316 u22 22) u23 23) u87 87),(R Z7838 u118 118),(R u45 Z625 45)⟩,⟨Z1585,(R Z5189 u78 78),Z1585,Z1585⟩,⟨(R u43 Z2247 43),Z5954,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,Z6726,Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37186 ok37186)
