import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s12326 : Store4 := (node (node (node (node (node (lf 90117) (lf 139100906021045) (lf 3522841) (lf 1080966172667084858)) (node (lf 10671480971) (lf 100948774286038799349235726) (lf 3342701) (lf 846766899831537684)) (node (lf 319523) (lf 193520556818512) (lf 105558753935384) (lf 12617416760)) (node (lf 16040583339) (lf 62129856946225) (lf 105564391079976) (lf 16040583339))) (node (node (lf 2483101701) (lf 12953575583) (lf 3326251) (lf 1080976068271767624)) (node (lf 15944596496403) (lf 5436448841) (lf 286744) (lf 90170691846180)) (node (lf 6641602578041397330052) (lf 7852630117) (lf 12080021532) (lf 6641602578041397330052)) (node (lf 32439150206995) (lf 68727329415253) (lf 17047060606) (lf 32439150206995))) (node (node (lf 9597689991) (lf 97926681079912863791333380) (lf 3547567) (lf 936823494652854280)) (node (lf 1261038683667202056) (lf 974919) (lf 1597512) (lf 129753110380600)) (node (lf 57728185999397) (lf 7449960523) (lf 927853678659469340) (lf 57728185999397)) (node (lf 64325255864357) (lf 2072701) (lf 12483035194) (lf 64325255864357))) (node (node (lf 10403029131) (lf 42336231399437) (lf 3318163) (lf 87970326413324)) (node (lf 1302559) (lf 6510321741) (lf 10603446296) (lf 90167738564644)) (node (lf 103915460059301) (lf 9298240007368016167084) (lf 112160789856286) (lf 103915460059301)) (node (lf 11585104751532957909034) (lf 139654890127552) (lf 13825212494) (lf 11585104751532957909034)))) (node (node (node (lf 1106053) (lf 139100905971885) (lf 3522845) (lf 1135009369001033786)) (node (lf 1006739465) (lf 1071971074416656526) (lf 3252619) (lf 103364025581588)) (node (lf 1368227) (lf 876647) (lf 1144027563506122776) (lf 1062963868517335120)) (node (lf 16040386703) (lf 62129722695761) (lf 864783493874843688) (lf 16040386703))) (node (node (lf 2483200005) (lf 17114325151) (lf 3195187) (lf 7674476113383164837896)) (node (lf 46732801187861) (lf 62128917192777) (lf 286748) (lf 10737877040)) (node (lf 8412526040113556504708) (lf 7852564517) (lf 13690830876) (lf 8412526040113556504708)) (node (lf 837768498751226002) (lf 8523800691) (lf 113261777895476) (lf 837768498751226002))) (node (node (lf 1677795333) (lf 125357547602052) (lf 3424585) (lf 936852085713534984)) (node (lf 1946378251) (lf 1007691) (lf 786499) (lf 114361827065936)) (node (lf 11342758052) (lf 16040943787) (lf 1080977167783411740) (lf 11342758052)) (node (lf 103915996881045) (lf 1139548160517701820) (lf 12885491776) (lf 103915996881045))) (node (node (lf 11476787339) (lf 130306155323595) (lf 3473761) (lf 765699907515662356)) (node (lf 10551960982613777367054) (lf 6241820701) (lf 1409048) (lf 114361826410544)) (node (lf 103915460010125) (lf 69826572574799) (lf 138549069316126) (lf 103915460010125)) (node (lf 105016045559987) (lf 3219847) (lf 16107044948) (lf 105016045559987)))) (node (node (node (lf 1138823) (lf 1564735) (lf 3195173) (lf 7600977398250670227520)) (node (lf 3288440841) (lf 53331750412365) (lf 3391869) (lf 90170691289124)) (node (lf 10773348921001831055364) (lf 1876163) (lf 756691601501437980) (lf 10773348921001831055364)) (node (lf 130854635782286) (lf 13577312605488510795824) (lf 1080962878159061044) (lf 130854635782286))) (node (node (lf 11074084997) (lf 175926223028272) (lf 3162431) (lf 7674512142180183867400)) (node (lf 12080816274) (lf 132505178595533) (lf 10940039198) (lf 10738368560)) (node (lf 11342766215) (lf 7449927719) (lf 16107044892) (lf 11342766215)) (node (lf 1482805) (lf 8389615723) (lf 139650057355316) (lf 1482805))) (node (node (lf 9195012228) (lf 12101532530700077023240) (lf 3359055) (lf 8707800026287440527368)) (node (lf 12550660251) (lf 1810635) (lf 16912449571) (lf 104464343007294)) (node (lf 1342104577679573002) (lf 13429788193594314408036) (lf 11544018974) (lf 1342104577679573002)) (node (lf 35737953542185) (lf 17114816703) (lf 138551351017536) (lf 35737953542185))) (node (node (lf 5167620109) (lf 130306960662733) (lf 3162467) (lf 103364831641620)) (node (lf 104464276209806) (lf 16980353229) (lf 13690830872) (lf 1062963868517138480)) (node (lf 1062952877763674276) (lf 17114734831) (lf 7527136360068471586846) (lf 1062952877763674276)) (node (lf 7010609527555859234970) (lf 3326211) (lf 16912449632) (lf 7010609527555859234970)))) (node (node (node (lf 1597579) (lf 69823216705567) (lf 3211559) (lf 8855365002464456196160)) (node (lf 1225023082331209736) (lf 5436465225) (lf 3539325) (lf 936838893184614436)) (node (lf 99517145063557) (lf 1597603) (lf 86867861291036) (lf 99517145063557)) (node (lf 7583703081) (lf 16175177937) (lf 1409108) (lf 7583703081))) (node (node (lf 11074183301) (lf 565315) (lf 3350935) (lf 7674584199774221926408)) (node (lf 1677910023) (lf 64327135043605) (lf 12482797626) (lf 12617777208)) (node (lf 26940786663461) (lf 1925227) (lf 105558753935388) (lf 26940786663461)) (node (lf 29140480991253) (lf 16980598971) (lf 12482838586) (lf 29140480991253))) (node (node (lf 2885787659) (lf 99740291179273090748661770) (lf 3490133) (lf 720657313635139596)) (node (lf 10478164980977407000588) (lf 1663131) (lf 229400) (lf 801730897383931940)) (node (lf 12550774955) (lf 139104396091565) (lf 7084360459103108497438) (lf 12550774955)) (node (lf 1405158271937314856) (lf 2089153) (lf 16912449608) (lf 1405158271937314856))) (node (node (lf 112161729912970) (lf 8707854109071898132620) (lf 3228009) (lf 1062937482922655764)) (node (lf 12886220958) (lf 778271) (lf 16107044888) (lf 1071986461069115440)) (node (lf 12819194023) (lf 17114718415) (lf 1080950779504295966) (lf 12819194023)) (node (lf 106115557187765) (lf 3227925) (lf 139654889193596) (lf 106115557187765))))) (node (node (node (node (lf 90119) (lf 139100906021037) (lf 3375389) (lf 927843784262795322)) (node (lf 10671480967) (lf 100949364644900102929465358) (lf 3457393) (lf 738671710534139924)) (node (lf 352291) (lf 843877) (lf 105559559241752) (lf 114361826607184)) (node (lf 16040419471) (lf 62129856913489) (lf 11274977320) (lf 16040419471))) (node (node (lf 1409392645) (lf 12819325087) (lf 3178801) (lf 131948912312392)) (node (lf 29139004497941) (lf 62128917192781) (lf 548888) (lf 93469226237994)) (node (lf 8412526040113757855906) (lf 7315693637) (lf 12482723868) (lf 8412526040113757855906)) (node (lf 11289920812058490978322) (lf 68727329169461) (lf 131952938975316) (lf 11289920812058490978322))) (node (node (lf 11208302727) (lf 97926681115943859833552900) (lf 3178821) (lf 1071931485487235080)) (node (lf 1269787) (lf 581655) (lf 13826023502) (lf 10738368568)) (node (lf 57728186064937) (lf 7449960491) (lf 112156629106716) (lf 57728186064937)) (node (lf 64325255864341) (lf 1711436586065756252) (lf 131953878499386) (lf 64325255864341))) (node (node (lf 11476770955) (lf 59928551710733) (lf 3375457) (lf 87970460073998)) (node (lf 10551960965571011592206) (lf 8389402717) (lf 864777994168942616) (lf 103365099814948)) (node (lf 103915460059277) (lf 1957999) (lf 10603888670) (lf 103915460059277)) (node (lf 11585104751532957909018) (lf 3162371) (lf 131955220676686) (lf 11585104751532957909018)))) (node (node (node (lf 1138821) (lf 1135012671898730676) (lf 3359007) (lf 918839882200711232)) (node (lf 3288457229) (lf 130855844044942) (lf 3449251) (lf 81371645542420)) (node (lf 1400995) (lf 106994141370981130044981282) (lf 138546787385368) (lf 1071971067906293840)) (node (lf 16040583311) (lf 62129722695729) (lf 12081004596) (lf 16040583311))) (node (node (lf 4630814725) (lf 1581121) (lf 3227955) (lf 720654014831771656)) (node (lf 83418980840614172431630340) (lf 6510223433) (lf 1335324) (lf 12617777200)) (node (lf 1324080283297005574) (lf 15906676901) (lf 13825064988) (lf 1324080283297005574)) (node (lf 1089973376486105250) (lf 8523800679) (lf 12080283700) (lf 1089973376486105250))) (node (node (lf 2751668233) (lf 5302198343) (lf 3342667) (lf 7674701293364533772296)) (node (lf 3959660571) (lf 614427) (lf 1597536) (lf 12617777256)) (node (lf 11342758024) (lf 1941613) (lf 92369580261406) (lf 11342758024)) (node (lf 103366241173668) (lf 14093884496544902529118) (lf 112163071557696) (lf 103366241173668))) (node (node (lf 1155085) (lf 130305886871693) (lf 3490145) (lf 87970862727188)) (node (lf 87971601793166) (lf 8389369933) (lf 12080021528) (lf 12617318448)) (node (lf 130304812884133) (lf 69826438324303) (lf 139648580960286) (lf 130304812884133)) (node (lf 103916399648939) (lf 3227907) (lf 16912449620) (lf 103916399648939)))) (node (node (node (lf 1204359) (lf 35738356244511) (lf 3227941) (lf 918839883542921280)) (node (lf 5436219405) (lf 62127843434573) (lf 3416479) (lf 801730904363253796)) (node (lf 99517413531813) (lf 1990887) (lf 10603446300) (lf 99517413531813)) (node (lf 130854635749518) (lf 13577312605488242360368) (lf 12483657786) (lf 130854635749518))) (node (node (lf 10000375941) (lf 175926222979120) (lf 3211583) (lf 87970057420808)) (node (lf 12080816260) (lf 16107839694) (lf 1409059) (lf 97867272749106)) (node (lf 15503532199) (lf 16040911015) (lf 16912449564) (lf 15503532199)) (node (lf 31339638579237) (lf 8389615675) (lf 864790090139303988) (lf 31339638579237))) (node (node (lf 11275411590) (lf 12101532530700077006856) (lf 3457359) (lf 8781587002582412951560)) (node (lf 12550627475) (lf 2056413) (lf 138546787385379) (lf 10738368616)) (node (lf 1342130966965346338) (lf 13429734148749317144652) (lf 837764099294576670) (lf 1342130966965346338)) (node (lf 35737953542169) (lf 140204511707326) (lf 139650862661696) (lf 35737953542169))) (node (node (lf 112711552835717) (lf 130305886822541) (lf 3195235) (lf 855771900063236116)) (node (lf 12886220958) (lf 794719) (lf 13825064984) (lf 1071971067906097200)) (node (lf 1062944631225090188) (lf 16175194319) (lf 864777995511398430) (lf 1062944631225090188)) (node (lf 9224227824150620029098) (lf 3350935) (lf 17046683744) (lf 9224227824150620029098)))) (node (node (node (lf 1597587) (lf 1432179870104240158) (lf 3162411) (lf 1080969471202066496)) (node (lf 3422724115) (lf 62128917192783) (lf 3359103) (lf 90170691747876)) (node (lf 125906229469349) (lf 8929278100447367282850) (lf 11274616860) (lf 125906229469349)) (node (lf 7583834161) (lf 132507124990160) (lf 1409120) (lf 7583834161))) (node (node (lf 13221798021) (lf 1614019) (lf 3408193) (lf 7674593206973476683784)) (node (lf 31337759285257) (lf 12544200348022960848916) (lf 12885426211) (lf 107762877497400)) (node (lf 31338833174565) (lf 7449976939) (lf 105559559241756) (lf 31338833174565)) (node (lf 64324987412517) (lf 17114816699) (lf 112162668904506) (lf 64324987412517))) (node (node (lf 5033271307) (lf 13893214411) (lf 3359067) (lf 87970325856268)) (node (lf 1279072873654468628) (lf 2056347) (lf 105557411463192) (lf 846774597486788644)) (node (lf 11611234443) (lf 132507057627309) (lf 9297969747952281223198) (lf 11611234443)) (node (lf 1531963) (lf 2072817) (lf 13690896460) (lf 1531963))) (node (node (lf 112161729912964) (lf 8707854107422429315212) (lf 3178861) (lf 87970863284244)) (node (lf 12886220958) (lf 1585320401457348688) (lf 16912449560) (lf 103366038847538)) (node (lf 11476983951) (lf 1974385) (lf 1144001175227105310) (lf 11476983951)) (node (lf 106115557187757) (lf 3375385) (lf 9371810782835944980538) (lf 106115557187757))))) (node (node (node (node (lf 548875) (lf 106115557138605) (lf 3391773) (lf 8855364999165921312826)) (node (lf 13892837519) (lf 100949364644900102929432590) (lf 3482023) (lf 801722101290909716)) (node (lf 417827) (lf 876645) (lf 1144019866924613656) (lf 1071971073140834384)) (node (lf 12819161231) (lf 62129856913457) (lf 11275075624) (lf 12819161231))) (node (node (lf 2483134469) (lf 17114325179) (lf 3211569) (lf 1080976068271931468)) (node (lf 46731190542357) (lf 6510223437) (lf 1597464) (lf 93469226631210)) (node (lf 8412490009117514285188) (lf 7315693605) (lf 12885426204) (lf 8412490009117514285188)) (node (lf 102816485367955) (lf 13724936101522781798452) (lf 102266661453876) (lf 102816485367955))) (node (node (lf 1122313) (lf 125358017388738) (lf 3293509) (lf 7674647250169005228040)) (node (lf 2080612379) (lf 974871) (lf 1597524) (lf 104466222415934)) (node (lf 92919941079177) (lf 7181262891) (lf 1144026463994478620) (lf 92919941079177)) (node (lf 64324987297813) (lf 1711436586065690716) (lf 138550948364346) (lf 64324987297813))) (node (node (lf 13624254603) (lf 59928551661581) (lf 3408225) (lf 103364831592462)) (node (lf 10551960982613777399830) (lf 6510321693) (lf 11274616856) (lf 103365502369834)) (node (lf 130304812884139) (lf 69826572574827) (lf 10603986974) (lf 130304812884139)) (node (lf 11585104751532957843482) (lf 3187075) (lf 138552290541646) (lf 11585104751532957843482)))) (node (node (node (lf 1204357) (lf 1135012671898730668) (lf 3522847) (lf 105559559307328)) (node (lf 5435940877) (lf 130855776895118) (lf 3187075) (lf 103364026073108)) (node (lf 1466531) (lf 1892581) (lf 139646433230872) (lf 8781713142954398154832)) (node (lf 104465014505614) (lf 62129722499121) (lf 864790096044884020) (lf 104465014505614))) (node (node (lf 9463472261) (lf 35738356228145) (lf 3178809) (lf 7674485120582419595272)) (node (lf 98966046916740) (lf 7583965257) (lf 548892) (lf 114359947362352)) (node (lf 1324114368224616482) (lf 15369543845) (lf 688156) (lf 1324114368224616482)) (node (lf 1089970077883973778) (lf 2056315) (lf 12080382004) (lf 1089970077883973778))) (node (node (lf 4899151881) (lf 57729259970569) (lf 3391821) (lf 7674728314962298044424)) (node (lf 3959676955) (lf 1007643) (lf 16107044899) (lf 129754989854828)) (node (lf 11342741640) (lf 68726792478797) (lf 7084306415907579953182) (lf 11342741640)) (node (lf 103366241173652) (lf 14093884496544902398014) (lf 12885590080) (lf 103366241173652))) (node (node (lf 1946263563) (lf 130306155323589) (lf 3514795) (lf 801728704534691860)) (node (lf 104464343359642) (lf 6241755165) (lf 12482723864) (lf 130854501072944)) (node (lf 130304812884109) (lf 16175194347) (lf 7084387480700872769566) (lf 130304812884109)) (node (lf 103916399648923) (lf 3252619) (lf 17046683732) (lf 103916399648923)))) (node (node (node (lf 1597575) (lf 69823350956091) (lf 3309861) (lf 9371864829330008408128)) (node (lf 1225023080049508360) (lf 53331750412361) (lf 3441021) (lf 90170691354660)) (node (lf 95119098552453) (lf 1892515) (lf 864777994168942620) (lf 95119098552453)) (node (lf 4362477609) (lf 16175194349) (lf 12886310976) (lf 4362477609))) (node (node (lf 11074117765) (lf 12953559201) (lf 3244351) (lf 103364831543304)) (node (lf 1677910035) (lf 16107839692) (lf 1597612) (lf 936846589766008882)) (node (lf 1035920284480454790) (lf 62129453998121) (lf 17046683676) (lf 1035920284480454790)) (node (lf 31339638579221) (lf 8523833403) (lf 1080962874132299828) (lf 31339638579221))) (node (node (lf 11275411588) (lf 1663051) (lf 3391829) (lf 936823497069035528)) (node (lf 12550627467) (lf 1810587) (lf 138546787385411) (lf 129753110446188)) (node (lf 1342130965958639626) (lf 130307900154029) (lf 98966650126366) (lf 1342130965958639626)) (node (lf 31339638497305) (lf 2089213) (lf 688200) (lf 31339638497305))) (node (node (lf 94567463469188) (lf 130306960629901) (lf 3342691) (lf 936836693356052500)) (node (lf 1319070) (lf 778319) (lf 688152) (lf 129749620686896)) (node (lf 1062952877763674252) (lf 16040943823) (lf 864777996316704798) (lf 1062952877763674252)) (node (lf 9224227824150620029082) (lf 3547567) (lf 138554572243056) (lf 9224227824150620029082)))) (node (node (node (lf 7158066364012550996100) (lf 12953575611) (lf 3195179) (lf 1080969471202164800)) (node (lf 12013707411) (lf 6510223439) (lf 3383707) (lf 1062939682751217700)) (node (lf 99517413499013) (lf 7315726437) (lf 864783491727163420) (lf 99517413499013)) (node (lf 1369155863667154984) (lf 7852679219) (lf 16107536496) (lf 1369155863667154984))) (node (node (lf 1006706695) (lf 1663171) (lf 3506497) (lf 7674611221371986198536)) (node (lf 1261021641035644936) (lf 12544308438262509879316) (lf 12885450816) (lf 114359947362360)) (node (lf 31339370061861) (lf 7315742795) (lf 1144019866924613660) (lf 31339370061861)) (node (lf 64324987412501) (lf 16846315707) (lf 113262180548666) (lf 64324987412501))) (node (node (lf 2885804043) (lf 1679437) (lf 3391835) (lf 87970325921804)) (node (lf 1279072873654468620) (lf 137453719077018) (lf 94568603435032) (lf 801730901410463780)) (node (lf 102815948431499) (lf 130307497500845) (lf 102265185058846) (lf 102815948431499)) (node (lf 34638576115755) (lf 2072769) (lf 131955086458956) (lf 34638576115755))) (node (node (lf 1171471) (lf 8707854109071898083468) (lf 3244397) (lf 6567779561946705330196)) (node (lf 1573025) (lf 1585320401457348688) (lf 17046683672) (lf 97864319959090)) (node (lf 16040419495) (lf 62129856946281) (lf 94569274966056) (lf 16040419495)) (node (lf 139101174472891) (lf 3408153) (lf 927843783054786618) (lf 139101174472891))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139101174472885) (lf 3440925) (lf 1080966172667281466)) (node (lf 927828394254614662) (lf 114363102478478) (lf 3178869) (lf 801722105317441556)) (node (lf 1351843) (lf 827459) (lf 1144026463994478616) (lf 130854501073000)) (node (lf 16040583335) (lf 62129856716849) (lf 138549740404776) (lf 16040583335))) (node (node (lf 4630618117) (lf 140200551866527) (lf 3162419) (lf 720652915320127496)) (node (lf 46732801155093) (lf 7583965261) (lf 139651063988248) (lf 93469226729514)) (node (lf 8412526037914533249156) (lf 7852564549) (lf 589852) (lf 8412526037914533249156)) (node (lf 133603213615283) (lf 13724904574675183108148) (lf 105565196386356) (lf 133603213615283))) (node (node (lf 1677795335) (lf 1026932878448541828) (lf 3342661) (lf 936823494652919816)) (node (lf 1946378259) (lf 761883) (lf 786467) (lf 107764757299268)) (node (lf 92919873962120) (lf 15906726059) (lf 113256140750876) (lf 92919873962120)) (node (lf 103915996995749) (lf 16980484285) (lf 139650460008506) (lf 103915996995749))) (node (node (lf 10403045515) (lf 100344827939109294114947084) (lf 3440993) (lf 738678309751390228)) (node (lf 10551960982613777399822) (lf 8389369941) (lf 864783491727163416) (lf 130849266139184)) (node (lf 130303739125901) (lf 69826572574823) (lf 131951999451166) (lf 130303739125901)) (node (lf 11585104749883086422042) (lf 3195139) (lf 786516) (lf 11585104749883086422042)))) (node (node (node (lf 1597573) (lf 1135012671898681516) (lf 3178789) (lf 1080969471201968192)) (node (lf 3288457225) (lf 1712209) (lf 3219847) (lf 765702107344224292)) (node (lf 10773348927599102173218) (lf 1990885) (lf 1144052852273938456) (lf 1071986461069115496)) (node (lf 130854635782310) (lf 62129454063665) (lf 918833291573428276) (lf 130854635782310))) (node (node (lf 10000343173) (lf 175926223028280) (lf 3359035) (lf 720657313366704136)) (node (lf 10000416900) (lf 7584096337) (lf 1597468) (lf 10738270256)) (node (lf 10847144904496058220550) (lf 7449944167) (lf 786460) (lf 10847144904496058220550)) (node (lf 1089973376418857106) (lf 8523849851) (lf 138550545711156) (lf 1089973376418857106))) (node (node (lf 92368171745412) (lf 12101424440460528091144) (lf 3490125) (lf 936823496263729160)) (node (lf 10671579283) (lf 104576584825608356753915930) (lf 16107044931) (lf 130854501482606)) (node (lf 1400875) (lf 68727060930637) (lf 756691605259616286) (lf 1400875)) (node (lf 103366241058964) (lf 14093884496544365527102) (lf 12885688384) (lf 103366241058964))) (node (node (lf 1946263557) (lf 114912724033677) (lf 3539297) (lf 87970862792724)) (node (lf 104464343359630) (lf 8389369885) (lf 12885426200) (lf 114356189265968)) (node (lf 846771849111306380) (lf 16175194343) (lf 9371783745845017919518) (lf 846771849111306380)) (node (lf 138001394393267) (lf 3293443) (lf 16107044960) (lf 138001394393267)))) (node (node (node (lf 1204363) (lf 69823350956063) (lf 3162407) (lf 927847082797678656)) (node (lf 1225023082331226120) (lf 62127843434569) (lf 3506557) (lf 855774099891798052)) (node (lf 125905692598437) (lf 1990851) (lf 918821190502694940) (lf 125905692598437)) (node (lf 62126769446953) (lf 16175194321) (lf 1409096) (lf 62126769446953))) (node (node (lf 13221601413) (lf 106115624304800) (lf 3309887) (lf 936836692550746120)) (node (lf 2080579607) (lf 696403) (lf 12482723875) (lf 97867273240626)) (node (lf 1384489) (lf 13282160193960349040680) (lf 864793387331960860) (lf 1384489)) (node (lf 64325255864371) (lf 17114833147) (lf 105565599039546) (lf 64325255864371))) (node (node (lf 1006739467) (lf 5302231115) (lf 3424597) (lf 720654015100207116)) (node (lf 1279038238836817932) (lf 2056395) (lf 86863432089624) (lf 1071946878650023972)) (node (lf 10994736881380117200906) (lf 132507057823917) (lf 6862999530218191224862) (lf 10994736881380117200906)) (node (lf 35737953443865) (lf 2089201) (lf 16107044936) (lf 35737953443865))) (node (node (lf 112159649513604) (lf 8707800064226900869260) (lf 3211625) (lf 87970863185940)) (node (lf 12886220958) (lf 1040479) (lf 786456) (lf 130849266532400)) (node (lf 1062952877763625100) (lf 17114718439) (lf 86867861635102) (lf 1062952877763625100)) (node (lf 9224227824150619963546) (lf 3522833) (lf 139654083887216) (lf 9224227824150619963546)))) (node (node (node (lf 1089541) (lf 106115691405471) (lf 3244331) (lf 112156629106760)) (node (lf 1220629) (lf 7583965263) (lf 3506559) (lf 1071946882005975076)) (node (lf 125906229502117) (lf 7852597349) (lf 1409052) (lf 125906229502117)) (node (lf 1466419) (lf 16846315699) (lf 16912842876) (lf 1466419))) (node (node (lf 2617368583) (lf 1613893) (lf 3522881) (lf 103363220209672)) (node (lf 1261038683667218452) (lf 974931) (lf 13087801408) (lf 10738270264)) (node (lf 57727649128485) (lf 7315742763) (lf 6443040796) (lf 57727649128485)) (node (lf 31339638464533) (lf 16846250171) (lf 12482936890) (lf 31339638464533))) (node (node (lf 9597722763) (lf 59928551710789) (lf 3490139) (lf 103364831576076)) (node (lf 1279072873654419468) (lf 6510321749) (lf 810734797835190296) (lf 103365099323428)) (node (lf 8633913990596238000266) (lf 139104127393965) (lf 105563719991326) (lf 8633913990596238000266)) (node (lf 11584834533905444192282) (lf 1974465) (lf 13825114190) (lf 11584834533905444192282))) (node (node (lf 5301854223) (lf 100949364644900102929465414) (lf 3309933) (lf 738671706507608084)) (node (lf 303139) (lf 193520556818524) (lf 864793387331960856) (lf 103366039339058)) (node (lf 12819193999) (lf 62129856946257) (lf 102265856147496) (lf 12819193999)) (node (lf 103916399665325) (lf 3424537) (lf 102261024423994) (lf 103916399665325))))))
set_option maxRecDepth 524288 in
private def p12326 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6cc09d810e8017002c015c0050c72190400fc13d0c8d002e0018645000a18e407f800b0c7605e40c381850c7a194c3168119083e1224209802a8017000c32280050c72002c032863d000a18e408780d3081e18b4246818b003d01960c0865306621ccc20b848d081e01760018645000a18e4015c10f001706cc3234003801618ec0908079081e123420d84170c8e001431c8641027a03fc080812d025618f418480028017002c325812100f2103c246841b000a18e407f8179030e061408d863c8017048403c840f091a106c00286390c8203fc0058629011618b40c4817b0ca618f41a1812480171904323822d0242001431c813d00f210442478425033a04a431e800b0c5a062432983850c9d002e03d812100f210542308445081e123420d810d000a18e407f805d0c92055419f865102da002c12e827504e619340158075002e01941cf81ae8057001431c802b006618c41218654825301ec086817d0e2a02b61a3806302ce057a03dc72f0c92001431c81db01fe07bc0f6812100f2103c246841b02a21cec3148651015a05b400540798c8e001431c8641027a043a005c079001601ea087c0050c7203fc08783290ca9049602c81548243191c00286390382195208dc6530c5a04661a1811881a700fc07f811b025e0c0c184810f01a6046208dc0ff082e1064246848f081e10740878305023301740aa40d384fa103a056c26b04ea0b7201cc09d006602b200fc65306620d0c08c40058c92007c002811b0c9e191c01c863d020604dc320816b02d21944314833f071601640aa841b07ca108c0ce822d011604943254005823600e431e8107000a0cfc1a186510ca60cac0698129006a062421540d38c92071c0e48644800b007c08d864f000a0cbc3298647007218f408181370c82041c06981870312192c316842b045a017401a81550252106c19583e50ca2108c1c5819c81a7046c3278005065e194c090801f0c8e00e431e8103026e1cf4320822d05a2054c0ec87350835001632480d3038e001432240d38c8e19040d5864b045a192439e80d30b19072601c863d02061cf40e486310caa026c1ce83ed03f906ae08d864903561914327873d0c82041c0028185030e10ac3298035070a04a43968590800b193c01c863d020607243188655073a0c7c0fe83e5083611c40aa8005061507f6327831f0e7a121c12483a683eb122423c4131843a07c208dc14b003d04660818417083604bc001c00302a9034e11a863680d30f8c0034039803e04dc39e86410c8e1cfc0fa811b00d208b4324864b0072071c31886550c8a026c1ce810501a618ec0d1842907d210641f9812c81a7191c3208069045a05e4325406981a6192c200864100d2034c325801f026e19040c08101082e0f94211819d06f60d8438a40d3803e04dc0fe83e5082e034c080863a81a7034c39f859d0c9e19040be83850ca5034e320806903fa0f9420b847b0422007c0fa811b02321cfc09b810702be040431d8131026612d42ca801d063607e40d280d288f70d1c1a4839a83fb007c09b8641084607f41bd819c83fb11ec39f81fd0b290d8600f81f502361cfc083834702be0d84100864888f71904034c06300d21caa0fec1fd0846007c0fa81190e7e04dc320819d0e2a060c03a872a8887022c31441fd803e07d408d873f020e0d1c0af836103fa1922215c6290e5219020fac73f0e7a162a069c317077a007406981f487e70cc41f94101820204b40958331007e194c0c1862c884f0cbc1c28336880305e431d424384720c9c15c82428073041c01c81c90251007e00f864887eb0fd420043f38302194a093c42b0912107a092c1850c5904860c3864a803f1954320801f039218c4323812102d20494326864f0572050c2be41218c520484092864d0caa0c9c00f81c90c620ae439e81c70c8a0e7439b801f039218c40e38645013619541ce81050e7a049a1f6c3e5024f109c0d14121803e072431881c70c8a026c32a839d020a1cf40b0816b0c7a194419f805902aa107c1f6842b0345007e32a873d0c8200ec3268327003e0cac327865107160484314827704ca163c0b081230c790486083803502d20482091c33f02060fca00fc655007619341938239020e048c093816102d205ac00f80390c7a18a432886310206016419f826505720554121841b091a110a1f9c05904ca0d4c23d83e508360552196c3f3090100ee083803b065a049a39ec73d0c8a1d04323474388f60d4a23ac73b067e108418583f308e91d060db86548e5f1cbc31e473d8e7a18c404e8039036202b239fc1610c911cf632381c30ca91cee19f815282a301640a84739891e1072168c1dd05a2191239bc3e5090e0e9a39ac48d085906ae08381c70355091e11d803b065a091a124c2b90c9a08ec01d832d04911cce080812c85a3071c324427d891a106a13bc27d05a209da092c10700760cb409247318912104a397c1eb0c911cb6195839a861f0d4c20d848d08f506ae0f481a90356003418781288e5718a4394c08b0c591c9e24e840a877f0efc1de831a8e4b119422ac49308a91c8e22b848b080d1c8617280d905fa1c7e202871d892611920f9c3b902b2080c0fb41f183e60b6c0f8471b819e03c238cc0d101d91c5e17982df05fd1c56329865107021902389c2f3055e0c02032c06100ca0b72388c0ff0221) (ReplayFast.packedGroup 6 0x48a207c33f02a90fe610b82150ab9054e0a9840e879706fc371402180421c420c2c29b06d20fe41e582c1048a061413f43f987f2127a221c2e50883046417f443f83ba11a221ec00d00ed10e60388098858f105c0d040df81be0b1c36e81c30cf90b1e0e081bf0d0d037e37e8685038a1b6206bc0d7058e037a219c2e10489018e031807682a709f40a9434986921192169c2d305aa07da067c0cf01d910c61d18064885f05640ba442d88ca05421cfc15903e106b61cf81ac885307ec21443f7869e0fda215c07105da03721fbc3b307890b3e167849680f701ec15e418985ce0e8c0c483f686930d2413340c181820912214c21d084b05640fb441d82b205ba1b2c19d0e72109219cc0cb05de0372198c6570c5602443314305855e0912135c2e50609094e06580dc818309ac23140b380960302058c0b3001a02c2120c3310b2a0f7c2ce405b865e100a003c2410672001a013c23902020ba415b80cb076a036419783cb004e016c130836906ca094a198c59507ba0cc220dc25b06cf021414643318b3213a420d851f0b36167c2ca83d905d202940a88465003e036c17480a502a2119422a82bd0742007c1848243064e08e42318101059a12cc2d0841d058a043c1e5836706ca0cc4219821a883b02940a88467025e02f402685968837166428f841109d1106618484178e3e054220ac0a508270ba42024411814a0ba4062859b004b00940a8440d834e0c6a04bc46f03de025a205c2df048904861d181208813033410c83b500b9076603f81d90505101618284018e3e0bfa1ffc3bb07a50fe60958244867b03c4040c0810106007213dc27b07910ae6185874284b30cf4197425384b2001a0c2c18508d1094614282830586076616580e28293010c0a4406980d207620b1c25304a20ae40b143f785ce029c1d182bc84f70b5c13d42c985920f2a1f9c0d101e10fc60178050849f0b0c1274337866e0cc423b43ef816e031407143ed85ca0bfc06284630e4e038a1f5c24308aa119412243e9875e0f321f3c49507850a06165828087cb0b9412242f98806036a034c069085909a613482dc8207040c23a407985c601e2002c2f900090496174812482770bcc09d43e385e61c82032c2df00c9059e17781668603040c39d40e785f2039a0d1c2f30601041608281a282ab040c0aa41578206055a0a9c10302a5090611c824085030bd414042bd856e0af21e6c2f70799038e17c80e281d30be407443cf85ee0f3a1e5c2f707950a1617a828484ff0bd413f428385ea0a0a167c46d059d0bf624482fc86c312241fc4331891e0cc2195c49306550d26249844c865f12741974347893a10ba12cc43904b10ce621c8446861712341854069891a01a2185c47106150cc6239830a859f117c167432f88b60b3a195c45d059d09662258258800f0fc400342fd87d6001a0bcc2f302f1091617982fc82530434094423b8476091209ac109026906b608681ac8653070c0e286de815b0e8c056430985de034a01fc3a3007d0c1e24b846d089d02b615b82ef01590c1606280da815b0f0c05480ac82a30bcc0a8403f85de00fa17fc2f305fd0c0e17480a501a50bee245844885770adc05280d30e460aea168c139018109d623780d304e71104204426b893a0bdc24d83cc84930b941da80cb04320172121c2b7057508ce17481aa844f02a406d403f815200fa106c00708c20fba0fec2e5018a039617c80e4817f02dc05f41c985da07220f7c44107ed07b624e845083bb121424141c980e2037a0d7c46b08da10f411941ab814a036a0d4c08901b90686065816683170b6413d410f85e60b8c1d7810e817702ec04b4189876601ea0c3c441087d061624284528307066c119410f879a043c17f4181844e1c620bcc2a905f505b6155804d0005059e05180da82c70b0c05e415f809a02f20a8c2e505fd04ee21e846d08d60bfa072c2ff016e11bc0728441081904e6233812f89160ffa096c2230e31046e08d840a825711b42354129813a06a2069c0cb01b5001606280b7000a039202ac0b701a5014e029800900a90496052803f856e00fa090c3b30785017617b805c82371274231405d85fe118c24e840b0936017207fc2f701fd0466117811188d611b421e410f88c6040624e849a81ff0b8c00584910926119417f40f389261242069c2f90426033407240ad892a01d415e407b88b211b424b83c280f30f0c015871680eb122c22b4065856e0af4392871680bb039416283cc807f0af422b848b080e036a015c71d0921009638f80da803f124c202400b875e0f0a002c0db0816127420140038c92048400186410016192c00286390c8e04f4116810f081e1234218821b01c218dc11a80f280071904005864b000619140ee863d004a05ec31684430016192c001864503ba18f4012817d021619240ed8641000a18e4056816300ea194438a8339064a007c2088413091e1224212847d06a20f04015819d0456083200fc641000a18e400f805c804b002c32580030c8a077431e8641000a18e407f863b0272009431681830ca60cc40968417091a103c0328646804b190400286390c7604e400186450016192c32481dd0c7a076c07f807d007e064c0958349082e1064246848f081e0f9c08781a100ea18a4012805702220c1c00340758216018c0b1815e80cb000c32280050c72)) (q (ReplayFast.packedGroup 6 0x48610a8440823707fc2ca410585560abc31040df820a07a406f4111854e0abc30f410586520b7c34081c10d19027604e80ae81cf1a5c348822d0d29034e17782c28013002422440c185ce048205dc19b022208c2050c2e3087d026e192871080ff0acc13c405585ca046a011c2e50196008c2b18213081204ec2f6809b0462118c2328727003e1184073402385ca01fc2f68401042a0ed402a80cb05ca0bcc2ea82ab03460304231846f057e0d1c0808187065e008c1a083ce80ab0544231872700aa158c1728465003e068406580dd01a6028408285ed00ff01fc2ef80ab86f20a3204dc2e5048a0abc12b407f8456026c03e807f0ac608a407e80ee81370b94065829d048a119400f80dd017613d2011c0cb076a085406980dd03c607941178023013601b40da8155064602aa05dc15105ca119400f80d308de07bc167808d053606bc0cd80ba859f05441728465003e068406980a1020a0f5c2f64105876a041212bc3d7011906161bc80e90bbd01960528064800f001c265405185c20612003c4a509860a74007801b015e0054028800706f60acc007801b0032005426083f7098a01340528630800f003c00d80af002a014414e8019000e13041fb84c5009a029431783df01f906a60ff81a883570b940d541b9882e0c0a09fc3b305ea095c16740df8372037c0db81bb027d0d0e2198482820b118c0808347019608540f181e5079e0f3402c834307520412140c1d3050106e606f836f036a06e43704049803e01221f1c08b0c4d0a060718243064e0a02183c30705090b3e16783a28797074c05380be860f1c7c21542bd85d20f2a002c2e9014a084c0024243814a090a13fc21703f900f601e80b9017909d618383c48353044c20e40e385d20af204ac075059a0f9a046c095000f001c29884f90bde0b941f2846508aa0af42f44049818a10aa003c53109f2001c2b380b7018a012404685ef05ca0f9423184650e4e007c0d480e2811b012400385670bd214c427c80b7014a02f4097846707ca17ba024c531000e159c06284f9016e01242f480a5017a0fec1fe8727003e038c04681c985d2029406c4007800e025624785ee800f17bc27c85e90a620294222807d01c2133c266840b04fe09d423783270b8607bc0e485dd000e01ac037806d0b3a025417ec0fd0259025629884f90816119c09785c3014a09fc11f82e9099e133411581fb04f617d41ec85f7075e012405e82c5016a02e406082fd086a086a024c49109f1001e04a83e30092013402380c70192001a0e4c53109f217a42058465003e02940e4405b85ee0ba415b80cb06060ed402d44458bde17a424985ef091e09d42e180fd0889124e24785e904ea170c10f83f2892301342eb42758a6213e405282e504ea091202ec0c500b9123e15585d681cb033410980e484f70bc41af827a851b08a404283d305ae0a320bfc08102fe033a168c2d105fd022604480bc891b196c044863286530ca43444433886606dc0e086da88671b7c0dd86fa86530ca4380422785d2089a128c29f04a100ae01584328917028c20c4025814600921d3c0d109150c2e0e9830b074d122e11181f2891303f40764487837206f43504485843a0e7a1a4c21700090b0610e82c085930da4141429185d60a4208dc0c502350a4612b8291069e0d24122413d827a0b22241c6ff0dc606cc380428383da0404141447b85ce0f2a164c6910d2a050c34d413f8cfe06f4370413d859204fc09e86be85931abc0a086a8858307ec11b428585c20a941224283850a0a0c16082c887f311ec30682ad0c3906be0cd81af06090f2e052800481cf033410980e684a307b4393825083b30fe41e5402785ee009a02ec2e300b903a603f829d01d20914108846307a61c9c0f6836303b1117e22f846e83470aac0d140e9853a0914074846287ff08941ff414b80a2052a1d2c13901790b0e1d783c485030c2c1d240e983da1c9c03f80e901ce0b0c1404111855e04440d1448185c60f1223dc2ab055e183a144c25b05110f261af83c888f300ac1e24477855e0a742f141d988ee0a740ec425180fe094223bc2c305090b761df82dc880b0b9420244138546104a15ec0a5057909ae052826a88a708242294475813e036221fc13b04610fe610b83f8872710fc1c94473823a05ba238c10d021607c2236c11302b207fc0b8446b882e0ce214ac46b05520a54302446b8bfa0a6c300407b85ce01ea072c2e301c9118604580dc86170c2c243445f830e08c222ec225073f07fc1cf412785c60bfa082c105024e055222dc2130b8911661b9839a80f7029c03d4457842e17ca229c113039d1146083810b02dd113e089816e889b0d2c0ba444b833e0732224c1490299111e02685b8829305240284413852218621fcc2130b8d0f2e1fc856f04260f2a1fbc4af095600721f5c2150a690f2e10a856a87470bac1fb4079874601e216fc1c3079509fe16f83ea838f067c0f3814f02ea071c0b9424b8152104a02ec3af042e0172056c295049609fa01fc03f059a02b2222c0d101d501ee1d1807a87031c2437783810e150dbe06f868b03661a0a1b6c11302990d8608981ca83c307fc0ac811f02dd077e0f082cd03bd046e122811b01cd013e1b7836d0635010e021804e86470d8420f4135866604d20c2c257075e061210cc55f0ba608642db41238646) (ReplayFast.packedGroup 6 0x3bc03282e90e2e119422a8243064e08fc11c801f06060294079846303da11bc06981ab01ae0994165806b06960dec25b85bb04ee0ac402385bd0b7211fc056836b06a501d600180cf01da038c04a850b0c1213542698074812b13dc1bd805b812a0e8417b82e9056e170426484c701960854181805b0576100c1398101093204fa071c0e309f9033e067808c81db08ac17e40cf8006033c076812d05d2076413a8003019e03b4092812d833603a4096871708ca007c174843f0422085c27081ab018607cc06d412d81d213dc17480a506921592076c0cf045603f4001812d024a1c5c232801f045603f40cd82e9030610fc0d58211018603b2092c3c1000604940c1c2e909ee1c5c2318465068e007c27684fd019608541da8227087e078c275819709d2067c272820906c1049600180e30b821324263807581960c0c02d8215076a04942018407003e0d1c0808075087607940c181e281c717cc0dc85c681b710442a840c98756096204ac2e90129031e0428288812b049404a80e2808f0fd413980db01ae0324063806f041a02e402380bc83ef0344111842482c70134155816281d303a42b54183868a0e7417483cd045e0eac140413f87d2034c0d183ab04be0962077c5f10e2e119400f84fb06061712067c003019d03a6074841509f903a622b82bd0a19033e11583e0815308a405580cf000e03ba03fc0b1045603dc27080a50cde074c2aa400387ae000a02ac0a90861000e001807f01d213dc270805509d903a617483bb07fe0de427b84e101d213ca03fc0030306023427b82e905fe1194079801f08c613b4065825300d602ac1ea822905e608ac15b84f309f604fc1d984f1065e0f1412a834b09120b5403f41838456060607e818080e311ec2f84003800602340388183030f054420a8465003e07da0c1c5c1000a1592038c3ff06f2001c1b183d5043e054420a846508de007c0c384b10ad200fc03881830aaa15442b081d70402152a10fc0a505d2159406285e104a20be2001c22b01fa02ac0018303003e11940a8808d0bc2066c14f80af85661ab2001c22b01fa08a406780ab03020acc0018295043e181a001c0a5045603f433a80af005e111c001421f852a17fc14a82970c0507de181855c83c30a8c04641a78b7e008c2f3416780a21732024c28500921192028c0510a5903760ea80b280a30f742f583df03ee0f6406e85e702ce176c10f85ed011a01442ef808507e5059e27a85e702a2119400f81a70ac603142f581670b55069e1ef80dd0bb6179c0fb85eb058e158c0fc810d043a0544232801f05da031405b83ed00fa13142cc808d090a056402881a7032206342ef833306ea0c6c08f81e100d611d40e741f78a5a16fc27a85e701ba07dc1ee85ea83ef03042ed802b03ee0f7c2da41f787be0bac015815108c611942d1834703ed08c616b82d9085108961c186ea81bb097406e85e68427053c226413b85c60ecc12240dd817e14b2049c2e50609015606582e5042604ec118840101ba024c0458054817f089401180be844b089405f41f7840a007c1d981f6844b0f6414141f7861207dc065822503cd0a0e14185ed02a21194079801f08c60d1c06582e5076a16641ee82050bd60a3618482b9067108960a782248047008c2e6428389ea03042d542758336117c182421b886e086a112c01f01e603741e2806b08990806146846d08ba0d741aa840c83fb01cc239418585360a0a05fc5db040202fc27a82750b7e17ac17e852d0b9a0b8c2b1827f0bda07f41dd818507a507f6108822503f909d62df84f5057e131416682750b310b3615f821d0b06012c1ef808d0332025c03e83f2858f0f642f642bf843a07e407a823684eb07e410f847101a212140ac8113034a05bc039815484df09bc0bb41fd83fa15ea05fc52d09ea0804172815108ca007c07985eb0b5616fc05f816701460b3406b83c500d60d2c2cc81fb085d08062ed82bf0b7e080413a8598857f14b41ee84f5017f0544233812f08ca007c17285cd0b56074c0518443017e036c10885630186122215cc3c5038f027c035834b038e0732098c3af05c603fc093810f08c6119423783a9075604040798187079e0b0c117832106760c2a086c10b021a04c2053c2bf014e136a13cc2790b0104d609a818c831f063c027c373000e013a153c1c30d4103be04080ee851b0ddc1ff41f7813e112a04bc2af012e1c4a0f8c017087906b60f881ad03ed09d61dc82f10791099e34c86bd03661ad212cc3210571068e1d88259078904ae095812680e30bbc1538071069e068c21541af8716048a04ec0b1013a072a0d1c2cb059a09d4133407987b201e2015c2a300560e8a03cc0790b4e01e427780790b9e068c0d7848b05190afe05480a30a010a3603c83d9077616da122c479048906be03c83d90a49029e053853883470f640d141a185ca10b400f81a10b89068e03c83b70ba1030617282c680f30eec03c85a50b5a148427581510196119400f81ab0b5501e60d181af075a01e4177822704e61264060828c844f032c11381a109e901e629780790a590a3601185e684f3074c27241af876e0eec115820b09da074c29184ed014602c434441a3834608ac07b83bb076e08ac10583d1035e116c36241af876e068c2b44117822e05bc0b8835d00ed068e11482db045612220aac2230679))) (q (q (ReplayFast.packedGroup 6 0x15a402d855c8127001c2a981b909b9020e003856880d30704333405b80560b940348418807b05e415483350725008e1be86f2800f00f40118003000e0f542e8803f0b9900f601e8023000e000c2e6803f07b6174201ec003000e008c01e8595018216dc1d383e0807b000c00384ee8047020c003c3d907ba024c003815108ce04bc110805b01a2008c05780a3016a00f406e859f03f607dc0ac8471077a161c0d68017001a045c05940b582a2008c02d80d10442118c003859f03f605642fc808d035a1c6c03e808501921792057c023000e16ba011c3df025a016c0a88463000e0344110808d0b1607ec0ac81ad0e3601f4042802280b7024c003805b025a02ba04bc04b0332025a057c007015e10642d240af8232024a04fc15d0359025619f830f02ad024e1ee84fb012601540284093800e13aa041c00701d9008e2d880c90b51001e011800705f9008e04180070006027c04985b700560f54065815108ca115400f846305ca0bcc0018023019e0adc0e48095076a0cbc035823f04c209ec2e5409f800e000c04985b7000e036c0d580228127001c069408380061654003c3df000d01a6041809f033e01a2041c0cb06720ecc1e2810b03cd001e1ec808d07ba001a040c003024901be015807a80db00ac2274043828a010a034c02b0399015e01581ce809b00ac10740478056082a01ec319008d009e01581ca800f009c00380030481009e0498027015e17e2013c093010200f42e282af02a2119c0978465003e118c26880570b0e044c07185d902be013416280b9016a009c0284057855e054423781ef08ca007c0cc804b087202fa01ec2af02a2119400f846304420384172802b075e039401e857f0226038c0e7805700d2036406180f080d306c4036806f02a2119c09782e5000612e425b85b9088e057c16880b9016a01a202bc07d010602140c383f1056605b42fe403d855e054423781ef08ce04bc0018199009612e425b80970132015c0378119017a00f416280b5041a086c08740e582a2119400f8463068e00ac065846b0612071c09d40818b3e024c0728592800f08841cf81a502b200ac23880ff07e60214003808081ff00ac08e81cf006605ba049c08d07ba088407f84e90126118c08d850f094e0e7c0d28159005611c406883f302aa021408e81fd0a1205bc283806b0521046e11083f300fa02140c384f281ff13a4049846308ca0d1c00f80f309da0b9401580cb01fe143c1d9828c81ff032c172802b076a0a3427d40e38056027c0e740af81ca171a03ac237005701d4015820902fd01d6015820704121652015c075000600ac2994075805607942e8402b805614bc01581a701c500ae01581ff02fe01d2015c02b034601d605783df023602bc1ef85b7005703fc015818300e903fe1d982e3015e0dec03a8003042a048407f812b05860c840a781d7024e043c231846707520eac08082fb025e0f3c19d84ad0952149c098833702c501d60f284ef0a4a032c0d58074825704ac24b41e587be02ba0f1c0e30a5d077e2ba80030a31062e16a818a815f02bc29780af01c608142cd80af815e077c06d853283bf02bc102859e8357029420c40af835602bc10281f90b2506ae05782050a3e081427480e582321062057c3e1005702bc0ec802a815f00ac0bf802b000602bc29981ff0346000c26c80e50a2502be01583d7045603f40558477011a066c057402b87b2173c27785d107ae1494015859503fe16da015c15108ca007c0d580bf0056186a05fc0bf0357032c0d541d9800614ba0e9c2ab054a182a0d3c2050b35049626c81d30a4103360668536809f076410c401d809e049400e41a38006148a0d0c0c50ad9065e24386b7038a1a4a0c7c0030a4d06360018520829b000c0a64187853e0b220c2c0030a51060e001853482ff000c28f414f800613620a6c2170a2504fe05b83ec82230ab4088402d805a0532021c03100850416152810481df14941f58522809b013417d812f01dd00b60168448826b000c2c0412d807e0142092c15b026a064203dc07b07ba038a03dc07b0b590466052805080f717c427b807b01c5042e035821280f701ec2f941098332023203dc3af00f60142077c24f02bd03b600185a681d3000c2db40e38006173a06dc0030ba1034e00184ee819f000c2e9409d8226082404e40c986d2061204ec09d08a502ce1df80ad8266063a04ac2e90485023e085817e80ff0cc4246808f07c5011e1888317008d002e0a781de8007002c0018563018a179c03ac307017d01c6042828680cb0f6c046400b81da002a02ec1190509016e0d085ae809f0424085818c8017000c11581a6800b02fc2f34003819e0f6c027800b00060014077805d09ed001617480a50691000e005804f000613f400285c68017002c270804f001615a4001856b019e0dec0c3805a809f033c1ed800b000601c4074804f0e2e119c097806509c2152c05281d7016501c6001800b01d20ba4027871708ca01c407980650ad21384161834b08da036a038c07f00cb017413f84fa809f000c00580e90016013c2b2807109ed013e10b8564808f013c11e8367000d002e06783db0006033c07680e306f601d402380ef0e2e119407982e900160e8406983af003e118c17b82b709da128c25080cb042a0ce419581a3021e098c06440478006033c07680e300ea) (ReplayFast.packedGroup 6 0x8601e832500de016c0f481db004a04dc00b833f005219cc180841f084209f4398832d084600841a8819d05d6000c03a822d01020b4426b4029804a04dc01481530e2100f604f804a8077004c0128137002e1a4434d869d07160c7401d809303b607ac046868f067e0c0420f842104fa07d4196842306a606740018081054a1a641cb84270d3d00ee053804a805b04a401640258056009401d803c804b005c01280f7027900f6037805b017e005c01280f7002600f4071813c807b014c00b80f70079020608681de80a702f4025403d80a61aa201cc013005600f40408039012d014e35f86c10cba1a8c0d786ba809b070c3544025820a01340128052813f1a9c0e28668804b01d401284e6812f07ac069409380de016a00bc01700df0f5405683dd00de02b407083dd009602dc049809709b613fc12484e281270f7407080ad0a4a012c01580930182027a05bc5050bf6030429e40ad87aa060c00180e10a46085405683db01760232056c3dd03c5027e012856c81370e6c04640998d660264337409789b6001c2814085810a032c0d04085819a1452040c04b01ee00b6016808501021a82037c06f0a7502160e081b70109009e0138096810b021436c405180a216ca04bc18d07be169a04ac0c9062a0c4c18680ac810b020400480fd0d2502060d981c1001203f435b400186a6025423e80010e62026a012c0c505ca0094025407b801213ba026c51100ea147201ec04b01f600f2016c6c3005a1aca023c27104d1004e00980b7012e011c025802b001202c40264013816e0e64023800901f2039c0098267009501c600480fc808f0f1c0048017802e011a02dc009008d005e00482fc8027002404f801300d2004c0408075002e0a3c06a808d055a0a7c2bb8003018e151a009c09f0102004c00182af053a016c06a854880b70a7402d4013802e0a3c06f800900e202140c882890446004c04b804680e3020403a807100f6027e0408003054a0a8429f40818102002400b83f9012e0a9429d804707fe01ba040c00907f203540e9861280f7035400480b900ea172a00bc01700f60abc087407b81020dcc04f4071855e0aac2bc4017802e00240848081051e00ac03d80690a76096c03a807103bd005e084801701020dcc0f040818212042c04083950119043e04b808c81030024087837b05460a6c02d8080821f01a403782930a8d043603a853a8217042406a801d015d04261b880b6820b153c03a8588816f0f1c04fc0b700950206209829b0c2101d6001852d03b2000c025807509b1012e004804b0006027a025c02b0b4d010e04085248047008c021838b0095022600381e280ab022402a40ff81fe0152007c00f00a9027604e805481eb06a402a406d80da0152078c1f700a903b613d805481cf05ac02a40e5822a0152071c16900a90386101805480e701cc02a40df82ca015206ec16100a9036e0ad805481b3044c02a40d586b60152069c17300a903461ab8054819f047c02a401d86be0152007c00f0039023e007808e8193003c1df40c382ee015205fc15900a902f613c81d103aa13ba05cc5710006145a01ec03d017206fc15340b98d86071434a40a7832e19b433781b30ccd0136026816b008e07a405340b7815e02cc004804d02d6011c06f8181014f03dc01e80a701ce07140df86c2807b00f433d40b5801204d428d40b3805602c2057c00907c1027e0158520813306f4361409786b2015203ac71702720f2a00dc45100a900660b88054801f003c004c00900a900560ba8054801f003c00d8019002a12fc00183f680ab166c28f800300aa1652021c043009501a630980030a85016e001854080a7153400185108047008c37786f506fe1bda011c02307120e0c37c402380461bc2025c381070e0e343874043870a0e3c386403d80d219ba016c1bb0d29005e037852e80130f740044013820a044431182a10c490026004809f001214ca006c3890dd5002601e800d02260db4004803d02260fc402b400d80260f6403d800c80270154006c03d001a044c02b800907e20db2006c00d0a42148c26c818900a1003601e81fb043a043411880af001a06a4089802c801b03440ac82d3002e06b4009800d0036045c16e8133029500f601e807501ea010c00385848087146c01ec075046a00f4021800707be13dc046804b0332014c31f404381ea01d201ec52f07be01d407a822107b214d4299808d0212136415787130096025c237846900fa07bc0ee809900d600f4021836302fa11341c84043811a136404b807d00960abc1718109016614ac1b4805b0dce190c0a080430dad02ce145841b056900f6171819306c600f4293407580ea161402a851b00eb0f7c1ec80750a5e02340cc806f0d5501d602a83df09b214cc29a82e302120b0429184090a26088403a86a903aa148204fc0550be1024e003807a811309b4137401781aa005c04f4083816e0e9417f405587ba015202dc39305fd0156028805b0496014402d8055010500f60cc803c80b7016c049800701ea0b040288717011213a2049c05100b61c5c044809307b213f2049c24909d90226233812f08ca007c2318727018a029405b83ef0112072202dc09300b502be07a82c08127001c07a82c1000e154202dc051000e016c2ad84df0356155a02dc05105ca0bfc232801f012603cc2318347000e)) (q (ReplayFast.packedGroup 5 0xe3c1c3806e807f001c06c803b816a01c40664039855e0a7c05d40038006010a019c003012d00be000803b070a01d2015c2990121007e0388038802701c40264007800601c4021802a800b02fc016400380f602cc003809b01a602cc003815108ca007c0018005010a08cc0b340058166001c04d815108ca007c00280a500b2035c00980b0800b001404f80b3000e000c05c80c5080a028c01740058166001c0018033000a012405c403382a2119400f800700060294135803f01ae004c05b402f81660544232801f000e026c001802f016e014405281c900d60112017c0b3000e026c06c8057013a00bc01980ff0192051a022c2e5027e020c03e80448167000c0594091855602ea026c04f01220132069c0b5019b013c01381430055031e1cc808c818703540464099830a026203dc14f00f502f605e80030a8903060c180c680ff030400184a88053030c00184ac801b0034014406985560a840344045808a01fa04fc5330006027a05dc0bb0006151a048c09100a502060268027049a0202065c399015d03260bd807e802701ac07a40098012004a042c0090109010e004804280d3002403440c78012174a061c0090979030600484ba817b002430a40bb8012185a05cc0090ae502de0048558816700242e740ad81b202d2016c0090059029e0c780090b91027e00485d08137002407c40978012149204ac223017e025404b40998012172a00bc00903c500060008016801b00040064097800203c2049c00101d9006e000801a80ab000402a4089800206b2040c0010d8d01d6000870480df0004383405b80021b3a02cc0010ce1014e000865e809f0004355404d800218d2025c0010dc900f600086648047008c04d403b80021c0a01cc0010d9100b607485228057000435c4029800201c4366401980020062013c0010d9500960008343004d008600080c2802b000400a40178dd208943764013809e0224077400d80260e3400640138e060e2c37440018012005c07b80b30002009409b804b0026038c06e8021005200ac02686b0805700ac0e186bf0d820c7c1c5865d0d460cfc02c8123081e1aec210832d06a60974123402b8da61b541c5802a805319dc33586790ce61964334866f071600a2015c6b10daa1a9c36186610da200a602c822d06ca103a010c06f0166012c01081e900b5008604c80210cf606d435b4021836e070c33640018002005c025802b007200b2000c06f00b602fc01d804b014e004c02580010cf2071436a400180de016c0ed803d064a00041c586770d4a0cfc014400180de016c0ed803d004a04dc0258021013e0c9419f8000807b012c33581bf0d51) (q (ReplayFast.packedGroup 4 0x3cc032809f04ae03041d780030016041c240834b000a0054003803500ee0044030805f001208440a68021001e033c01240098002000c12b8065013e03040028099075e0a1423280f309020d3417183c30642118c080807f005202841e6819507520eac08183370095000e005825700120304006800280130004032809f04ae0024171812100ba02f2005c00100ca027c00983b304ae002404c82850256118c240834700460d2c0cf800b0031004e00080050032031c0538069003d0036032809f042a02840ca80ac800f07c4000c00d0002030c00380a7004e00aa006c007003d0006003801f001a006c0008379007100060038000801b0074032800d000f00ec00380a7005e004c03880808027004c03980d90291009e22c808c804b00b404a808c80470094046400983b60022010c0890059006e1bd80ae802700bc04980710026013406680b5003601040108027010e0ac41bc80230119009e06d806700da005403c8046804302bc06582b1002a036c043401b80e200f4027808b00a5004e009802101aa0acc05580ae802701c4017801b01aa062c00a80270062004a013c08f01d5006e00d80cd016a039405480ae8047009c027838500b5000601180d500020232017c03f00aa0ad411d80d1007e01540108019006e018a000c02f0002) (ReplayFast.packedGroup 0 0x3300e2013c0cd8033002e000404c828508ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12326 : (runProg 5 (evenMask 217) (s12326,get4 s12326 0) p12326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h64 h78 h87 h88 h91 h92 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have good : Claims4 f s12326 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1552,Z3439,(R Z5721 u100 100)⟩,⟨(R u87 Z340 87),Z2018,Z3817,(R Z7193 u30 30)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5015 u76 76) u106 106),(R (R (R Z7739 u30 30) u92 92) u122 122)⟩,⟨(R u87 Z1189 87),Z2844,(R (R Z5353 u27 27) u91 91),(R u87 Z1189 87)⟩⟩,⟨⟨(R u1 Z38 1),(R u87 Z1606 87),Z3525,(R Z5792 u100 100)⟩,⟨Z460,(R u8 Z2062 8),(R (R (R Z4073 u27 27) u76 76) u91 91),(R (R Z7305 u16 16) u122 122)⟩,⟨Z930,(R u49 Z2527 49),(R (R (R Z5115 u27 27) u78 78) u91 91),Z930⟩,⟨Z1260,Z2952,(R (R (R Z5453 u22 22) u27 27) u91 91),Z1260⟩⟩,⟨⟨(R u65 Z115 65),Z1754,Z3620,(R Z6823 u88 88)⟩,⟨(R (R Z591 u16 16) u44 44),(R u43 Z2222 43),(R (R (R Z4480 u27 27) u91 91) u100 100),(R (R Z7358 u16 16) u92 92)⟩,⟨Z1004,(R u49 Z2693 49),(R Z5165 u78 78),Z1004⟩,⟨Z1322,Z3158,(R (R (R Z5658 u27 27) u91 91) u112 112),Z1322⟩⟩,⟨⟨(R u65 Z225 65),Z1950,Z3756,(R (R Z6930 u16 16) u122 122)⟩,⟨Z724,(R u45 Z2331 45),(R (R (R Z4925 u27 27) u76 76) u91 91),(R (R Z7451 u92 92) u122 122)⟩,⟨Z1126,Z2782,(R (R Z5250 u27 27) u91 91),Z1126⟩,⟨(R Z1488 u30 30),(R u128 (R Z3314 u112 112) 128),(R (R (R Z5688 u27 27) u91 91) u112 112),(R Z1488 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1563,Z3458,(R Z5745 u112 112)⟩,⟨(R u8 Z354 8),(R Z2046 u111 111),Z3854,(R (R Z7248 u30 30) u92 92)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 Z2495 49),(R Z5041 u76 76),(R Z7833 u116 116)⟩,⟨(R u87 Z1193 87),Z2852,(R Z5377 u112 112),(R u87 Z1193 87)⟩⟩,⟨⟨(R u1 Z43 1),(R u87 Z1618 87),Z3555,Z6725⟩,⟨Z478,Z2066,(R (R (R Z4141 u27 27) u78 78) u91 91),(R (R (R Z7333 u16 16) u88 88) u92 92)⟩,⟨Z934,(R u49 Z2531 49),(R (R (R Z5130 u27 27) u78 78) u91 91),Z934⟩,⟨(R Z1301 u91 91),(R u43 Z3011 43),(R (R Z5591 u27 27) u91 91),(R Z1301 u91 91)⟩⟩,⟨⟨(R u8 Z152 8),(R (R Z1781 u100 100) u106 106),Z3654,(R Z6850 u30 30)⟩,⟨(R u45 Z627 45),(R u45 Z2309 45),(R (R (R Z4495 u27 27) u91 91) u112 112),(R (R Z7364 u16 16) u30 30)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R u113 Z2720 113),(R Z5174 u78 78),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1350,(R Z3209 u122 122),(R (R (R Z5663 u27 27) u91 91) u100 100),Z1350⟩⟩,⟨⟨(R u65 Z232 65),Z1972,Z3761,(R Z7175 u16 16)⟩,⟨(R Z749 u16 16),(R u45 Z2336 45),(R (R (R (R Z4954 u22 22) u27 27) u76 76) u91 91),(R (R Z7654 u30 30) u88 88)⟩,⟨Z1138,Z2795,(R (R Z5256 u27 27) u91 91),Z1138⟩,⟨Z1493,Z3320,(R (R (R Z5694 u27 27) u91 91) u106 106),Z1493⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1572,Z3489,Z5761⟩,⟨(R u8 Z365 8),Z2051,Z3874,(R (R Z7295 u16 16) u88 88)⟩,⟨(R Z906 u22 22),(R u113 Z2509 113),(R Z5057 u78 78),(R Z906 u22 22)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z2864 u64 64),(R Z5439 u22 22),(R (R u87 Z1198 87) u88 88)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1649 u16 16) u30 30) u64 64),Z3606,Z6758⟩,⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z2078,(R (R Z4206 u27 27) u91 91),(R (R (R Z7341 u16 16) u88 88) u122 122)⟩,⟨(R u87 Z968 87),(R u49 Z2588 49),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u87 Z968 87)⟩,⟨Z1307,(R u45 Z3113 45),(R (R Z5597 u27 27) u91 91),Z1307⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z1862 u44 44),Z3680,Z6870⟩,⟨(R u109 Z660 109),(R u109 Z2315 109),(R (R Z4505 u27 27) u91 91),(R (R Z7375 u16 16) u122 122)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z2756 u22 22),(R (R (R Z5210 u22 22) u27 27) u91 91),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1424,(R u128 Z3241 128),(R (R Z5670 u27 27) u91 91),Z1424⟩⟩,⟨⟨(R u8 Z262 8),Z1983,Z3765,(R (R Z7179 u16 16) u30 30)⟩,⟨(R (R Z776 u75 75) u111 111),(R u109 Z2363 109),(R (R (R Z4994 u27 27) u76 76) u91 91),(R Z7674 u88 88)⟩,⟨(R Z1143 u88 88),(R u87 Z2822 87),Z5269,(R Z1143 u88 88)⟩,⟨Z1513,Z3327,(R (R (R Z5700 u27 27) u91 91) u112 112),Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1588,Z3500,Z5770⟩,⟨(R (R u8 Z379 8) u16 16),(R u8 Z2056 8),Z3879,(R Z7301 u16 16)⟩,⟨Z923,(R u113 Z2520 113),(R (R Z5068 u78 78) u112 112),Z923⟩,⟨(R u8 Z1220 8),(R u128 Z2880 128),(R (R (R (R Z5448 u22 22) u27 27) u91 91) u106 106),(R u8 Z1220 8)⟩⟩,⟨⟨(R u65 Z69 65),(R u49 (R u1 Z1688 1) 49),Z3613,Z6787⟩,⟨(R u43 Z521 43),Z2175,(R (R Z4471 u27 27) u91 91),(R (R (R Z7353 u16 16) u30 30) u92 92)⟩,⟨Z990,Z2681,(R (R Z5151 u78 78) u106 106),Z990⟩,⟨Z1315,(R u109 Z3141 109),(R (R (R Z5654 u27 27) u91 91) u100 100),Z1315⟩⟩,⟨⟨(R u1 Z200 1),Z1913,Z3713,(R Z6901 u16 16)⟩,⟨(R Z693 u16 16),(R u109 Z2326 109),(R (R (R (R Z4909 u27 27) u76 76) u78 78) u91 91),(R Z7434 u92 92)⟩,⟨(R u87 Z1070 87),Z2775,Z5237,(R u87 Z1070 87)⟩,⟨(R (R Z1435 u27 27) u60 60),(R u128 (R u124 Z3297 124) 128),(R (R (R Z5678 u27 27) u91 91) u100 100),(R (R Z1435 u27 27) u60 60)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z1993,Z3795,(R Z7184 u16 16)⟩,⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R u45 (R u43 Z2395 43) 45),(R (R (R Z4998 u27 27) u76 76) u91 91),(R Z7682 u88 88)⟩,⟨(R u87 Z1185 87),(R u87 Z2833 87),(R Z5281 u100 100),(R u87 Z1185 87)⟩,⟨Z1546,Z3415,(R (R Z5707 u27 27) u91 91),Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1554,Z3451,(R Z5733 u112 112)⟩,⟨(R u87 Z343 87),Z2020,Z3829,(R Z7200 u122 122)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u49 Z2490 49),(R (R Z5016 u76 76) u112 112),(R (R Z7782 u30 30) u116 116)⟩,⟨(R u87 Z1190 87),Z2846,(R (R (R Z5357 u27 27) u91 91) u106 106),(R u87 Z1190 87)⟩⟩,⟨⟨(R u1 Z40 1),(R u87 Z1612 87),Z3545,(R (R Z5807 u100 100) u112 112)⟩,⟨Z471,Z2063,(R (R (R Z4075 u27 27) u76 76) u91 91),(R (R Z7322 u16 16) u92 92)⟩,⟨Z931,(R u49 Z2528 49),(R (R (R Z5127 u27 27) u78 78) u91 91),Z931⟩,⟨(R Z1278 u27 27),Z2965,(R (R Z5495 u22 22) u106 106),(R Z1278 u27 27)⟩⟩,⟨⟨(R u65 Z117 65),Z1756,Z3632,(R Z6826 u88 88)⟩,⟨Z618,(R u43 Z2223 43),(R (R Z4488 u27 27) u91 91),(R (R (R Z7360 u16 16) u92 92) u122 122)⟩,⟨Z1007,(R u49 Z2694 49),(R (R Z5167 u78 78) u112 112),Z1007⟩,⟨Z1323,(R (R Z3181 u30 30) u64 64),(R (R Z5659 u27 27) u91 91),Z1323⟩⟩,⟨⟨(R u65 Z226 65),Z1953,Z3758,(R (R Z7056 u16 16) u88 88)⟩,⟨(R Z746 u16 16),(R u45 Z2332 45),(R Z4927 u76 76),(R (R Z7459 u30 30) u122 122)⟩,⟨Z1129,Z2787,(R (R (R Z5252 u27 27) u91 91) u106 106),Z1129⟩,⟨(R Z1489 u30 30),Z3317,(R (R Z5689 u27 27) u91 91),(R Z1489 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1568 u78 78),Z3460,(R Z5753 u100 100)⟩,⟨(R u8 Z356 8),(R (R Z2047 u99 99) u111 111),Z3861,(R (R Z7255 u92 92) u122 122)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2505 49),(R (R Z5049 u76 76) u112 112),(R Z7834 u116 116)⟩,⟨(R u87 Z1194 87),Z2853,(R (R (R Z5431 u22 22) u27 27) u91 91),(R u87 Z1194 87)⟩⟩,⟨⟨(R u1 Z45 1),Z1625,Z3557,(R Z6732 u16 16)⟩,⟨Z483,(R u8 Z2067 8),(R (R (R Z4142 u27 27) u78 78) u91 91),(R (R (R Z7334 u16 16) u30 30) u88 88)⟩,⟨(R (R Z957 u23 23) u27 27),(R u113 Z2555 113),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1302 u91 91),(R u43 Z3016 43),(R (R (R Z5592 u27 27) u91 91) u106 106),(R Z1302 u91 91)⟩⟩,⟨⟨(R u8 Z158 8),(R u43 Z1789 43),Z3670,Z6857⟩,⟨(R u45 Z628 45),(R u45 Z2310 45),(R (R (R Z4496 u27 27) u91 91) u112 112),(R (R (R Z7365 u16 16) u30 30) u116 116)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z2734,(R (R Z5196 u27 27) u91 91),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z3232 u64 64),(R (R Z5664 u27 27) u91 91),(R (R Z1355 u92 92) u122 122)⟩⟩,⟨⟨Z247,Z1979,Z3762,(R (R Z7176 u16 16) u88 88)⟩,⟨(R (R Z772 u75 75) u111 111),(R u45 Z2337 45),(R (R (R Z4979 u27 27) u76 76) u91 91),(R (R (R Z7655 u30 30) u88 88) u116 116)⟩,⟨Z1139,Z2801,(R (R Z5257 u27 27) u91 91),Z1139⟩,⟨Z1497,Z3321,(R (R (R Z5696 u27 27) u91 91) u106 106),Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1575,Z3491,(R Z5763 u112 112)⟩,⟨(R u8 Z369 8),Z2052,Z3875,(R Z7296 u16 16)⟩,⟨Z920,(R u113 Z2512 113),(R (R (R Z5061 u27 27) u78 78) u91 91),Z920⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z2865 u64 64),(R (R (R Z5443 u22 22) u27 27) u91 91),(R (R u87 Z1199 87) u88 88)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1651 u16 16) u30 30) u64 64),Z3608,(R (R Z6767 u16 16) u88 88)⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z2100 u72 72) u100 100) u112 112),(R (R (R Z4321 u22 22) u27 27) u91 91),(R (R Z7343 u16 16) u92 92)⟩,⟨(R u87 Z969 87),(R u113 Z2614 113),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u87 Z969 87)⟩,⟨Z1309,(R u45 Z3115 45),(R Z5611 u106 106),Z1309⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z1863 u44 44),Z3684,Z6871⟩,⟨(R u109 Z663 109),(R u109 Z2316 109),(R Z4701 u112 112),(R (R (R Z7390 u16 16) u116 116) u122 122)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z2757 u22 22),(R Z5211 u22 22),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1425,(R (R Z3263 u111 111) u123 123),(R (R Z5671 u27 27) u91 91),Z1425⟩⟩,⟨⟨Z292,Z1988,Z3767,(R Z7180 u16 16)⟩,⟨(R (R (R Z824 u72 72) u76 76) u78 78),(R u45 (R u43 Z2383 43) 45),(R (R (R Z4995 u27 27) u76 76) u91 91),(R Z7675 u88 88)⟩,⟨(R Z1144 u88 88),(R u87 Z2823 87),(R Z5271 u106 106),(R Z1144 u88 88)⟩,⟨Z1514,Z3328,(R (R (R Z5701 u27 27) u91 91) u112 112),Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1593 u23 23) u27 27),Z3517,(R Z5775 u106 106)⟩,⟨(R u1 Z414 1),Z2057,Z3880,(R (R Z7302 u16 16) u116 116)⟩,⟨Z924,(R u113 Z2521 113),(R (R (R Z5076 u27 27) u78 78) u91 91),Z924⟩,⟨(R u8 Z1221 8),(R (R Z2889 u88 88) u116 116),(R (R (R (R Z5449 u22 22) u27 27) u91 91) u112 112),(R u8 Z1221 8)⟩⟩,⟨⟨(R u65 Z71 65),(R u113 (R u65 Z1714 65) 113),Z3615,Z6800⟩,⟨Z579,(R Z2177 u44 44),(R (R Z4473 u27 27) u91 91),(R (R Z7355 u16 16) u92 92)⟩,⟨Z991,(R u49 Z2682 49),(R (R Z5152 u78 78) u112 112),Z991⟩,⟨Z1316,(R u109 Z3147 109),(R (R Z5655 u27 27) u91 91),Z1316⟩⟩,⟨⟨(R u1 Z201 1),(R u109 Z1918 109),Z3733,(R (R Z6920 u16 16) u88 88)⟩,⟨(R (R Z694 u16 16) u30 30),(R u109 Z2327 109),(R (R Z4911 u76 76) u78 78),(R Z7435 u30 30)⟩,⟨(R u87 Z1071 87),Z2776,Z5245,(R u87 Z1071 87)⟩,⟨Z1466,(R u128 (R u124 Z3301 124) 128),(R (R (R Z5681 u27 27) u91 91) u106 106),Z1466⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z1994,Z3810,(R (R Z7186 u16 16) u122 122)⟩,⟨(R (R (R Z828 u72 72) u76 76) u112 112),(R (R Z2456 u44 44) u64 64),(R (R (R Z5000 u27 27) u76 76) u91 91),(R (R Z7688 u30 30) u92 92)⟩,⟨(R u87 Z1186 87),Z2840,(R Z5302 u106 106),(R u87 Z1186 87)⟩,⟨Z1547,Z3432,Z5716,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1556,Z3452,Z5734⟩,⟨(R u87 Z346 87),Z2021,Z3830,(R Z7238 u92 92)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2491 49),(R Z5020 u76 76),(R Z7784 u30 30)⟩,⟨(R u87 Z1191 87),Z2847,(R (R (R Z5358 u27 27) u91 91) u112 112),(R u87 Z1191 87)⟩⟩,⟨⟨(R u1 Z41 1),(R u87 Z1613 87),Z3546,(R Z5828 u112 112)⟩,⟨Z472,(R u8 Z2064 8),(R (R (R Z4076 u27 27) u76 76) u91 91),(R (R Z7327 u16 16) u116 116)⟩,⟨Z932,(R u49 Z2529 49),(R (R (R Z5128 u27 27) u78 78) u91 91),Z932⟩,⟨Z1286,(R Z2968 u60 60),(R (R Z5587 u27 27) u91 91),Z1286⟩⟩,⟨⟨Z141,(R (R Z1778 u100 100) u106 106),Z3639,Z6833⟩,⟨(R u45 Z622 45),(R u43 Z2224 43),(R (R (R Z4492 u27 27) u91 91) u106 106),(R (R Z7362 u16 16) u30 30)⟩,⟨Z1018,(R u49 Z2700 49),(R Z5171 u78 78),Z1018⟩,⟨Z1327,(R (R Z3182 u30 30) u64 64),(R (R Z5661 u27 27) u91 91),Z1327⟩⟩,⟨⟨(R u65 Z227 65),Z1962,Z3759,(R (R Z7059 u16 16) u30 30)⟩,⟨(R Z747 u16 16),(R u45 Z2333 45),(R (R (R Z4940 u27 27) u76 76) u91 91),(R (R Z7600 u30 30) u116 116)⟩,⟨Z1130,Z2789,(R (R (R Z5253 u27 27) u91 91) u112 112),Z1130⟩,⟨(R Z1490 u30 30),Z3318,(R (R Z5691 u27 27) u91 91),(R Z1490 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1569 u78 78),Z3467,(R (R Z5756 u100 100) u112 112)⟩,⟨(R u8 Z357 8),(R (R Z2048 u99 99) u111 111),Z3866,(R (R Z7263 u30 30) u122 122)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2506 113),(R (R Z5050 u76 76) u112 112),Z7837⟩,⟨(R (R u87 Z1195 87) u88 88),Z2856,(R Z5433 u22 22),(R (R u87 Z1195 87) u88 88)⟩⟩,⟨⟨(R u65 Z62 65),Z1630,Z3581,Z6742⟩,⟨(R (R Z506 u76 76) u78 78),(R u8 Z2068 8),(R (R (R Z4143 u27 27) u78 78) u91 91),(R (R Z7337 u16 16) u88 88)⟩,⟨(R (R Z958 u23 23) u27 27),(R u113 Z2558 113),(R (R (R (R Z5132 u27 27) u78 78) u91 91) u106 106),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1304 u91 91),Z3105,(R (R (R Z5593 u27 27) u91 91) u112 112),(R Z1304 u91 91)⟩⟩,⟨⟨(R u8 Z159 8),Z1853,Z3672,Z6863⟩,⟨(R u45 Z634 45),(R u45 Z2311 45),(R (R Z4497 u27 27) u91 91),(R (R Z7366 u16 16) u30 30)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),Z2742,Z5198,(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z3234 u64 64),(R (R (R Z5666 u27 27) u91 91) u106 106),(R (R Z1356 u92 92) u122 122)⟩⟩,⟨⟨(R u8 Z249 8),Z1981,Z3763,(R Z7177 u16 16)⟩,⟨(R (R Z773 u75 75) u111 111),(R u45 Z2338 45),(R (R (R Z4991 u27 27) u76 76) u91 91),(R (R Z7657 u30 30) u88 88)⟩,⟨Z1141,(R u87 Z2817 87),Z5258,Z1141⟩,⟨Z1498,Z3322,(R (R (R Z5697 u27 27) u91 91) u106 106),Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1576,Z3495,Z5767⟩,⟨(R (R u8 Z375 8) u16 16),Z2054,Z3876,(R (R Z7297 u16 16) u92 92)⟩,⟨Z921,(R u113 Z2514 113),(R Z5063 u78 78),Z921⟩,⟨(R u8 Z1218 8),(R u128 Z2868 128),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u8 Z1218 8)⟩⟩,⟨⟨(R u65 Z67 65),(R u128 Z1667 128),Z3609,(R (R Z6770 u16 16) u30 30)⟩,⟨(R u43 Z516 43),(R (R (R Z2101 u72 72) u100 100) u112 112),(R (R (R Z4324 u22 22) u27 27) u91 91),(R Z7347 u16 16)⟩,⟨(R Z986 u91 91),Z2647,(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z986 u91 91)⟩,⟨Z1310,(R u45 Z3121 45),(R Z5639 u106 106),Z1310⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z1890,Z3708,(R Z6872 u122 122)⟩,⟨(R u109 Z664 109),(R u109 Z2317 109),(R Z4703 u112 112),(R (R Z7393 u16 16) u122 122)⟩,⟨(R (R Z1065 u22 22) u23 23),Z2770,(R (R Z5235 u27 27) u91 91),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1427,(R u128 (R u124 Z3291 124) 128),(R (R (R (R Z5674 u27 27) u91 91) u100 100) u106 106),Z1427⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z1989,Z3774,(R Z7182 u16 16)⟩,⟨(R (R (R (R Z825 u72 72) u76 76) u78 78) u112 112),(R u45 (R u43 Z2393 43) 45),(R (R (R (R Z4996 u27 27) u76 76) u91 91) u106 106),(R (R Z7678 u88 88) u116 116)⟩,⟨(R Z1145 u88 88),(R u87 Z2829 87),(R Z5272 u112 112),(R Z1145 u88 88)⟩,⟨Z1515,Z3339,(R (R Z5703 u27 27) u91 91),Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u87 Z1600 87),Z3519,(R Z5779 u112 112)⟩,⟨(R u65 Z440 65),(R u8 Z2058 8),Z3881,(R Z7303 u16 16)⟩,⟨Z926,(R u49 Z2523 49),(R Z5078 u78 78),Z926⟩,⟨(R (R Z1223 u22 22) u23 23),(R u49 Z2902 49),(R (R (R Z5450 u22 22) u27 27) u91 91),(R (R Z1223 u22 22) u23 23)⟩⟩,⟨⟨(R u1 Z89 1),(R u113 (R u65 Z1723 65) 113),Z3618,Z6812⟩,⟨(R (R Z587 u16 16) u44 44),(R Z2178 u44 44),(R (R Z4475 u27 27) u91 91),(R (R Z7356 u16 16) u92 92)⟩,⟨Z1000,(R u49 Z2687 49),(R Z5156 u78 78),Z1000⟩,⟨Z1317,(R u109 Z3150 109),(R (R Z5656 u27 27) u91 91),Z1317⟩⟩,⟨⟨(R u1 Z206 1),Z1943,Z3735,(R (R Z6922 u16 16) u92 92)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z4922 u22 22) u76 76),(R Z7442 u122 122)⟩,⟨Z1076,Z2779,(R (R Z5247 u27 27) u91 91),Z1076⟩,⟨Z1477,(R u128 (R u124 Z3303 124) 128),(R (R Z5683 u27 27) u91 91),Z1477⟩⟩,⟨⟨Z300,Z1995,Z3813,Z7191⟩,⟨(R (R (R (R Z829 u72 72) u76 76) u78 78) u112 112),(R (R Z2457 u16 16) u44 44),(R (R (R Z5001 u27 27) u76 76) u91 91),(R (R Z7695 u92 92) u122 122)⟩,⟨(R u87 Z1187 87),Z2841,(R (R Z5321 u22 22) u106 106),(R u87 Z1187 87)⟩,⟨Z1549,Z3433,(R Z5718 u100 100),Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1558,Z3454,(R Z5743 u112 112)⟩,⟨(R Z348 u72 72),(R (R Z2044 u99 99) u111 111),Z3842,(R Z7246 u122 122)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2493 49),(R Z5035 u76 76),(R (R Z7788 u30 30) u116 116)⟩,⟨(R u87 Z1192 87),Z2850,(R (R Z5361 u27 27) u91 91),(R u87 Z1192 87)⟩⟩,⟨⟨(R u1 Z42 1),Z1614,Z3553,(R Z6715 u16 16)⟩,⟨Z475,(R u8 Z2065 8),(R Z4120 u76 76),(R (R Z7330 u16 16) u122 122)⟩,⟨Z933,(R u49 Z2530 49),(R (R (R (R Z5129 u27 27) u78 78) u91 91) u100 100),Z933⟩,⟨Z1287,(R Z2970 u60 60),(R (R Z5588 u27 27) u91 91),Z1287⟩⟩,⟨⟨(R u8 Z146 8),(R Z1780 u100 100),Z3641,(R Z6842 u92 92)⟩,⟨(R u45 Z625 45),(R u45 Z2301 45),(R (R (R Z4493 u27 27) u91 91) u112 112),(R (R Z7363 u16 16) u30 30)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u113 Z2714 113),(R (R Z5173 u78 78) u112 112),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1338,(R u128 Z3199 128),(R (R Z5662 u27 27) u91 91),Z1338⟩⟩,⟨⟨(R u65 Z231 65),Z1967,Z3760,(R Z7173 u16 16)⟩,⟨(R Z748 u16 16),(R u45 Z2335 45),(R Z4942 u76 76),(R (R Z7649 u88 88) u92 92)⟩,⟨Z1131,Z2792,(R (R Z5254 u27 27) u91 91),Z1131⟩,⟨(R Z1491 u30 30),Z3319,(R (R (R (R Z5693 u27 27) u91 91) u106 106) u112 112),(R Z1491 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1571 u78 78),Z3488,(R Z5757 u100 100)⟩,⟨(R u8 Z359 8),Z2049,Z3868,(R Z7294 u16 16)⟩,⟨(R Z905 u22 22),(R u113 Z2508 113),(R Z5056 u76 76),(R Z7843 u116 116)⟩,⟨(R (R u87 Z1196 87) u88 88),Z2859,(R Z5435 u22 22),(R (R u87 Z1196 87) u88 88)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1648 u16 16) u30 30) u64 64),Z3589,(R Z6748 u16 16)⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R u8 Z2069 8),(R (R (R Z4144 u27 27) u78 78) u91 91),(R (R (R Z7338 u16 16) u88 88) u116 116)⟩,⟨(R Z959 u23 23),(R u49 Z2576 49),(R (R (R (R Z5133 u27 27) u78 78) u91 91) u112 112),(R Z959 u23 23)⟩,⟨(R Z1306 u91 91),(R u45 Z3108 45),(R (R Z5596 u27 27) u91 91),(R Z1306 u91 91)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z1859 u44 44),Z3677,(R Z6869 u116 116)⟩,⟨(R u109 Z657 109),(R u45 Z2312 45),(R (R Z4499 u27 27) u91 91),(R (R Z7367 u16 16) u30 30)⟩,⟨Z1042,Z2748,(R Z5203 u112 112),Z1042⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z3235 u64 64),(R (R (R Z5667 u27 27) u91 91) u112 112),(R (R Z1359 u92 92) u122 122)⟩⟩,⟨⟨(R u8 Z258 8),Z1982,Z3764,(R (R Z7178 u16 16) u92 92)⟩,⟨(R (R Z775 u75 75) u111 111),(R u45 Z2339 45),(R (R (R Z4992 u27 27) u76 76) u91 91),(R (R Z7673 u88 88) u116 116)⟩,⟨(R Z1142 u88 88),(R u87 Z2820 87),Z5267,(R Z1142 u88 88)⟩,⟨Z1499,Z3325,(R (R (R Z5698 u27 27) u91 91) u112 112),Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1582,Z3498,(R Z5769 u112 112)⟩,⟨(R (R u8 Z378 8) u16 16),Z2055,Z3878,(R Z7299 u16 16)⟩,⟨Z922,(R u113 Z2518 113),(R Z5065 u78 78),Z922⟩,⟨Z1219,(R u128 Z2874 128),(R (R (R (R Z5445 u22 22) u27 27) u91 91) u100 100),Z1219⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1672 u88 88) u92 92),Z3611,(R Z6773 u16 16)⟩,⟨(R u43 Z519 43),(R u45 (R u43 Z2103 43) 45),(R (R Z4469 u27 27) u91 91),(R (R Z7351 u16 16) u122 122)⟩,⟨Z989,(R Z2650 u60 60),(R Z5138 u78 78),Z989⟩,⟨Z1311,(R u109 Z3134 109),(R (R Z5653 u27 27) u91 91),Z1311⟩⟩,⟨⟨(R u1 Z195 1),(R u45 Z1892 45),Z3710,(R Z6885 u16 16)⟩,⟨(R (R Z692 u16 16) u30 30),(R u109 Z2325 109),(R (R Z4904 u76 76) u78 78),(R Z7431 u88 88)⟩,⟨(R Z1067 u22 22),Z2773,Z5236,(R Z1067 u22 22)⟩,⟨Z1430,(R u128 (R u124 Z3295 124) 128),(R (R (R Z5676 u27 27) u91 91) u100 100),Z1430⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z1992,Z3794,(R (R Z7183 u16 16) u116 116)⟩,⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R u45 (R u43 Z2394 43) 45),(R (R (R (R Z4997 u27 27) u76 76) u91 91) u112 112),(R (R Z7679 u88 88) u116 116)⟩,⟨(R Z1147 u88 88),(R u87 Z2831 87),(R (R Z5280 u100 100) u112 112),(R Z1147 u88 88)⟩,⟨Z1516,Z3399,(R (R Z5704 u27 27) u91 91),Z1516⟩⟩⟩,⟨⟨⟨Z35,Z1601,Z3521,(R (R Z5791 u100 100) u112 112)⟩,⟨Z459,(R u8 Z2059 8),Z3885,(R Z7304 u16 16)⟩,⟨Z927,(R u49 Z2524 49),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z927⟩,⟨Z1254,(R u113 Z2937 113),(R (R (R Z5452 u22 22) u27 27) u91 91),Z1254⟩⟩,⟨⟨(R u1 Z100 1),Z1731,Z3619,(R (R Z6820 u30 30) u88 88)⟩,⟨(R (R Z588 u16 16) u44 44),(R u43 Z2217 43),(R (R Z4476 u27 27) u91 91),(R (R (R Z7357 u16 16) u92 92) u116 116)⟩,⟨Z1002,(R u49 Z2688 49),(R (R (R Z5160 u78 78) u100 100) u112 112),Z1002⟩,⟨Z1321,(R u109 Z3151 109),(R (R (R Z5657 u27 27) u91 91) u106 106),Z1321⟩⟩,⟨⟨(R u65 Z221 65),Z1949,Z3739,(R (R Z6923 u16 16) u30 30)⟩,⟨(R (R Z697 u16 16) u30 30),(R u45 Z2330 45),(R Z4924 u76 76),(R (R Z7444 u30 30) u92 92)⟩,⟨Z1093,Z2780,(R (R Z5248 u27 27) u91 91),Z1093⟩,⟨(R Z1487 u30 30),(R u128 (R u124 Z3308 124) 128),(R (R (R Z5687 u27 27) u91 91) u106 106),(R Z1487 u30 30)⟩⟩,⟨⟨(R u8 Z309 8),Z2017,Z3816,(R Z7192 u92 92)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5002 u76 76),(R (R Z7703 u30 30) u122 122)⟩,⟨(R u87 Z1188 87),Z2843,(R (R Z5352 u27 27) u91 91),(R u87 Z1188 87)⟩,⟨Z1550,Z3434,(R (R Z5720 u100 100) u112 112),Z1550⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12326 ok12326)
