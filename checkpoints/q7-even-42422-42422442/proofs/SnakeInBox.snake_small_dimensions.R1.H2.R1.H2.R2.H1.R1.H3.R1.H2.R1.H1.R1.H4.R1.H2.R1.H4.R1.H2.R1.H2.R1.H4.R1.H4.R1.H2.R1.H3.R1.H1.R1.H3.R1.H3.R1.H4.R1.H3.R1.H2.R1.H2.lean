import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s23411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158188548192) (lf 57349) (lf 57349)) (node (lf 15570763912) (lf 918844283200045128) (lf 15570763912) (lf 15570763912)) (lf 1728659) (lf 16443662549)) (node (node (lf 1006739467) (lf 1008911879311720464) (lf 1006739467) (lf 1006739467)) (node (lf 135252279705750) (lf 7674485120582419595272) (lf 135252279705750) (lf 135252279705750)) (lf 1827037) (lf 3293443)) (node (node (lf 79724190736521) (lf 9371954879332323426328) (lf 79724190736521) (lf 79724190736521)) (node (lf 8412670170696942895236) (lf 1071934784022118414) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1925283) (lf 3440975)) (node (node (lf 253979) (lf 116559776251988) (lf 253979) (lf 253979)) (node (lf 61028331806735) (lf 1062977066146562152) (lf 61028331806735) (lf 61028331806735)) (lf 15906726061) (lf 918841536031588368))) (node (node (node (lf 1335443) (lf 1080976073842098252) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 1008919574282502222) (lf 130303739125901) (lf 130303739125901)) (lf 679959) (lf 113643491687329514818043960)) (node (node (lf 95117487743115) (lf 954842293893496848) (lf 95117487743115) (lf 95117487743115)) (node (lf 1564735) (lf 8781587002582412951560) (lf 1564735) (lf 1564735)) (lf 6510321741) (lf 3424537)) (node (node (lf 12013756563) (lf 954865386187816990) (lf 12013756563) (lf 12013756563)) (node (lf 99135164195684672269221896) (lf 1098959680723795988) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906676901) (lf 3440993)) (node (node (lf 10551960982613777367054) (lf 1008916280176803912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 53331750412365) (lf 140749836845104) (lf 53331750412365) (lf 53331750412365)) (lf 13503521126143666995278) (lf 1008913529116033048))) (node (node (node (lf 13221666949) (lf 139651063988344) (lf 13221666949) (lf 13221666949)) (node (lf 15973466254) (lf 116009215295500) (lf 15973466254) (lf 15973466254)) (lf 2023623) (lf 17248985325)) (node (node (lf 43432789811215) (lf 1008900884732313624) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325179) (lf 936836692819181580) (lf 17114325179) (lf 17114325179)) (lf 1827023) (lf 3195173)) (node (node (lf 1677910035) (lf 927828392710619166) (lf 1677910035) (lf 1677910035)) (node (lf 8560262142083443769480) (lf 9002947938064399990804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66527500738633) (lf 3162479)) (node (node (lf 123705863905425) (lf 918844288031883336) (lf 123705863905425) (lf 123705863905425)) (node (lf 53331750363153) (lf 1153055658985029712) (lf 53331750363153) (lf 53331750363153)) (lf 62129856946257) (lf 1144003926154002462))) (node (node (node (lf 9740205143287027277830) (lf 927836090902626320) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 958521) (lf 129757338665068) (lf 958521) (lf 958521)) (lf 14564368585) (lf 9445881521099733975230)) (node (node (lf 13892837519) (lf 954868684320047128) (lf 13892837519) (lf 13892837519)) (node (lf 1613893) (lf 1153035863212032012) (lf 1613893) (lf 1613893)) (lf 9445746397716005126304) (lf 3326271)) (node (node (lf 10330573028832560988180) (lf 109964049088584) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100344237589254090412032012) (lf 936846589766008882) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726091) (lf 3219847)) (node (node (lf 11611185285) (lf 113262583545934) (lf 11611185285) (lf 11611185285)) (lf 123709085556881) (lf 141303419314385) (lf 13087801530)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954483134576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342130965958639626) (lf 8855446071655795523656) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 102762089264516544363790356) (lf 8121147507)) (node (node (lf 10403029131) (lf 7527172381168909221904) (lf 10403029131) (lf 10403029131)) (node (lf 8120639513) (lf 936836692550746120) (lf 8120639513) (lf 8120639513)) (lf 1810587) (lf 3514795)) (node (node (lf 114909770817679) (lf 102266125402142) (lf 114909770817679) (lf 114909770817679)) (node (lf 6912860231) (lf 1153052356020912142) (lf 6912860231) (lf 6912860231)) (lf 8929278100447367282850) (lf 3375445)) (node (node (lf 10671579275) (lf 1144037462198173792) (lf 10671579275) (lf 10671579275)) (node (lf 100949364644900102929432590) (lf 140753461575790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175177933) (lf 107212048367632))) (node (node (node (lf 4630585349) (lf 113262784872526) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 1080980466855444564) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 103367511432038938879508502) (lf 8523833459)) (node (node (lf 112709673787525) (lf 9371954874934276915216) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953575611) (lf 639588116121894924) (lf 12953575611) (lf 12953575611)) (lf 761933) (lf 3375389)) (node (node (lf 5704458261) (lf 1144016570537721886) (lf 5704458261) (lf 5704458261)) (node (lf 114912455614661) (lf 140747420860436) (lf 114912455614661) (lf 114912455614661)) (lf 1892455) (lf 3539297)) (node (node (lf 8191075032088930599054) (lf 1144026468021420108) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 62127843434569) (lf 1062977062656868400) (lf 62127843434569) (lf 62127843434569)) (lf 132507192058063) (lf 107213927727134))) (node (node (node (lf 2617319431) (lf 7600743184681767469072) (lf 2617319431) (lf 2617319431)) (node (lf 167133284016144) (lf 140752454795278) (lf 167133284016144) (lf 167133284016144)) (lf 1777753) (lf 140754267504860)) (node (node (lf 87420906365063) (lf 105565599760408) (lf 87420906365063) (lf 87420906365063)) (node (lf 17114325151) (lf 1153011673955860492) (lf 17114325151) (lf 17114325151)) (lf 12986944728738600517712) (lf 3211559)) (node (node (lf 10671562903) (lf 8855446048566051340318) (lf 10671562903) (lf 10671562903)) (node (lf 7181295691) (lf 801730904363253796) (lf 7181295691) (lf 7181295691)) (lf 15638257865) (lf 3482023)) (node (node (lf 1008894837821472912) (lf 1080973874617516104) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 123709085573325) (lf 62129856716849) (lf 12886311075))) (node (node (node (lf 10268778631) (lf 94567664648208) (lf 10268778631) (lf 10268778631)) (node (lf 958501) (lf 140752454975524) (lf 958501) (lf 958501)) (lf 14564270233) (lf 17249067249)) (node (node (lf 26939175854093) (lf 1144019868669952024) (lf 26939175854093) (lf 26939175854093)) (node (lf 97926681115941660810297348) (lf 1153055654421626892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 106994141370981130044981282) (lf 3342661)) (node (node (lf 88520954929301) (lf 123158188621920) (lf 88520954929301) (lf 88520954929301)) (node (lf 112713566560397) (lf 1044936279357980728) (lf 112713566560397) (lf 112713566560397)) (lf 16040943787) (lf 3441023)) (node (node (lf 161630826807302) (lf 116561118429268) (lf 161630826807302) (lf 161630826807302)) (lf 132505178546321) (lf 1153054011731804368) (lf 116561320296532)))) (node (node (node (node (lf 1335429) (lf 139651064529022) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 8265096220299510841420) (lf 15772000427) (lf 15772000427)) (lf 9003002018649834406084) (lf 2023667)) (node (node (lf 11476787339) (lf 900799098364952592) (lf 11476787339) (lf 11476787339)) (node (lf 12953526425) (lf 936823494652772360) (lf 12953526425) (lf 12953526425)) (lf 1728715) (lf 3293449)) (node (node (lf 936828446616682632) (lf 927836091842150430) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 13490512007) (lf 936836693356052500) (lf 13490512007) (lf 13490512007)) (lf 7315693605) (lf 3539285)) (node (node (lf 837756402512576650) (lf 112163072458828) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 131405532717199) (lf 9002839860469435924516) (lf 131405532717199) (lf 131405532717199)) (lf 15906676909) (lf 102265521373208))) (node (node (node (lf 4630814725) (lf 1080980471888609364) (lf 4630814725) (lf 4630814725)) (node (lf 12819193999) (lf 9372026976508780085344) (lf 12819193999) (lf 12819193999)) (lf 2023641) (lf 2056379)) (node (node (lf 918813498284261508) (lf 864778000074522648) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953575583) (lf 6789068428839538032652) (lf 12953575583) (lf 12953575583)) (lf 14832804045) (lf 3522845)) (node (node (lf 117108257235077) (lf 954868684722700318) (lf 117108257235077) (lf 117108257235077)) (node (lf 128107132035269) (lf 7674674278363839266836) (lf 128107132035269) (lf 128107132035269)) (lf 16040927463) (lf 3309923)) (node (node (lf 8191210140077751713934) (lf 116560715776084) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 62127843434513) (lf 8560226106682844512324) (lf 62127843434513) (lf 62127843434513)) (lf 17114718443) (lf 900827138461597726))) (node (node (node (lf 13355786375) (lf 774706006990241808) (lf 13355786375) (lf 13355786375)) (node (lf 1089973376418857106) (lf 1098994317488193556) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 5973385241) (lf 14093884496544902529118)) (node (node (lf 113810124972175) (lf 954865385785163800) (lf 113810124972175) (lf 113810124972175)) (node (lf 106115624272032) (lf 1071933684510490636) (lf 106115624272032) (lf 106115624272032)) (lf 1585320401457315920) (lf 3162411)) (node (node (lf 1237139) (lf 1144001175227400222) (lf 1237139) (lf 1237139)) (node (lf 15772278987) (lf 140748495519780) (lf 15772278987) (lf 15772278987)) (lf 1080992019110461640) (lf 3375481)) (node (node (lf 1008911880453030032) (lf 954875284074168396) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 114912858284177) (lf 62129454063665) (lf 116559775957027))) (node (node (node (lf 9731907717) (lf 954865385248292880) (lf 9731907717) (lf 9731907717)) (node (lf 12416606359) (lf 1098994319904112696) (lf 12416606359) (lf 12416606359)) (lf 761883) (lf 17248952545)) (node (node (lf 44533509398543) (lf 7822347312344609701912) (lf 44533509398543) (lf 44533509398543)) (node (lf 112713432342661) (lf 1044923084010487822) (lf 112713432342661) (lf 112713432342661)) (lf 1876163) (lf 3424585)) (node (node (lf 101715094446217) (lf 927851485944463432) (lf 101715094446217) (lf 101715094446217)) (node (lf 130306960629957) (lf 1044942876427747396) (lf 130306960629957) (lf 130306960629957)) (lf 1941613) (lf 878285499884830736)) (node (node (lf 12416491657) (lf 1144037463540351072) (lf 12416491657) (lf 12416491657)) (lf 8855378520966094717072) (lf 16443662515) (lf 139651064479870)))) (node (node (node (node (lf 1597575) (lf 109964249989192) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 8855446073854818779212) (lf 15772115115) (lf 15772115115)) (lf 729159) (lf 66528306077753)) (node (node (lf 1155085) (lf 8265069165716397735952) (lf 1155085) (lf 1155085)) (node (lf 1126004372998078618) (lf 7674674271766769500168) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1663131) (lf 3522833)) (node (node (lf 82814444134824463330082835) (lf 94568604172318) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1646665) (lf 6567779561946705330196) (lf 1646665) (lf 1646665)) (lf 15638241477) (lf 3391835)) (node (node (lf 34636696838159) (lf 131954281758832) (lf 34636696838159) (lf 34636696838159)) (node (lf 8781650092566125265038) (lf 114354578391078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1957999) (lf 900827138058944536))) (node (node (node (lf 10000375941) (lf 123158389522528) (lf 10000375941) (lf 10000375941)) (node (lf 12752076942) (lf 74772361117704) (lf 12752076942) (lf 12752076942)) (lf 1728663) (lf 16846315707)) (node (node (lf 918828891648401540) (lf 900814493675225112) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564859) (lf 1153002877862707212) (lf 1564859) (lf 1564859)) (lf 778319) (lf 3473695)) (node (node (lf 954846693886673028) (lf 1144019869072605214) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8560262142083443769540) (lf 1153022669609173012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911047) (lf 3178861)) (node (node (lf 106113677910161) (lf 1144037463137697888) (lf 106113677910161) (lf 106113677910161)) (node (lf 62128917192781) (lf 8781695128555888640080) (lf 62128917192781) (lf 62128917192781)) (lf 17114718415) (lf 954870333990141982))) (node (node (node (lf 1122313) (lf 711647914015047696) (lf 1122313) (lf 1122313)) (node (lf 958515) (lf 114359947386960) (lf 958515) (lf 958515)) (lf 8120901705) (lf 115457101795695841518534718)) (node (node (lf 13892706443) (lf 1144016570135068696) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 1153029266142167052) (lf 565315) (lf 565315)) (lf 141302345375905) (lf 3211569)) (node (node (lf 1253401) (lf 123157785968736) (lf 1253401) (lf 1253401)) (node (lf 42336231399437) (lf 936842191719497770) (lf 42336231399437) (lf 42336231399437)) (lf 8255299691) (lf 3473785)) (node (node (lf 1351843) (lf 1144026468424073292) (lf 1351843) (lf 1351843)) (lf 123709085556937) (lf 141303419363561) (lf 13087637624))) (node (node (node (lf 110511187435657) (lf 900825488254631952) (lf 110511187435657) (lf 110511187435657)) (node (lf 16577454259) (lf 140753462091886) (lf 16577454259) (lf 16577454259)) (lf 1007691) (lf 1157564758318907584)) (node (node (lf 44533509398537) (lf 954846691940007960) (lf 44533509398537) (lf 44533509398537)) (node (lf 117111747289221) (lf 140747018125326) (lf 117111747289221) (lf 117111747289221)) (lf 1892547) (lf 3391821)) (node (node (lf 7969822186296669536392) (lf 954876382243618894) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8707854109071898132620) (lf 1062963872007028816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1639371844329750604) (lf 107214867136528)) (node (node (lf 12349374600) (lf 7600977402648716738632) (lf 12349374600) (lf 12349374600)) (lf 696403) (lf 2007157) (lf 113262785462350))))) (node (node (node (node (node (lf 90117) (lf 123158187999299) (lf 90117) (lf 90117)) (node (lf 127555698196616) (lf 8265069196502723313736) (lf 127555698196616) (lf 127555698196616)) (lf 1744981) (lf 16443547861)) (node (node (lf 2885787659) (lf 1080969473349779472) (lf 2885787659) (lf 2885787659)) (node (lf 135252682408086) (lf 1152999579059339272) (lf 135252682408086) (lf 135252682408086)) (lf 1810643) (lf 3326211)) (node (node (lf 88520417992845) (lf 1080947481506611224) (lf 88520417992845) (lf 88520417992845)) (node (lf 8412670172895966150788) (lf 8781587005880947834894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1990851) (lf 3457359)) (node (node (lf 221203) (lf 1144030865128407124) (lf 221203) (lf 221203)) (node (lf 100949364644900102929465414) (lf 1071984265401319528) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 130307900154029) (lf 927848735286345744))) (node (node (node (lf 1597587) (lf 112163273244748) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 9371954909019137376334) (lf 130303739076749) (lf 130303739076749)) (lf 974919) (lf 13872496543862660726840)) (node (node (lf 112709673787531) (lf 9371900831738748370960) (lf 112709673787531) (lf 112709673787531)) (node (lf 21341134878) (lf 9002947931467330224136) (lf 21341134878) (lf 21341134878)) (lf 794717) (lf 3473689)) (node (node (lf 7748434236364146507923) (lf 1008908581716361246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99135754527523827993837576) (lf 140747420778516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16443547845) (lf 3473761)) (node (node (lf 88521357615255) (lf 1144024268998164552) (lf 88521357615255) (lf 88521357615255)) (node (lf 62127843434573) (lf 1044949469739221040) (lf 62127843434573) (lf 62127843434573)) (lf 140203907735787) (lf 1080971123154092056))) (node (node (node (lf 13221798021) (lf 774702708455309328) (lf 13221798021) (lf 13221798021)) (node (lf 20401496080) (lf 950373879980359692) (lf 20401496080) (lf 20401496080)) (lf 1630359) (lf 1153058959936815324)) (node (node (lf 43432789794823) (lf 1080958478770372632) (lf 43432789794823) (lf 43432789794823)) (node (lf 140200551866527) (lf 1044923083876270092) (lf 140200551866527) (lf 140200551866527)) (lf 2089183) (lf 3227941)) (node (node (lf 2080579607) (lf 8265096195010743402526) (lf 2080579607) (lf 2080579607)) (node (lf 8560262142083443753096) (lf 1153035863748902932) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528037642313) (lf 3342703)) (node (node (lf 123708011454617) (lf 927851487286640712) (lf 123708011454617) (lf 123708011454617)) (node (lf 62127843385361) (lf 8781713156148537688168) (lf 62127843385361) (lf 62127843385361)) (lf 62129856946225) (lf 1144021518340046878))) (node (node (node (lf 9740205143287027277828) (lf 954857688666898448) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7852204069) (lf 130856850292846) (lf 7852204069) (lf 7852204069)) (lf 14564368537) (lf 9445881521099197104318)) (node (node (lf 7600770206283894702214) (lf 1008911879848591384) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 46734412161093) (lf 1153049057351761932) (lf 46734412161093) (lf 46734412161093)) (lf 843877) (lf 3350935)) (node (node (lf 84628054252196339615170568) (lf 112163072344140) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100344827939109294114947084) (lf 1098976176351641650) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726059) (lf 3416479)) (node (node (lf 15369347237) (lf 1144027567935701070) (lf 15369347237) (lf 15369347237)) (lf 132505178579089) (lf 1153054011731837160) (lf 109964250529864)))) (node (node (node (node (lf 1106053) (lf 12886237304) (lf 1106053) (lf 1106053)) (node (lf 1342130965958639626) (lf 1080973869785677896) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 102762974726248130400632852) (lf 8523817079)) (node (node (lf 11476770955) (lf 7600959357463881646096) (lf 11476770955) (lf 11476770955)) (node (lf 1581241) (lf 1071944681372106760) (lf 1581241) (lf 1581241)) (lf 1827019) (lf 3547567)) (node (node (lf 88520417976457) (lf 105564660285470) (lf 88520417976457) (lf 88520417976457)) (node (lf 98531217785703672605851654) (lf 738678309751390228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315726437) (lf 3391829)) (node (node (lf 12550660251) (lf 131952939040880) (lf 12550660251) (lf 12550660251)) (node (lf 100949364644899552838074382) (lf 6789203550022498926628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175177901) (lf 1144021517400522768))) (node (node (node (lf 1409392645) (lf 1144027568137027662) (lf 1409392645) (lf 1409392645)) (node (lf 129753983303820) (lf 9372026969911710318676) (lf 129753983303820) (lf 129753983303820)) (lf 1777875) (lf 2089211)) (node (node (lf 112711552868493) (lf 1143993478646005776) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115691405471) (lf 7674485122781442850828) (lf 106115691405471) (lf 106115691405471)) (lf 15101305045) (lf 3391773)) (node (node (lf 5704458261) (lf 900825489194156062) (lf 5704458261) (lf 5704458261)) (node (lf 128106595147973) (lf 6789203541226405904404) (lf 128106595147973) (lf 128106595147973)) (lf 7449944167) (lf 3162467)) (node (node (lf 8191210140627843104918) (lf 113262180892750) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535523123217) (lf 1071984262045827120) (lf 44535523123217) (lf 44535523123217)) (lf 16175194343) (lf 107214867251230))) (node (node (node (lf 2617368583) (lf 7822104113566684741648) (lf 2617368583) (lf 2617368583)) (node (lf 12550824083) (lf 950360686377500692) (lf 12550824083) (lf 12550824083)) (lf 6510288981) (lf 137455329968348)) (node (node (lf 9731956871) (lf 900822190256619544) (lf 9731956871) (lf 9731956871)) (node (lf 17114325151) (lf 140746883907596) (lf 17114325151) (lf 17114325151)) (lf 12986944728738600517712) (lf 3227943)) (node (node (lf 10268893319) (lf 1008893186003435550) (lf 10268893319) (lf 10268893319)) (node (lf 13893214411) (lf 828752502127525924) (lf 13893214411) (lf 13893214411)) (lf 16175145189) (lf 3506545)) (node (node (lf 1008911880453079192) (lf 109964048662600) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 132505178595533) (lf 62129722695761) (lf 12886310979))) (node (node (node (lf 110511187370119) (lf 1144008873016803344) (lf 110511187370119) (lf 110511187370119)) (node (lf 958485) (lf 17181696038) (lf 958485) (lf 958485)) (lf 761939) (lf 17249067233)) (node (node (lf 44531361898509) (lf 7822320290746845429784) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926681115943859833552900) (lf 87970460073998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1892581) (lf 3293511)) (node (node (lf 101715094462613) (lf 131954281644144) (lf 101715094462613) (lf 101715094462613)) (node (lf 130306155323589) (lf 1098979474886524984) (lf 130306155323589) (lf 130306155323589)) (lf 16846250155) (lf 3473791)) (node (node (lf 161635054706722) (lf 1144030866470584404) (lf 161635054706722) (lf 161635054706722)) (lf 132506252353681) (lf 1153054011597586640) (lf 123158390063200)))) (node (node (node (node (lf 1597573) (lf 918844288233209928) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 8855392030659290234956) (lf 102815948431499) (lf 102815948431499)) (lf 8117540287063797563540) (lf 17114783975)) (node (node (lf 13624270987) (lf 7600977371862391160848) (lf 13624270987) (lf 13624270987)) (node (lf 105015911276715) (lf 7674611221371986198536) (lf 105015911276715) (lf 105015911276715)) (lf 2056403) (lf 3195149)) (node (node (lf 936836693155233932) (lf 954857689606422558) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 15503843527) (lf 1071944682177413140) (lf 15503843527) (lf 15503843527)) (lf 6778560549) (lf 3359063)) (node (node (lf 172045) (lf 113262584086606) (lf 172045) (lf 172045)) (node (lf 8781650092566125297862) (lf 7674728330355460833316) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 130307497500845) (lf 107214867202072))) (node (node (node (lf 9463472261) (lf 116561319755860) (lf 9463472261) (lf 9463472261)) (node (lf 16040583339) (lf 1144037459111116896) (lf 16040583339) (lf 16040583339)) (lf 1777815) (lf 17114816755)) (node (node (lf 7527046280383705464964) (lf 711652312061558808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 17114341567) (lf 7674512144379207122956) (lf 17114341567) (lf 17114341567)) (lf 1810645) (lf 3359007)) (node (node (lf 83572884127876) (lf 1008911880251244574) (lf 83572884127876) (lf 83572884127876)) (node (lf 114912455598217) (lf 8707691946493453205524) (lf 114912455598217) (lf 114912455598217)) (lf 16577798375) (lf 3342691)) (node (node (lf 88521357598865) (lf 1144030866067931220) (lf 88521357598865) (lf 88521357598865)) (node (lf 53331750395977) (lf 1153049061109858372) (lf 53331750395977) (lf 53331750395977)) (lf 16040943823) (lf 918841536971112478))) (node (node (node (lf 10134610055) (lf 837756401773428752) (lf 10134610055) (lf 10134610055)) (node (lf 466995) (lf 140752454844436) (lf 466995) (lf 466995)) (lf 6510288969) (lf 14093884496544902398014)) (node (node (lf 13892722831) (lf 1008908581313708056) (lf 13892722831) (lf 13892722831)) (node (lf 140750441922744) (lf 7674674273965792755724) (lf 140750441922744) (lf 140750441922744)) (lf 123709890896033) (lf 3195179)) (node (node (lf 10671546503) (lf 12886425772) (lf 10671546503) (lf 10671546503)) (node (lf 13893197963) (lf 114359947362342) (lf 13893197963) (lf 13893197963)) (lf 1925227) (lf 3408249)) (node (node (lf 303139) (lf 1008918479602712652) (lf 303139) (lf 303139)) (lf 132506252353743) (lf 13577312605488510992464) (lf 116559775957059))) (node (node (node (lf 10268778629) (lf 1080966174814896144) (lf 10268778629) (lf 10268778629)) (node (lf 16577405107) (lf 140752455237700) (lf 16577405107) (lf 16577405107)) (lf 680011) (lf 17248952513)) (node (node (lf 26939175837705) (lf 927825094175735832) (lf 26939175837705) (lf 26939175837705)) (node (lf 125908377215173) (lf 1071944681774759950) (lf 125908377215173) (lf 125908377215173)) (lf 1876131) (lf 3457353)) (node (node (lf 6789122479188201341064) (lf 954873083708735560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 130305886822541) (lf 1071964474192019524) (lf 130305886822541) (lf 130305886822541)) (lf 62129722712141) (lf 878288798419763216)) (node (node (lf 15637880997) (lf 131954281218160) (lf 15637880997) (lf 15637880997)) (lf 8855446076609906966672) (lf 16577880243) (lf 109964049014856)))) (node (node (node (node (lf 1204363) (lf 1144024269602144328) (lf 1204363) (lf 1204363)) (node (lf 8633913990596238000266) (lf 1008918474770874444) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 974937) (lf 13872496543863466164312)) (node (node (lf 5167489035) (lf 8855364976076177129488) (lf 5167489035) (lf 5167489035)) (node (lf 1126004372998013082) (lf 7674728314962298044424) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2056347) (lf 3358995)) (node (node (lf 10134659219) (lf 1144008873956327454) (lf 10134659219) (lf 10134659219)) (node (lf 44535120437257) (lf 6789140490831622602772) (lf 44535120437257) (lf 44535120437257)) (lf 15638241445) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 12886425720) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8781650092016033906830) (lf 127550328537126) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 69826572574827) (lf 927848735823216664))) (node (node (node (lf 11074117765) (lf 1144037463741677664) (lf 11074117765) (lf 11074117765)) (node (lf 15973466282) (lf 950373879711924232) (lf 15973466282) (lf 15973466282)) (lf 1827015) (lf 16846250171)) (node (node (lf 1171471) (lf 918828892184739864) (lf 1171471) (lf 1171471)) (node (lf 12819325087) (lf 738678309214519308) (lf 12819325087) (lf 12819325087)) (lf 1040479) (lf 3490079)) (node (node (lf 116558232961156) (lf 7822338308443889827870) (lf 116558232961156) (lf 116558232961156)) (node (lf 7969930299079227113608) (lf 7674728321559367811092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1108016365787996358) (lf 3195245)) (node (node (lf 123705863954577) (lf 131953878564976) (lf 123705863954577) (lf 123705863954577)) (node (lf 53331750395921) (lf 1153049061915164752) (lf 53331750395921) (lf 53331750395921)) (lf 9372026984762366017742) (lf 1008913529518686238))) (node (node (node (lf 13745036271621) (lf 102266125287440) (lf 13745036271621) (lf 13745036271621)) (node (lf 3422855189) (lf 116012436684880) (lf 3422855189) (lf 3422855189)) (lf 5973286937) (lf 141304358953199)) (node (node (lf 10671480967) (lf 900825488791502872) (lf 10671480967) (lf 10671480967)) (node (lf 1614019) (lf 8560226075896518934540) (lf 1614019) (lf 1614019)) (lf 9445746397716005191888) (lf 3309873)) (node (node (lf 31337759301641) (lf 131953878990960) (lf 31337759301641) (lf 31337759301641)) (node (lf 44535388872717) (lf 114359947362352) (lf 44535388872717) (lf 44535388872717)) (lf 7449960491) (lf 3506553)) (node (node (lf 1400995) (lf 954876383585796174) (lf 1400995) (lf 1400995)) (lf 132505178579145) (lf 141303419363537) (lf 12886425635))) (node (node (node (lf 13490069641) (lf 918839886764146704) (lf 13490069641) (lf 13490069641)) (node (lf 104465954128022) (lf 720652915320127496) (lf 104465954128022) (lf 104465954128022)) (lf 614427) (lf 3187075)) (node (node (lf 10035389073414974177288) (lf 9371900836136794882072) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8412670172896167502018) (lf 936826793187737614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1892515) (lf 3457357)) (node (node (lf 7969822190145161576584) (lf 1008919577772163150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8707854107422429315212) (lf 1071971071261786192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1639371844329701452) (lf 105564056190992)) (node (node (lf 15570763940) (lf 7822338331533634011208) (lf 15570763940) (lf 15570763940)) (lf 1745107) (lf 8121131123) (lf 116561118781524))))) (node (node (node (node (node (lf 90119) (lf 123158390112352) (lf 90119) (lf 90119)) (node (lf 163830118498314) (lf 8855365006862502707272) (lf 163830118498314) (lf 163830118498314)) (lf 64327135043605) (lf 134706416615636)) (node (node (lf 2885804043) (lf 105562780925968) (lf 2885804043) (lf 2885804043)) (node (lf 135252682358934) (lf 7674512142180183867400) (lf 135252682358934) (lf 135252682358934)) (lf 1810635) (lf 3350935)) (node (node (lf 114908697059469) (lf 9372026936926361485336) (lf 114908697059469) (lf 114908697059469)) (node (lf 1630279) (lf 1153049057485979662) (lf 1630279) (lf 1630279)) (lf 1990819) (lf 3490127)) (node (node (lf 221195) (lf 1080987067414872160) (lf 221195) (lf 221195)) (node (lf 100948774286038799349235726) (lf 140753058922600) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175177957) (lf 1008913528579162128))) (node (node (node (lf 7158066364012550996100) (lf 954876383787122766) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119165653132) (lf 8855446078252865290324) (lf 95119165653132) (lf 95119165653132)) (lf 581655) (lf 13872496542763149099064)) (node (node (lf 112711552835723) (lf 8855446040869469945872) (lf 112711552835723) (lf 112711552835723)) (node (lf 21341651007) (lf 1153035862943596552) (lf 21341651007) (lf 21341651007)) (lf 6241820749) (lf 3490073)) (node (node (lf 1220629) (lf 1080966175754420254) (lf 1220629) (lf 1220629)) (node (lf 99135754527527676485877768) (lf 9002776801278559600660) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16443547813) (lf 3490145)) (node (node (lf 88521357615247) (lf 954875283671515212) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535523155985) (lf 1062963868517138480) (lf 44535523155985) (lf 44535523155985)) (lf 16175194347) (lf 107212585238552))) (node (node (node (lf 7231862348606289805445) (lf 837753103238496272) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 20402012209) (lf 140746884276236) (lf 20402012209) (lf 20402012209)) (lf 2023575) (lf 140754267570412)) (node (node (lf 87420906365067) (lf 94568201519128) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564831) (lf 140748226920460) (lf 1564831) (lf 1564831)) (lf 1826975) (lf 3326245)) (node (node (lf 1677910023) (lf 8855392005370522796062) (lf 1677910023) (lf 1677910023)) (node (lf 1663051) (lf 1153049057888632852) (lf 1663051) (lf 1663051)) (lf 13282160193960349040712) (lf 3408241)) (node (node (lf 123708011454609) (lf 954873085050912840) (lf 123708011454609) (lf 123708011454609)) (node (lf 62128917192721) (lf 1153052362060709992) (lf 62128917192721) (lf 62128917192721)) (lf 62129856913489) (lf 13087752364))) (node (node (node (lf 84122371432583) (lf 1008900884195442704) (lf 84122371432583) (lf 84122371432583)) (node (lf 7852204053) (lf 17181179987) (lf 7852204053) (lf 7852204053)) (lf 15101272265) (lf 9445881518900173848766)) (node (node (lf 1187857) (lf 1080969473886650392) (lf 1187857) (lf 1187857)) (node (lf 55530505183301) (lf 1153051256375050252) (lf 55530505183301) (lf 55530505183301)) (lf 876645) (lf 3547567)) (node (node (lf 10330573028832560988168) (lf 113262583971918) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 114912724082829) (lf 140749435043890) (lf 114912724082829) (lf 114912724082829)) (lf 16846282987) (lf 3359103)) (node (node (lf 15369281669) (lf 1008922877649223764) (lf 15369281669) (lf 15369281669)) (lf 132506252353737) (lf 1085498367919587536) (lf 112163273785420)))) (node (node (node (node (lf 1138821) (lf 13087801464) (lf 1138821) (lf 1138821)) (node (lf 12550774955) (lf 8265069198701746569292) (lf 12550774955) (lf 12550774955)) (lf 134704738771093) (lf 8121147495)) (node (node (lf 13624254603) (lf 7822320286348798918672) (lf 13624254603) (lf 13624254603)) (node (lf 12953526425) (lf 140748226887688) (lf 12953526425) (lf 12953526425)) (lf 2056415) (lf 3178761)) (node (node (lf 114909770817677) (lf 900814494077878302) (lf 114909770817677) (lf 114909770817677)) (node (lf 13893181639) (lf 828750302298963988) (lf 13893181639) (lf 13893181639)) (lf 7047258149) (lf 3424597)) (node (node (lf 12550627475) (lf 139649520484472) (lf 12550627475) (lf 12550627475)) (node (lf 131405666967755) (lf 9002812838871671652388) (lf 131405666967755) (lf 131405666967755)) (lf 132507057627309) (lf 878288798956634136))) (node (node (node (lf 2483134469) (lf 1008922875703066708) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1144030862041350228) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1827033) (lf 2056435)) (node (node (lf 112711552835717) (lf 774706007527112728) (lf 112711552835717) (lf 112711552835717)) (node (lf 140200686117051) (lf 1152999579327774732) (lf 140200686117051) (lf 140200686117051)) (lf 15101305037) (lf 3440925)) (node (node (lf 696341) (lf 918839887703670814) (lf 696341) (lf 696341)) (node (lf 110514274869385) (lf 9002812830075578630164) (lf 110514274869385) (lf 110514274869385)) (lf 7047274535) (lf 3195235)) (node (node (lf 8191210140627843104910) (lf 1008922877246570580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 62128917192783) (lf 1071986461069115440) (lf 62128917192783) (lf 62128917192783)) (lf 17114734831) (lf 105564056305694))) (node (node (node (lf 9597689991) (lf 8855121781696298680336) (lf 9597689991) (lf 9597689991)) (node (lf 16308986035) (lf 936830091924209684) (lf 16308986035) (lf 16308986035)) (lf 5973385289) (lf 140753864851676)) (node (node (lf 113809185431687) (lf 918836588766134296) (lf 113809185431687) (lf 113809185431687)) (node (lf 141300197744801) (lf 936825693676109836) (lf 141300197744801) (lf 141300197744801)) (lf 1585320401457348696) (lf 3309863)) (node (node (lf 1253527) (lf 9371954882630858309662) (lf 1253527) (lf 1253527)) (node (lf 15772262603) (lf 936838893184614436) (lf 15772262603) (lf 15772262603)) (lf 15638241481) (lf 3359091)) (node (node (lf 1008911880453079184) (lf 1144024269400817736) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 123709085573321) (lf 62129722695729) (lf 13087801516))) (node (node (node (lf 13490004103) (lf 105565599694864) (lf 13490004103) (lf 13490004103)) (node (lf 7852040213) (lf 140752455024682) (lf 7852040213) (lf 7852040213)) (lf 761931) (lf 17249067201)) (node (node (lf 26939175854089) (lf 7822338305145354944536) (lf 26939175854089) (lf 26939175854089)) (node (lf 117111747322053) (lf 882793497424855054) (lf 117111747322053) (lf 117111747322053)) (lf 1925349) (lf 3375433)) (node (node (lf 88520954912905) (lf 12886311032) (lf 88520954912905) (lf 88520954912905)) (node (lf 114912724033677) (lf 140749837697080) (lf 114912724033677) (lf 114912724033677)) (lf 15772246187) (lf 3506559)) (node (node (lf 1324114368157466630) (lf 1080987068757049440) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 8855446076609906966728) (lf 111830139851395719213236274) (lf 131954483085424)))) (node (node (node (node (lf 1138823) (lf 954873085252239432) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 954875279242330188) (lf 129205167038635) (lf 129205167038635)) (lf 9003002018649834406036) (lf 2089207)) (node (node (lf 11476885643) (lf 8265060158517142978576) (lf 11476885643) (lf 11476885643)) (node (lf 855786745484361882) (lf 936823494652854280) (lf 855786745484361882) (lf 855786745484361882)) (lf 1728667) (lf 3375377)) (node (node (lf 936836693155233928) (lf 1008900885134966814) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 13893165191) (lf 1098966279941685268) (lf 13893165191) (lf 13893165191)) (lf 15906709733) (lf 3424599)) (node (node (lf 1279072873453092876) (lf 116561118969940) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8191291231262545068174) (lf 8560172045895129923620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15906480301) (lf 105564056256536))) (node (node (node (lf 10000343173) (lf 1144030866671910996) (lf 10000343173) (lf 10000343173)) (node (lf 16040419471) (lf 1144046255204139120) (lf 16040419471) (lf 16040419471)) (lf 1728711) (lf 17114816747)) (node (node (lf 918828891648401546) (lf 102266125352984) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953575583) (lf 8781316788803793485836) (lf 12953575583) (lf 12953575583)) (lf 1810637) (lf 3408159)) (node (node (lf 954846693886673028) (lf 1080969474289303582) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 128107668906181) (lf 8781478922788425629716) (lf 128107668906181) (lf 128107668906181)) (lf 15638257863) (lf 3211625)) (node (node (lf 106113677910169) (lf 1080987068354396256) (lf 106113677910169) (lf 106113677910169)) (node (lf 62127843418185) (lf 1153052359644790852) (lf 62127843418185) (lf 62127843418185)) (lf 17114718439) (lf 927848736225869854))) (node (node (node (lf 13355835527) (lf 864777999537651728) (lf 13355835527) (lf 13355835527)) (node (lf 417829) (lf 14966587430) (lf 417829) (lf 417829)) (lf 8120967257) (lf 14093884496544365527102)) (node (node (lf 10671480971) (lf 1080966175351767064) (lf 10671480971) (lf 10671480971)) (node (lf 140750441922720) (lf 1153022669072302092) (lf 140750441922720) (lf 140750441922720)) (lf 123709622460577) (lf 3326251)) (node (node (lf 1302679) (lf 113262181318734) (lf 1302679) (lf 1302679)) (node (lf 8634004080183119200394) (lf 129753110380582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976939) (lf 3424633)) (node (node (lf 319523) (lf 1080976073640771660) (lf 319523) (lf 319523)) (lf 123709085573265) (lf 13577312605488510795824) (lf 123156846370912))) (node (node (node (lf 13490004101) (lf 102264246042640) (lf 13490004101) (lf 13490004101)) (node (lf 12819308695) (lf 140752455336016) (lf 12819308695) (lf 12819308695)) (lf 1007699) (lf 17248821441)) (node (node (lf 44531361882121) (lf 8265096191712208519192) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111478853765) (lf 140748226936846) (lf 117111478853765) (lf 117111478853765)) (lf 1925351) (lf 3539273)) (node (node (lf 7969714099905612644488) (lf 1008916279237279816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8707854109071898132676) (lf 140750643003460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722662989) (lf 107213927612432)) (node (node (lf 15637717129) (lf 1144046259633373296) (lf 15637717129) (lf 15637717129)) (lf 8855446076609906933904) (lf 16846315699) (lf 109964250579016)))) (node (node (node (node (lf 1335435) (lf 927853686511222860) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1080976068808933452) (lf 95119232770189) (lf 95119232770189)) (lf 729111) (lf 13872496543863466164280)) (node (node (lf 5167521805) (lf 8265096187314162008080) (lf 5167521805) (lf 5167521805)) (node (lf 1126002723126591642) (lf 8560226073697495678984) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9224371956932425629850) (lf 3375385)) (node (node (lf 10403094675) (lf 105565599809566) (lf 10403094675) (lf 10403094675)) (node (lf 57729259970569) (lf 9002749779680795328532) (lf 57729259970569) (lf 57729259970569)) (lf 16443613413) (lf 3375457)) (node (node (lf 10551960982613777399830) (lf 139650863153278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1712209) (lf 140753058463782) (lf 1712209) (lf 1712209)) (lf 69826572574823) (lf 954852741401444376))) (node (node (node (lf 13221601413) (lf 131954482544752) (lf 13221601413) (lf 13221601413)) (node (lf 15973302414) (lf 1004417075240370184) (lf 15973302414) (lf 15973302414)) (lf 2023647) (lf 17249034485)) (node (node (lf 43431850270731) (lf 927836091439497240) (lf 43431850270731) (lf 43431850270731)) (node (lf 17114325179) (lf 87970325856268) (lf 17114325179) (lf 17114325179)) (lf 778271) (lf 3522847)) (node (node (lf 116558434312324) (lf 918821193455861790) (lf 116558434312324) (lf 116558434312324)) (node (lf 8560226109437932765320) (lf 9002893894868871446548) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1908841) (lf 3244397)) (node (node (lf 123708011454623) (lf 1144046259230720112) (lf 123708011454623) (lf 123708011454623)) (node (lf 62127843418129) (lf 8781713142954398154832) (lf 62127843418129) (lf 62127843418129)) (lf 1974385) (lf 1080971123556745246))) (node (node (node (lf 40133852274697) (lf 105564660170768) (lf 40133852274697) (lf 40133852274697)) (node (lf 466981) (lf 122609506451536) (lf 466981) (lf 466981)) (lf 8120901657) (lf 141304358953151)) (node (node (lf 113810124955783) (lf 918839887301017624) (lf 113810124955783) (lf 113810124955783)) (node (lf 1630403) (lf 8781587004781436207116) (lf 1630403) (lf 1630403)) (lf 8302034753247350751392) (lf 3211583)) (node (node (lf 10330428896601853558792) (lf 12483657848) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 59928551661581) (lf 129753110380592) (lf 59928551661581) (lf 59928551661581)) (lf 16040960235) (lf 3539321)) (node (node (lf 1466531) (lf 1008919579114340430) (lf 1466531) (lf 1466531)) (lf 114912724066449) (lf 141303419347177) (lf 12886425763))) (node (node (node (lf 13490135177) (lf 927847086018904080) (lf 13490135177) (lf 13490135177)) (node (lf 135252682408114) (lf 7674476113383164837896) (lf 135252682408114) (lf 135252682408114)) (lf 1007643) (lf 3219847)) (node (node (lf 10035389090457605750796) (lf 8855446045267516456984) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7822338331541218279556) (lf 1044913185855242254) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1990891) (lf 3359055)) (node (node (lf 7969822190145161560200) (lf 1008922876307046484) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8707854109071898083468) (lf 1098992669026058320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177963) (lf 107215269789712)) (node (node (lf 15570600072) (lf 8265060189303468556360) (lf 15570600072) (lf 15570600072)) (lf 1728707) (lf 8121131109) (lf 116561320345684))))) (node (node (node (node (node (lf 548871) (lf 131954281570416) (lf 548871) (lf 548871)) (node (lf 163834346430498) (lf 9371900862525073948744) (lf 163834346430498) (lf 163834346430498)) (lf 102762974726248130400632900) (lf 2023543)) (node (node (lf 9597722763) (lf 1144019868133081104) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 87970057420808) (lf 1515577) (lf 1515577)) (lf 2056413) (lf 3482023)) (node (node (lf 88520417992841) (lf 1143997876692516888) (lf 88520417992841) (lf 88520417992841)) (node (lf 5302198343) (lf 1153051256509267982) (lf 5302198343) (lf 5302198343)) (lf 1597603) (lf 3539279)) (node (node (lf 10671579283) (lf 123156846018656) (lf 10671579283) (lf 10671579283)) (node (lf 100949364644900102929465358) (lf 1071986464424575084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057823949) (lf 1080971122617221136))) (node (node (node (lf 1089541) (lf 1008919579315667022) (lf 1089541) (lf 1089541)) (node (lf 129753983303844) (lf 1008922872817385556) (lf 129753983303844) (lf 129753983303844)) (lf 974871) (lf 2056315)) (node (node (lf 95117487743109) (lf 1008885489422041104) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953575611) (lf 720654015100207116) (lf 12953575611) (lf 12953575611)) (lf 761941) (lf 3522841)) (node (node (lf 204821) (lf 102265185566750) (lf 204821) (lf 204821)) (node (lf 99135754527527676485861384) (lf 828743699055116308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15369543845) (lf 3514795)) (node (node (lf 105014166282395) (lf 112162669264972) (lf 105014166282395) (lf 105014166282395)) (node (lf 53331750412361) (lf 1071971067906097200) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735783) (lf 1144021517937393688))) (node (node (node (lf 1006706695) (lf 864774701002719248) (lf 1006706695) (lf 1006706695)) (node (lf 167133284016144) (lf 140752454778892) (lf 167133284016144) (lf 167133284016144)) (lf 9076798002143725928598) (lf 140754267570396)) (node (node (lf 9731956875) (lf 1144008873553674264) (lf 9731956875) (lf 9731956875)) (node (lf 2089151) (lf 7674584201973245181964) (lf 2089151) (lf 2089151)) (lf 1843297) (lf 3162407)) (node (node (lf 10268893331) (lf 954849990474891294) (lf 10268893331) (lf 10268893331)) (node (lf 5302231115) (lf 1153052356423565332) (lf 5302231115) (lf 5302231115)) (lf 16175145191) (lf 3457393)) (node (node (lf 864779649745617040) (lf 1008916280579457096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 114912858317001) (lf 1153052362329145452) (lf 114912858317001) (lf 114912858317001)) (lf 62129856913457) (lf 12886310947))) (node (node (node (lf 9731907719) (lf 1080958478233501712) (lf 9731907719) (lf 9731907719)) (node (lf 303125) (lf 17181696160) (lf 303125) (lf 303125)) (lf 15101272217) (lf 9408965512754617893054)) (node (node (lf 9346855575561) (lf 105563317796888) (lf 9346855575561) (lf 9346855575561)) (node (lf 42336097181701) (lf 1153052355886694412) (lf 42336097181701) (lf 42336097181701)) (lf 876647) (lf 3178821)) (node (node (lf 10330573028832560971784) (lf 116561118855252) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 130305886871749) (lf 936849888300892216) (lf 130305886871749) (lf 130305886871749)) (lf 16040943819) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 1080980471687282772) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 123709085524113) (lf 1153054011731837136) (lf 113262785413198)))) (node (node (node (node (lf 1204357) (lf 139650862964862) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 8855365009061525962828) (lf 11611234443) (lf 11611234443)) (lf 134704470204565) (lf 17114783987)) (node (node (lf 10403045515) (lf 8855337954478412857360) (lf 10403045515) (lf 10403045515)) (node (lf 1515673) (lf 7674584199774221926408) (lf 1515673) (lf 1515673)) (lf 1826971) (lf 3211529)) (node (node (lf 720655664502898824) (lf 918828892587393054) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15503794375) (lf 882793497827508244) (lf 15503794375) (lf 15503794375)) (lf 7315693637) (lf 3473749)) (node (node (lf 12550627467) (lf 109964049203272) (lf 12550627467) (lf 12550627467)) (node (lf 131405666967695) (lf 1153019372147982372) (lf 131405666967695) (lf 131405666967695)) (lf 15906676941) (lf 107213927677976))) (node (node (node (lf 2483200005) (lf 1008922877850550356) (lf 2483200005) (lf 2483200005)) (node (lf 129753983254668) (lf 1080987063925211232) (lf 129753983254668) (lf 129753983254668)) (lf 1777863) (lf 2056427)) (node (node (lf 774698310208405636) (lf 837756402310299672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1581247) (lf 720657313635139596) (lf 1581247) (lf 1581247)) (lf 1843421) (lf 3473693)) (node (node (lf 117108257235091) (lf 927847086958428190) (lf 117108257235091) (lf 117108257235091)) (node (lf 128107132035271) (lf 1153019371074240532) (lf 128107132035271) (lf 128107132035271)) (lf 7449927719) (lf 3228003)) (node (node (lf 8191210140627843072142) (lf 1080980471284629588) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 53331750412305) (lf 9002839868166017318962) (lf 53331750412305) (lf 53331750412305)) (lf 16175194319) (lf 107215269904414))) (node (node (node (lf 10134560903) (lf 684626316250775568) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 950373880517230612) (lf 16308920467) (lf 16308920467)) (lf 8120901717) (lf 2089087)) (node (node (lf 10671497359) (lf 927843788020891672) (lf 10671497359) (lf 10671497359)) (node (lf 141300197695649) (lf 1062926485121531916) (lf 141300197695649) (lf 141300197695649)) (lf 1585320401457348688) (lf 3326247)) (node (node (lf 10671546515) (lf 1080950780041494558) (lf 10671546515) (lf 10671546515)) (node (lf 13758980235) (lf 1098968479770247204) (lf 13758980235) (lf 13758980235)) (lf 16175145161) (lf 3252619)) (node (node (lf 8265006124671624741008) (lf 927853686309896268) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 132505178595529) (lf 62129722499121) (lf 112163273670732))) (node (node (node (lf 84122371432581) (lf 900822189719748624) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819308723) (lf 17181696048) (lf 12819308723) (lf 12819308723)) (lf 1007709) (lf 141304358772929)) (node (node (lf 44531361898505) (lf 918817894920978456) (lf 44531361898505) (lf 44531361898505)) (node (lf 125907840344261) (lf 936836692953399310) (lf 125907840344261) (lf 125907840344261)) (lf 1990885) (lf 3408201)) (node (node (lf 101715631349909) (lf 139650863038590) (lf 101715631349909) (lf 101715631349909)) (node (lf 130306155323533) (lf 936856485370658884) (lf 130306155323533) (lf 130306155323533)) (lf 9224444023324234301610) (lf 3539327)) (node (node (lf 1324114368157466630) (lf 123158188195936) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 8265082710607389065360) (lf 16577896691) (lf 13087752312)))) (node (node (node (node (lf 1204359) (lf 1080973874818842696) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 9371900864724097204300) (lf 12550758539) (lf 12550758539)) (lf 9003002017000365523092) (lf 2023655)) (node (node (lf 13624500363) (lf 8855355968876922372112) (lf 13624500363) (lf 13624500363)) (node (lf 1126004372998078634) (lf 7674647250169005228040) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2056395) (lf 3457297)) (node (node (lf 936836693155217544) (lf 1080958479173025822) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 15503777927) (lf 140748226986004) (lf 15503777927) (lf 15503777927)) (lf 16443580645) (lf 3359067)) (node (node (lf 1302559) (lf 123158188736608) (lf 1302559) (lf 1302559)) (node (lf 8781650092566125297806) (lf 1153035864822644772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8855504637150434525356) (lf 107215269855256))) (node (node (node (lf 13221568645) (lf 1080987068958376032) (lf 13221568645) (lf 13221568645)) (node (lf 16040583311) (lf 122606285029384) (lf 16040583311) (lf 16040583311)) (lf 2023635) (lf 17114816699)) (node (node (lf 918828891447050372) (lf 105564660236312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 140200686117023) (lf 9002677717688710758412) (lf 140200686117023) (lf 140200686117023)) (lf 794719) (lf 3440927)) (node (node (lf 116558434312338) (lf 105563720450078) (lf 116558434312338) (lf 116558434312338)) (node (lf 128106595131529) (lf 9002839851673342902292) (lf 128106595131529) (lf 128106595131529)) (lf 16577847527) (lf 3342697)) (node (node (lf 123705863954585) (lf 123157785542752) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388905489) (lf 8707908152260916215888) (lf 44535388905489) (lf 44535388905489)) (lf 16040911055) (lf 954852741804097566))) (node (node (node (lf 891795199122014343) (lf 7822131135164449013776) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 417813) (lf 97867272970290) (lf 417813) (lf 417813)) (lf 6510288921) (lf 14093884494345342271550)) (node (node (lf 113810124955787) (lf 102264782913560) (lf 113810124955787) (lf 113810124955787)) (node (lf 140750441873568) (lf 7674728317161321299980) (lf 140750441873568) (lf 140750441873568)) (lf 141302345441441) (lf 3178801)) (node (node (lf 1237127) (lf 116560716202068) (lf 1237127) (lf 1237127)) (node (lf 1679437) (lf 17181179942) (lf 1679437) (lf 1679437)) (lf 7315742763) (lf 3449251)) (node (node (lf 352291) (lf 112163071918156) (lf 352291) (lf 352291)) (lf 132505178595473) (lf 132507192107241) (lf 123158389948512))) (node (node (node (lf 10268844169) (lf 1144016569598197776) (lf 10268844169) (lf 10268844169)) (node (lf 16577454265) (lf 140753059438696) (lf 16577454265) (lf 16577454265)) (lf 679963) (lf 141303419248833)) (node (node (lf 44533509398541) (lf 8855392002071987912728) (lf 44533509398541) (lf 44533509398541)) (node (lf 125908377247941) (lf 1044913185855160334) (lf 125908377247941) (lf 125908377247941)) (lf 1990887) (lf 3375437)) (node (node (lf 7969822190145161576596) (lf 112161729740876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8117504253868195217548) (lf 1044949473497514064) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1639371844329750628) (lf 102265521307664)) (node (node (lf 15637880969) (lf 139650862661752) (lf 15637880969) (lf 15637880969)) (lf 8855446076609772716176) (lf 9224480056519836713138) (lf 112163273834572)))) (node (node (node (node (lf 1597579) (lf 1008918479804039244) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 8855446074954330406990) (lf 130303739125925) (lf 130303739125925)) (lf 974931) (lf 13872496543863466033208)) (node (node (lf 9887797105876965343236) (lf 8855391997673941401616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9224227823600260169882) (lf 8707800026287440527368) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6510321749) (lf 3408153)) (node (node (lf 12013707411) (lf 900822190659272734) (lf 12013707411) (lf 12013707411)) (node (lf 99135754527527676485877828) (lf 1153011674492731412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15906676933) (lf 3408225)) (node (node (lf 10551960982613777399822) (lf 954873084648259656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535523156041) (lf 936849882931986480) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574799) (lf 954870333587488792))) (node (node (node (lf 11074183301) (lf 1144046259834699888) (lf 11074183301) (lf 11074183301)) (node (lf 130854635782286) (lf 140752454746120) (lf 130854635782286) (lf 130854635782286)) (lf 1826967) (lf 16846332141)) (node (node (lf 43431850270727) (lf 954857689203769368) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819325087) (lf 828750301762093068) (lf 12819325087) (lf 12819325087)) (lf 1843423) (lf 3178789)) (node (node (lf 1237015) (lf 8265069173412979130398) (lf 1237015) (lf 1237015)) (node (lf 8560262138234951729288) (lf 8781587009179482718228) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 66528037642343) (lf 3342701)) (node (node (lf 106113677861009) (lf 139650460008568) (lf 106113677861009) (lf 106113677861009)) (node (lf 62128917192777) (lf 1153052360450097232) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946281) (lf 107212987891742))) (node (node (node (lf 9740205143286557491204) (lf 900814493138354192) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 466965) (lf 127558315409512) (lf 466965) (lf 466965)) (lf 15101272277) (lf 9445881521099734106334)) (node (node (lf 13892706439) (lf 927847086555775000) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 9002947933666353479692) (lf 1663171) (lf 1663171)) (lf 9445746397716005191840) (lf 3244351)) (node (node (lf 10330573011789929414664) (lf 139650460385406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 100344827939109294114947140) (lf 130852622024752) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846266603) (lf 3187075)) (node (node (lf 1315106069256880132) (lf 1080977173152399438) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 132506252353741) (lf 141303419347153) (lf 12886425667))) (node (node (node (lf 7379382255801213173892) (lf 954868683783176208) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1107989974287270038) (lf 720654014831771656) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 104576584825608356753915930) (lf 3252619)) (node (node (lf 10035389090457605734408) (lf 1008889887468552216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8412634141899923931268) (lf 1062927584633159694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925315) (lf 3408207)) (node (node (lf 1269787) (lf 1080980470345105492) (lf 1269787) (lf 1269787)) (node (lf 1695823) (lf 140751448309840) (lf 1695823) (lf 1695823)) (lf 15906726093) (lf 900827137522073616)) (node (node (lf 127555698196616) (lf 8855355999663247949896) (lf 127555698196616) (lf 127555698196616)) (lf 1990867) (lf 8121131093) (lf 123158187999267))))))
set_option maxRecDepth 524288 in
private def p23411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31fe5e6802498fb0f5c1cc4c7b88460c9263cc4ad07be136a63bc2a105a531d6212815e98e713141558bd498e3034c5f84c1f8946307a637c0cf03a131b6244849b0c9528ee1fd8a3a98d7307c0a18729033a1af637286bc98d312b41f084dc98cf128c22b8c1f02c2319639086a18eae1a82631c6310c8d3186214869d0ece1c4a62fc4c5057e2f52549c2bf1525312e26182b70356126c33046b398961aca62ec6350c66142262dc0d1072931661fd84b10829315e1fd841498ab0bb42084c538132043a393c3fb08211c96393872498a31aec0b04c4f89860b2c3304c4d895e191a5efc5b10b6a14222d3c0bb17be0e240bf84250335168e2d185a70a11312e3b3871c989305540d54c47831203140d44aa188a20fe45504c458e3a1d963b387649887039c0ca4c41896a16243244c21898a308261fc12d154530f60b2825f02bd30ee10c850898730aec610c15517a9307e22b84cc98030c341a04bcf813a017453d470b8e162a963b186ee8e1b1d5c3864aa3894e0fe4225840b18022f4a550c40b02c22a7638587630d3d2a6e0a681768d571d8c3554a998c3e2a5e39287270eb52a5635987670d512a4e0a48bd4952312fc60f41df8062077a540c4b105da104a51ec6370e57185433046e189fa140409082508d4b1d6c342c7270d49157e15286e90dc61b8205cc0b90e562a5a0f5c55f0d8102e60f58684816b02d400680b88d0b2a64003825d151d08260ee8684810b02141044a3b89561052445c67d0d7d1cce18783408da3047c01c81328d8f14cc28444e78b7e139a326c5bf0c990c0e188802483d707ac3af86bf000e2a3c0e9826915460c0c54f851103be222c0138031023e1ccc54d430384e2001c54781d3147628f428e830303be222c289850d15362a7413982db0082103c19a8300860714740038a8f004e00c4017802d15362a1453e82db081e0c0a0f5c1eb1521139e2aa857683d71b443638007151e074c0f581e909ce14bc002804b15422a041048235152507ae0038a8f03a607ac548473f88c2111a399c40f02751cae0038255151d1976020865c8dcf063c0c680248db30aa414a424381d2090a369c18d053119ee33d86c718510dc616d830386e60c0a1b3c37106ce1272345c68b0d4d19362aa852b0aee13a439c875f0e55191632284870c99015602a84468d970b6c18146938d26157e3b086d8800f157c0034685823e1d3a33fc6850e7d19f63af86c68abf07545484007800e2a5c2af82531531157e2af867d043e2a540f98a9d153e1734548852d187207aa33ecc210abf001c54b855f007e095c542455f800e2a5c0ec81e70a4a096455144e38cfe1b2a132c4e90d0a1cca003c1d904ca2a1401f800703ce1494551811f1875001e61e800718422a62003c00704c22a92103c55f0ac21272003cc3d1526081c369867d0d921b4433d86e70dae09945428a9f03c62a541308aa3048a16f42e68bcf153a14c45488bdb111e07a40f583190806103c000800709c60ba454d4c2198422a4a61ec265150a047c01f81d9041a1d3c5518c3b84c22a6414781329873091461bc6c70ebe1b5a619c509004a185c611c157050509961328a93184608746194c23984607640f3803b1867064c53e426584ca097c54c8c2183e62a4454e852d03d61b2433e86d3040f30cc1038a7d0aae088c54f4265986e2a641328c21154530de0ec81f315222a7429681eb0d9219f43698c3314fa00ec0f38521153e30d62ab82069867020c1024c2183b214942f881e70026009c01d804314fa2a6c04182050da21b4c33d867d0d922a4416c81eb09c614a42978c210a122a841ae855d153d30c63648c2f8ec21b4a552caa30c822a920f6c6d30cfa1b240f64c2d85b6010c29382fe98570b6c0218527060130a60ea81ea984f10cc141437d896a0df23a7c5f104a11b0e3a786c2984b15b404b821a984714941358aa298431b9c09682ea8e5f19fc39784e8983f12ac22f84dc83db075c02581ec983b1d9c3594c1b8a32154260cc51f0c85223e2f8860491172a3c1338a849113222c60c8889076a0e7c44d488b9836222444783a31115306e60d89ff074a281260dc3bd076227e260cc3c3076e0eac50748899126225c1d48888868701241a146f3840207e428d85508d13025c24e46878eb21d6c34386890de61a94192842502c5305e3ac8c158e921bca609c4bf08ca0f9c26e4c11897e0fec22f8446981f12fc1e4834b07290cd619a832b088d30362b285ba981718ec31c850898132f740d88c07831200921a1c52d03dd0cf61a1842f0679197616d840f0a460c0a2b3c65d0cf115962b38565093930162348178980711a40bd4c018e3e2ffe3b1870a97fb129c2048bfb832a2fe638687570d592fde251819509962fd635587630e3d2fce1a383608e0b1a243824bf189820c341a583c707292fbe106823e97db18c45f5c20d05352fa618684bf079a0e525f3c6370cc52f9625f83d9095a136a5f1c6310c952f861a5837497bf130c30a86370cce08d414d46bb8d661d9c34e42978ca61aec393876c82fb185c284417382fa10cc0b94295852e126c14a4bdd829e061c0d84bdb8a2e15425ecc57f0b1e14225ebc5810b2214225eac18b03552f4e25b844b093e13325e8c1ab030e04ca5e7caa1153e170c54a4bcd8112023424e4bcb83a6077a5e4c0390161) (ReplayFast.packedGroup 6 0x1c5c6698d1705c234962fc84169a4715a410d4d218086149c0f34d1f916e34764b6845d0d42342268dc62b0cc13466211831e9a2f150c3124d098e421342669c6f10e2e150c18f84230c45328e22e84d0991f18ac32f4c7d9a0e197a633ccef070530d61a383829813128c6624bfd819e0aea5fbc34b07292f46171815f153a10223b3c2a104f51d8e0cd81950176334a3b0c59f07050bee28c82fa8ebf0c3419c4757806a00dc209405180a2111a3aac4ab09b51d360a880248b4f0ae42d34749897234223a1c463194512de25b8c668d0f116c3434741898a302239dc3f917f91cde25b8bf68e6313145e8472d898231f20efc51303bd1c6e25b8c8e89cf142c273408583aa02120ebc1d71869067e25e819e83d307540f444d1896e1342102c1d70409082e0eb820a85d30b6417442eb85b20baa1c2c4b90709102e1fc840a880f0fe420344cf896e133a329c4bb0ca5066e25e819a834312f40d0465589761952328c4bb0ca1196625d8658871712e41c5438989720e221c1c4b907050e1e25c83868d371d8434d46c18ec21b0238cc7610e751bee3a486fa8d2f1d2434b44298eae10a238bc7570ea91a0e3b186828df31d8c37c45ed8ece17b223fc76708fd04663b381188dc71b8c3a147158dc61cda374c6e30dd10c2e38d830a8d231c6c34846eb8ebe1d022f6c74d0bd913a639884e88d371cb4274447f8e2e11fa341c71908fd10a638a842886171bac18541198d360462004c683001107be0ea81ee899312dc264419d897a0672662c457099712dc2654c5588c212c462a46578976195a208c4b3082131a625f8c68991b07146464c8989863222645c4bf1915223e292888e8e9f07743a74be789862f9a0f3c1d903cd0bee16d82fa86030b6c18045f787fe17da091c4010245138625f84e089bf12fc26f44dd897e137226dc4bf09b5105e1fd841688270fec209435585be0d5217ec2db05f90bfe16d82fe872b13041ca421b83b6086a1cbc4c1072d0e4e2608392873313041cc439b89820e6a333c4c30ccd197e261865e8cc7130c3314a8f800e2a3a128c1dd04a106be26281ae835313140d441ab898a06aa0d6c4c50359198626186608ccb130c3324cb788ca331215dc2bb196d34561598c94984b076c6124be588ca2f925eec4c517b9344e0a3817499bf337c4b54d1181a6303a687c00d01c534360aa8cc3858a06c626281b086bb15c4170809906ba330c4b14d0b861e111a684c19b08f60e1266fc3ad19be034c4b24c998c820df2540c3dd067510461fd86030821105630583fb096e2a0420a85f912c6326430f4d078c0618042d14d058c1625bc395c62b0e552a860958aa08afb15f464f4d0389820c342234ca382ee05ec0978ca2988f13146234cc5897e12b41ec84dc98f312fc2cc859f12ca0c341e68393090a1372377c6ef0d3e057c2128143064a242c1e18cc4983f12fc63c4aa5860e2fcc1908aa50df11c2e385831e819312dc60f40c5818a03240124d0180f20cea266c4b7099933fe0b286a50c4533f625683c906e933ee230897499f312f40a1819c99ef0e9c671462f8c5e18b428446f18eae1bc267acc6502b91b962c28cf48d631b943584c9b895e326a67ac57d0a1133ce06781148b5b18ac16585ac99e312fc257867109bd321e25f8c86999b333442e40658366052426280cf022a06a4032806f030e301a677c61509861664163866698b7131418683d118b533b62b886488e571314164872a81530c54054802488130fe42044ceb898a12bc23381b709bd33a609384a7154317fc5504ce787d6071a672c60b12dd338e1838324996712a46594ce18382304a66fc3b9077e0eb44b1896119bb2fc44b2468180121c6c3404cd18c623342635c4bd18d5336e0a18160993b0fec2598c9c99b3050c66bc12702c133560c7834f0939334e04c811099a30b042d64a3d898628f2667c61b0bf2192a2efc85d0bbe1624666c963016a02741dd8ac09997181c664c14d088d331e04c819497d3305435146fd81a62fa234cc6e50d31059e3b386fc82bb059c20e815c8d4f1a9c25c83870dca1c1a662c1bb10b9326e3388c9a952712fc0db8a928b5b130c2d64cc387b60df2660c3f9089e04b42ff84a7081531561fd8c5481fb02741d280fc997f0fec5404cbd807a02ba2d6c6690b5a198a3a3c7490e8d32ee25a85890c851046179841097ab0aec0aa818b098a2f5463781b099231144648429789760a5a13ec45d04f932e6652861e996f13140aa818b036132d62a18324996702740ca4cb18ce60b4a657c12f004932b62b8864a953311545e985ff153109f60b086a50c3d09ee13d844504f931ee63d861a852f0a5c0ce4c958c2a3252655c14d08c605da64ac4c30cda325261cc4c5187128f615e8a3c9953130c30a862b0ccd314e2318c58989302ec6294481891212046244ca780f2300a646c4bf0cee3232652cbff0ea5328e0378065004916c62d88c9e99431d943a847138ece1c4c2144c9f8c1e184c2844c9d88c6105264cc75509421d5c64c4c9b897e0f9423284da99331c842664c978ed61c0e3a48702992b18ac3304c9380ba0592648c12902c1323e22a84a3099932361f584e0991719d46434c898cd6321e25784de990b1164641c5430c4530ee6058c3a8993114c1df84c8990303445f84c3b85720a6414d824d1875)) (q (ReplayFast.packedGroup 6 0xb140d2874100da015a6bdc351093a06941ca4d7789521aac37c8d769af3290c254896f12d60c14186830f12ca0d1c2cf838315ba1bfc2dd86ab0aca05fc0ca4d77832a11ec1b04d7592d600bc42e8963077a027405a896f116e259c0948ab31aea02e403a813c9aeb00bc42e8963077a027445b896702522acc02c8d7506760d04020854d0d9535d6017885d077a0c141868965068e167c1c18d310dfd2a766a384af08ca136c01781c71ac625b454e8d73997e315417686411adb0dd41be834f007202ba54ec8b712ce04a46b6828919822a740ae4d71869a14226b6c96f1ada22dc305845d02b635be66085ff197135b645b8d6b8c16356a6b4cbd91acf0d341ba4d6588f219426b1c4af0cd618ac26d8431189d358610b829a9abf01d417a833a9abb19ac3158615058e198266ec0bb018233726adc2890bfe04ac13e4a7d92ce258c017885d116e258402e83b705c629f45598ad7006a0bf23aac45f0ea91cd638c87349ab3182c3284d5797fe101a6aac18b0361354e01a807e9a9f006c0994d4d8d6e1c043a44d47805e0742688c4250c32059266fc543064e0c9417084250846057c30d81251a49330e3058652872315941c88354992302ec6614c7b861a0e52054c4c508860c1421a830d093a25941a28383070a167c05d80a912dd2f461838384967700dc17e474d8a8631ea054c2cb036100be017839d19be02a44b1874d095e304c27089610ce20ed44b5476380f6153c08b8115067a00f404380b68e9b02a44b18cdf005e0e7445b81bb1216050c254874d095e326c338896112da136c22d845f12ce04a46488bd08e9b02a44b18cdf095222dc0dd890b028600bc1ce896b076a258403d896d08ba049c3b18b3a8647055c3a640a999be00bc1ce84ad015213843388c69085e32dc4b0896b075234444b240a999be00bc1ce87c90f9a02a42c486710bd6152c2a3862f188102a645b8cdf0376242c0a184ad005e0e744b58d4d12ca0d2c6a7896108b625b42a180a900b2041c0858c0f06ee0c1417083230dea049c345815e815300bc1ce8cdf095a25b46a68965069612fc3e487cd1a8e259c1fd89530c62034c24e8c0f022202240c680a89a9f35344b2834b0dfa337a6a6c96b005e0ea46a68960993331541768c989a9b337c5f2807b0376242c45b814312da19ac4b7860b1a8e259c62a8d4b824e17e4144827c9a8f22dc22e8cdf0376242c0a1802f073a129c64881290ec6057a66fc02f073a25a46a3896307660e844b0896500f6337c069811499bf00bc4b48d4712c60ecc4b0839d00f6337c2a7833d074225940e58c5b01a20d4c088803d016d351e66f8969005e0e7445b8d4b12c20e9c4b2834b1a9e351c2c484b506f204046a64d51828606040cd4d478946115c08a80bb01a2242c0a18d469a9f00bc4b48d4b12c20e9c4b2834b19be0e740e580d11a9b16bc1cb4d4b99be25a4017839d116e01ec2a7833d05c20bb44b3849f08ae2f4c38f8bff025210226a4c4a31a8f13340c08d458e3a30740cd4cdf92d2337c0174d43832a2a5654a819a9a83102468fcbff0e3e1332651c2e308120d7c3a5c6fb0e1d1c2e2048bff0e3e132a017c96d116e0a24017446b894a1c2a017c46b194600bc1f0896307ce25841f5896b07aa259445b845b12da150c3a581271a3a0582385c2e30e1610223a5c307068e1a743518167182a0e0c18f859f05c625bc4b3845f19111c161c185d30e0a1d2a651c46b116e328c68ec14319e7242c61c8952994734ec45b896912da328c39086a108ae2cee14481608a830c1c65a402f916e00bc144896c8617148c17f41eb85c62cea017c46b005e07ac4b68b67151207dc03d8b7712c2150c257896b0ce21382124c34b072507ae02c846b005e25b41858cf3121500be4b4802f1a3e22dc68e815c805f347c4b6846b01ca2d9c54481f703e201ec5bb8b4d16b625842a0802f0a862f2c0f582489a7f0d1c1c24d1f88d625a469d8d1f1216016445b845718121c7439081670d42058408b8115084a026405d80d10e6e259469ec47b0709347e45b84570286347c0b04d3b824e22da66bc14f024511ae45b896d051211aa29fc5710c8911ae23588b712da117466b81bb09b20f841f383eb07aa242c4b1896112d625940c08143068e0c1c09381610d3a30740b3819d07060a842cc859f12de18ac331446b916e25b414488b70a7e06ec485814308d625b422e81650d0a1d6c69d896708be1d54338866b12d625bc30586230a8602e403d89609a7706ec48588b7028611740b28d310d3d14fe45b896d12d20a2445b8c090e421a84235812702b911ae45b896d19ae06ec4858289061732444b3845f0eaa19ac4b7860b0ce225ac45b8143030212f402c845d0f961f1c093816104fa1a7434287630bfa17ec60e87650eb611bc235819b0c46194438980470a7e150c2cf859b061613a2648c8b70286016425381290ec60a24648476383021d8a69ac66b1479335e45b896d051234d44b384b307f622dc4b48c090e3a059c0e58cd7084a254c262818b0c620aec24e80bb01a20d141c2896499af22dc4b48c090e421a844b6845d19ad34e628c82fe9a6f16fc1c14d3592da22dc4b48c091a671c7c698cbff198134be29e8543067a2582696ca9d02bd346668c861a8ec71a7434f8c1d0d561d8a695c543064d34a629e82009a4f) (q (ReplayFast.packedGroup 6 0x132a666c07702e529f612685f68e9310bc22181788d4f0c1c06087490d4e109c53e47638ec633326a3c5270d9534ee14780269a6311140bd4d1d8e061c8a679c90b029205ea672c4250709337e4b48967093e112c4b68d33099932f60a6817a81531f243e68311180e02a263cc62b19ca29f2602c14d1809313e21f8443158b332c5624b81829a009a56ec1a912152b1619f88b78a7a186a386c43709391a9e351896f19de0e22351c59f07120e1c21285df88f6066a05ec305061a25942cf8388805f0c341f94027916e00bc42e8027017a177c69884af193619c44b084df09c2017422f839d07be0f4c4b3896312ca129c04e82e31549177e05e8027005e21744b585df07860ef44b08cb712c5177e4b580bd116e00bc42e80271a6212bc4b685df08be3224093896f0c161a9c4b0805d0a862b140af86a30d0a30543ad83270c360b842fc87268d4f009c05e896d08be32244b7860b116e049c5488d31005e217465b83cd18f2258c4b2834705121a9c38689530316242a2efc9670bbe258469888b7025200bc42e805d12da129c56285ff09a52b1645b80271a391cae335872a8bbf259c25388b70252009c05e896d1a6225ac017885d196e11944b18c89013a25bc3058c791aea177c205475f8d5606522efc5ff12cd02f6017885d12d202f44b385df158a0f043af846112c12b164b68969116e00bc42e8c090e421a8469d8ac512c2017465e4ac59a7622dc017885d12d2302439086a10e2e1c7c4b680bd12ce12cc2ef845708c22b144b18c4f06b92b1623084b30b120f6c65f82ed1ad9177e05e8967116e25a422b802f10ba25ac1e28c090e421c5c37886a1096625b466f896912d622dc017885d078a115c01381270bbe258c05a809d158a1cdc33c81811216254c1618c208bbf25a44b5896d116e00bc42e83c518121c843508717017a259c22b8adc86bb02746bb40bd92d2009c017885d1a9a02f41ce83c1075e33344b089650b1212d45f8834b06f20dd404382f1015d02f64b688b70252128c22b802f10ba302438f872117fe1bc4350840b08120d744b0805d017a05721aec8b7005e302439086a1004e153c679815d0c322e145bb85df07b62e0405a835d158533ce45b802f10ba009c6a38cf29a9b22dc4b4802f10ba25ac1e28c090e3e2ffc660896c9a8f302438e8c1d08ae050c0c0819b01ce1cda3afc02f10ba0e741e083bb075e25844b189650a9e0bb43af40bd8c3202f2698c8b708ba25b2696c2e106c11c36013802f10ba22dc1e68c7912ca0d1c353890b1a5a058434e81670eca0e1c38686569a5b04fc21281ab07060a84381876b0cad1a9e0a180c10d4e0582688ccb90815337e4b0805d19bd2b762308cbf18aa049456e4c75807a0bfa386c0bb054206b237ac383192e1942377c1430182057c3508d4c89ab11140d544d39a5a102a202c6f1064102f61938325080a31d2013c02f10ba22dc3e587c7004e0e7426985bd09aa258402e845b03a20f7c1e9896312ca02742548aa505ce049c4b6828902ba1a7c35186ab0d2e06540c180bc8db7116c2fc841705c20c9c68883208ac3125c1bd44d589a6009c01783e503a10b2630b853a81ff15c42f140bf8c2a0b2433340bd81f603fc05f80bd048a1a0436d44d3804e0e74017885d116e25ac6a384bf09a6136426a86f512c625b422e870d12ce0fec254809d024e158435686af0d561c5c35086fb1a6225941e6896100ba150c3774d3188ba2fcc627c2e10e4e2b762fc86c28e1b22dc4b6845d0dea258c0138d4709b2134c25f802f10ba129456e8437013a04a42b086ad0e1a102c2fc86f512c6009c6a3802f10ba027405a896d09b2358a56ec8b712da117437a89631a8e25ac013839d005e217404e812915ba258402e82e30a8634c256ec8b71a8e2b74094802f10ba1bd44b1809d016a009c26c896d1a0a129422e896b079a2594627896f0b3e358c2fc840b1aeb1c2438887650d62194423e8194989f18ac6274d638bfe2ba22b0c19502fe15846afc63112a534c66bb86ee8deb009c6a3896b073a00bc42e88b707b20f244b0896500ba116c183896d0a860c9437a868b024e32f6144815c86d71c9c1b5864489af182c26b4a9f802e04ca54ec953147a25ba547c7030d712a16317849c8ac31924323849d0a3a15842cb4a7d8c4e18ac26b896e8d870a240b08511884e187a26bc59f0ca1009e017885d116e351c26b8c9b0ce21d544b3802712c602d4094809d14f9009e0178d4709ae2a74257867109b610c43aa8967116e217464d896100ba16f41ab858915ba04a401386c30a2207dc2f546c3806e00cc1be4511805e01fc1628c22804f2a3c5428a9f0a2215ec39e86c31796009c09e4add805e071a180c49706f20dd401e8300953b12bc33884db085e326c4b0885d076e0eac4b189650b120d2c607837906ea021c65e44d7805e071c4b588b71a8e25b442e8a9d12c201741e185430172055456e843109ae2eec16281f705052b766a384af116e00bc42e8a9d12c201744b583c30172071c56e875700fe013415d895295bb22dc017885d153a258402e8d4712da11744b5854312ce04a469886ee953b351c257896d005e071c6b1896f12d612fc42e88b70f921f342328a9d12c602d404e83bd148635d4093841102aa35e46af8c110c22185c284862f1af625942cf8add0aca) (ReplayFast.packedGroup 6 0x1c445ff81670d621d4c0ca861b013214f42a1837912c20d2c66e834112ca0ec405e41198bf2011c335896f12da182c4b3844f09b2009c25381b7121606040e0885d19822ffc3a9861b1a76150c4b08027008e119c03e8cdd02f21d2409f833b03360b846ab86b48153011c335896f12da182c4b3844f09b225ac01380a902da33042ff8bff0ea6186c30f85431a5e094c12e896100820bbc09d81e7023e2e32054c04712da136401381c110ba02a44b083c3025a17fc5a040a9808e19ac4b7896d0c16113c013807d198217fc6bf8cb8808f02a40138cdf08c625a43e487cd008e12cc4b68455023225842518ac5024a04bc0988d3b170205ec02c807700d2217401283c1099a1ca434c820304921cdc07d817f030202ec56e4249813202744b18589069e0dea101c9690946009c66f896d08aa011c2318d3b170205ec03b885d099a1c84378871f023225841e08ac5024a0b841ae896305ee0c8208cc96919be25b422a80470946105426687210e2e04642fc840f065d04664b484a3004e337c054896d08aa011c20a84cd0e3e0494259846318aa1c9c4b1876305c20e741f4835d10b9026e5fa84cc808f02a466f8969004e1f243e684b3158a04c40b6816f1726258412486010c06103c0f3804707820ecc42e89630b121762023c02719be2b1409882490c06079c30085f9015225b44b484a31726258422984cd0e421c5c38f86f90d561c743b2816f02da049425987cb0f8e2e544b189530c62011c42e835d013a0b9439b847708f611f41b185710c9219a44b7860b0ca2187c30d82530bda1932023c6f10e2e307401387cb0f921f1c3e681b30406242c29e8547030235ec312861b0a12065417282e704a6109c211841f0c1a18242a9809b033604641928265008e00225cac02719be2b1409882490c06079c207860112d2128c5c9896108a6133438e816702de05b425980a907f61f243e6858917c2259418385d9039a3244262837b015e357c5e645d987c6080c1ba85471ae109264b484a31726258422984cd0e3e1aac0138cdf158a04c409284b30152118c3938b9504920e741e083a7076621744b2896303660d2c48583790302331a124c02719be118c259872717262b140b7816d0262092417f8c2d0a32080a124c0a9004e337c56281311726118c2598727172a0b843e687c912d2128c4b08453099a1c84378816f02da0bdc0f38c4f18ce14f42a3831f0c5e0c1c32189650bb217841244c67804e337c562813108c612cc39382f703ce05bc0b68202989f25a44b08453060a334c18f4bf7863e0c145fb4b958b12161417f4b93804e2b140b7816d19be04c405484630822153c0f38202958b25a4251802719be12cc231841318ae25b42918455099a1c843788d3b082a0c840a68178864325841708cdf096602a44b4802700b201dc039885d05fe0f042c48321060a0c1c4b283cb06960de41ca8087015d1056013807d1afe25a466f896d08aa12cc013846318ae17e405487c90f9a32fc20a896312de128431586691a0e133432f87210c0e1c5c30f435f8c6e199a054c969004e337c68484a312d6118c4b68455099a1c8438b86f106be17e420780a91a760cbc4b083bf0a86186c2118325029a2a7602c817a865f34ec013846307f601f46278c028153009c66f8d0902620d7c30181e70bf225a44b584a312da115426687210e2e118c1fd816d02de0cbc33c80a9098625842a1861b199607fc1acc53517b50cbe0138d0902de05b466f813106be180c0f385f912d2128c4b68455099a1c8438b8cd30c36182c54e40a992d225ac56289630772009c684816f02d205b466f813106be180c0f385f9094625b422a84cd0e421c5c38f86ab0e3a059c09781250966118c1fd86790c7a130c1978359039a07fc0548d8286b3009c23183fb0366334c485861b0302181c21181951a060d646338964865f25a44b58ac512c60ee40138d0902de05b466f813106be180c0f3840f0bf2128c4b68455099a1c8438b846307f6334c312861b04ba332c5c9832f1729334e29e8202958b25ac4b48cd310ba34141e28ac499a7009c684816d19be0d7c207860112d2128c4b68455099a1c7c35584630f921f340d983dd19a60cec1878bd89a0b009c684816f02da337c098835f0c06079c2fc8969094625b422a84cd0e421c5c0e681ff1a0a22da562c0271a1205b466f835f081e17e44b4896b094625b422a84cd0e421c5c38f86ab0e3a059c098812f0966118c1fd86790c8218f42618cd301522b126c1cccb116d334e4b484a3024a242c0e6818107ba065404c837c86bf25a466f84b3004e34240928131094625b422a84cd0e3e118c3938cd312d6258c1dc82e10df2128c1ae885d12a618c432585710a3e0d7c17f8597068a0d1c2ae896507a23606186839299a7009c66f846309661c9c170896912d6128c4b68455099a1c8462a8961077e150c66982611af534260138cdf096625ac23189690826315c4b682e10bf211546c08961077e150c6bd8d089b03009c602c07d051e30126bfc027050e30126bec4b118b2104c2fc82e11a3135ee38b86f11a3115f62c2857c888b11140bb4d6d860e30d268fcd1f0815035606a80db004932460138149068a126464883848ac315843254be187962f826b1c2bd0ccd1cb62d7872c97ef1094183819b12ca02ec5fb4d4d8d66)))) (q (q (ReplayFast.packedGroup 6 0x1a8438b871f0d561c743b287d30fa222fc31882a70dd2244c0dc818b10c60a64125812705121b0c2fd85fd026e12dc0ae814500b6060c145819501e62c9a374c8bf0d03050c2cec127051212da048c09111822314274cd3317a502460138d15031202444c389890512182c09484a70bfe3442048cbd30e3e2ffc6608090830711f40c184e90b3a1942274c47d030a194434084e880131ba40044091825206242538bd30e3e2ffc20580270e920a2c13081b910d22f4c39086a1056204a40ae895d0c62062c15d829b05320244125813704d22c9c58d80f3156200ec0574749804e34540c487490252129c5e9871f17fe102c66089190286098425b4749922a261c4c486ed828635aa362c0910049145628a86448b3703841cd44e98b3613a22f4c3d30b5e17a2357ca8f07111a9e24284da8bdb0a2454c45df8d42057a2ecc2af1961154e16f849c8a9b0a2c169447785520b4a210c49f0995107e305861e882b0804036807500490dae2a4854d0a110d6606085df070d0c8610c829a85cf030407d42658182066a131c2af05a506260c488bf08ae25f20c4c45108962302054c6e90d89011e28f82fe804f009c02384670f921f340548265152212ac1ce84df05ce04bc098835912c63224338896d12de25ac19089611a760dac4b28263121605240bd8069004a062406b81a884c70d644b1802704ca0b9c02380a91522119c1ce896d191225bc25584df0ce225ac190896106d625941ea885d013a02d469d854308b2182c254812503022afc56181950d5a1c5c0a6861b02f6098c0fa8aba86d7150c22c860b09760d1c183859f07061c0438180bd0ed611d43284321804e0a3c013826505ce01f41ac89630952049402384ab0152119c1908cf286b3009c13282e7026204bc054804715220e7425583fb08ce12fc3e487cd196e31a41ef83c912c221744b58965060e32244b6896f08b2150c305859f1a760d64485814902f601640348325004a1bb41a781890eca31e424e435988b20c1c25c818101820e243808707017a1af4210819a865f305c30d42658152009c0238467190e259c0548027008e119c644867112da25bc4b5844f0c1617fc6608bff0ea6186c69d854304c90c860c08027008e119c26e807d19c20f340bd885d12ca04fc04e80c11a850b9e02380a9004e119c69d8a9a84cb258403e8cbc840703045e84119994a186a05ec7170de210a43118325027e0a1c54e40a9808e009c0e081b710ba242c25e8181095e02a408c8755073a02f44b180b509520274522826512c2080c1e9896501820c1c1a383850dfe1be434183630c4e33b2101c26512c2011c01381c110ba02f44b1809d095202d408c80a907f612bc0db890b0302119c25f896b040604940b7819515aa1ab438b82e70bf225b422c854315c6186c1ac8cca85cf1c9c5748c2d04c62b22101c265008e009c0e0885d017a258c04e80b501520464257846708262ae4616820284cb011c01381c110ba02f44b1809d095202d405481190eaa0e7425781b7121606042338411079a2594060834704ca04940ca86a9183a059c172cce5033509962098ab905ea079c101c267159102f6054804702321d541ce8027095e06dc4858181038221742338be507be0f244b0896b12ca030418380bd0ea20dac2fc896d08b2150c30d84270c16066c4b786b90c5633bc38183888233009c0548047095e06dc48581810382217423384d90cd619c44b6896f12d6182c08c8963016a12a404e83bd04ca258422c854315b6080c092813102de065435687170c36092428d81e68407104c5598c2d04050996023802703822174338896b077a027433584d9095e119c25f841100fa0994092813102de35e40f3833b0492103c56f42658822104c55982f503ce080e1338ac68233011c26c80a907f612bc01381c108ce12fc08c813104061c9c31e864106fa2f340574203808e1364338896b004e07042578467015235cc4b08119026204bc4b6854308b20fec25f87c90f9a0b844a98631040625941a5849d031e009418a80df181d09265698263158d080e0238027038221741e18307017a1bb418f4119808e19c44b5896d09b2009c25781c108ce02a46b989610a86116442e83c30cd625bc30581b7121606042098c5705c217e430d8d7b0eb21adc60a8bf68153011c2578027036e242c0e0885d08ce259c0548c9b0ce2258460f84db12c602d41e9809d05c6259456c80c105fa2ab40058d0e8153009c0238967094e12bc0db890b0302070442e846712d602a426d839d023204941018963013a065435486af02ce1a5c37d896d089e1cec1718961079a25940608347070e03f607e85c306c5080e02384af004e119c26d839d094e2f941e4896112ca113405e8709081617e46af8646823302a44b58967004e011c0e0885d0232258c05a809d025a2ae208cc047095e009c23384db073a2f941e4896112ca25b405e8709198102f60138047036e242c0e0885d183a059c3b286a6815325ac4b38047095e009c0db890b0302070442e8467097e1364335896d089e02a44b180b5013a0ef405e812502da1cec17082e312c235e419d40bd808e009c0e0885d12c6027405a8967025a2aca054c0470cd625bc4b6860b12ce113c26c896b004e129c25781b7121606040e0885d08ce02a42fc8641023204940b6840b0e12) (q (ReplayFast.packedGroup 6 0x368624d86488f331e942a1879899df0b6c16f83fd096633bc3934d9f855206426cec2db05ba11a419f4d9b884e067209ec3e3027936663188648999318546644d97879604f616d82df0279365616d82dd00f211a419d4d9385b60b7c25a858906f52afe3fb82e30ff917b630585ec88130c1c254845b05c604a4204846b0e12059c55f4d918b3214f42f14d8f8956104a635c2b9050525ee2338c88885b10fc216807b037e05ea4b8c1c910c30a2c168485f897e13140e445a5898212fc2d2885f12f60eac4ba485f875e0f044b845a5898212fc4328861074e217a1b8c46f08fa31aa01ec03d0a3e0dc21a1c5ab0b4a14220eac1d50685222e44581e89b1b01dc1004beb891e12345f54d858c8e36143254cff8de2338a33fc14319fd15de33f85769b17130c25f8678820313042628087020235fa6c4c52b0a89361e07280b08097012c6c3455d8a621304261855d0bae16ea6c3c52f03dd36162c586789b07060425181948843112c2104d7f809a038a349c46709bd00b60168bca848f0ccc616409f848e1a4c04f4b2b9afe2cac1338b8a9aff095c12a8b1a95770ad455d4d7b860e0e9c1c24abb83722aea669c0e10575282e0df82d0940b11542298a0a93ff00cc0808cd28b5316a44ff83a7141d27e61dc89f893fb0e8c1d489fc93f30eb41df89f88b530e841d98a048b0f16a4189839285ef12c41a583cb0b0e0bdc1ba4a85896a2a12173c3a505cd2fe62058bf9196535e622983a7099535d608e808f0049347622984d08c9b142c32646b38832109426586b303391db61d6859f0eda194420d8423099634741c1476d8ed61db4381872507061064265456388c601bc0988174866f00dc28c833705fd14862b18521043e165a63cc60b18f135ce25984b50d9535c618c85509adf147c29186449abf003c0584d57896a163c3244d4d8792136a645c1c31915350e6a6819a983312cc3018c190e4d243648686229a77006c09d4d37979a15f40574d2f8956117c26f4d1f867207dc19d4d0f88aa1332684c4b30b0a180c3214d07870e11b42654d058c0619121e7c54f079d33ce25084ca99df18f424e4ced89420ee42654cdf8966105a66ec0dd01ae009266bc03d19a7021c0584ccb8c621272663c08b0161002600482e8997f00fc20b45e7807e010c20941539a0e054c2f3475f813a12a43af416188ba058265cc4790705329622f84ab18fb1c9c63e8c5699472f5c3244ca183160722648cc570e4e047c63ec0410265121e2438489053531e630f8ca10ca1319e1a9802498a30e641cb8443093206c2603c461197d15f601c803d082506b62a18bc4818b053c06241538c5615f463e40c5818a053c0d781ad02a6301a627cc9f0cc9312e06380cb004931160388067004916c633085b10cc5310e22b84cc988319cc54d4c178556062c14c4c0f831606b23b1c1430ec52fde03d833a89fb13f4302496780f6259a5fac6731881053e0c3814f03552e5624f8d1e9727061c66b4b81855606b25b1c1430f952d26106822a968312d42ca8648967322b445f4ae9871e0fca56ec03301612b561a383869593113c6b74ac78b161922562c20d05291d861da8347060e1d8255fc3b5068e34dc6514abb819e06b24b4c4ad12d12ac604e8aae955b0f542704a9d889e11644754a9b85520b5226ac66f09a92a6663984331915135626a84df086210cc6254a4588ca0f9c1a044d58912121c15b84d5056e19824c6c127162d2176256885c92df0f9c03d8465068125b62a18b8492d712bc646496987c21382377c3070ddd259e2a783e9067925962c5822e92c713dc30249618a4a079a29ac4550a69255e0a18c5119f11bbe02e86ee92a7195c62284ca8a6b113c22e88f48a6714d42998446846f08dc1ca491b91f2115c5134237846e0e4a45dc5250c091d2e25283630e96102a28ac5170a2922e645d8259117122ee45d8b62922f17fc2528d1092230b8c204490f8c3e243654b84ca9217117438b86a10c46109c0b048bb84aa2d3a45cc269169122b61548bea90d708341124867842a142242ec3df09c1214623284de90872a9c53f80f315d50f3e18683cf06811f4e1e284ce8f93115439b418380fa0a3c0a68c028123009c0c18091117e1f2409b812713020a241458b388f97049c25b47c98ce625fa048c183004e129c04881c5037a1f2c4618843115a19dc0c088c5025a330438886b1116a0654318809d0f910c0664d84af07be16241808c408fa311941f2854f06711f2e013809103061f2c3e6c28b0bb11f2e0de81c510ce245c26985f9095e19d4631895a8f93310445d413d896a16241ba4137827a003c09b47c78776027439b4763825212da3a4cd1d071117ee150828705a5060e01381830bf619d44ab86e9854e15322fdc027030606f40e286750bf61ba43058749108622b40c085ff025a113c253840b0e222ffc3588753032a186c04e854311762f9445c47498bf607140de86e90c16113c33a84af094e04a437688510bfe102c5ff87530c36150c486846517ca136c48783cd013a24442cf8d748dd3231448c8675095e21a426985f918c625722fdcd15037a0714463886b1236134c2ff898c89a7050c0c084510252129c269840b0e121c4460e86b11886066a29fc5f90a7d06262268ca28307009c0c4809112fa26044ab8d151306182c25184cd0e42) (ReplayFast.packedGroup 6 0x336c0b180c380b21a7a038c06715220f541ce8d5d028612bc6098e3f139a263c4e489c1138637ec05d82b904720834013406780ce237447184a908aa133438f8bff00e20ecc47188e908aa182c25484cd0e421c5c38f86f90e3a059c60e80c307a223942a18e0919090f4646484550952133438e816707a2237c2d780d31be10f466d583cf9c9235b2061c8e911c6039446d807b08c20f3c472867907722a345bf800107a21a3446f867d0d46030c5ab43cf80f6259c1f483cf05c2045c46f80991b8d01c603388e308aa237425484cd0e3e2ffc03883b399822382038c06711c6115446e84a9099a1c8c3a388c91ad2236c1d984b30c5633446b188e50b32150c03885d30c0632b26b4c41100e318ac3ca87971c71019e22e814303021a04402880113a6265c144812719b6255c34f82a100ce01c43738d0997da009a624c5710cf219222d1c62b0cd234242d1469f8952060434e869f183a1aac0cd8c4903292f862fc841e896f050c25b89968abf01ec70e42eb8abe0baa066c4b507ba01ec62a82ed0c020cf42a48d6906d5028e1fd83e309820d2c5f08379093a0be4051818d019910a61da87610b3e0d1c18387010dea11d4214466198ae105c2308c2c8b47168c3304e5381760902728c49f025617fc48b41538c5619a40a946cb8a3e1b2a727c5f91bb13936231861d851e18740fc811f1c9700fc09d4e498176391a5abc1e916ad391e2cc8df09ac718546b14e45877e134265dc6a51909152e10081f90a96079a0a9c3e302a632ea371c6e30d9d390e209830b18ad390615c8bee808b11a40988044870b043c08b80bb073a0e1271fc4af0ce20fac2704d1b858232242188d1a9c7b17e451d4e3b8302049c4ab4e398c2a2dbc5ef8e378c0229f271ac5090c023152719c1dd03b60a52718c6011c2d38761ee8e1c8e5b034c3964e2f88d236c25f4c4631b61058e0b18be919c51c1e38386bd033534b61a38d2c9c5b1c5c30d4e2b9896043a714c09d05c61cea713c3e1152135866b080249c4b04944854e23895a0f7c26e4e218afa02c2022c2f50eae15f42f380449c3f083411c4d6d873e35b270bcbdf16dd0a5e38e8e17052d387605581169c370f2426e4e1988ce1372202c4050e4106660cc83889c2f11c4266490f88aa243a288c41d0a2138562dc8b6e880f0ed42034e13851e05da69fc3a11a7d101e25282e30a86101a708c4250339342e30b8d0a9c1f130418683ff0c22111a1afc75702f10af630a82bd06bd101e22c84069c1b053414781789c170a3c6664e0984c2186a701c53d0bf2186a6fece0311c134666168dfd05fd101e203870f17fe30543a98d188adb15b41aa4e07874a2fca702c6f1063d380e17182fa84070edc1a382029c0309c42234a3b88be28ea6ffc465061a0f3419d430385ba0c0a563c671158d37f628f82269bdb18bc6f64dfb8b3e2b5438387030d7a1dac0cd847d1ab12dbe30a82c70ccd0bee5b782fb16ed37e64ef8543138537de05d8238819b03340124df58c06315a6f9c6030b22192a6f8c2b9048115d660e87650ae9161630185850c9503361918067019a37be18a80569bdb1924323860117ad37ae1338b909b8707646e14de989e213e42a84d11889e34426f3c28304f618441284de585160b5a6a3c0431a8d378e03d82009bc3047c1284ddf8c2e18445eb431186221cfa6eec1d903b6089269cc3311a71376e08f82989bb3050c13e4dd781820e126eac27b050605441284dd3828609926e8c51d0a3e105a679c311068116ae1d08cf28427084c14d453b8b5614ea6e7c62b0c913736260830d0e7d372e106823a9b93037c01240ff8a7a03fa5f3c2ad17cd371e1d08bf29b8b016429e8dbc9b87076c1134c278862309a6e0c2af05a1245e22a84cd0e421c5c35086c2805f0cfc017833c8737066c05d839a89fb0a2448b44ed89da13f26dfc5ff081536f614582009a5311740b2862300b234a210cc219042e30ca20ac1db0432085c1b58414982310c42198c6a95431d5c0ba4917922e109c5504ba188ca0f346004aa1894a2a8234dc617062630422baccc308fa33e22b9c5750ae61a6a5cfcb9f09b22e826ddcc1d0eca067c23e8cc28cff117433f4d1b8cd6346a6dcc2dd07fa111a6dbc0a1014e0092689c463025e344a6dac1470245111621884449b67052c02b4da98196018a312c43707fe0944140461d829a36a40bd40638622015a030c3bd07720e8c44c400180c20004031441b8c3a106c3124db1829a01dc147817a9b5f0b1c30a814d051e0a0a6c7c2bf181d31ee06983d118f5353623283cd09b9245e22e812b122d320e0aa82c5035d17562cf83a30ba924462528910860319c4180448588a6320a049c485012511ae226846a9a2f114c68b442d852210b22d4c9f90b5127f61d689fc923714d448d4a9d895a35320efc45d1539074e0e981de8e17112c24f870a8c1f05243074c8b88be363a633c467191513560de84d4882311842084c5d8b3e32e432a461387320e5c18a8c668c1f06d463945a38c26183c62e85a30cc51cfe1fd873e87230e9c18383828127024c1c84dad8316131431884b5093936ae1a38d7a9b5310c41404da785520b4267ec2db05be33f26d2c45f09561c9a6d1c2df05ba0f54069839497ef0b6c16e846507ce2fda6cac3dd1b29367603e8d9c976f2edc5d185c31771))) (q (ReplayFast.packedGroup 6 0x325c38e430187be162433884af0c92191418084970a45077e229830703bd1d5e3ab8e42965b0294056802483db05540d58c6f036102160f68084882f374420b8c5706e6118463a425784ae099c13482551659095e683825704d62e32683cb1904b22c7236ac0eb157907be36786d503de00141054cef99ae27fc19d4c9387ce119426d4b8f83821a4a181c45b192501ae2348303004a01ac19d4b2f83861a4a189c167183a0604189425b962e096c5b24b1f965e2c7c12b8b8e965f099c12a8b2e98070c3c19f4bc78b8e17345e3442d885a06fc03c828b1806051c0b9828b03f2078409d4ce98e3a33462cf8c96975f06046a284ce8e0f026c20e8a94885b01e421681d9052207e2216c1bf00f2344c2348baf085a0a44383801f05a20b5c6cf8cee975f06fc03c8d13175e36dc0a58426921b11544864a9583022a546c14ccf8946360c355871f099d2ebe1488bae9827060422a84a31a852ebe03c81bf021e344c0b9813118952a8622a8d48952f06ec6094205840a30c461442b7856e3252264c4550a86132454b861a809b05ec0bb804d006a35d22b5c46302622a82192c41d084a0c920adc45b084a056c192421b8ad6086a5c8cb91171a09745d74b9184a609545c84cbb94b6297424e4ca788aa134264bc1670eca0e1a632c1251c792fd631584af0cd6191a383c149036a300a34bc4a10776133a32cc11d02650e1e1c4838708463592213c28d194d0e2e1d783590e3a2fd463241a18342067c212842708f611f41c58c970cb103f61a383a5018212a404e818103361c1c35a86b90df21a5c07e4b37829206dc0d74b1b966e09a458d4cad837e36c263fc4a309990e6e09f8443073531ae4ce859f13310d660b38c1d06b10bbe35c82ef0e0610641c44c65899e134462ec46d18b915d61d784718aea1c7423840938932024a321c18d0c8529f63088a7c9223113448840bd88b202f22d3c4b90b4d2fe622c8d7c95f7129c5fc4aa587f634da361c45d0d852a3e1cf8aa488130e8c204447181820ebc57d84d108e211b420c819f151e375a62ec41d0e0d2fd623884ce8e0f0304383838697d30ebc2ba4b578782347257dc3af099e15d438e4655983a1d9432a865708fa366a555c71d099d2a36632815e94b30b7c16d837a94af2aac0798afa92d318c45fa460d8cae108c62e45238a460dd22bac167183a03040d0819f084a34f21b8c4550c190a5e1b8814308aa182c2ba829691d30b8c695434988aa0d22401c2b91896387a10cc2b9189607e413d82010472093428d82188fff02ec6bd455387fa154a3b0c16d04011d360a6872f851e0a0236fc31d01f51a7e0348e0c8d1b0a3c63546658b120f6c1ba465f87fe1812321c24b1b6918762ca864a8c1b127c6df460980b205e22fec2f90825157e06086a289fb11542a18e45077e1c847128d26896f00fc0fc440b81b237221acc0c106b1101e02e874c86b30d642128388880b0d2c1e38d8087a30b042d843b3855e15321a4c28919b50c7e1d784a109961c7460e816706250ace30a82b30cc90c4e1a382e581820b92177c6b9183a1c0c38e8d0685d70bbc1ba41df874e10146bc409b8946026c6c141198232102a0ccc5ff080d028e051802900ee187470541538872052c63f40cd8626111a051cbe9005101c62188d3080cf1b9c6b0402980ce12d403880291c7e304c4b48e2711ca236c0ef866b11c2150c4748cc10bfe182c08c402980e22324318806706ae060447184550946133438e871f0e421c8c60e8bff0e2e1bc43a38cc111c2028c47280cd0a860efc17d84270846067418f83250052182c46488e91ac616642e9850f05d5028e03888e308aa128c266871f17fe330447087210e2e1c743b28167119218c43ca879700ce12d425e83e30b12054c474860b019a0bec29e80a311be17941d383070b32296438981990cad0bee7048622819b1e543cb80cd11b501c603384b500e238fc609896907c219ac5488163054a27ac1d989e682c70a944e2407182860bec0388067096a0d2434089f10512049c3058dd9096e058c2fc863113da16243254349828616744e389f118aa0a24093860b1c9d0bee17d82a582860f42038c0710c5611740c084fd19a2358c34089ed0512049c2a1816319b6255c48584230c1a182434587010eba106c2fe88030ffe166432785b9054a277436f83a907060d2439744fd8d02265a1c2c09907090f461448ce880e3019c038855f004d0bee2ce89e481870044010813280e3050c2ce89c680cf019c2578e3f182601c446e88e511b60ed42a180c311d20bec46f83d5152237f217dc60b08b2150c1da8347060e167c3b087050dea1c042b886270e2e333a061c4af1826236c71f88e50a860ed4315866b191234bc270843111c20f5432f840711be16642fc8347060e190c2b8870480e3019c0a18d5d00e2030c4ec8d6b13a1030e0338e3f095e304c6ae807101860f442a183b3076a27ac171840905f60f544f143d189fa279a061c9c509fa2702038c0671aba38fc03880c313b227541d9c60b02c7117414481271976336a061c07100ce357471f814308ba2a441ea84af1826058c6fc89e30512049c3058cdb018619fa0b1ce3f1522117c257839d060e0ecc2a1845d0286058a1d9c45d028612f44fa860b0512049c66d827d0d3a17e43898c9104b2295a0b1c289024e) (q (ReplayFast.packedGroup 6 0x7ac204cc9b103107ae3d282db0026008c4198135025207aa1c4c7a510462fdc40c840910fe20ca07ec0fd1019099616f83fd1b59080e058877e81fb1e6c00c801f01fa038c54c87ee81fb0b4c3f787890f36228433187a510ae1efc0a1818103361ae43818203107a099407e8841104619bc5f28be7103216641c442038f1202bc2c6882304062062132c64f0302198c3d281430f121e6c16984ff09f220f42dd83b101fa167c1328b031a4a208a450c0bb01821efc42bc18b10ad1e6e3cd87bf0fde2e343ec479b8f12198c3d2883905a60ebc06081430302351460446638fde0b4c00f801917e6038c33187bf10721e24723838a8cc70b4c3c48bf30f7e030400c801f01c61fbc27f83fd05ba13e42338d370f36198c71188a115e5198e233879b1c46198c41e479b8f12004c00f879b104534de0e1880c8cc716642cf88410c6e0b043358662914322842dd4d2587b220625f9c7ef0c1e20323cdc0b10f352f3e2a18cf700b236f25e2c46905b60b7403e833a968b06d415a8a83851a0b42414cc6710fd206e26c8b3e8f3337a440d81290f4e1e64541481b968a2d1c2a1859f1035135625784bf09aa20a25c8c461161f12cc16d8013004604cc209446d88da1bd240ac28d055e282a3bfc013003201fc0118d2f026a1dfc2f78bcf10291dfe16d8129161e2abc171809d0efd2b8633c8b8895bf14f46ce4a838b3e2f1243fc2db0026008c0998c8a90571be45f948298c561a1a057c2db00260b7c00f80ae904f0ff416e846311411f460d98d3687bf131c0e540af895a0f7c1ba80af06ed163616d82dd0fa102be2c680ae904b0e9c3bf47f98e3a16aa3f3cb9110fe09845c847b58f1611c441d479b81822b7a3c1c05d1505154e318855285a70b4c3fc4553898a062c2a942d390520b4c25784b3104e13a441242d390521f9c16d882b0f36183c63387b5104e115414684e9104a118c3938413024a026c04c8cad0f0611dc169864114b120ae41487e7055a20ac0ac8ad3104e182c16d8013004604cc09384a31b56245c692882495a718c416d80130a06008c27886750c8e04cc6458604903b06e469b42d3903a19cc3f382a9051a0b4a40ec19701ca004c00f80b1103a027441383bb07e62b040e68ae1199e0b3c12f8ad299ef114c67b4a95824a2a526d0c4891b413726259872689b712bc26d474f8c2a19e20bec5f10e9e3754011817c94f703a453d4c5b8df60d825c4c59f171110861d6859f084106a60d4849918b5371e29682049b8319ac6e74dbf9b3e009a6dac5f9024e37626d8c3070752167c65c8d58860701742a183c3190a1d643ad8c150d0a0c0a6d5c127094e2c326cfc6750765307e3388c1e8d1b0b143464d9b89320dd213fc611049a09fa6c7c463195935f61468a0a98bf05240d98c5e8c1b1d940b3859f07621832173c3a505cd35d637b83628343167c17480c103411abe0a180fc84cb0c1c2cf80c10d5e09926b5c181192b32546594adf813a2a9a4b0c5e712c109261248ade9ad3021c5e44c5780ee073209cc03502712ac60938ab08d0f007c01181910aa50dc609583708c431a1c310473188c21c9c62b82f50e612ab60e28aac92af06044ab4ce79a5e339c3aa4d65893a18ac60646eb8dd616826b1c4630e4d358601b80469aab07040514d43837634da181c325060534f60dd8c388d1b0a3c0d54387829a1a32174c6bd0ede1ae438180c10b3e0e1a054c51305d202a40e947098e12244265fc043197d34de0678c82870b0c1c1a3838517e5148e03b810e87130c1c1d583888843148c21043919aca0e42698c4b50b2a3662014c1cb005134ae0dc8c6e8e131c240b38d6c9a4f06e4168474b88f61d2a173c09d06261a541734a99837a2a62688c01501610d76170835c99f3117c25584dd09b619d40e346db894e04a40ca461989520274703415b8db604940ae815f0c32056a67ac4b3093933660a482bf1aa9335e2338cc9895e137264ac3130d5131be0678d8e8bf7060467c85fb19b5158625a85950ac12e2e1b68cd6835705240d54b8183ba09ea599c18b0c6e0b0c14d4b2f89620bb41ba4b1b99ea1332586c5ff0512344255ec0e702bd022604480b0853f07740ed829e84a30ffc12848a3957a039c54348a1898633220a9c14702a5227623381c11b61223658d826b1bd521fe1348b8a84b309645c84213804a1b9c109487187620d62431c4b50b2a2f8a42bc1bd1701108e0b38765186a108c328484b8c1613222f7c87f10e217bc45182ad855a32522f7c5ef10e221fc1538487041a218a2f7c8a10c1622344388857113a115463185f90bde212c144861f18de1d6a2f7c87f111a21c463186310c92147430285f10bde0a9c146814d04fd215e43f8871054e22844468b2f10960a2422e860b0c62318c32485f90a3a187c302875b0be21a1414c818b19b2215a44fc4ad1c35223643f828b114222344258289026e049c586888d1096049c09b88a1051221fc43882a7164e218c33a86310ce62274650829b113e032425189170e4217e44858b1b0b9a087c599488d90fe228433a866d0ce62274451889f0c162284446845509461334390871705f52236450887f0a7a150c4468d1d80fa36f2689c28b1b81341e33a8de490bb19dc42e4c6f8e4a0322026c04d08620a0a5c6c18b057e2fb20d5c1b708ce2cdc02681aa8a47) (ReplayFast.packedGroup 6 0x4c00c879300fe1e0a07fc0af032e03f4169801f00321fb407f812503861f8c6f484590752150c0f581bd01c61de406086ef03222bc20dec1c5037907ae07e87ed03861f8c2a182d3075211646f480ff024a02bc3f58bbb07ea31fc0de871d0e4206fc60e86a103d5070e07f8125015e0b4c0c081c317ca2fdc3f28779074a32520e1c0af01fe049407e87eb08aa31fc38e8721183a1a840e181eb8bf61e4a0e1c7eb015e03fc16981eb038610b43e241eb8fda0eb40df816f0ef231dc23840ff8fda02bc0cb80fd05a603fc3f58455075a31fc38e8c1d02ce07ac101838907ba36543bc838b0abe166415987f087bb301c3f48793039204a41ee8b42871303f407f87eb08aa1fb463f87210de20b4c3f18de9179d080e22a8c7f0e421a8438e876502ce30743f683ad0fca0c4c3bc81bf1a2a080c3f887e30c160e22101c7931722198c3f441eb8fda13fc16984f91a2a1fc42dd8b88837b06f43f641c3815e065c169801f0032038c3bc80c115e906f63f18de912d906460e1879281ff007c01180af032e064416d8c8b0fd212fc3f682d305be0ff427c84af18ce13546b2879303d61fc2057c0fd05a6004c27f802309f202bc07f846d0a7e1fac39584af10fe1fa409a85d30fc206f442882030cde1fb2101c4af10a2004c3c9801f10ba38fc10187e48ba711b429f879301fe1fac43f87e90252004c011813505a602bc39587f109fe13e433887ed0b76167c58981bb0f4a0ec43bc453f81fe14fc40280fd01fe11b429f87a1015e004c0118265026a20bc0948265105e0b7c1fe8dad103e004c281801f09e230e40dc86050f0a02c42ff809d156d14fe057818b0ff111b6057846d152603fc057846d0c1e2012236c0ff0fd6319c3f0426d8e021da46d840ff815e03fc5a2826c863711bc236426d85a60c6c136828b0f261f8c1d38c090e421bc40098019103a1de403f820100ba14f467b426d85a60c6c29f81b90cee004c0118265026a131c16f850307fa13c42e986051b5a2e341f7826c8cef0ebc41245d38a7e0b3c18d8013003206e403f84f1171a079c0fc426d89e2004c0f38bc1168609b45cb453f8556218218dc31b055609946108b8d012111262ff85ee8767128c0938916863703f418d879307662e443f443b388aa04a45ca431b97221fa42ff80fc81ff02bc3f080ff04cb12cc2a940ff84ca03f416984550fee1ff469985aa815f02bc07f86730f5d03fe1d987ae815f02bc3dd87ab01fa0b4c3de83ad01fe0c6c3c684490f6237a42a18c090e3a2e140b38765039636c415687c288930c6c3c680ff05a61ef427f87ab0026008c27c8a3d0f8616ec2cf8b9108910c6e07f82d3015e1eec3de83ad01fa1eac18d8a3d0f86167c30584550946132c39087230e2e1d1c30d853f0ba50c6e2a18adf0f6103fe07f878d05a602bc3dd87bd075a03f422a84a309961c7c5ff87ab063612cc5878b910f6213f41438c10863733043dc40ff81fe0b4c05787bb0f7a0eb407e84550946132c38e876502ce19dc3e186790c16167c1c486570f620a8456f831b121919de3d582ad0f5d03fe05780ff0cee06fc6d7867881ff0b4c05787bb0f7a0eb427f80fd08aa128c265871d0f5613e40e582ad059a1f0c2dd859f192e02ec07f4677815e13fc3d5801f09f2006407181cd055a0b342dd80ff97de1ea2057c7af015e20a43dc40af81fe02bc3de84030f5603f4169801309fe008c27c8c670cea0ab409a8be50cdf16ec3cc40af895a323405740ff8f660b4c3d580ff0cde1ec42c68bf70ee60274009801f0162100c27f802309f2319c156878d026a16ec3bf466f8e1204a4633878c81ff166433787c30b3e03fc3de858d0f6119be3378be681ff0e7c1838599068e129c2cf87bd0cee04b40c480ff08d5112622487b88ff312fc16f83fd095e332a0d0c3b10341067e0c0819e8fdf39043eb42e987620ba23d2c81b168d1dfe0948ab48e77325c5554663825217ea224c13502522d1a1e7c457024e17ea1c8c4531ada059c3fc43898b3e0e4218dc28705a107ae094859f168d03f616f83fd0fde07ac07e8dad0f7d03f633183cf0f4a050c0f580fd05b6004c16f802303020e2441c83e118d212b47138cb708920ddc419813510320264094873b0db62c44356831b0bbd0e260f580fd0fde1dfc09e83cf0f4a210425184570cc6050c0f580fd05a613fc27c883d0b760eb42cf8cc516f61c841ee86a10712016461e479b815616545a44663879e065c07e87ef0cc61e6c15681ca8cc703f433188390f3707144064663879e1e942518663183a1c746214663879e065c26381cb0f4a050c0c0819b017607ac3f784ff09f225a42dd8df0879f03f41e787ef0cc61dfe156880c8cc703f40f58d9500ee04f41c4c84110320b4c16d84ff09f220f46f485bb0b3e2dcc5c1831d151507ae07e81eb0712206471783cf837e20321c4c7ef05a6208c1c483ce8813166415e43cf9072114c1a385ab0e3a059c1e78d7a871307ac44e80fc83d70b4c07e87ef0f4a07ac41c838910460e8460487210d4231bc3df8457024e336c1438da710190e263d2882305a61fbc07e81eb10720e8460487210d421c7460e845709fe13e41c481b90f7e050c0c0819b0176345409385fb0ce61f642dd8e4087130b4c3f780fd03d62ff40e541eb90460e2441e81eb073e10220f5c87f07d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd6645836d0ea90f5e06883d70b5e0b14628472b88ae2c6a0b8c46302e21d5a148c1bf05223332394c63105391c8e1a1823a87270b7416f839300311c0633986e88c5b12cc31686010c8d1bbe2b1801b001a12cc63e8cdf08c2011a1a1c5af00320d0a371c4970b0e18ba36fc3fb19e91b2e2828611004a093c2fb46c78022008409d4699825a049c468468788c619ba222c14d04f6379c141811f088919de07080188cdf12cc69089610e4d19960068d3a806b05b401a81328cc703e40768a568c73006c6af46359a5e04ea319c63304d209845a5463396d609745a7461d896a1872037c1bf00de05ca2efc1430192352404d872101ce177a312c46f18f117f617085608bf717042e48b5c8bc312cc6fa45d38ba603c407c8a7e8ba72a1c0778aea81e72d6c54480f31581168625a83788a6b12bc6a64451923614d4225845111fd164e4448b7e8b1b18cc31a8bdf189d16160058a9e8adb04b409388e08ac700346a7455f84b205bc12b45198a32145c393454585120582213c1bf029a109a29fcc93038d14ae0f18225044e164c058425188020942291c26104be2a8a271c28b03f513861fd84011c95135601b86ca827305c409c438187021554025c52f00961b8c2d044d3850e05e2268c46900fa300225cc1090399096612c87e6894b223412f825d04c22c720f4c4e30e79075e0f48c3103ad124630886c688ff142c29584e70e6a15121e8c63707a111c62518bae87170ed41c540a980d236ca018c031015111b60df852286b710041ad4429820a2e2a169c63905a510566d18018812712440494097812e15b2204ccfd0031101e6cb801887fb116420343df851610521eecb8118650f3e25d84288717113c47443898762157a08cc44f02310d6e21c8624831312940c4431f88a63912169c6111c6d0ace2578ac6852f12cc2c242459bbe0a0a062c1490ac6031211fc63914f907ae002800311162f2a0f3c4b10bf904f61d0889a81ff05546f340fd848a30dc61440af85560344607407f827600940a587428033079c07f807f0c6202bc07e82d3003207ac339813d047e1f5a09ec07f05a603f405780ff03ce00640f5813d05660e8414b87ce8567128c22a84cb0e421a8438e8c1d0ce60a5c54d81bf079e1e3a14bc6730c6208fe2c58da1115907ae09e8805004e1fdc22a8347074216ac38e816703d6083415c8df683d733946094019815e06040f380ff00fe065c07e82d305b60b7c00f801901c608fc402877d039a07ac0138455094603041d78aed15de12d46c986651a62132c2f080990fea1ca457886990dbd08fe057818101fe01fc07e82d30026007c4b480b1047e115414b831f04061f3a14bc2030ee908fe009801f00fe03fc4b480b103ce1f5c101c58b169107ae40287f70efa115418f41e781fe01fc0e1cdbf037b12bc3188ac6821312bc27084db08ce071a07fc07f037a0ab408480ff015e03f416980a3100a1df4204838a837b03fc03f81bd035a20220dec4ff09f216ec08480ff05a606f45708810837b01fc07f81ad85522182084c0ff00fe13fc27c81090b7606b403f80af032e03f4169801f003206f463388110b3e028c071877d01822bca0dec4af0026008c43f813515a620443cb87fd0b3e04a458941ad895e20246338ad2821303fc68d807e81ff042407f807f015e065c07e82d309fe13e440488051a6a20442dd859f035a13640de87f517ee2f140e341bd86320ea42a18de9177106b640481bd0fea37a40d641bd8026007c5f28bf70fee02c43be809d15cd042605780ff098e065c08483df0cf201fc30a8386821303fc03f8a3d098e02bc0cb81cd07be01fc27f84f90b760ae400984f1051e01dc0fc8dcb03cd03fe03f80af032e03f416984ff003e13e400c82ad0b7606f408481c301fe038c6f840ff837e0ab407f8297054215320e1c0fd015e042403f82ad038606fc34087a683870424057807f055a20fc16983ad098e13fc27c85bb032e007c00c80e303221ed2084c1bd09fe13e403f82ad0b7618c405781c3021220ec2578c67038a191c43f87a70f1617e42698834838720dc2578c67038a191c43f87a30f0e17e42698830821302bc0cb82d30026008c00f80190b3e042463381c510fe038c09a8b09168e03043b881290bdd042603f82d30b3e0b6c5da80af032e007c00c81c301c6040c0848ae7177e0d6c40f8d310fad070e154823f041a1f5a0dec2cf0cea13fc27c807f055a16ec16d82dd037a070c6f88c11020e042419d86f2838701fc0578197003e006407187ee837b0b3427f84f900fe0ab42dd80af032e03f4169801f003206f407f81bf01c6090207fc4550f461e9c63f859f075a1c7407f8c96837b050c55080ff817637c203fc0fd01fe1fc43f0807f05a613fc27c86750ce61fac3f685bb08aa0eb42cf84d10e3a325c1578e5281ff01fc33687e080ff1f84057819701fa0b4c00f801900fe1fac07f80e30ef20ebc22a84a30716132c2cc871d17d20646150824081ff01fc3f580ff015e0b4c0c881bf0f2606f43f183a718121c743908c1d0d420f3a0c8c0ff03221f8c0dec2db12cd064607f80fd00fe1fac22a80af05a60e9c0cb84b905b613445328b7f14ce2dd438e83e30fca0d1c25082e30fd2060423f862709661a1a03fc0ff12d603fc2c680af032e0b4c00f801901c6319c3f187790182) (ReplayFast.packedGroup 6 0x53431884af08ce12fc1c3828f015210dc308849d0a121b9c0f2807303fe05ec26c851485cf17bc1de82e71ad601640928e0c85e3265415c82f085d70d2c20285b30b6e383c2848bd905d50bee1c384d10c220daa178c4af1b7e083456285950bbd02be1a482f101ae02bc2a58994815f0d244f280af13d6115467687210e2e1c7c355860b1262060417d85ef0f0e32ca17dc2fb0a7a0a3c6c642f19b5e035a06ec53f10a1035e1a489e713d2238438087751a6a12bc4f5860b079e17bc1448303138a119406b8475013a0ef406e89db1a9a0c341e681c7057633bc09b856d156503761a489e711c21abc4988b8d1b7d035e232834913d21ff43fd837f13b60f241a58cb717e20c340e380d701ba36b409b84010ada009452582f11a3d0dfe2f783491a6a27ac25784bf13ce23841bf83b10b3e12dc4e28465196e0f640e38155031604dc2b68b3f149e342c60643cf869227a469a89eb0c1634f449882b90f320f3c4ed8699138a1bf424c8d088d330d24470828908ba32143ad86850ada336a1e7c34911c227a469e89310c160a240a184bb08ba0f3c4e283e707460d244708d3d1262050c4f4845d026e15b466d8a4d0d3a1a2c389875d00f60c1434c82fa8f330d2423a879b004d1dd6380834911c227943cc81d118721dd23ccc3490e0227a45fe8349005224c2380c349132915061d18ad4896f0f0c13686f108ba01742a0434986921c0425b4349869212dc307879912260534146860f0f721edc15387a68f331e643d487a1069212dc23a85ef077602741568697199e1c8438b87b114561eac51447b188ea17bc34b87210e2e0eec04e8ccf051a0a9c5c0814d055a1ec43d98bed158a083424485df048a1eac41947b38f5626023d8c125145a097c1358d17180a281a3d5c4550f0d1ea61a48c67096e0a9c0a6828d105a20bc4be87a797da2b141068489048a177e2ef8be28f4b331c11347a3829605ea25bc3490f060d245a289af0f3211d43d085ef013a0d241de892118ce26b46678697024a1c8438b82af051a0534602827b133e0a0c22989b10c0e12da3d0c81506911e7e0058d108ee717345bb46998a7a2912292c09d09520d1c1898d748693367c1a441c5838a341a1a4c7cd0a4a0d2447b8699171a22fa34cc34911ea1e6423a83b90a4a1dcc25484cf0e420aa438b845111f2182c17d853d0a8623ac1458de302750d261a486990f3b0a2c3ce46998f3e14941a4818b0f3211d455d85ef07761e6423a852503162aec34c85ee8f3f1e6423a8a250a4a0d2469585ef077a1a6604e8137024e334c5c683f3016a2aca1a4c7cd0a4a0aa44b886990a4a1e6423a8349128a1a0451443498db20aa406487210d42115c31883b9024e1e7c456817f031a1cdc04c886b16920d2441981e110050d2609380c90e421a842ce8349027e1ee414582448f3f244c1a489808d33149415481271286050c51385450d3a30746a880bb1c3e25f2292c4510f3211d44d684a111a226c406487210d3214923cec2b51961125e24b849911591e666cf8357015e26b4154876912f91e3e67f826c8f1b19d4131414f829e03540d7478b8bf213222f9c4a30fa504ee0e482d0815f02bc09d878b132a17cc6d789b28be726bc25188150bde0f1426787210e2e26c422a860b055e0a340a6827b050612de2f98de1096e0bea3c5c0af027626543c1c28d0bb11dfe1f18064896f30142a1899e82771e0c09d877e8433304413d80770496086425b8e0c8eff24c42a5cb8d004d04ee3c180af08ea36bc15c84c70a9619e4698828f070e09ec608877f0882185c12585ef00ee3834379813b00822a022a5c2b9029a065c263854b039a0a3c13d8c1102ee05ec12580730275152e3cd828f182201dc0fc854b007e38323c1c0af08ea1e0c30782a70ed2244a3c3c25f04d6107a3c1c28d054e34544b48769141617bc3bfc98113061c6c39087170e3a059c60e84550c160bec29e897f0712150c4bc8973078e1342167c2a91af902be1678995059e131c5ea82cf015e1dd6498868113d1160e1d68c96863f160c108822a859f02bc23a80c90e420c7c16784570946049c4d885258512242c6e28b1a859f0ac40aa84b50c62154c0c58c391c660a641268775059e0a0c30b8bd91876192c292851709c51dd631884b518c6355c302431f863e24840a1859d13610c7e1538769063e1a04489431f863e251a3b4c59510c62b1410685df911e089a18fc457024e177c2f7879b130102be470847511a2128c3b48773063e0aec0578cd30176133c67488f0863f128c2638775099e0c7c1e283ad11d617bc63888f08eeb1dfc0c7818d054e1dd44b8477f8c622ce23bac7210e2e1e7c3ce8c451b7a114447c853d0c160bea057c3c5075a17bc47881b9015d1dce47d82ad11a11da647b896911a111d64d289d10ed211d461c893a88eb1da423a88ed051a369a23ac4750ee628423b4c9d108ea28443b485ef037206fc49d88ed0ee7050c2ce8a148ed3285423a8a1109461c0450983c5099e1c84072828b0ed223b40e48137024e0a2415d890b16622ba459a85c7164d1da63b48a170c1611d4508845509460f1426787210e2e0bec29e85431b7a01f44fd47718ce6153223ac9d10cea1ba44d2447388ea11ca3b4cd1513a111ce23986f48e8f11642a18e2c8e7b0084008816f02651b660ed81dd0db1)) (q (ReplayFast.packedGroup 6 0x1c7c39087170d42081c18f89bd137e0f141448e510d86242c39583490bf214f42a1805913463154230802f06ba26a218fc1b101921c7c158828b02aa1dd45ff871d098a03fc13d835b0036008c0c38bdd023e093c05d80e103da0d241b887ef1375081e350871702aa0ac426284c70ef21ddc43a887710e617b4144860b0d86242c1a48c850e5617e429e83fb096621bc02c828b0eea31542308411005e18bc63e82f50c96005c00d81870a062f5c10341ed850610c45c084b30bc23034284823b04221c320d8c2b703620aac0c581ed17da231a0f6c1b105760aac0c58631053613140f68bed19a6231438d871d0e3e2ffc66083490dbe025c4b487f1118507b60d882ab031618c415d829b017e1314427871b0e3a1c7c5ff8cc106921b7c6698583012e25a442641b1856e0dfc46c82b111ae115438d87210e2e06c446a867303da22d20d8c0bf11ae1c6c390871708aa055415888450f261e441fd84c509460f1445a81b10f0e1f243e38099119a0c7c24288cb08c2342c2088e34890b182c4258261090906c60bf847b08fa06c43b680e1119d0dfe1a4812d154617fc46b41ed9962162c322828717c102fe5fe81ed0c5602fc2cc861502aa20741bf812701921c7438f87211336059c5ff87170d420a242ce83710d8610944ca85f90b5a0fec25989990fda13f44c78c5508c2340c4c88c3513250dfe40e88c883db207426381ed17fa1b2c2518127004e266c1bf85f9122d1b2e40e854b11910efe1df854312191a0e3fb8cb30ef918ee61687128af30914636451f88c61d5a02ac01f00a90a7e203829e897b12f42bc44458a161a0a02bc15700ad0dce1b9851e85d70f1c175407f80fe04ca122cb8104890a7e0f3829e880b0a3c222425184a21012281c5030d950bee17d877e81ab038400c80d4864318ec1904583817603842c188488ff3090469182388fe302ec07087b711791fbe2c189aa8fdb1fb41df898e8fdb0eb41dc8993190226421a1c3430bc91fae1d789ce8e1b309410d870d050501365c0804c87fb317c4434029832e00a20adc3c300ba1c5c37886a102b60ff23f4c70f08f6316a3f3c45d024e0a244ab475782da1d5a312c2890b3e18923f2c14d1c25189622e860b025617fc31247e3952626623e9c42519711e3e2a183a90f1d1f3e22c8cb4884726744c887990846264a3dec7bd108d1eee3dd88e48f8b119c65e47bd851222123ddc28913e51ee60c0891c8893112444247b78762334207ac0f515511ed60a184571a9116a609e88a48af70e941dd89dc8af316a45048a19073e287a25ec9f909790f3e16e82df079d03662c880d889cb15e4272857a8f670bb460d40518c562d02027c04f00a11ec62448d9a82fb07740be405580261054058405381c6015402980e28f570c641f846ff86320bfa198c331185904f609e88968d0716fc6c4451f8a3e31d225ec9fd14060ed450642e5868e12f434186b50dfe0b923d4c1330cb2376a35cc2b11a4d081e10385968a831ae438185408a7f0fec29f44d189a204bc60345418b3e15023d3c53d1bc51e8613685431c091e6663589928c87302c3214473823631f205ec60b0b3e02f41838472817b182c25d854304da0c1c05e4481825a17fc2a1811881ff0ad414580fe829f0b140a48481029d1dd630b82828b6b18ac5b785b9003216d41638bed05a638cc5eb8c6d0c0638c23b0c44101510dee147846306f632aa10cc28f05720862258c37f17d902d605a84b115491c4e023822e8cef05bc3b045838b3e160a23ac4a7095211d2084c67107a604221b5c58117ae0dac60141ab858a2e0459b8677035515ae6cc8e3317ad053e2b58149058a053a37ec45f05b600642048dc90c822a7234ccd2d19151a3623781948c87219c14d4613841a16c615c8238818b06cc06245a3874a35aa23fc5bf08fd166e1c9861280cb0bec032458d89d6258a189c3a506250bee16e82fa805b143401641e788c6079a049c48b01250e161cf838482b711640ad40679c66019a1fec3c307f9054e21f8152825704ac586456d9086228c0768a7a8a7f2f347104525979a0dda165c2cb0929145628c855089a312ac1fd84bf17ca0bb402283d919322f3403544b7812e0a6a24dc12f0c850f6e3388754858704c40a682c5029e0524097816f1bcd0a7e2c483db053e2cba066c4c10c2e0332114c57d0bce08a214fc34f180e0bb41ed812f00d509960c5863705860a7c13285a288d70d1c23542fb89e2140c17d44958b1a16c2235c39f17a1079e09881e6889b0b6c37344058dc215921e7c39500310e3600c8c4a86ff122424d8d8486f7315c70642fb86860b7c2cd801885e312540d8415f82be03d436d42e7895a08b41bd837907b230aa0ffc0e119b107b616281ec837b1134714417b860e0e7c23540d9991e160464f40d7874a1492057c77500e60d244ca81bd004d01ce039834913cd01ce1a489e9015e035c1a4807312621ff43fd868c80e70d2406b80af05e211d44ca8d5508ce0ae417389db00e60f3406c81ff1b0103661e683490ffa1fec2d982fa80e70ae43fe87fb02f60e1c147837f0c2e09ec06c80df049601cc012437f85722fbc013417b857218c425784bf0ffa1fec2db8387051e10dc0ff849d02f6037c373807380e61bca0bdc387088205ec1ca41ff89322fb46df417b870e11042db85b3071a) (q (ReplayFast.packedGroup 6 0xe746688751045f1aa430d819508320c6a0bcc0df02fe122414582af158a08341a481790bbe09143c282bf103d06c606f818d09120a2c1578631001a2fac1068b8104c6176405284a308c608bc13281b1042a2d2413f8e210f7e253c59683c51b9608e4054859901761cec4a04215829a085213fc463091208345a48229013208e405d8707024a104c34f844c8363029423180df09120a2c0a682af0c620034106878910b206c4122841d08a62d2444882390132388460380bb15290996145820d055e2fac06f8489045e176468a88ab108228d44a881b1078a10746fb8470845f0294231814d1a26115438d81b10e420b6c6dc87171ac6104c30385f9116e19da10ac2450c820b6c6b141b1814a126c23184b305160a9c0a6827f0c6200347198477059e09941ce86410c0608bc0d883dd09ea085432182270456022414f840f0d3d0b562538cc1025a2fea167c0a50936118c259828b054e053413f8631001a38cc23b82650c82180c11781b107ba13d410a86430456026434f812502fe1cda117c5e70afa08ba132c49b0966053413f8631001a09945f18411008a16041ee42c381be1ba433a8ca0857f113c2ff812d15f50aee33084a4840f049c22e8289040d0ad60368cf2855b01a43d142a991fa06d44a4429f893212241bb822306e90a660538133082d0996318861d0966358c64e8be306e6084e020863a840f336c35d8d50802b114c50283b91401003600f8015001a006c0d841ff99221b4c63e41e5997e21aa0efc239020e36f20d8ce33042506a622b8143151a310a0adc15b0e41037e31888ac814b037c052867301ca00bc2638783055e072416a40df8692112c25184cd0e3e2ffc66080de82f30aa43b44065878e2f140a6806481bf0d2422580a50362060406f812d02f22a8c3e3898b0bf2218c50e40df8692112c05284a3099a06c406f818103520aa40968aa30f8e17e40ef897711de208c1068ac5090e177c0a6828d0489077e36c82a90c6212d430e864b0fb223142c7857f029a0a3411f87750a1106a61e28181089604b4551809b0f8e1c2c4d381a912b906c61a481df025a06c20efc02f124d06c60528349154617e42258631005e246443188ad127a05fc3e3406588d201920afc1290d6a1adc35586a102bd037e39086a10e3e1aac38e8c1d030204a40a18d51157a1b6a052c349014a037c0d8812d09d22a8c3c485f9054e0a340a688690af22fb20d8c34901be06c427485230ec6213a0d8c02f09d2216206fc7cd0692037c05282ad09d2148c3b182cf120e231448186130176034c21088f281bf0294167828b0692029409682a7005e2a8c2fc85ff0f7e22cc29189190f962fb409f85788153037c054418b85be31ec00c40a58f9a34540524177837e0b5a052c34902ee02920bcc4e9137505de2748bd30e421a842258875025a0abc2918cdb1afa235a0a4c53d00f636f2052c349005e128c49289271252214c30585ff1b56212c4578427123d019625a82ea805f00bc0d881ff036205e40bb82650362062c017817902ee019406a84c5101e27dc4f1871b0c621b7c38e834502ce02944e6829f029106c606a817700ca16b44ce417982ee16b403280d513ee13a44f54177805e36bc068c06501aa1314263899d0cf2062c318817702f227ac36f834501a22764698802682f3035403289f513ee05dc69985f282ef0354032899d07fa00ba0a4c2bf096d034625980d50946131c34b83bb013a1c7c37c8c4906c5019606a854b00c902963ff8cd880cb035401787dd0fc20194052899505863012062c62f0c95029606a84e91335019606a899b0946019468787210de21c5c38f80e508aa1f743f0802f029213144c783c1018a0fec259846301a226640bb80a5132202740bc86030c020334317850906a21b7c0bf87870f8d05e62318c9d1b9204941708d76814b118c25983fb029213140f3834b05ee16241e5858706f21b8c54280b5014a061c0128cdd00d237ba0bbc0d5094600bc4cd80651a1e1c8438b86f1018a12cc06889990c16263c23183c10e3e1be40728455098e264c0bb899107de186404e834707220b841b185991b9215c470185e482ef0354251802f1336019406287dd0966182c4c7899307821f840a482c308c6316420985f905c205e448740d1931e0f0430587e10fba05242a183bf050e0b0c0bb40c581aa266c2518d0f0e3e2ffc660899480cb03544cd860b08aa1f7432787e1005e0524251886d036206cc06282a103be03440328993133231ac3f6895283bf1f840a481b30fba311c3a1828708c612cc4cd860b131e0efc4cc83d7132635e41d382fb0e3a1c7c487899102e2059c37c85f9070a0b846e440a9862a02a20d8c1df036203542f78449187d077e06a802f0fa221b20d8cc5f005d05ee3848d9102f505e6143860903bd01961f4806482ef118c0bb817917f2147a0d4c5f9013217f206dc7a5045d034606881a881ab0ad401781b5150502fe2df8ba6805f00bc26380bf03a2035461c8155024e128c0648721133621b438b86a105123944361872b015e17e402e84b3131e0b1439840d5817e00bc26381d118722322017c2b70f3a00bc158818b0c620a64126824b053602fc158828b02aa1dd471982bb0316334c06a80db0642006428483df03ca1bcc2718d5317b61292017c1b1024e02fc25184c70192) (ReplayFast.packedGroup 6 0x26642e6802b8b8e17445de4003801e12e41ce8002800b003c07e893513be030457b400380062e7c12f8b288007000c6148b9d15962c8c57c8bc701d200ac040809e80071b2433e87190dae000c1218ae515c6139c5734003960e2c142738b088003118c1fd814d019a14a400a84b30b161654000852104460a3c09d86410006342c2998e43040219dc03b83f10b25000e5238a6d14d6020c10240018b2a162c0078015029a118c25983fb000208840018d63020e3462001c0010b2a185c27d84f9002a0534231815909660fec320863f00062f3468584471c860c5c0978db71791000e110852914d229b403c8a790ab629ac61480850d921b3452486c1185e1a4408081d3041628fc5398003000a346418c805e80f329a4294855d14ee29ac286803183d60812000c61709ee08940008233041a0a3c6ea4001896600542ca8225027618fc04884bf0c82162c007846307f605340668159080603541f983ed01ca01e418c8a69148e28fc00080310d1e29cc3608d39005a29da09dc5950b16003c0a6846309660fec64e8d630426041e685848d1b16191a06ac46307f6053406680150966190431f84db012210ec5378a7914ea29a452385c9097a03dc06a826714a50356231840f1a02220a048c46307f6053406680970c2e13ec27c8d0b088e12747218317012a32ba00ac14d09660a3c00a406f8516003c06a82af184e0244656806f116a25743408908818b01640d440918bb201bc007895b001e01bc68a895f001e035403780a5055e216c4ae89090be61c7460e81670eca0e244aa84c1018a02ec12082390122166461280951ab2189c36f40c5801e257405284b3055e176455087b5027e22d43ba86870189024600787f880df0a2c007806f014a3044337406f80de0a2c15382d1037e38cc007809103f204ec0838238827709ec60881f9042e092c5878c4480df00bc263813b03923104037413b8f0601be09d82a7051600bc037413b814a037e146814d0966003c34382a70eea0316231828d03f2138c03e8514802b118c00a407f801e30e4307809080df131c09d401582620d7a007c7cd00fe0054007828b1a2a1ae4132806f145e23fc519894b136e1e6c3098a1b0176034c6a88541144101be132800f05161ae468a807f002a01bc46989b9124626d422e81270512050c30581610d161d74642862302922682037c265018a0a9c007828b1b4e01bc23b40c584ca01fc2288349001e0a2c6d382a71a2a01fc00a812d198217fc3888bff0d161d4c36189010c16186c29e820d03bd01fe0e2800e802b00bc06f8015124e005406f807f014a12cc251828b11ae0abc09381a90f6a016405d827b1b7a08e46138519042205f4648401581be01fc00a80a5096611540bb871b0e421c5c35081ad051203120d6c02f115d05de00a84550c16037c03f80a50966128c007828b0d0231fc46a87210e2e0abc13d8c27192217e4425861b0f4e232a06fc28b08ee029403f800f05160a9c0378da680ff02946c7800e802b005403f8d15137e00bc46c8681125101fe1458477035a029400a800f05160b34037c79b01be08340c6806f0c822d24081823880df18c42598be305760a640f287a8802b0294259800f051606fc0bb82d10cda10b403f801500de084c6b18641045608c4236406f88c6003c145806f1c85005623180a71c8604bc00a407f801e06fc25980ab0b2a079c52c8ddd052201dc1314015824a00bc04c80a100fe026c6678455002901fe3e087c300fd099640a800e84c704bc715424f81a60e32117cb2b04ba097c1298b18845308a407f81b0845312d42ca8dc303610856180845f183d07b62598dec82f3124c24685330c5d03fe00e801101623772007c28b0f1a344c00781b501fe0b0c0bc89b681ff344c00781b5058605e40aa828b05620a0c3088607086e09ec3ba8cb1098a345407f8de10036008c0c38bdd01c207b41a48dab11a506c63178ca282f3035400740c58c160abc145827b1702107c3118d290bf214f409f84e31bce1dd40f18023049e2f5c062400f9a2607240bc81b1136e344c0e481790362053414582af04c6176410a827b001e0a0c1a486111bc230144da860b094e12044d042159a2a26e20d8c28b055e098c052800f88c612cc0a68775170209ec6f382830046047c1278121087a32742f08413180a18f428486df069a003c18541799a2607240a6828b055e2e042ec8d150c62037c1068ac5001a12240bf818d036205e44a58a33114e20e4517824518220e1c5a485df0452372c11c86070132388459685990176102c34f8a21024a0ec417483590d461aa438181950ed611bc32841799a2607240d880df031a05fc244828b029a0abc318800d092e08345c082630bb2056468a817908c608545a48be30452026471085f9070e372c11c86070b3202ec132827f05ae2cb4205829f00d21a7c49f82a91b7a04941d887b7059e14f411742d785b600641c78374853f02ec04c846305160abc5c08b2d00d21a7c6de81250a7a0b3c30d841d03361ad435e86ab0ede0a7a167c7510ea61d94355829f8d1a356213fc09905160abc5c0883b129a28c4596840b00d21a7c5118dbd024a0ec41ac853d0ea21aa430d8c5d0329099605d809908c6053414582af0eea2e042ec8d1511521e144528b2d081601a434f88991b7a1bcc092853d165e)))) (q (q (ReplayFast.packedGroup 6 0x27cc0518d43126906b66cf817883532e34013417782ee05f40c5c0df126905f6017817981be27b20bbc1770cea1f8a0bbc675126901fe257864a801f003c03f4161801e05e20afc00f03d9056e00781b080a7003c0294153801e102a026c00f0099053e007856a8293003c321413d801e0daa09dc00f043104d6007814e8243003c165410d801e134206cc00f01b1041e00784948203003c24840ff801e0912075c00f0dc903560078152819b003c1e84067801e019a035c00f00d5030e0078e16816f003c6ef40b5801e36da059c00f0645029600786e68123003c3174065801e1d02030c00f17ad009600785088047003c0124021894a008c02080210866372409b4055841a009a011c4a504b2047c0998021894a05a4319401d8042007401183a5075e2862011c5a90043018401083ad07622252010c06111260f14506401d943e04f41dd8a0e8023162c013400381be202c06f800300221e54144802f16c61eb2008c1d903ba021c2fc8daf01be000c40787dd0e361c8438b8455083e0a1c15c8b808007000c06f87dd058238ca001c06501be14140ed81d909e6077440080350006095c32080230c0a0154008801d0e6a0242001c05503b2076c01a80df0a02008400884f30e7a18d436380c3152219c41b78597000603fa032c09f00aa07640ed8035097e077425782590c8218fc05286c70186117c5c78065016902960ec81dd045d027e06f880081231d5405b810d01fd019600781d903b600d428284fb09e619045c7822880ab37740134035844e009a011c50509e634bc302401f90c6009a00cc00f03b61b12009c2091bc217d4325400f802601bc00980a5001e1f5a009c09f0966004c06687ae802702cc04f8013003e006443f8028803f027c3be8827003e202404f84b301662e4443f87970fea02444024019904e027a009c0b31022182c0cb801f0026008c0c080d50efa00d402a88050cf20064099898d0f2d006625180b308aa007c404809f0966006416d850708c6358c20985f9024a1f1c26487f700ca1fd202ac01f101202cc04f801909f213c437e80550a6a1fdc2a887f5013a150c5614035803e202404f84b30166006416d8023038e07346b18c8b0dfa00d42fc81251bfe1a0c3fa87470d59035600f8809016620443058197013e12cc16d818b014610543fa81cb100a358c251878a803f0b7400c872d004e004c00f84070162003c10187e0816702cc41c80a5101902ce037880c814b20a404fc09f016620e4052880c8167027c06f880509d21ff204fc101003203541e4809f01d6203405988228203006406a83c9013e10543be80b30f0103ae04f8073003203541e48055079a0b6c07588211012205c04e82e30cea2b62075c01901aa0f341e4809f01d61fd440980b38cea02ca075c4f109f2027c00c80d5079a15441e482db0a8603ac06f8abe81d72dc426c8bb281ab035406f87af082a035406f8013004620343fe80eb089e04d41e780bb0efa071c3cb8d51030204a40a1815f162103ae04f841505b613e42788c67178a1df440485510fea150c1e18bb1157e009c2ca8408813f00641e9809e81ab035406fc00f004d03560178805095e03362a987e0816700642578357002613fc00f84f1001e2ab42cb80b30c92366410d80bf8456009a04fc5af0725025e11680268123056c5ab407f85721dd461d4027804e345404f8dbf130e26243058959004e0a9c03f80910bfe129c6d5812d0232230429e8771130a150c68e897480ff009c04f8dbf12b20a9c4c3807f017e230409381430a8a1a9404b40bf813e36fc4ac82d309661f543eb8027000202fc33986e51b3102fe04f8dbf004e037c4ac40978966027c6df89590c62261c4c4860b00fe009c0ac8127051237643e685f9130a07fc6428cfa80ff027c0138dbf130e24540aa895900fe31cc01381b9012d027e0378026812f13141fd802f004e1f5c43281b511820a2415b84b31312182c4ac82ab194218c460b829b093a334c04b8969130a0c0c4ba8c55180e180408f83de81230d24013402b805601e2043c55f117102162598df280bf09dc1398294800712cc33c8ce10005014e0ed8866800b0a6c1378728800712cc320859505fe358a000c14d08c60fec0008687051e000c29981fa8007185c0a683fb08c60a0c06684bf098607ec0fc85470a9201dc2d283f514ea0abc33c40018c2e13dc0a684b30002000c5f18c9d1bc21cba001c003001e0004259848d0c92362c2a386170006003c00084b3091a19246c5843b0a75000e000800f08c60fec0a680cd0c2e342c29984470a720c5c00185e30bca18f4338828f05060a04100807707de0014115829304120b141bd400589f613e4596836502421b7a001c3fb08c605342998003051e07ea001c3fb08c6053430b84470a7214cc066828f0eea080403b8003043a08f404382c500a5000e231814d07f614cc147820100ee185c1408775088e14e46858001001e03342948015096608ac149820904620b143f28e4306ae0dec00184d9000a017c040c08117462ea42e08baa810302042e585c51759020605f8ba480bf220c02f808117322e9461481e909c90206042808115a203ac5804085959e03ac57f408189ce11fc2aa873907561baa02fcba317522eac57e838117350016007805f00f200144414079976e17242e78bc280bf) (q (ReplayFast.packedGroup 6 0xa7c14a892b1396011c22a87f30d0213a446d89c50c620004169829701d60dec092809b01320912023c0df054e0a7c4e587f3008e19e44c7863109d2271423180011832057a023cdaf054d010606f898f11b6272c0b180df054e18c446d87f3019a273430582a900fe12fc22f8dc914760104023811d19490aa60a18d4a854f037c46d829512560a7c34089ca853f037c4e3429d81be270a0e8c0df03a1014e0948052852b037c14a422d81be08b41dd87ea8533190405f4295805e271a149c073094e0462148c1c500690a362578dc0819b18dc257866b189a370428e80cc81ab118c2be80d485170c641854283827e134c28841ef8a16155c296857703dd0a0633b82ac84ff0f9c1f082fe84ef1804301802484cb351c65b8c2a84c7020423182ac84b304b40394243851e1b42120c02f11c50206098808084670e9411941c98056001a0dec023012b0254344417b8c061804000802480a7027425481bd12220b8c3f4404583b2076c01a400f80a617bc0228881110e1dec12081cd094621b4442817b1a1e115423187210e2e05342598631002a000416981c90bf2180c20f8287055a029400741c98c96191c075867880a701144408bd30e3e2ffc6608884808b014c02285ee80a705ec1218887110a182c20181c900a614f433b8c048393221c442860b080621e40e4887b042a220c2a18052839321e4442819910da070c44140538bde129c4428449025a0462022c17b0486221c442860b0ef612ac43686310386009c44181c909b20054000849b05a60184012805317c617e4022887908b2150c30d88870ef61c5c136887d0b6608ba022c4ab08ce12fc022853f017d07260bd886d0c62009c3bd818d8002057a0bdc885048203bc0e4885502f617bc443860b10da095c0c6824110aa072444287bd1b6a329212bc2b903fd090e12b8887110a119c6788883095e38641ce824310f606640c1887884af221c442846719e2220c2578e19073a090c25f877b0bde21b431880270a7e0b4c0008061048b014c05f424388ce227c65b887d017a21e2120c54b10d905ee376888681df072444080ef0d022152035c1b702690116255804508be0fec00184bf196e0f6460382ed18aa04bc0b68169067a01ac0bd8517069e06fc2924233895202742d18313024a1bdc34c423183ca02fa117c1530b3508b62bd89d28393037c423413d83920fec09e85270cbd08ae0e3896f0395072609e83fb1a8e124c0e4413d87fe0fec45d84e1027a07c4115413d885610d419f851b07fe0fec302813c845708ac528825f14e108ae130826b149504f624984830c9610ac0ec83ff027908a60e583e7038d089e1a488e0844318fc36f411d880204741b3401d803a32ea078c0550572082c12680f08243147409040058c6200120eec8151aa906fe0018090836b07742f8802483630e9417241ad81be0882026c14d009903de1e980e101ed06260bf8d0c81e303c439180eb03a600d20bdc5330e6503de2d7814881e313dc27587228147028c0788aa701ee2baa078c0f10da9053e2e98b5b15de03b454440d187a616bc0a78671029101be03780d0829f034c07082310ce21534084414987320e5c21786a6825707141be40f9814a0a7207ac02f13dd03be017888081d305b40e840e7898a06fa037c0ef00dd034652b80f901e9028e5ad8ac101d22bba042c08511020ef40bc408587760ee44414081825e008a03cc347031215c40bd406f8cc6295c0738acc8057020401585cd00f101a603489051a2a2392034c64f000d019e048805780c2192a003c00700de06b2003c9990c6227d400388e513e6182c02b8179095e06c40d4893480af03443408934800f021415c8631100e27cc1138179014604ac2578467036a3554169849b002a0004301814f00ce05240308053093208a4207828f18460ab4034844109b2015c19d83751ad227242a889d5012e0edc04e800715ae0c7456d422988ce1a7a113c9f30572131c33c84e913ce12cc1698001029d021615c8631047e02142638220810b201c0bc812b00fe00040304027810a009a0afc15f004d014e029802681b7036c013400d801a009a112c63b004d014602880268447184c013414f829e009a110c4b1004d05260a48026827b04f4013421f8b6a009a10ec2e7004d036606c80268437177c01342198a56009a07fc0ff004d085e2b08026842734c401342119b96009a107cb49004d0836435802684172b1401342098566009a05bc0b7004d02d605a8026840b2fac013420392ca009a0ffcbed004d0186030802683f7160401341ed8446009a0f0c1e1004d07ae10e802683d3088401340ad815a009a0f3c21f004d0796108802683c7083c01341df8b22009a0e9c1e3004d05de11280268143028401340a7814e009a095c1ad00e6129c4fa817711ca27cc305812a8393187401341c58b2a009a0bbc1ad038a01cc01389991a6216540bb818113e60b5404c8b48836b06d449a41c5814606b40bc89d500e627d44cc89f3025a129c3058cc102561c4447286b1152624d40c08cb2837f0554685415b82b6009a0dccd6f0c063692051c1ad0146220a0dac17719d5028e0d68179014627d425781c1037624d44f9860b133218c40d8c8e5028627cc22e87bb1ab6049c71d827d00e60a842fc845f03fd028e0bc81ad014502ae05580268147) (ReplayFast.packedGroup 6 0x36a43cf411b82120a7429381bf179a076402180b28223351c0838c2d01aa149c0ec85490c020094085c0610461041e06a80430a4e35cc61681d90a92024432581fb0202010c616854f0a4e351c0ec854902be0a746b9803508c20424074833481b710fc059815102aa2f34115801881ab007410040978222003a03ec00b0512052201bc1a3034a018a01ac01d1a8e30b401a8036803302fc00c810e806f11847064035806a05a46a3865d0086149c6b98c2d08c204240ec803702c2153c3258647053a02dc19a40378cee00d60c18c2c803b007401a807d185900d600e8037006a01f4185408987f610fc06a8147037a025a01ac01d006a01f46b04035803a01f401a8003003a2cec2598171193a147c131401d806e022400e80db02360bf201ac1e30069036e00e8089006e036c259801d011200dc03d82ff061608942778be3021622e46f08106834f09cc700411b80f6036a046c13b16fd00fe048853e803b35841968333006e077c6b984d503f60224001808d0c82197413b801d08c20fec073807b0eaa073c01f401d8c821d540fd800304ee11841fd801100f602dc073801d039e1cfc5a8827104b5023603d8003016e004400e873f0dde02ca044c03703b2149c6a38c2d048e35cc1968089002202340f8801d016e1cfc0aa80b319f2073c01f86410ddd007625f848b091a123c260885f003903a62398660811b01ec6164089985a01ec08d8c2d006e149c6b982471a8e03a4044808d0c7a1d540e8408d90be118429f4089985a03a40f8800f02360cb401b85271ae6091c1258add13fe02240468395007e18f41168cba81d3046c616832d006e149c6b982471a8e076419b86450c961984246862b012203a412581a70a6e179409d41a788c211cc39f40e981d218e4652411b985a01ec616832d006e149c6b982471a8e04240ec83370236069c31e87550bd602140e88b7e834f180405f83430c92118414e80950166342c22382770c2a15a40e4411b88c207643258661091a0244099811b1a15068e0d181a5034e0192167c43905e10b361d883bd04a50b2e1978ce2855f0f3400a41c18382003a0f2c1e503f600d2132cb7916f6170c5ad424d893e3502120c6670275044e120811c8147044c051800e821f043c2b6800e84972a44132406d80da0052077c30d0029003e0078d5d01dd01fe30d857100fd03be0078daf01de002a122c46500290216042824b048a0f1412640d181a20aba163c23502ed0b0e2d583a110561c7a068c2c302fa062c068801b00d103460ac80d08587001c14a82c1858e02d215ec0690fce062a068c0290015006e6d78006801b034400d800d0069037e06f87b88483037c120422b81be08aa114c0df0451003e06f800e81df037c07740e981be03a215dc0df132d0ade06f8932810b037c04242b381be24e2014c0df00510ac606f8422855f037c44142ad81be1e62155c0df06f5037606f80dc8553037c3a742a781be339a14fc0df18d50a7606f8d8a852f037c2b341cd81be073214ac0df100d0a0606f87ac8397037c0e541c781be071a0e7c0df039d09ae06f89d884a7037c4e7424f81be24b2126c0df13a9092e06f89d2848b037c43d423d81be277a117c0df13c5087606f88de8433037c497421181be2792106c0df0ff5081606f88dc83bb037c471419b81be1f7a0b1c0df0fb5054e06f89908293037c464413d81be1f7209dc0df0cf1048606f891c823b037c458410d81be27ca058c0df13e100ee06f899c803703442d7823d042a003406880bf0b5e0f4c0ec803b045e006c06980b0801b0f4c08685dd0bae0524069800c821b19c42f44053876e014a084c3fb027a30aa083c107169e09ac585410784d2099c58a403f96da00fc12e8b50807f097c0018b170b0a158c01f8023023e094c5b240ff867a005207bc0df132503d603e801481d7037c6d780010cf2057a061c18109460bbc0cd841d084a1d2426540b597ea0a34335851d020d013614781aa801b037c33880f70211002e06f899b01be202c15c80b500aa082c2d8824d009a18dc70a8b3301860034071800b0431013606f82b901d627cc05a88850422082c125824d00aa16c4026880b13ee18c40d481ff001a24dc0bf80ff13c2038c6bf82e901ea002c6e989d70432239c00f8605021a0a3c00086f281ff16dc0a9806103c200d207ac5a30466096205ac0df0572082c125880b0446032c12780b503c20832026c0df01d627cc07a89ef126e128c02686790c6e0af470a859913c20eb4267871d183a059c2d38222809b037c15c880b01d627cc07a8055090e081451e893713de16c410880bb0f6a239c09d8387051e22140e684370c2e01341e28b7f071e3032075c0df101603c203fc5f900fd01465fa84af0cd604846e0404785720842020c66b00a1005606f80471396047443c80eb139a182c0b1892b030201044c78055057205340ff8499002a271456482bf05aa0a1c4e0809901fe087200ac0df008e03ac4c782b903fe1264105824d049618c400681c3139201540b1892b0082119c08e8879030227344e584af0fe60054000802700460184012851500fe15bc2fc85990b660a7406082e910e2066c3a88511050e0a0434f416381be06a44c7411d81be058c08e892a82c7037c4e5804703ba010208ec0df008e34f44c740eb9aba011e06f898f01be))) (q (ReplayFast.packedGroup 6 0x12c15d835b000e030404d81b70242182c0a6813d08ce12fc0098e0d040207e4092853303a635c4061812f02be379c26c82a1034203dc05480ef006e08da061c7010bfe0a4a060c53d0a860a3c07a82008137052402582bb0c16020406f800708ce004c04d828704be09843e280f508b201a42a180f70c36227c3a9875f02a5026e02582bb029212bc003846715921c04000828f0f8a03d42a18b690a3235c2040c14900960aec09e81ab026a0a1c5648700809b0524025804d0575012e0a48013098e012c0178105051e32f47268172809700bc6d7800b098e0484009810502c6066c01d860b00b203d420283c116ae0a8438e87210aea19546dd8c1d0eca1bc4329847d08de1564314819d0d660c943e7864d000e012c0088b5480a30c1c1d484590f4100fe06880cf021d00960a482bb005e026c09081cb013201443da4013807e0204012810f02160aec0058097073a329c38f8bff0192048409e8cc10e0200046d780130c5a057c0308d04804b042c15d800b08aa02646d7803b013600943c3409b805e026c09040818102033c09080d301ee02ec005810b057600fc38d8aa10e3a109460e81671a7e067c0a982a10156003c1ce80e901861664654829e8103042c15d80cf0242034c07b80cb018e02ec01f80d90016020438d8aa10e3a1c8421281670e2e34fc0a9810d018204b4380410d88c6314c2fc8282810304f4092808101831c6c55087010e3a10940b38d3f0182054a085c10d00be0354003810b001504360e08cd6821707042338c89095e00ec26e806901ba03da05ec0ab0179030655180c10bf20b8410b4109819e06ba004c36306c2143c16c8008820f017c26e40518176043a00dc727000a22e2003c01b052a05f4028800681cb03943d540e381ca038a082c0e50399040e07281c6801f045c00740eb822a003a03dc07b001d02ae055800e81d30f8c00740e787c2003a06ec3d5001d036e082800e81b3040c00740d587d6003a069c0d3001d033e067800e81a306ec00740cb8196003a050c0a1001d029e053800e819306cc00740c7818e003a060c44b049900a6017802880e309cc03840bd838a168200ac341002902d619c8014812b0cec00a409385ea0052047c2ed002902361958014810f0ca400a407b80f6005203ac075002902162a4801480ff0bcc00a4079873e01e2034c3a90179006e068801b052a001c0868069016a0a8415e4069831601a403f871d183a001c3158d510182385411e407f819205e2031c0d91b9d00a60318181098e12cc31882d3004e087c15c81ff1c66126407880770396002c09d871b0052084c0ad871d010a185c60e808d07e60fdc6e685b70735018e10f828101e20ae414084c700ee044c2638063035901de318802701d5018e2fc83b30015017e00a83e7001d015e30583070a86116413686f50e0a1c5c313807e80870f9400a403f80ee003a01bc353010100d6313820880330f6400a4013827616f4001801b002603c427487008027006c00180f10002118c259801b0022000c01280190bf2372464e864b002602442938086804b1d6c392871a8033006400084b307f6006c008800308aa065c38d871d0e3e00ec60e86ab083e1e1c1438d8301320aac10180bf0026074c3a68767012210f40cf809501761d8404040198cd2006a002c043004a351c61681d90032015402f8005091e063c05280b30621006601b8025006a351c0f98c2d08c20c6400e8019098a10ec0e5834114ce295452f8a37053a075400885db0d9e298453187150889006601280351a8e010c2938d7303e630b4230810903b2007402b86610c020064048827700c2023c01f82b500c610a4118403f803a076402181091a8e30b42938d73006a00940f980370032024402b866104ee1804030808f02be002c23082e1012611041868329046202645e6803f004600a406a82b70226093c10c845709420b0a06ac1871726159413785e50481024e2308341088e0aa41f4853f0461023e221815701b500666a380430a4e35cc02b8661004a07cc01a8c2d08c204240ec801d061e1ccc16480e71a1608ac059827502ae054406a810f0032024c047822081ab07ac2148238806f009401a8d470086149c6b981f3185a118408481d9003a12fc01b80570cc2035418780e71a1608ac06e815702a2190400c40d58c02042c13b40579a8e010c2938d73006a30b4230810903b219742b1858501d2342c048850300ad00de01a8d47185a118402185271ae604240ec803702be1d5426f80e7045100de00e85271a8e30b40218d73006a00940f9803703da0a345d08c9b097e11840058007007e09fc52287330056110c2dd8251050a0a8454b81210fce052201fc53f0c7218f463e4037897e11840ec84410c2e291401f4025806a351c61684610086149c6b9810903b2007406a853d06620cac08385f90c02153c2a48061004a06fc0af829d022207ac08d84470c0e051c091817f09321b842b785990cb604ec125827b006e0a8400580070b6601f420d8751183a059c3b2865704d608bc1598347074638441c14123803a07640218c2d01aa041c2a785491a8e18042938025037e057c08881eb1ae6046c084829d179a19742b2823b1a8e30b4230832b02120a7422383310086076414b82790496048c0118063020633ba0a3c1470e5209e414d4147814a) (q (ReplayFast.packedGroup 6 0x1904107402d825a0054257802b026e2ae2015c1c10d25003600681a9049e060416a800a801b18c400a84af0022001c015800b09da330438786fb0022001c0cc83bd025a11d400a84bf057e05fc23d836105c200b45208aaf001a12743328354805b005412284bf09b22acc52181370cca05b424e809501de0d52015c3bd0bf200542578d990ae2002c096844f0e960afa014c1c30011003e33280391b0d003600682af000e0ef40074023802a002c233897b00d209aa00ac0231b5e0052011c0150046129c001800b005202c4305812d0bfe046400480f10182001a014c0290045005600a802303ba00a65e9871f17fe33040054023804600540ee822700520022011c023042200ac004809f00ed00ae0118009013e03c2012c1c50156083a011c009005201cc10680f0802b002400a80290016056472880ae8023004402280f10011005600a82b7003306a400440158012004e11180bb040e002a007c00f002605dc0118b4c801f004c5ac801503da2b04007808303ea2d4c6e38b76802b2d6c0098b5916f200540fa8b5316ee00940f7401580262d645448b530092075a009c0150032028c00782350025006600a8b4d1582028c00782c700322dec5a986bf0a5e19ea00cc02d16ee09740fb8b668027079c0fa8012802b2d6c0f48015046a2dec00c8b530a5e03f2011c25504ce09745b08b1104862d9a00ac08b03b6296c52e8015006607ac5a6826904aa099c12e8b7d16c22c445b3811f04e6008c09c840d009d003e079800e804b173c3b9401984ca17ec5af85cf170d00560a780ea802700ac2f280068013002409380128013002415d802f0242128c009845702b2031401240098096010401a80f701de00dc12280190076002c3058009002636ac093870102ba1a2c3ae8051016a0054047801c8097002c1448012806b002c0098289009600dc01a8041048a0064664803b0016182c009845d001212ec029804d01a201ec09080b9002a050c2e8830502ca28e4630404d806e00d4020824500323324009800b08ba002401d813d02b2040c1d88155058a02e4036807500ca02ec3db87510d3a18940264053806a00dc01d859f0082091400c8cc90016182c009845d0012188c33f87510eb604840b387650d0a034426b816507621f4a025c53d006a00dc01d859f0016182c009845d0012056402887510eb6059c3b2868509ae195c23c82a100fa059433f813f084a048402583b10705014629e80370076002c305801308ba0a24311401980321a743a88041055e03dc009800b08ba00d401b800900760564312807d009b1c0420f8c6502b9006601b803b0082017c15780f7006a00640a9859f073a091425f813d02ce18343db8359186a0a8405d8121060a320c68682cf02aa13646d080b7088d010601a8041009a054c1da8050809b013401b803b006a0024005801308ba1e3c07b834b017901460208037007600d400580130c16014460a875905123212028c0350016150c004801308ba0c9c170804d006e00ec305815900a2054c1c587011b4a322c2fc812500fa1882028c0ab0255013601a800b006e00ec1ce80e701ba054c07b859f068e015a020c035001600dc01d860b00260a24181403f848a041a004c0090e0200dc01d800b0c1636ac009400980b204f4009800902a6010407380ab001600fc04b81210176081a020c45f0956016402e8019011e1c9c07f8085038a359c13b4009801600d401b803b0c16004c22e845f0956100c0b18159095201046458727024a17e403e827d1bb2187c09f8145028204843a986ab0df20b1402583bd00ba016c04e8cb308f60614004404b81a20422020c357000a12a401b803b00b204f4009804b03ca013407b80dd01a62a4404b80d10132029c050812101be02cc34d8277147604940ca86ad00820a1c0fc404d86ae001402c81e505c200d401b803b08be12ac25f813d00a201fc1fd81fd03f202340428101034e09dc03380910bed012e1708035006e00ec1ab85bd027a066c0b1801302b20ef402e807f0126012c07b82ad0d5e186437b86f902ce183466882b10e8a30d415180ed0c52175418485730db9012e22f84ab07f6016425f82af01de2a4400a8103010a0384048806f00872f346c34035800e19c40058013000e01343aa804308b6012c02e8159054e003407b821502a60e94254809d151e0b846458125006a1a5435480fb196602ec0c44035809a001c3aa8043042a054c00680f7006e00ec01a81670eca11ac6b680bb0b320644661404d800e08540a9804b00261c043388053048a010c26d404b800e003407b821502a6004c06a804b0e0204a43388079048a136a025c00701aa0f6a020c45d0e2e1a8420f8c6519b500de09e82c08027012c15d8037007604f400980f7095e19ac2dc80628027052402582bb009a04840208153006e00ec009828d0ae2035a020c04b057600dc020803a806f002c0a4804b0576182c01b8215001a00d40a980f700d61c041fc809b036e020204dc1490952004c09080df036101ae0a4804b057604f4009823300d6048201bc1490c16001c04d80c1018600dc0a4804b0576001c060816d19160074054808e8187096406140a9800e052400983c308b205b402c804b057604f42338001193a322c2f0815f0bf219040bd801d0f661364165802b0b6603da01bc149051e) (ReplayFast.packedGroup 5 0x2401680010006015400f888f0521000e000800304260022001c005002a00040e2863d000e00240018c8b06da083a001c3fb002a000425684bf000a18f400180070012335426c81c5041e095c0568659051e098a003c001038a001c3d882570011001e00a8a9100120054001800105f2001420781c508be0fec25684bf004a06a402a8103017e0da424e869f01490016000801f0011000600a800d0002002431880550042001c14c8da5000a05da003c001001206a400a800d000618c4255845f190e3664626810303f605ea000c0090002005400684ab0386001c005820503822a4401f80dd0045002e00081a90026093a000c001001600243188015001a12ac22f800300aa05dc2f3800519161614099811f01f1002e0058001002a0034255845f000615f40048631004e004401f800f0dfe005c64580550da203e2008c00901b2088a005c00b004218c4004400b800200640058001002a003454882af0012004455885630b0a30e407182228023003400a821d035208cc08e400b8022001c04e8001001a002c2a18019001218c40138ac31ae214c402340198032040a000c015000200a40034001801a0054000801b01ba0704548401b8002003404e83bd003600243188027003a190400486310042083a00ec00d002a007401782af1521006e00a800d000606e40c6400180560b3404e801b003a0024318805500420a6400a800d0c02180c25580030002056a010c015001a12ac22f83fb097e15f4021401d801a005451d8da5026205bc00280090c62313401884d90491006e01585bd002a0034255845f07f612fc54880e5001200cc51d8da5003a00140438021088e01c400d402182d60082019c631001a005469784ab08be000c320803319160074002809302ea052c0444033801a005469786410c6204c41078031802a003425583fb097e010a015c015001a12ac01581c1152200fc004863100aa009c0178641041e036c2d8402f9476369409886fe801f005400684ab08be31f4099828b191500360088073001a064c04c80090022001c23a8003002a003c04e80cd035209ac127800b0bfe182c152811901820812007c6310006015415c85b102ee0a6c06581e101490036006800e8047008c129400f80220054004863100e6002c2ff8259095e192c001823f001e018409b8529156e2c8401e81ed03d22cf458e8b250a2600c2007c003016e0e1a006c009002201cc00a84af001a00bc0fd81df0c8207b4007802b026e00ca007c00d005e07b432081df03f6003c019cb1f0b1a06d2017c015095e015410d802d8572082a006c00d005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23411 : (runProg 6 (evenMask 217) (s23411,get4 s23411 0) p23411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h26 h30 h64 h78 h84 h87 h88 h90 h91 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u30 (R u26 (R u14 Z1525 14) 26) 30)
  have u32 := (R u30 (R u26 (R u14 Z1531 14) 26) 30)
  have u22 := (R u30 (R u26 (R u14 Z1536 14) 26) 30)
  have u62 := (R u30 (R u26 (R u14 Z1538 14) 26) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4570 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u88 88),(R Z5793 u124 124),(R (R u84 (R Z1040 u83 83) 84) u88 88),(R (R u84 (R Z1040 u83 83) 84) u88 88)⟩,(R u109 (R u107 Z2141 107) 109),(R u126 Z2978 126)⟩,⟨⟨(R u1 Z195 1),(R Z4863 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 (R Z1410 u83 83) 91),Z6742,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,(R u109 Z2313 109),Z3325⟩,⟨⟨Z380,Z5050,Z380,Z380⟩,⟨Z1781,(R Z7115 u88 88),Z1781,Z1781⟩,(R u113 Z2517 113),Z3683⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5496 u22 22) u124 124),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z2006,(R Z7388 u16 16),Z2006,Z2006⟩,(R u126 Z2769 126),Z4020⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4636,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1131,(R Z5844 u124 124),Z1131,Z1131⟩,(R u43 Z2218 43),Z3076⟩,⟨⟨Z276,(R Z4891 u124 124),Z276,Z276⟩,⟨Z1572,Z6871,Z1572,Z1572⟩,(R u45 Z2331 45),Z3434⟩,⟨⟨(R u65 Z449 65),(R Z5262 u29 29),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1859,(R Z7213 u83 83),Z1859,Z1859⟩,(R u113 Z2555 113),Z3760⟩,⟨⟨(R Z749 u16 16),(R Z5720 u29 29),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2051,(R (R Z7651 u64 64) u88 88),Z2051,Z2051⟩,(R Z2810 u23 23),Z4104⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4728 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),(R Z6038 u16 16),(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,(R u107 Z2238 107),(R u126 Z3195 126)⟩,⟨⟨Z309,(R Z4961 u22 22),Z309,Z309⟩,⟨(R u87 Z1613 87),(R Z6926 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3489⟩,⟨⟨(R u43 Z516 43),(R Z5295 u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1888,Z7281,Z1888,Z1888⟩,Z2642,Z3818⟩,⟨⟨Z821,(R Z5753 u32 32),Z821,Z821⟩,⟨Z2067,(R Z7842 u64 64),Z2067,Z2067⟩,Z2843,Z4250⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4806 u22 22),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R Z6280 u16 16),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,(R u107 Z2270 107),Z3260⟩,⟨⟨(R u87 Z346 87),(R Z5015 u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1731,(R Z7026 u64 64),Z1731,Z1731⟩,Z2485,Z3612⟩,⟨⟨(R Z588 u16 16),(R (R Z5464 u22 22) u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1965,(R Z7347 u16 16),Z1965,Z1965⟩,(R u113 Z2713 113),Z3868⟩,⟨⟨(R u84 Z921 84),(R (R Z5771 u32 32) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,Z2090,Z2883,(R (R Z4516 u29 29) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4576 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5807,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z2177,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z225 65),Z4868,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1429 26),(R Z6773 u16 16),(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u109 Z2317 109),Z3337⟩,⟨⟨Z388,(R (R Z5211 u22 22) u29 29),Z388,Z388⟩,⟨(R u43 Z1801 43),(R Z7171 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2521 113),Z3707⟩,⟨⟨(R u109 Z659 109),(R Z5502 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2021,(R (R Z7396 u16 16) u64 64),Z2021,Z2021⟩,(R u126 Z2774 126),(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4664 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),(R Z5857 u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2225 43),(R u45 Z3117 45)⟩,⟨⟨Z286,Z4897,Z286,Z286⟩,⟨(R u87 Z1600 87),(R Z6889 u88 88),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 (R u14 Z2338 14) 45),Z3451⟩,⟨⟨(R u14 Z472 14),(R Z5267 u29 29),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1864,(R (R Z7237 u64 64) u88 88),Z1864,Z1864⟩,Z2575,Z3764⟩,⟨⟨Z772,(R Z5731 u29 29),Z772,Z772⟩,⟨Z2055,(R Z7678 u88 88),Z2055,Z2055⟩,Z2819,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4744,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1227 u20 20) u22 22) u32 32),(R Z6168 u64 64),(R (R (R Z1227 u20 20) u22 22) u32 32),(R (R (R Z1227 u20 20) u22 22) u32 32)⟩,Z2242,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z331,(R (R Z5002 u29 29) u32 32),Z331,Z331⟩,⟨(R u91 Z1617 91),(R Z6945 u64 64),(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R Z2456 u64 64),Z3500⟩,⟨⟨(R u107 Z545 107),Z5303,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u45 Z1904 45),(R Z7296 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u84 Z2664 84),Z3830⟩,⟨⟨(R Z825 u78 78),(R Z5757 u32 32),(R Z825 u78 78),(R Z825 u78 78)⟩,Z2077,Z2850,(R (R Z4330 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4810 u22 22) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z6348 u64 64),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,(R u107 Z2277 107),(R u126 Z3292 126)⟩,⟨⟨Z356,(R Z5020 u32 32),Z356,Z356⟩,⟨Z1755,(R Z7036 u64 64),Z1755,Z1755⟩,(R u49 Z2505 49),Z3641⟩,⟨⟨Z592,(R (R Z5468 u22 22) u32 32),Z592,Z592⟩,⟨Z1976,(R Z7357 u16 16),Z1976,Z1976⟩,(R u113 Z2720 113),Z3883⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R (R Z5776 u32 32) u124 124),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,Z2094,(R Z2891 u88 88),(R Z4532 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4588 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1072 87),Z5823,(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2202,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u65 Z232 65),(R Z4873 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1456 84),(R Z6800 u83 83),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u109 Z2322 109),Z3357⟩,⟨⟨(R Z402 u88 88),(R Z5215 u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u107 Z1819 107),(R Z7182 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2529 49),Z3715⟩,⟨⟨(R Z665 u78 78),(R (R Z5709 u29 29) u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2038,Z7451,Z2038,Z2038⟩,(R u126 Z2778 126),(R Z4078 u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1188 87),Z5865,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2229 107),(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z295 u78 78),(R Z4927 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1604 91),Z6907,(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u109 Z2360 109),Z3458⟩,⟨⟨Z500,(R Z5271 u32 32),Z500,Z500⟩,⟨Z1875,Z7251,Z1875,Z1875⟩,(R u113 Z2602 113),Z3773⟩,⟨⟨Z776,(R (R Z5740 u29 29) u124 124),Z776,Z776⟩,⟨Z2059,Z7818,Z2059,Z2059⟩,(R u87 Z2828 87),Z4220⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4769 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1305 u90 90),Z6226,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2246 43),(R Z3232 u64 64)⟩,⟨⟨Z335,(R Z5006 u29 29),Z335,Z335⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z6979 u88 88),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,(R (R Z2460 u16 16) u64 64),Z3517⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z5311 u124 124),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u109 Z1930 109),(R (R Z7306 u16 16) u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2675 u124 124),Z3858⟩,⟨⟨(R Z829 u78 78),(R Z5762 u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2082,Z2859,(R Z4345 u22 22)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4853 u29 29),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u91 Z1389 91),Z6562,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u45 Z2301 45),(R u126 Z3304 126)⟩,⟨⟨Z363,Z5036,Z363,Z363⟩,⟨Z1770,(R Z7063 u16 16),Z1770,Z1770⟩,(R u113 Z2509 113),Z3654⟩,⟨⟨Z605,(R Z5474 u22 22),Z605,Z605⟩,⟨Z1986,(R Z7378 u16 16),Z1986,Z1986⟩,Z2734,Z3976⟩,⟨⟨(R u84 Z1029 84),(R Z5782 u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2098,(R u113 Z2928 113),(R Z4552 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4612 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1083 87),Z5828,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u43 Z2212 43),Z3067⟩,⟨⟨Z247,Z4884,Z247,Z247⟩,⟨(R Z1515 u94 94),Z6842,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2326 109),Z3399⟩,⟨⟨Z429,(R (R Z5219 u22 22) u124 124),Z429,Z429⟩,⟨Z1837,Z7191,Z1837,Z1837⟩,(R u113 Z2551 113),Z3735⟩,⟨⟨Z741,(R (R Z5713 u29 29) u32 32),Z741,Z741⟩,⟨Z2047,(R (R Z7506 u83 83) u88 88),Z2047,Z2047⟩,Z2787,Z4088⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4700 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R Z5981 u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,(R u107 Z2234 107),(R u109 Z3150 109)⟩,⟨⟨(R Z299 u78 78),(R Z4957 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6916 u64 64),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R u45 (R u43 Z2393 43) 45),Z3464⟩,⟨⟨(R Z509 u90 90),(R Z5276 u32 32),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1884,(R Z7256 u64 64),Z1884,Z1884⟩,(R u113 Z2613 113),Z3810⟩,⟨⟨Z811,(R Z5746 u29 29),Z811,Z811⟩,⟨Z2063,Z7834,Z2063,Z2063⟩,(R u87 Z2833 87),Z4232⟩⟩,⟨⟨⟨Z141,(R Z4781 u124 124),Z141,Z141⟩,⟨(R u30 (R u26 Z1314 26) 30),(R Z6269 u16 16),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,(R u43 Z2250 43),Z3237⟩,⟨⟨(R u87 Z342 87),(R Z5011 u29 29),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7021 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2481,Z3546⟩,⟨⟨Z565,(R (R Z5459 u22 22) u29 29),Z565,Z565⟩,⟨Z1950,(R Z7326 u16 16),Z1950,Z1950⟩,(R u49 Z2692 49),Z3862⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5767 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2086,Z2871,(R (R Z4360 u22 22) u124 124)⟩⟩,⟨⟨⟨Z185,(R Z4859 u32 32),Z185,Z185⟩,⟨(R u91 Z1399 91),(R Z6708 u64 64),(R u91 Z1399 91),(R u91 Z1399 91)⟩,(R u45 Z2309 45),(R Z3315 u124 124)⟩,⟨⟨Z372,(R Z5044 u124 124),Z372,Z372⟩,⟨Z1775,(R (R Z7094 u64 64) u83 83),Z1775,Z1775⟩,(R u113 Z2513 113),Z3672⟩,⟨⟨Z615,(R Z5488 u22 22),Z615,Z615⟩,⟨Z1993,(R Z7384 u16 16),Z1993,Z1993⟩,(R (R Z2758 u22 22) u62 62),(R Z4008 u29 29)⟩,⟨⟨(R (R u84 (R Z1036 u83 83) 84) u88 88),Z5789,(R (R u84 (R Z1036 u83 83) 84) u88 88),(R (R u84 (R Z1036 u83 83) 84) u88 88)⟩,(R u45 (R u43 Z2103 43) 45),Z2946,(R Z4564 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4571 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5797,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,Z2155,(R u126 Z2989 126)⟩,⟨⟨(R u1 Z200 1),(R Z4864 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u91 (R Z1411 u83 83) 91),(R Z6747 u64 64),(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,(R u109 Z2314 109),Z3327⟩,⟨⟨Z381,(R Z5051 u124 124),Z381,Z381⟩,⟨Z1782,Z7160,Z1782,Z1782⟩,(R u113 Z2518 113),Z3684⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z5498 u22 22),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z2017,(R Z7389 u16 16),Z2017,Z2017⟩,Z2770,Z4024⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4640 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,Z5846,Z1140,Z1140⟩,(R u43 Z2222 43),(R Z3077 u64 64)⟩,⟨⟨Z277,Z4893,Z277,Z277⟩,⟨(R (R (R (R Z1593 u23 23) u27 27) u29 29) u32 32),Z6872,(R (R (R (R Z1593 u23 23) u27 27) u29 29) u32 32),(R (R (R (R Z1593 u23 23) u27 27) u29 29) u32 32)⟩,(R u45 (R u14 Z2333 14) 45),Z3436⟩,⟨⟨Z455,(R Z5263 u29 29),Z455,Z455⟩,⟨Z1861,(R (R Z7214 u64 64) u83 83),Z1861,Z1861⟩,(R u113 Z2556 113),Z3761⟩,⟨⟨Z751,(R Z5724 u29 29),Z751,Z751⟩,⟨Z2052,(R Z7673 u88 88),Z2052,Z2052⟩,Z2815,Z4108⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4736 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),Z6078,(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32)⟩,(R u107 Z2239 107),(R u126 Z3205 126)⟩,⟨⟨Z318,(R Z4962 u22 22),Z318,Z318⟩,⟨Z1614,(R Z6927 u16 16),Z1614,Z1614⟩,(R u109 (R u107 Z2420 107) 109),Z3491⟩,⟨⟨(R u43 Z519 43),Z5298,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1889,(R Z7282 u64 64),Z1889,Z1889⟩,Z2645,Z3825⟩,⟨⟨Z822,(R Z5754 u32 32),Z822,Z822⟩,⟨Z2068,Z7843,Z2068,Z2068⟩,Z2844,Z4252⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4807 u22 22),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 Z1322 26),(R Z6284 u16 16),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u107 Z2272 107),Z3261⟩,⟨⟨Z348,(R Z5016 u32 32),Z348,Z348⟩,⟨Z1742,(R Z7030 u64 64),Z1742,Z1742⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨Z589,(R (R Z5465 u22 22) u32 32),Z589,Z589⟩,⟨Z1967,(R Z7351 u16 16),Z1967,Z1967⟩,(R u113 Z2714 113),Z3875⟩,⟨⟨(R u84 Z922 84),(R Z5773 u32 32),(R u84 Z922 84),(R u84 Z922 84)⟩,Z2091,(R Z2888 u88 88),(R Z4520 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4578 u32 32) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5811 u124 124),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,Z2178,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z226 65),Z4869,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 (R u84 Z1444 84) 91),(R Z6776 u16 16),(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,(R u109 Z2319 109),Z3339⟩,⟨⟨Z390,(R (R Z5212 u22 22) u32 32),Z390,Z390⟩,⟨Z1807,(R Z7173 u16 16),Z1807,Z1807⟩,(R u49 Z2523 49),Z3708⟩,⟨⟨(R u109 Z660 109),(R (R Z5503 u22 22) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2022,Z7434,Z2022,Z2022⟩,(R u126 Z2775 126),Z4048⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4672,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5859,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u107 Z2226 107),(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z289,(R Z4902 u124 124),Z289,Z289⟩,⟨Z1601,Z6895,Z1601,Z1601⟩,(R u109 Z2356 109),Z3452⟩,⟨⟨(R u26 Z475 26),(R Z5268 u32 32),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1866,Z7238,Z1866,Z1866⟩,(R u49 Z2576 49),Z3765⟩,⟨⟨Z773,(R (R Z5735 u29 29) u124 124),Z773,Z773⟩,⟨Z2056,(R Z7679 u88 88),Z2056,Z2056⟩,(R u87 Z2820 87),(R Z4212 u29 29)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4745,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1292 91),Z6194,(R u91 Z1292 91),(R u91 Z1292 91)⟩,(R u43 Z2243 43),(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u87 Z332 87),(R Z5003 u29 29),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1618 87),(R (R Z6958 u64 64) u83 83),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R Z2457 u16 16),Z3501⟩,⟨⟨(R u107 Z547 107),(R Z5304 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u109 Z1918 109),(R Z7297 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u84 Z2667 84),Z3831⟩,⟨⟨(R Z826 u78 78),(R (R Z5758 u32 32) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2078,Z2852,(R (R Z4331 u22 22) u32 32)⟩⟩,⟨⟨⟨Z176,(R Z4812 u22 22),Z176,Z176⟩,⟨(R u30 (R u26 Z1326 26) 30),(R (R Z6400 u64 64) u83 83),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,(R u45 Z2298 45),(R u126 Z3293 126)⟩,⟨⟨Z357,Z5023,Z357,Z357⟩,⟨Z1756,(R (R Z7056 u16 16) u88 88),Z1756,Z1756⟩,(R u113 Z2506 113),Z3649⟩,⟨⟨Z594,(R (R Z5469 u22 22) u32 32),Z594,Z594⟩,⟨Z1981,(R Z7360 u16 16),Z1981,Z1981⟩,(R u113 Z2725 113),Z3884⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5778 u32 32),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,Z2095,(R Z2892 u88 88),(R Z4536 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4592,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5824,Z1076,Z1076⟩,Z2203,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z233 65),Z4876,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1503,Z6812,Z1503,Z1503⟩,(R u109 Z2323 109),Z3373⟩,⟨⟨(R Z403 u88 88),(R Z5216 u22 22),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u107 Z1827 107),(R Z7185 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2532 49),Z3716⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z5710 u29 29) u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z2043,Z7468,Z2043,Z2043⟩,Z2779,(R Z4080 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4684 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1189 87),(R Z5867 u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2230 107),(R u109 Z3143 109)⟩,⟨⟨Z296,(R Z4934 u124 124),Z296,Z296⟩,⟨(R u91 Z1605 91),Z6911,(R u91 Z1605 91),(R u91 Z1605 91)⟩,(R u126 (R u109 Z2361 109) 126),Z3460⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5272 u32 32),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1876,Z7253,Z1876,Z1876⟩,(R u113 Z2603 113),Z3774⟩,⟨⟨Z808,(R Z5742 u29 29),Z808,Z808⟩,⟨Z2060,(R Z7826 u64 64),Z2060,Z2060⟩,(R u87 Z2829 87),Z4224⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4773 u29 29),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R Z6232 u64 64),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,(R u43 Z2247 43),(R Z3234 u64 64)⟩,⟨⟨(R u87 Z336 87),(R Z5007 u29 29),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1673 u88 88) u94 94),Z6995,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,Z2476,Z3519⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5454 u22 22) u29 29) u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 Z1931 109),(R (R Z7314 u16 16) u83 83),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2681,Z3859⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5763 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2083,(R Z2861 u64 64),(R Z4347 u22 22)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4855 u29 29),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u91 Z1390 91),(R Z6652 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u45 Z2306 45),(R u126 Z3305 126)⟩,⟨⟨Z365,(R Z5039 u124 124),Z365,Z365⟩,⟨Z1771,(R Z7065 u16 16),Z1771,Z1771⟩,(R u113 Z2510 113),Z3656⟩,⟨⟨Z612,(R Z5475 u22 22),Z612,Z612⟩,⟨Z1988,(R Z7380 u16 16),Z1988,Z1988⟩,Z2737,Z3984⟩,⟨⟨(R u84 Z1030 84),(R (R Z5783 u32 32) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2099,(R u113 Z2934 113),(R Z4554 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R Z5829 u124 124),Z1093,Z1093⟩,(R u43 Z2213 43),(R Z3073 u64 64)⟩,⟨⟨(R u14 Z256 14),Z4885,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1516 u94 94),Z6863,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2327 109),Z3401⟩,⟨⟨(R u65 Z434 65),(R Z5221 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1850,Z7192,Z1850,Z1850⟩,(R u113 Z2552 113),Z3756⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5714 u29 29) u32 32) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2048,(R (R Z7507 u83 83) u88 88),Z2048,Z2048⟩,Z2789,Z4096⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),Z6006,(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,(R u107 Z2235 107),(R u109 Z3151 109)⟩,⟨⟨Z300,(R Z4958 u22 22),Z300,Z300⟩,⟨(R u91 Z1610 91),(R Z6917 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u45 (R u43 Z2394 43) 45),Z3465⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5286,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1885,Z7272,Z1885,Z1885⟩,(R Z2626 u83 83),Z3811⟩,⟨⟨Z812,(R (R Z5747 u29 29) u124 124),Z812,Z812⟩,⟨Z2064,(R Z7836 u64 64),Z2064,Z2064⟩,Z2834,Z4236⟩⟩,⟨⟨⟨Z152,(R (R Z4802 u22 22) u29 29),Z152,Z152⟩,⟨(R u26 Z1315 26),(R Z6270 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u43 Z2251 43),Z3242⟩,⟨⟨(R u87 Z343 87),(R Z5012 u32 32),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7022,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2482,Z3550⟩,⟨⟨Z573,(R (R Z5460 u22 22) u29 29),Z573,Z573⟩,⟨Z1956,(R (R Z7337 u16 16) u88 88),Z1956,Z1956⟩,(R u49 Z2694 49),Z3863⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5768 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2087,Z2874,(R (R Z4513 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4860 u32 32),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u91 (R Z1407 u83 83) 91),(R Z6715 u16 16),(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,(R u45 Z2310 45),Z3318⟩,⟨⟨(R Z375 u16 16),Z5046,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1778,(R Z7112 u88 88),Z1778,Z1778⟩,(R u113 Z2514 113),Z3675⟩,⟨⟨Z616,(R Z5489 u22 22),Z616,Z616⟩,⟨Z1994,(R Z7385 u16 16),Z1994,Z1994⟩,(R (R Z2760 u22 22) u62 62),(R Z4010 u32 32)⟩,⟨⟨(R (R u84 (R Z1037 u83 83) 84) u88 88),Z5790,(R (R u84 (R Z1037 u83 83) 84) u88 88),(R (R u84 (R Z1037 u83 83) 84) u88 88)⟩,(R u109 (R u107 Z2129 107) 109),(R u26 Z2950 26),(R Z4566 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4572 u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5798,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,Z2175,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u1 Z206 1),(R (R Z4865 u32 32) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z6758,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,(R u109 Z2315 109),Z3328⟩,⟨⟨Z383,Z5053,Z383,Z383⟩,⟨Z1784,(R Z7166 u64 64),Z1784,Z1784⟩,(R u113 Z2519 113),Z3686⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z5499 u22 22),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z2018,(R (R Z7391 u16 16) u64 64),Z2018,Z2018⟩,(R u126 Z2771 126),Z4032⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5853,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u43 Z2223 43),(R Z3078 u64 64)⟩,⟨⟨Z283,Z4894,Z283,Z283⟩,⟨(R (R (R (R Z1594 u23 23) u27 27) u29 29) u32 32),(R Z6873 u64 64),(R (R (R (R Z1594 u23 23) u27 27) u29 29) u32 32),(R (R (R (R Z1594 u23 23) u27 27) u29 29) u32 32)⟩,(R u45 Z2334 45),Z3437⟩,⟨⟨Z459,(R Z5264 u29 29),Z459,Z459⟩,⟨Z1862,Z7225,Z1862,Z1862⟩,(R u113 Z2557 113),Z3762⟩,⟨⟨Z752,(R Z5726 u29 29),Z752,Z752⟩,⟨Z2053,(R Z7674 u88 88),Z2053,Z2053⟩,(R u87 Z2817 87),(R Z4112 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z4740 u29 29),Z87,Z87⟩,⟨(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R Z6097 u64 64),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32)⟩,(R u107 Z2240 107),(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z328,(R (R Z4963 u22 22) u124 124),Z328,Z328⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6931 u16 16) u64 64),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u109 (R u107 Z2421 107) 109),Z3496⟩,⟨⟨(R u43 Z521 43),Z5299,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1890,(R Z7286 u64 64),Z1890,Z1890⟩,(R Z2651 u20 20),Z3827⟩,⟨⟨Z823,(R Z5755 u32 32),Z823,Z823⟩,⟨Z2069,(R Z7847 u64 64),Z2069,Z2069⟩,Z2846,(R (R Z4328 u22 22) u29 29)⟩⟩,⟨⟨⟨Z172,(R Z4808 u22 22),Z172,Z172⟩,⟨(R u26 Z1323 26),(R (R Z6289 u16 16) u64 64),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u107 Z2273 107),Z3262⟩,⟨⟨Z353,(R Z5017 u32 32),Z353,Z353⟩,⟨Z1743,(R Z7033 u64 64),Z1743,Z1743⟩,(R u49 Z2491 49),Z3620⟩,⟨⟨(R Z590 u16 16),(R (R Z5466 u22 22) u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1973,(R (R Z7352 u16 16) u64 64),Z1973,Z1973⟩,(R u113 Z2718 113),Z3880⟩,⟨⟨(R u84 Z925 84),(R Z5774 u32 32),(R u84 Z925 84),(R u84 Z925 84)⟩,Z2092,(R Z2889 u88 88),(R Z4524 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4580 u32 32) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1070 87),Z5818,(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2197,(R u43 Z3007 43)⟩,⟨⟨(R u65 Z227 65),Z4870,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1445 91),(R (R Z6778 u16 16) u64 64),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u109 Z2320 109),Z3351⟩,⟨⟨Z394,(R Z5213 u22 22),Z394,Z394⟩,⟨(R u107 Z1815 107),(R Z7178 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2526 49),Z3710⟩,⟨⟨(R u109 Z663 109),(R (R Z5507 u22 22) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2025,Z7442,Z2025,Z2025⟩,Z2776,Z4056⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4674,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1146 u94 94),(R Z5861 u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u107 Z2227 107),(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z292,(R Z4922 u22 22),Z292,Z292⟩,⟨Z1602,(R Z6900 u64 64),Z1602,Z1602⟩,(R u109 Z2357 109),Z3454⟩,⟨⟨(R u26 (R u14 Z478 14) 26),(R Z5269 u32 32),(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1867,Z7246,Z1867,Z1867⟩,(R u49 Z2579 49),Z3767⟩,⟨⟨Z774,(R Z5738 u29 29),Z774,Z774⟩,⟨Z2057,(R Z7682 u88 88),Z2057,Z2057⟩,(R u87 Z2822 87),(R Z4214 u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4747,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1293 91),Z6209,(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u43 Z2244 43),(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z333,(R Z5004 u29 29),Z333,Z333⟩,⟨Z1661,(R Z6976 u88 88),Z1661,Z1661⟩,(R (R Z2458 u16 16) u64 64),Z3505⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z5306,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u109 Z1924 109),(R Z7301 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u84 Z2670 84),Z3833⟩,⟨⟨(R Z827 u78 78),(R Z5760 u32 32),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2080,Z2853,(R (R Z4332 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4849 u29 29) u32 32),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u26 Z1327 26),(R Z6448 u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u45 Z2299 45),(R u126 Z3294 126)⟩,⟨⟨Z359,Z5030,Z359,Z359⟩,⟨Z1768,(R Z7061 u16 16),Z1768,Z1768⟩,(R u113 Z2507 113),Z3652⟩,⟨⟨Z602,(R (R (R Z5470 u22 22) u32 32) u124 124),Z602,Z602⟩,⟨Z1982,(R (R Z7361 u16 16) u64 64),Z1982,Z1982⟩,(R u113 Z2726 113),Z3885⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5779 u32 32),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,Z2096,Z2916,(R Z4540 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4600,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,(R Z5825 u124 124),Z1077,Z1077⟩,Z2204,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u65 Z237 65),Z4878,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1513 u94 94),(R Z6823 u88 88),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2324 109),Z3392⟩,⟨⟨(R Z404 u88 88),(R Z5217 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u107 Z1828 107),(R Z7186 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2549 113),Z3719⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5711 u29 29) u32 32),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z2044,Z7469,Z2044,Z2044⟩,(R u126 Z2780 126),(R Z4082 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1190 87),(R Z5870 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2232 107),(R u109 Z3145 109)⟩,⟨⟨(R Z297 u78 78),(R (R Z4955 u22 22) u29 29),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1606 87),Z6914,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u126 (R u109 Z2363 109) 126),Z3462⟩,⟨⟨(R Z507 u78 78),(R Z5273 u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1877,Z7254,Z1877,Z1877⟩,(R u113 Z2604 113),Z3794⟩,⟨⟨Z809,(R Z5743 u29 29),Z809,Z809⟩,⟨Z2061,(R Z7831 u64 64),Z2061,Z2061⟩,(R u87 Z2831 87),Z4228⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4774 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R (R Z6240 u16 16) u83 83),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,(R u43 Z2248 43),(R Z3235 u64 64)⟩,⟨⟨(R u87 Z340 87),(R Z5008 u29 29),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z7000 u64 64),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,Z2479,Z3525⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5457 u22 22) u29 29),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1939,(R (R Z7316 u16 16) u83 83),Z1939,Z1939⟩,(R u49 Z2682 49),Z3860⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5764 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2084,(R Z2864 u64 64),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4856 u29 29) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u91 Z1392 91),(R Z6672 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u45 Z2307 45),(R u126 Z3306 126)⟩,⟨⟨Z366,Z5042,Z366,Z366⟩,⟨Z1772,(R (R Z7067 u16 16) u64 64),Z1772,Z1772⟩,(R u113 Z2511 113),Z3660⟩,⟨⟨Z613,(R Z5476 u22 22),Z613,Z613⟩,⟨Z1990,(R (R Z7382 u16 16) u64 64),Z1990,Z1990⟩,Z2746,(R Z3992 u22 22)⟩,⟨⟨(R u84 Z1031 84),(R Z5785 u32 32),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2100,(R u113 Z2937 113),(R Z4556 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4624,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,(R Z5832 u124 124),Z1127,Z1127⟩,(R u43 Z2214 43),(R Z3074 u64 64)⟩,⟨⟨(R u14 Z262 14),Z4889,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1517 u94 94),Z6869,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2328 109),Z3432⟩,⟨⟨(R u65 Z437 65),(R (R Z5258 u29 29) u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1853,Z7200,Z1853,Z1853⟩,(R u113 Z2553 113),Z3758⟩,⟨⟨(R Z747 u16 16),(R (R Z5716 u29 29) u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2049,(R (R Z7560 u64 64) u83 83),Z2049,Z2049⟩,Z2792,Z4098⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4712 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),Z6008,(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,(R u107 Z2236 107),(R u126 Z3185 126)⟩,⟨⟨Z304,(R Z4959 u22 22),Z304,Z304⟩,⟨(R u91 Z1611 91),(R (R Z6920 u16 16) u88 88),(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u45 (R u43 Z2395 43) 45),Z3467⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z5289 u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1886,Z7276,Z1886,Z1886⟩,Z2628,Z3813⟩,⟨⟨Z813,(R Z5749 u29 29),Z813,Z813⟩,⟨Z2065,Z7837,Z2065,Z2065⟩,Z2840,Z4240⟩⟩,⟨⟨⟨Z159,(R (R Z4803 u22 22) u32 32),Z159,Z159⟩,⟨(R u30 (R u26 Z1318 26) 30),(R Z6272 u16 16),(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,(R u43 Z2252 43),Z3244⟩,⟨⟨Z344,(R Z5013 u32 32),Z344,Z344⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7024,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2483,Z3608⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5461 u22 22) u29 29) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1962,(R (R Z7339 u16 16) u88 88),Z1962,Z1962⟩,(R u113 Z2708 113),Z3864⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5769 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2088,Z2877,(R (R Z4514 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4861 u32 32),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u91 (R Z1408 u83 83) 91),Z6725,(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,(R u45 Z2311 45),Z3320⟩,⟨⟨(R Z377 u16 16),Z5047,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1779,(R Z7113 u88 88),Z1779,Z1779⟩,(R u113 Z2515 113),Z3680⟩,⟨⟨Z617,(R Z5494 u22 22),Z617,Z617⟩,⟨Z1995,(R Z7386 u16 16),Z1995,Z1995⟩,(R u126 Z2762 126),(R Z4012 u32 32)⟩,⟨⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),Z5791,(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,(R u109 (R u107 Z2139 107) 109),(R u26 Z2961 26),(R Z4568 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4574 u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5806,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,Z2176,Z2999⟩,⟨⟨(R u65 Z221 65),(R Z4867 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,(R (R Z6767 u16 16) u88 88),Z1413,Z1413⟩,(R u109 Z2316 109),Z3335⟩,⟨⟨Z384,(R Z5055 u124 124),Z384,Z384⟩,⟨(R u43 Z1789 43),(R Z7169 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2520 113),Z3688⟩,⟨⟨(R u109 Z657 109),(R (R Z5500 u22 22) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2020,(R Z7392 u16 16),Z2020,Z2020⟩,Z2772,Z4036⟩⟩,⟨⟨⟨Z35,Z4656,Z35,Z35⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5854 u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u43 Z2224 43),Z3105⟩,⟨⟨Z285,(R Z4895 u124 124),Z285,Z285⟩,⟨(R u91 Z1599 91),(R Z6885 u16 16),(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u45 (R u14 Z2336 14) 45),Z3439⟩,⟨⟨(R u26 (R u14 Z471 14) 26),(R (R Z5265 u29 29) u124 124),(R u26 (R u14 Z471 14) 26),(R u26 (R u14 Z471 14) 26)⟩,⟨Z1863,(R Z7228 u88 88),Z1863,Z1863⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨Z753,(R (R Z5729 u29 29) u124 124),Z753,Z753⟩,⟨Z2054,(R Z7675 u88 88),Z2054,Z2054⟩,Z2818,Z4120⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4741 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z6100 u64 64),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,(R u107 Z2241 107),(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u87 Z329 87),(R Z4965 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6940,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,Z2435,Z3498⟩,⟨⟨(R u107 Z542 107),(R Z5300 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u45 Z1892 45),(R Z7291 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u84 Z2661 84),Z3829⟩,⟨⟨(R Z824 u78 78),(R Z5756 u32 32),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z2076,(R Z7850 u64 64),Z2076,Z2076⟩,Z2847,(R (R Z4329 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4809 u22 22),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u30 (R u26 Z1324 26) 30),(R (R Z6292 u16 16) u64 64),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,(R u107 Z2275 107),Z3263⟩,⟨⟨Z354,(R (R Z5018 u32 32) u124 124),Z354,Z354⟩,⟨Z1744,(R Z7035 u64 64),Z1744,Z1744⟩,(R u49 Z2495 49),Z3632⟩,⟨⟨(R Z591 u16 16),(R (R Z5467 u22 22) u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1975,(R Z7356 u16 16),Z1975,Z1975⟩,(R u113 Z2719 113),Z3881⟩,⟨⟨(R Z934 u90 90),(R Z5775 u32 32),(R Z934 u90 90),(R Z934 u90 90)⟩,Z2093,(R Z2890 u88 88),(R Z4528 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4586 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1071 87),Z5819,(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2201,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z231 65),Z4872,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u91 (R u84 Z1447 84) 91),Z6787,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,(R u109 Z2321 109),Z3352⟩,⟨⟨(R Z400 u88 88),(R Z5214 u22 22),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u107 Z1818 107),(R Z7181 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2528 49),Z3712⟩,⟨⟨(R u109 Z664 109),(R (R Z5708 u29 29) u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2032,(R Z7443 u64 64),Z2032,Z2032⟩,(R u126 Z2777 126),(R Z4064 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4676,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5863 u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u107 Z2228 107),(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z294 u78 78),(R Z4926 u29 29),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z6901 u16 16),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u126 (R u109 Z2358 109) 126),Z3455⟩,⟨⟨Z489,(R Z5270 u32 32),Z489,Z489⟩,⟨Z1869,(R Z7247 u64 64),Z1869,Z1869⟩,(R u49 Z2588 49),Z3769⟩,⟨⟨Z775,(R Z5739 u29 29),Z775,Z775⟩,⟨Z2058,Z7695,Z2058,Z2058⟩,(R u87 Z2823 87),(R Z4216 u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4748 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1296 91),Z6210,(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u43 Z2245 43),Z3211⟩,⟨⟨(R u87 Z334 87),(R Z5005 u29 29),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1670,(R Z6978 u88 88),Z1670,Z1670⟩,(R (R Z2459 u16 16) u64 64),Z3506⟩,⟨⟨(R u107 Z551 107),(R Z5307 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1925 109),(R Z7305 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u84 Z2673 84),Z3854⟩,⟨⟨Z828,(R Z5761 u32 32),Z828,Z828⟩,Z2081,Z2856,(R Z4340 u22 22)⟩⟩,⟨⟨⟨Z178,(R Z4850 u29 29),Z178,Z178⟩,⟨(R u91 Z1387 91),(R (R Z6492 u64 64) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u45 Z2300 45),Z3300⟩,⟨⟨Z360,(R Z5033 u124 124),Z360,Z360⟩,⟨Z1769,(R Z7062 u16 16),Z1769,Z1769⟩,(R u113 Z2508 113),Z3653⟩,⟨⟨Z603,(R (R Z5472 u22 22) u32 32),Z603,Z603⟩,⟨Z1985,(R Z7377 u16 16),Z1985,Z1985⟩,Z2731,Z3886⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R (R Z5780 u32 32) u124 124),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,Z2097,(R u113 Z2921 113),(R (R Z4544 u29 29) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4608,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1082 87),Z5827,(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2206,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u65 Z239 65),Z4879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1514 u94 94),Z6833,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2325 109),Z3395⟩,⟨⟨(R Z405 u88 88),(R Z5218 u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u107 Z1830 107),(R (R Z7187 u16 16) u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2550 113),Z3733⟩,⟨⟨Z724,(R (R Z5712 u29 29) u32 32),Z724,Z724⟩,⟨Z2046,(R Z7478 u64 64),Z2046,Z2046⟩,Z2783,(R Z4084 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1194 87),(R Z5968 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u107 Z2233 107),(R u109 Z3147 109)⟩,⟨⟨(R Z298 u78 78),(R (R Z4956 u22 22) u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1608,Z6915,Z1608,Z1608⟩,(R u45 (R u43 Z2383 43) 45),Z3463⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z5274 u32 32) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1879,Z7255,Z1879,Z1879⟩,(R u113 Z2612 113),Z3800⟩,⟨⟨Z810,(R (R Z5744 u29 29) u124 124),Z810,Z810⟩,⟨Z2062,Z7833,Z2062,Z2062⟩,(R u87 Z2832 87),Z4230⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4778,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u30 (R u26 Z1313 26) 30),(R Z6249 u16 16),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,(R u43 Z2249 43),(R Z3236 u64 64)⟩,⟨⟨Z341,(R (R Z5009 u29 29) u124 124),Z341,Z341⟩,⟨(R (R Z1677 u88 88) u94 94),Z7016,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,Z2480,Z3545⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5458 u22 22) u29 29),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1943,(R (R (R Z7319 u16 16) u64 64) u83 83),Z1943,Z1943⟩,(R u49 Z2688 49),Z3861⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5765 u32 32) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2085,Z2867,(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4858 u29 29),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u91 Z1393 91),(R Z6688 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u45 Z2308 45),Z3310⟩,⟨⟨Z369,Z5043,Z369,Z369⟩,⟨Z1774,(R Z7090 u83 83),Z1774,Z1774⟩,(R u113 Z2512 113),Z3671⟩,⟨⟨Z614,(R (R Z5485 u22 22) u124 124),Z614,Z614⟩,⟨Z1991,(R Z7383 u16 16),Z1991,Z1991⟩,(R (R Z2756 u22 22) u62 62),(R Z4006 u29 29)⟩,⟨⟨(R u84 Z1035 84),(R (R Z5787 u32 32) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z2101,Z2942,(R Z4560 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5843,Z1128,Z1128⟩,(R u43 Z2217 43),(R Z3075 u64 64)⟩,⟨⟨(R Z270 u22 22),Z4890,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1518,Z6870,Z1518,Z1518⟩,(R u45 Z2330 45),Z3433⟩,⟨⟨(R u65 Z440 65),(R Z5259 u29 29),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1858,(R Z7201 u64 64),Z1858,Z1858⟩,(R u113 Z2554 113),Z3759⟩,⟨⟨(R Z748 u16 16),(R Z5719 u29 29),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2050,(R Z7646 u88 88),Z2050,Z2050⟩,Z2795,Z4100⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4720,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6028 u64 64),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u107 Z2237 107),(R u126 Z3189 126)⟩,⟨⟨Z307,(R Z4960 u22 22),Z307,Z307⟩,⟨(R u87 Z1612 87),(R Z6922 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3488⟩,⟨⟨Z512,Z5293,Z512,Z512⟩,⟨Z1887,Z7280,Z1887,Z1887⟩,Z2633,Z3817⟩,⟨⟨Z820,(R (R Z5751 u29 29) u124 124),Z820,Z820⟩,⟨Z2066,(R Z7841 u64 64),Z2066,Z2066⟩,Z2841,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4804 u22 22),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u30 (R u26 Z1319 26) 30),(R Z6276 u16 16),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,(R u107 Z2269 107),Z3258⟩,⟨⟨(R u87 Z345 87),(R Z5014 u32 32),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7025,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2484,Z3609⟩,⟨⟨(R Z587 u16 16),(R (R Z5463 u22 22) u29 29),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1964,(R (R Z7340 u16 16) u88 88),Z1964,Z1964⟩,(R u113 Z2712 113),Z3866⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5770 u32 32),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,Z2089,Z2880,(R (R Z4515 u29 29) u32 32)⟩⟩,⟨⟨⟨Z189,(R Z4862 u32 32),Z189,Z189⟩,⟨(R u91 Z1409 91),(R Z6732 u16 16),(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u45 Z2312 45),Z3322⟩,⟨⟨(R Z379 u16 16),(R Z5048 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1780,(R Z7114 u88 88),Z1780,Z1780⟩,(R u113 Z2516 113),Z3682⟩,⟨⟨Z618,(R Z5495 u22 22),Z618,Z618⟩,⟨Z1996,(R (R Z7387 u16 16) u64 64),Z1996,Z1996⟩,(R u126 Z2768 126),Z4016⟩,⟨⟨(R u84 (R Z1039 u83 83) 84),Z5792,(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,(R u109 (R u107 Z2140 107) 109),(R u26 Z2962 26),(R Z4569 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23411 ok23411)
