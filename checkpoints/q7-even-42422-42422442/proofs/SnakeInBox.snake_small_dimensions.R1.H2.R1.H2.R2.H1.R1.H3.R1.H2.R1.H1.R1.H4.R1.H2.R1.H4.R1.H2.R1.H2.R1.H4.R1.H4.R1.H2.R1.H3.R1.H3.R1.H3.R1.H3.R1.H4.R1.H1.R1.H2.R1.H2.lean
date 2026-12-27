import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s31643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678910) (lf 8781713142954398154832) (lf 57349)) (node (lf 204817) (lf 112163609403468) (lf 204817) (lf 204817)) (node (lf 138001528610995) (lf 9371810775139363586092) (lf 138001528610995) (lf 138001528610995)) (node (lf 614427) (lf 666609714691473420) (lf 614427) (lf 614427))) (node (node (lf 1188963496839159812) (lf 3162419) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 129204361732267) (lf 7527082309176361648144) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200551866551) (lf 9371783757939645825076) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369543845) (lf 801718803024461838) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 3375473) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 7527055291976643887128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 7822347334334842257472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143362735) (lf 7010528450110397169700) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 117108257235091) (lf 878307490654584856) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 7527082316872943042590) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 130849266360380) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 8781713122063677227050) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 141304291885248) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 1144030866671910996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094124085) (lf 7527082325669036064814) (lf 4094124085) (lf 4094124085)) (node (lf 778319) (lf 747674507984289804) (lf 778319) (lf 778319))) (node (node (lf 13490135177) (lf 3522875) (lf 13490135177) (lf 13490135177)) (node (lf 59926403964965) (lf 7600896307069098344464) (lf 59926403964965) (lf 59926403964965)) (node (lf 4362575921) (lf 9298086853637220974644) (lf 4362575921) (lf 4362575921)) (node (lf 860263) (lf 8781388850795878055956) (lf 860263) (lf 860263))) (node (node (lf 7600842271574581174406) (lf 3391869) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105872015) (lf 7600878297068635340824) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 9371900865823608832078) (lf 44535388872717) (lf 44535388872717)) (node (lf 8657936489) (lf 855774093315112996) (lf 8657936489) (lf 8657936489))) (node (node (lf 10671562903) (lf 927848736225869854) (lf 10671562903) (lf 10671562903)) (node (lf 16443154611) (lf 9297996769550045495326) (lf 16443154611) (lf 16443154611)) (node (lf 1744981) (lf 639585917903945736) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 8781505959779352690736) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 9463472261) (lf 9463472261)) (node (lf 12282290311) (lf 6420178585559972954128) (lf 12282290311) (lf 12282290311)) (node (lf 35738356244527) (lf 7600896323561772761134) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925349) (lf 8707655913298387664908) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 9371864802941729341456) (lf 130304007577771) (lf 130304007577771)) (node (lf 11953940565910645915652) (lf 927851486615552054) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 8707655917696434176020) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 734173610343907344) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477613) (lf 918844285347528728) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323533) (lf 950352989393338382) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 9445795905419894161444) (lf 16443662515) (lf 16443662515))) (node (node (lf 483355) (lf 864790095440904244) (lf 483355) (lf 483355)) (node (lf 12819292339) (lf 9298113863140357341214) (lf 12819292339) (lf 12819292339)) (node (lf 729111) (lf 8707628889501600137224) (lf 729111) (lf 729111)) (node (lf 114852675792889672658419804) (lf 8707718984583891894322) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 15637717129) (lf 900814493138124816) (lf 15637717129) (lf 15637717129)) (node (lf 69823216672815) (lf 9298086850338686091310) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852597349) (lf 8707908114877520871436) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401546) (lf 3424599) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189349391) (lf 9297870665461944008728) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503794375) (lf 1135017069743407162) (lf 15503794375) (lf 15503794375)) (node (lf 139104127393965) (lf 7674728321559367811092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936845489248256136) (lf 109964250185744) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 32439284441139) (lf 7600833264370896437278) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858267791) (lf 1044951123436044330) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664461493) (lf 9445525692740786323498) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 105565331554456) (lf 6863008545114027376684) (lf 105565331554456) (lf 105565331554456)) (node (lf 2023575) (lf 7674701293364533772296) (lf 2023575) (lf 2023575)) (node (lf 115457138711704186634616894) (lf 1071984262045827132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548871) (lf 70927023841345) (lf 9445804952201567518828) (lf 548871)) (node (lf 303139) (lf 139651399835774) (lf 303139) (lf 303139)) (node (lf 138001260109995) (lf 1135017068803883052) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 6272631652368769122316) (lf 2056403) (lf 2056403))) (node (node (lf 10268778631) (lf 3375413) (lf 10268778631) (lf 10268778631)) (node (lf 6862972516324592599178) (lf 9371756716550672252944) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 105015642808479) (lf 7822284277342989189172) (lf 105015642808479) (lf 105015642808479)) (node (lf 7449927719) (lf 1044913185855340558) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124972175) (lf 3506545) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221931) (lf 6862999526919656341528) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663051) (lf 9371900858127027437632) (lf 1663051) (lf 1663051)) (node (lf 1076488969238724782) (lf 8781415881189735350308) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117110136316053) (lf 927848735823216664) (lf 117110136316053) (lf 117110136316053)) (node (lf 29140480991253) (lf 9371756724247253647390) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 5239505895649074839560) (lf 14027448465) (lf 14027448465)) (node (lf 8658002025) (lf 801737494722134064) (lf 8658002025) (lf 8658002025)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 6420151563962208682000) (lf 15369347237) (lf 15369347237)) (node (lf 8389107771) (lf 9371756733043346669614) (lf 8389107771) (lf 8389107771)) (node (lf 17181638864) (lf 765688906493804556) (lf 17181638864) (lf 17181638864))) (node (node (lf 2885787659) (lf 3350935) (lf 2885787659) (lf 2885787659)) (node (lf 33538393350181) (lf 900825488254566416) (lf 33538393350181) (lf 33538393350181)) (node (lf 17248559295) (lf 9372080995515052818484) (lf 17248559295) (lf 17248559295)) (node (lf 128108541542600) (lf 7674593213570546450452) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854093) (lf 3506557) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 7084387477402337886232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 936823494854443016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315529777) (lf 1062939679261163556) (lf 7315529777) (lf 7315529777))) (node (node (lf 12282159251) (lf 1144021518340046878) (lf 12282159251) (lf 12282159251)) (node (lf 12148056213) (lf 7600923336363444011038) (lf 12148056213) (lf 12148056213)) (node (lf 102762089264516544363790356) (lf 6272631650169745866760) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599027) (lf 8781587024572645507120) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 7084261372214724771856) (lf 11879637157) (lf 11879637157)) (node (lf 35738356211743) (lf 900825490267832366) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 801717703512834060) (lf 1925351) (lf 1925351))) (node (node (lf 5167751181) (lf 3359055) (lf 5167751181) (lf 5167751181)) (node (lf 97318390243469) (lf 9371900831738748370960) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111478853765) (lf 9298113876334496874550) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 7674647256766074994708) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015053) (lf 878297594512916496) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702701) (lf 1144024266716463128) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697804) (lf 116008409333780) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007157) (lf 801731997163995174) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 1144021519816441908) (lf 12550660251) (lf 12550660251)) (node (lf 16577454263) (lf 6715398563727063498796) (lf 16577454263) (lf 16577454263)) (node (lf 581655) (lf 7674638242969750470664) (lf 581655) (lf 581655)) (node (lf 114852675792886373586534460) (lf 1071961172301299772) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10134610055) (lf 3227943) (lf 10134610055) (lf 10134610055)) (node (lf 1908873) (lf 9371720687753653223440) (lf 1908873) (lf 1908873)) (node (lf 96114251527134608856825886) (lf 9372080992216517935150) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7315693605) (lf 9445795892225754628108) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 7084324427007554584600) (lf 61026184060967) (lf 61026184060967)) (node (lf 15503777927) (lf 9371873833230728282170) (lf 15503777927) (lf 15503777927)) (node (lf 1135037413930401964) (lf 8560226080294565445652) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 927848735286345744) (lf 10134659219) (lf 10134659219)) (node (lf 102816619602099) (lf 6641611579735509680158) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 1153037514493132842) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513980596) (lf 882798990016872490) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 105014032031895) (lf 109964049014848) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064487979) (lf 9297978762848117375020) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 8707800026287440527368) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985975) (lf 1153051255569743932) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1106053) (lf 1056893) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 1126004372998013082) (lf 9298077842039919706156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056347) (lf 7010501415318493364236) (lf 2056347) (lf 2056347))) (node (node (lf 9731907717) (lf 3522869) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 7527091316375616405520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7084410014100092207262) (lf 927851486481334324) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15638257831) (lf 8781505941087655018510) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198697611) (lf 3375481) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155279) (lf 7600869289869380583448) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 1135019269706186828) (lf 13758980235) (lf 13758980235)) (node (lf 8657952877) (lf 7674638258362913259556) (lf 8657952877) (lf 8657952877))) (node (node (lf 954862087250813074) (lf 1144003925751349272) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325524299813) (lf 7527091324072197799966) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 630578718649188360) (lf 14027399313) (lf 14027399313)) (node (lf 1693418338862825560) (lf 1044931877553012784) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 7084234350616960499728) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 17181638864) (lf 8707628891700623392780) (lf 17181638864) (lf 17181638864))) (node (node (lf 10403029131) (lf 3473729) (lf 10403029131) (lf 10403029131)) (node (lf 59927477755949) (lf 9298023783451228373008) (lf 59927477755949) (lf 59927477755949)) (node (lf 565315) (lf 9371783759039157452854) (lf 565315) (lf 565315)) (node (lf 7449960491) (lf 6494019607249497178132) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473615) (lf 3408255) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 9297996766251510611992) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 950340894631034892) (lf 114912724082885) (lf 114912724082885)) (node (lf 8657707057) (lf 8707718976887310499876) (lf 8657707057) (lf 8657707057))) (node (node (lf 1253401) (lf 810743594935025710) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 918844285750181918) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 972894631594852500) (lf 7231862342004387381256) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816747) (lf 9003074054247129382960) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (node (lf 1368201) (lf 7822131135164449013776) (lf 1368201) (lf 1368201)) (node (lf 69823350956063) (lf 9298023799943902789678) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990891) (lf 1044912086343712780) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3375445) (lf 112711552835723) (lf 112711552835723)) (node (lf 792728653582860428) (lf 6641539518842936737816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7822338331541218279556) (lf 7527136375461634375738) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792233005) (lf 882786895388966932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559503) (lf 837759150552727568) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 9371873814539030609944) (lf 11879702673) (lf 11879702673)) (node (lf 61028331806735) (lf 116009483075620) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566517) (lf 1098969576328626214) (lf 8389566517) (lf 8389566517))) (node (node (lf 221205) (lf 954870335600754742) (lf 221205) (lf 221205)) (node (lf 12282405017) (lf 7600842279266732589100) (lf 12282405017) (lf 12282405017)) (node (lf 1777863) (lf 801715504489578504) (lf 1777863) (lf 1777863)) (node (lf 141304224719085) (lf 1062957271447273532) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 13356032135) (lf 13356032135)) (node (lf 32438747488267) (lf 900815592649768976) (lf 32438747488267) (lf 32438747488267)) (node (lf 106115691372719) (lf 7600878312461798129716) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906709733) (lf 738668408241160206) (lf 15906709733) (lf 15906709733))) (node (node (lf 43433863667727) (lf 3228003) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810471) (lf 7822194189957278826520) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 927851487286640704) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735119) (lf 9445795896623801139220) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 1135014318145765392) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 900815593589293086) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416623758) (lf 97862105399346) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135041811574325428) (lf 1071950177185005610) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 104464276209806) (lf 927847087293972544) (lf 104464276209806) (lf 104464276209806)) (node (lf 94902964506261946789871642) (lf 7600896322462261133356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368537) (lf 6051171644292049518604) (lf 14564368537) (lf 14564368537)) (node (lf 141304358953151) (lf 8707908142365311565886) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1597573) (lf 17249067261) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1144027568137027662) (lf 1351717) (lf 1351717)) (node (lf 35738222026797) (lf 9372080991117006307372) (lf 35738222026797) (lf 35738222026797)) (node (lf 761941) (lf 8707601870102859120652) (lf 761941) (lf 761941))) (node (node (lf 13490004101) (lf 3359035) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 9371765723749927010320) (lf 26941055131661) (lf 26941055131661)) (node (lf 1581121) (lf 7822338320538517733428) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 6493992585651732906004) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 3539321) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 6863008534118911098904) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921869) (lf 1144052857240010876) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449944145) (lf 801730897652367396) (lf 7449944145) (lf 7449944145))) (node (node (lf 3691175955) (lf 864780749256523806) (lf 3691175955) (lf 3691175955)) (node (lf 11363716799950764785684) (lf 7084387480700872769566) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1745107) (lf 8559919828922833928200) (lf 1745107) (lf 1745107)) (node (lf 8523849851) (lf 1153018270220517424) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 7822104113566684741648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8389107757) (lf 9371765740242601426990) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 792710504258076684) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 1135017066924834832) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630403) (lf 7822284278442500816950) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 9445498659048394145812) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (node (lf 3288719405) (lf 7600923333064909127704) (lf 3288719405) (lf 3288719405)) (node (lf 112713566560397) (lf 116007872462860) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 8707908128071660404772) (lf 1990771) (lf 1990771))) (node (node (lf 14563877013) (lf 109964250431534) (lf 14563877013) (lf 14563877013)) (node (lf 11437512784544503578662) (lf 1144024267119116318) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729171) (lf 7674593206973476683784) (lf 729171) (lf 729171)) (node (lf 9372081034555501134010) (lf 1062947375842558002) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1006706695) (lf 1006706695)) (node (lf 11879620745) (lf 6641602564839673528336) (lf 11879620745) (lf 11879620745)) (node (lf 34638576082975) (lf 7822338317239982850094) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990819) (lf 1152998479011217420) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 900806797093486616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1630279) (lf 9371810782835944980538) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 1071938082557100052) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559497) (lf 864770297789153296) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751766673) (lf 6420241643651337650206) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929432590) (lf 950357389318963242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676543674628493180980) (lf 7010555475006696325162) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 499733) (lf 878307492936286266) (lf 499733) (lf 499733)) (node (lf 1581237) (lf 7084360466799689891884) (lf 1581237) (lf 1581237)) (node (lf 2023635) (lf 1044909887320457224) (lf 2023635) (lf 2023635)) (node (lf 139105000128748) (lf 1062963868517138492) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 9739988966106397196292) (lf 3457327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 6715425569931664982032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140200686117039) (lf 7084387492795500675124) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906676933) (lf 765690006005432334) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723245044522893318) (lf 3178861) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 6715398552731947221016) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 7600977398250670227520) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485263) (lf 9445480653445977653284) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5704458261) (lf 878288798956634136) (lf 5704458261) (lf 5704458261)) (node (lf 8929061901273753084066) (lf 6715425577628246376478) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523155985) (lf 127557509644348) (lf 44535523155985) (lf 44535523155985)) (node (lf 974903) (lf 8781505956480817807402) (lf 974903) (lf 974903))) (node (node (lf 253969) (lf 1135012670153392192) (lf 253969) (lf 253969)) (node (lf 94905178115550791936065562) (lf 7527136367765052981292) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 761931) (lf 7010402336126691033100) (lf 761931) (lf 761931)) (node (lf 1153061709118619886) (lf 9445795923012080205892) (lf 1153061709118619886) (lf 1153061709118619886)))))) (node (node (node (node (node (lf 90117) (lf 2105473) (lf 9445804936808404729936) (lf 90117)) (node (lf 532505) (lf 113263121031246) (lf 532505) (lf 532505)) (node (lf 105015911211163) (lf 918844286689706028) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 8781316788803793485836) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432583) (lf 3195187) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815948431499) (lf 7600869285471334072336) (lf 102815948431499) (lf 102815948431499)) (node (lf 105015911243935) (lf 900825490670485556) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 855761998687207438) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 3408241) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510375) (lf 9297942723055982067736) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262138234951729288) (lf 9298086860234290741312) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773255855) (lf 7674611236765148987428) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117110136283283) (lf 109964250251288) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661834789) (lf 7600869293167915466782) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858316945) (lf 130856044576828) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783927) (lf 9003074050948594499626) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570860085) (lf 7600869301964008489006) (lf 68723570860085) (lf 68723570860085)) (node (lf 1040479) (lf 8781397853597086302220) (lf 1040479) (lf 1040479))) (node (node (lf 7379382255801213173892) (lf 3178813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898317) (lf 7822257235954015617040) (lf 33538124898317) (lf 33538124898317)) (node (lf 8657575985) (lf 9371873829932193398836) (lf 8657575985) (lf 8657575985)) (node (lf 860261) (lf 9002749779680795328532) (lf 860261) (lf 860261))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 7822239225953552613400) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 9372081009808703979598) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726417) (lf 882795691481989156) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268893319) (lf 954870333990141982) (lf 10268893319) (lf 10268893319)) (node (lf 99517816152213) (lf 9371783745845017919518) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045589) (lf 7674485120582419595272) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332411) (lf 9002866888664269963312) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 6641539514444890226704) (lf 15503646887) (lf 15503646887)) (node (lf 35738356244511) (lf 7822257252446690033710) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990885) (lf 8781442889593360089100) (lf 1990885) (lf 1990885))) (node (node (lf 3020038157) (lf 3391821) (lf 3020038157) (lf 3020038157)) (node (lf 95119232770189) (lf 7822347307946563190800) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681115943859833552900) (lf 1135017069474971702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 8781442893991406600212) (lf 16846250155) (lf 16846250155))) (node (node (lf 5436219409) (lf 711647910458277904) (lf 5436219409) (lf 5436219409)) (node (lf 3288702993) (lf 927851484602286104) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 950349691261059092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 9445804912619148918820) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 927848737702264884) (lf 3959676955) (lf 3959676955)) (node (lf 12282388647) (lf 9371900839435329765406) (lf 12282388647) (lf 12282388647)) (node (lf 680007) (lf 6567833598545164107784) (lf 680007) (lf 680007)) (node (lf 114852675792889672658419772) (lf 8781505960878864318514) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 1450121) (lf 7527046280379342618640) (lf 1450121) (lf 1450121)) (node (lf 69823216672799) (lf 9371873826633658515502) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258181) (lf 8781695091172493295628) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060971) (lf 9371657641756916432920) (lf 61026184060971) (lf 61026184060971)) (node (lf 13490512007) (lf 1144024268998164538) (lf 13490512007) (lf 13490512007)) (node (lf 1135037413930598604) (lf 8781532965983954173972) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936845489248239752) (lf 918813493921603600) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 63225610018867) (lf 7822194193255813709854) (lf 63225610018867) (lf 63225610018867)) (node (lf 131405666967695) (lf 1062965521945559082) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664330421) (lf 801734196187250730) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4228112399) (lf 1144016570873266234) (lf 4228112399) (lf 4228112399)) (node (lf 1531963) (lf 7084369473998944649260) (lf 1531963) (lf 1531963)) (node (lf 1108004269683425430) (lf 8781505937789120135176) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 115457138711704186097745982) (lf 1099005860212703292) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 155659) (lf 1056895) (lf 9445831973799331790956) (lf 155659)) (node (lf 319523) (lf 139651400097918) (lf 319523) (lf 319523)) (node (lf 855786745484361882) (lf 1144024268058640428) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728667) (lf 6493992581253686394892) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3391797) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913991695816810658) (lf 6863008529720864587792) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200551833775) (lf 9298023803242437673012) (lf 140200551833775) (lf 140200551833775)) (node (lf 16040927463) (lf 1062927584633257998) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198713999) (lf 3178869) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155303) (lf 7084360455804573614104) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302231115) (lf 9372081002112122585152) (lf 5302231115) (lf 5302231115)) (node (lf 1144045712696787118) (lf 9445498667844487168036) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136283269) (lf 954852741401444376) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412517) (lf 6863008537417445982238) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 6051162634893771505672) (lf 14027432137) (lf 14027432137)) (node (lf 13872528069060857757784) (lf 855780690384879664) (lf 13872528069060857757784) (lf 13872528069060857757784)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 6641512492847125954576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575925) (lf 6863008546213539004462) (lf 4362575925) (lf 4362575925)) (node (lf 1769680) (lf 7010528436916257636364) (lf 1769680) (lf 1769680))) (node (node (lf 2885804043) (lf 3375425) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 7527136352371890192400) (lf 26941055082509) (lf 26941055082509)) (node (lf 141300197744817) (lf 7084387493895012302902) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 8781397857995132813332) (lf 1925227) (lf 1925227))) (node (node (lf 1140973577) (lf 3539325) (lf 1140973577) (lf 1140973577)) (node (lf 8781505959783715651750) (lf 900822190256504856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 950373879711924232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8657903697) (lf 1071946878650122276) (lf 8657903697) (lf 8657903697))) (node (node (lf 10671546503) (lf 918828892922937388) (lf 10671546503) (lf 10671546503)) (node (lf 16443154597) (lf 7822284265248361283614) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632852) (lf 6493992579054663139336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599019) (lf 8707908134668730171440) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 11074117765) (lf 11074117765)) (node (lf 1368229) (lf 900806796556615696) (lf 1368229) (lf 1368229)) (node (lf 69823350956087) (lf 7527136368864564609070) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 855760899175579660) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3408207) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 9372080975723843518480) (lf 130304007577765) (lf 130304007577765)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389501005) (lf 9002812830075578630164) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697059469) (lf 810737552788455440) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783085) (lf 7822338305145354944536) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062962225558880396) (lf 950352990869733412) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679253) (lf 1044926379994873894) (lf 7852679253) (lf 7852679253))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 12550627475) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 6862972516317008347180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 8707655911099364409352) (lf 974871) (lf 974871)) (node (lf 141304224768245) (lf 1098982770468175932) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 11208351879) (lf 11208351879)) (node (lf 1044931881714614408) (lf 6641611572038928285712) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 106115691405487) (lf 6863008549512073887796) (lf 106115691405487) (lf 106115691405487)) (node (lf 7852564549) (lf 7010429358823966933006) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994319) (lf 900814493674995736) (lf 34637904994319) (lf 34637904994319)) (node (lf 8486430125394151096454) (lf 9298113878533520130106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298226494919463764140) (lf 8781587009179482718228) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 1134986279256350736) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 6715398556030482104350) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071971074416656582) (lf 116010288382000) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135041812513849524) (lf 936842186350624810) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 105014032031887) (lf 109964048228416) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064422427) (lf 7084387488397454164012) (lf 33539064422427) (lf 33539064422427)) (node (lf 729113) (lf 8781587002582412951560) (lf 729113) (lf 729113)) (node (lf 141304358985967) (lf 1153052355081388092) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1138821) (lf 8658067521) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1144026468625399884) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 9371864818334892130348) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 137453047988378) (lf 7231862344203410636812) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 110510650499205) (lf 3359031) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 7600878292670588829712) (lf 1417261) (lf 1417261)) (node (lf 9371810785588751548590) (lf 954873084245606452) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16577847527) (lf 9002947934765865107470) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3408249) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 7822230218754297856024) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893197963) (lf 1144026468960944204) (lf 13893197963) (lf 13893197963)) (node (lf 7449976913) (lf 8707655926492527198244) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087049461892) (lf 1144021517937393688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299797) (lf 7822239229252087496734) (lf 64325524299797) (lf 64325524299797)) (node (lf 941365585509941392) (lf 7010393326728413020168) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693423836555182168) (lf 1062946276330930224) (lf 1693423836555182168) (lf 1693423836555182168)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 900803498021683216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4094074925) (lf 7600878309163263246382) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 8781415867995595816972) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3522881) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 9371810759746200797200) (lf 59926672416781) (lf 59926672416781)) (node (lf 581699) (lf 900825490804703286) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 765693304540315668) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435957263) (lf 3441023) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 9371783742546483036184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 950349690724188172) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577380159482921549904) (lf 9445615761434799013924) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1677893641) (lf 878300895061114926) (lf 1677893641) (lf 1677893641)) (node (lf 1499191) (lf 927851485004939294) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 7674584199774221926408) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114816699) (lf 855781789896507442) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 1908903) (lf 9297870661063897497616) (lf 1908903) (lf 1908903)) (node (lf 34638576148527) (lf 9371810776238875213870) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925315) (lf 1062926485121630220) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 6715326495137909162008) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8412634141899923931268) (lf 7600923351756606799930) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110016824868412175078228012) (lf 936830091722719252) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 97316510998665) (lf 878304191582781456) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783057) (lf 9298113859841822457880) (lf 106114751783057) (lf 106114751783057)) (node (lf 100949364644900102929465414) (lf 1062965521542905892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7852564533) (lf 1153012772662378534) (lf 7852564533) (lf 7852564533))) (node (node (lf 499739) (lf 1144014371850010678) (lf 499739) (lf 499739)) (node (lf 1581239) (lf 7822203208151649861676) (lf 1581239) (lf 1581239)) (node (lf 2023641) (lf 7674647250169005228040) (lf 2023641) (lf 2023641)) (node (lf 1153060609606975724) (lf 1071964470836232252) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90067113590792198824411146) (lf 7822203192758487072784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 106115691372703) (lf 7822239241346715402292) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443580645) (lf 8707601871202370748430) (lf 16443580645) (lf 16443580645))) (node (node (lf 81604190059559036492267526) (lf 3260771) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770743823) (lf 9297933715856727310360) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107132035269) (lf 954873085050912832) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 9445804903823055896596) (lf 8523735087) (lf 8523735087))) (node (node (lf 7748434236364146507923) (lf 1144003925214478352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 7527055295275178770462) (lf 133602945163411) (lf 133602945163411)) (node (lf 1071970524325265550) (lf 116010422599730) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023543) (lf 1098971775351881770) (lf 2023543) (lf 2023543))) (node (node (lf 104464276177038) (lf 927848738507571264) (lf 104464276177038) (lf 104464276177038)) (node (lf 94905178124558541550665770) (lf 9297996777246626889772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777865) (lf 6272532573176966791180) (lf 1777865) (lf 1777865)) (node (lf 141304358887615) (lf 8781695118660283990078) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138823) (lf 141304359002305) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 1135023662652096547) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575931) (lf 6862999539014284247086) (lf 4362575931) (lf 4362575931)) (node (lf 8389369933) (lf 8781388846397831544844) (lf 8389369933) (lf 8389369933))) (node (node (lf 10268844169) (lf 3391803) (lf 10268844169) (lf 10268844169)) (node (lf 59926672416811) (lf 7084387473004291375120) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356260913) (lf 9298077846437966217268) (lf 35738356260913) (lf 35738356260913)) (node (lf 15503777959) (lf 6567779561946705330196) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904783) (lf 7084369463003828371480) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928551710789) (lf 9298113888429124780108) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944113) (lf 7674647265562168016932) (lf 7449944113) (lf 7449944113))) (node (node (lf 3691241495) (lf 878307491057238046) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764670996) (lf 900822190659158046) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728707) (lf 8707493781512778776584) (lf 1728707) (lf 1728707)) (node (lf 8389615675) (lf 7231979457584931782704) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 9297843639466133225488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 95509714830349899919687724) (lf 7084387489496965791790) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 876611) (lf 7010555458514021908492) (lf 876611) (lf 876611))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 1144024266179592208) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663171) (lf 9298023804341949300790) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 792714902304587796) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 734170311808974864) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622097) (lf 7822284261949826400280) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871693) (lf 1062965519932293132) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 9445777891021384646692) (lf 7852679219) (lf 7852679219))) (node (node (lf 972861642219094152) (lf 918829992434565166) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11437512784544503578646) (lf 7822338308443889827870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778329) (lf 6494019600652427411464) (lf 778329) (lf 778329)) (node (lf 2072701) (lf 1071954575231516722) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 15637815461) (lf 6715389541134645952528) (lf 15637815461) (lf 15637815461)) (node (lf 69823216705583) (lf 9298077843139431333934) (lf 69823216705583) (lf 69823216705583)) (node (lf 1597603) (lf 8707718963693170966540) (lf 1597603) (lf 1597603))) (node (node (lf 774698310208405636) (lf 3539285) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 7526983234382605828120) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6912860231) (lf 918844287629230138) (lf 6912860231) (lf 6912860231)) (node (lf 139104127590605) (lf 1098959680723976212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 792713258540826760) (lf 878307490117713936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 7084324430306089467934) (lf 12953460881) (lf 12953460881)) (node (lf 131405666967755) (lf 116009885728810) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664576213) (lf 7674638261661448142890) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 499725) (lf 109963646361658) (lf 499725) (lf 499725)) (node (lf 12953493657) (lf 900818893063749676) (lf 12953493657) (lf 12953493657)) (node (lf 1728663) (lf 1062924286098374664) (lf 1728663) (lf 1728663)) (node (lf 140754468897004) (lf 1071971067906097212) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 1188959098322862084) (lf 3178801) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 6862999522521609830416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 140200686117023) (lf 900822192135553076) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676901) (lf 8707628892800135020558) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 3244397) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585063) (lf 6862972505321892069400) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 6494019616045590200356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 810737553325326360) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 6862999530218191224862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465169) (lf 129749620514876) (lf 5436465169) (lf 5436465169)) (node (lf 8523800631) (lf 9445615764733333897258) (lf 8523800631) (lf 8523800631))) (node (node (lf 532511) (lf 1135014321366990912) (lf 532511) (lf 532511)) (node (lf 94905178124557991190806554) (lf 7600923344060025405484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 8707502790911056789516) (lf 1007709) (lf 1007709)) (node (lf 1153061709118619838) (lf 9445804930211334963268) (lf 1153061709118619838) (lf 1153061709118619838)))))) (node (node (node (node (node (lf 90119) (lf 8658083965) (lf 8781713156148537688168) (lf 90119)) (node (lf 532497) (lf 116561655914580) (lf 532497) (lf 532497)) (node (lf 138001528610987) (lf 927851485944463404) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 9002677717688710758412) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 9731907719) (lf 3227955) (lf 9731907719) (lf 9731907719)) (node (lf 129205167038635) (lf 7822230214356251344912) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200551866543) (lf 7527136372163099492404) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449944167) (lf 882783596854083598) (lf 7449944167) (lf 7449944167))) (node (node (lf 113809185431687) (lf 3457393) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015240155307) (lf 9371729699350954491928) (lf 105015240155307) (lf 105015240155307)) (node (lf 8560262142083443769480) (lf 9371873836529263165504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983758) (lf 8560054952304818077732) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516071190661) (lf 918823944382414872) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661834773) (lf 7822230222052832739358) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448521) (lf 134154579509308) (lf 14027448521) (lf 14027448521)) (node (lf 16577781943) (lf 9445795908718429044778) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3195139) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 5829855753602429288464) (lf 12148121765) (lf 12148121765)) (node (lf 4094124077) (lf 7822230230848925761582) (lf 4094124077) (lf 4094124077)) (node (lf 778271) (lf 6494019602851450667020) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 3244349) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 9297996761853464100880) (lf 59927477723179) (lf 59927477723179)) (node (lf 11806492703664705601584) (lf 9298113875234985246772) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638257865) (lf 9445471637450629873684) (lf 15638257865) (lf 15638257865))) (node (node (lf 9346855575561) (lf 3441021) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 9297978751853001097240) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 9372081013107238862932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315726385) (lf 936838887815741476) (lf 7315726385) (lf 7315726385))) (node (node (lf 12282175639) (lf 1134996726899245086) (lf 12282175639) (lf 12282175639)) (node (lf 134702322573477) (lf 900825489194090526) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 666607515668217864) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266875) (lf 8560226095687728234544) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 11074084997) (lf 3293455) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 6715326490739862650896) (lf 15503515783) (lf 15503515783)) (node (lf 69823350956091) (lf 9297996778346138517550) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 9002803818478277361676) (lf 1876163) (lf 1876163))) (node (node (lf 5167521805) (lf 3457357) (lf 5167521805) (lf 5167521805)) (node (lf 130303739125925) (lf 9371873810140984098832) (lf 130303739125925) (lf 130303739125925)) (node (lf 117111747322053) (lf 1144024268729729078) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772246187) (lf 9002803822876323872788) (lf 15772246187) (lf 15772246187))) (node (node (lf 82209907429028706310520840) (lf 878288798419763216) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4362477585) (lf 954873082366558232) (lf 4362477585) (lf 4362477585)) (node (lf 1062963875027697860) (lf 950352989795991572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846315699) (lf 765703200144965670) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 1135006073083625524) (lf 10671579283) (lf 10671579283)) (node (lf 12282388631) (lf 9372080983420424912926) (lf 12282388631) (lf 12282388631)) (node (lf 974931) (lf 792708305234821128) (lf 974931) (lf 974931)) (node (lf 114852675792889672658288700) (lf 882809985133166652) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 11208302727) (lf 11208302727)) (node (lf 1908913) (lf 7600833256674315042832) (lf 1908913) (lf 1908913)) (node (lf 69823216607263) (lf 9298113871936450363438) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258149) (lf 8781713105571002810380) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891648401540) (lf 3391835) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994343) (lf 6420241640352802766872) (lf 34637904994343) (lf 34637904994343)) (node (lf 15503843527) (lf 7822338323837052616762) (lf 15503843527) (lf 15503843527)) (node (lf 1135037413930598572) (lf 9002893894868871446548) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 918841536031588368) (lf 1204243) (lf 1204243)) (node (lf 63225878454323) (lf 9297933719155262193694) (lf 63225878454323) (lf 63225878454323)) (node (lf 113813078204559) (lf 1071972721200316458) (lf 113813078204559) (lf 113813078204559)) (node (lf 134705544077493) (lf 8707664936990316838954) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 86441664369572064459407374) (lf 1144021520219095098) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399027) (lf 900819992575393836) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (node (lf 115457138711701987074490430) (lf 1071986461069115452) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 548875) (lf 8658083905) (lf 9445831974898843418734) (lf 548875)) (node (lf 352291) (lf 954875282128011340) (lf 352291) (lf 352291)) (node (lf 1126004372998078634) (lf 7600977387255553949740) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056395) (lf 6567779557548658819084) (lf 2056395) (lf 2056395))) (node (node (lf 13490004103) (lf 3424565) (lf 13490004103) (lf 13490004103)) (node (lf 8633859947400709554314) (lf 7084369458605781860368) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 140200551833759) (lf 9371810779537410097204) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577798375) (lf 1071934784022216718) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 3277173) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 900818891721572376) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893214411) (lf 927853686846767180) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712428351662) (lf 792723698397610020) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 810731505810817156) (lf 954870333587488792) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987412501) (lf 7084369466302363254814) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 6272523563778688778248) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693423836555280488) (lf 882802288551755824) (lf 1693423836555280488) (lf 1693423836555280488)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 68723839311925) (lf 7084369475098456277038) (lf 68723839311925) (lf 68723839311925)) (node (lf 2097368) (lf 7674611223571009454092) (lf 2097368) (lf 2097368))) (node (node (lf 5033517067) (lf 3408193) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416805) (lf 7600923328666862616592) (lf 59926672416805) (lf 59926672416805)) (node (lf 17248559281) (lf 7822257256844736544822) (lf 17248559281) (lf 17248559281)) (node (lf 7449976939) (lf 9002758786880050085908) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 3359103) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781442908838841073806) (lf 7600896311467144855576) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 936823495659749384) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8657903665) (lf 1098968476816998436) (lf 8657903665) (lf 8657903665))) (node (node (lf 12282224791) (lf 918841537910636588) (lf 12282224791) (lf 12282224791)) (node (lf 16443154581) (lf 9298023791147809767454) (lf 16443154581) (lf 16443154581)) (node (lf 134704470204565) (lf 6567779555349635563528) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598971) (lf 8781695110963702595632) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 13221601413) (lf 13221601413)) (node (lf 1450151) (lf 7526983229984559317008) (lf 1450151) (lf 1450151)) (node (lf 35738356146207) (lf 7600923345159537033262) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892547) (lf 882782497342455820) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3457359) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 6346391613663047041048) (lf 130304007577741) (lf 130304007577741)) (node (lf 117111747289221) (lf 9372080996614564446262) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389500973) (lf 9445534687845413175316) (lf 8389500973) (lf 8389500973))) (node (node (lf 97316511015049) (lf 819734301515366416) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524526737) (lf 9298077831044803428376) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062963875027648652) (lf 950356289404665892) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7852679221) (lf 1062940778772791334) (lf 7852679221) (lf 7852679221))) (node (node (lf 12550627467) (lf 109964250497078) (lf 12550627467) (lf 12550627467)) (node (lf 12953510069) (lf 900815594528817196) (lf 12953510069) (lf 12953510069)) (node (lf 103367511432038938879508502) (lf 8781442887394336833544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304224768237) (lf 1153025966801928252) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 6862972500923845558288) (lf 1400875) (lf 1400875)) (node (lf 106115691405471) (lf 7084369478396991160372) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564517) (lf 8781316789903305113614) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 3162467) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770743847) (lf 7527046284777389129752) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455614661) (lf 9372080998813587701818) (lf 114912455614661) (lf 114912455614661)) (node (lf 1135037413527748780) (lf 9002947938064399990804) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013707411) (lf 1134996725959720976) (lf 12013707411) (lf 12013707411)) (node (lf 133603213615283) (lf 6862972508620426952734) (lf 133603213615283) (lf 133603213615283)) (node (lf 936862535504150670) (lf 1062965522348212272) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1103514964915290292) (lf 1044928579018129450) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421510402190) (lf 109964250579008) (lf 87421510402190) (lf 87421510402190)) (node (lf 67624059232299) (lf 900822191598682156) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777877) (lf 9002947931467330224136) (lf 1777877) (lf 1777877)) (node (lf 141304358985919) (lf 1153055653616320572) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 954876383787122766) (lf 1400995) (lf 1400995)) (node (lf 9224227823600260169882) (lf 9298086849239174463532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 7674584201973245181964) (lf 6241820749) (lf 6241820749))) (node (node (lf 10268778629) (lf 3408183) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 7822239221555506102288) (lf 26941055131685) (lf 26941055131685)) (node (lf 9371810785588751548574) (lf 1135017069340753972) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16040911047) (lf 9445795893325266255886) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 3424633) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403519221903) (lf 9297969744653746339864) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634004080183119200394) (lf 1135020369217814606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976881) (lf 9002803831672416895012) (lf 7449976881) (lf 7449976881))) (node (node (lf 954862087250813060) (lf 810737553727979550) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987297813) (lf 9297978755151535980574) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 7231754255613330292744) (lf 696403) (lf 696403)) (node (lf 1693423836420964440) (lf 1071953475719888944) (lf 1693423836420964440) (lf 1693423836420964440)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 7526956208386795044880) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 68723570810925) (lf 7822239238048180518958) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 9445498654650347634700) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 927851484065415184) (lf 33538124849165) (lf 33538124849165)) (node (lf 614467) (lf 7527136373262611120182) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 8781415872393642328084) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957193) (lf 3473791) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 900825488791437336) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 950352989259120652) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380159482921549872) (lf 8707800041680603316260) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10268893333) (lf 837765199141748782) (lf 10268893333) (lf 10268893333)) (node (lf 34638307680295) (lf 954873082769211422) (lf 34638307680295) (lf 34638307680295)) (node (lf 9002984002601856041108) (lf 8707601867903835865096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 936846584397135922) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 9371657637358869921808) (lf 15637733513) (lf 15637733513)) (node (lf 34638576148511) (lf 1135017068938100782) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925283) (lf 1071933684510588940) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3424597) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 6862900447727854010392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8412670170696942895236) (lf 7822284280641524072506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639757) (lf 1044916484390223892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114908697043081) (lf 864770297587589136) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460909) (lf 9371900836136794882072) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 950352991003951142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852433461) (lf 8707800042780114944038) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093861901) (lf 1144021519950659638) (lf 4093861901) (lf 4093861901)) (node (lf 12953510041) (lf 9297942734051098345516) (lf 12953510041) (lf 12953510041)) (node (lf 1777815) (lf 9002812823478508863496) (lf 1777815) (lf 1777815)) (node (lf 140754468946164) (lf 1153029265336860732) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622626) (lf 9297942718657935556624) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 140200686117047) (lf 9297978767246163886132) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241477) (lf 747675607495917582) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370723237347941498886) (lf 3309923) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61027123585067) (lf 9371720692151699734552) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912455598217) (lf 1135017070146060352) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449731119) (lf 9445831925420820168724) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 1143993478645571600) (lf 1220629) (lf 1220629)) (node (lf 133603213598867) (lf 7822203200455068467230) (lf 133603213598867) (lf 133603213598867)) (node (lf 1712209) (lf 97862910705714) (lf 1712209) (lf 1712209)) (node (lf 974963) (lf 1153014971685634090) (lf 974963) (lf 974963))) (node (node (lf 855771350710796430) (lf 954868685058244672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665754) (lf 9371783753541599313964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777817) (lf 6493893502061884063756) (lf 1777817) (lf 1777817)) (node (lf 140204578824383) (lf 8781713133058793504830) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204359) (lf 17249067201) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 1135023662652096579) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 68723839311931) (lf 7084360467899201519662) (lf 68723839311931) (lf 68723839311931)) (node (lf 761933) (lf 9002749775282748817420) (lf 761933) (lf 761933))) (node (node (lf 110511187435657) (lf 3440955) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124898341) (lf 900822189719633936) (lf 33538124898341) (lf 33538124898341)) (node (lf 4362592317) (lf 9371864822732938641460) (lf 4362592317) (lf 4362592317)) (node (lf 9076870068535266164902) (lf 738671706776043540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746027) (lf 900819991233216536) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928551710733) (lf 9371900864724097204300) (lf 59928551710733) (lf 59928551710733)) (node (lf 8657952817) (lf 9002812838871671652388) (lf 8657952817) (lf 8657952817))) (node (node (lf 3691175943) (lf 109964250300446) (lf 3691175943) (lf 3691175943)) (node (lf 12148170917) (lf 7527109338470707314718) (lf 12148170917) (lf 12148170917)) (node (lf 1990867) (lf 8781280757807751200776) (lf 1990867) (lf 1990867)) (node (lf 8523833459) (lf 8560145030894435418160) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 9371630615761105649680) (lf 12282355879) (lf 12282355879)) (node (lf 1564735) (lf 900822191732899886) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 7674638245168773726220) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 7822338300747308433424) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1613893) (lf 9371810780636921724982) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 7010555462912068419604) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288473609) (lf 684626312694005776) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 9298023787849274884120) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323589) (lf 1071933684510777356) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 8781713118765142343716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 1144009973803499566) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 9298077834343338311710) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729159) (lf 765686707470549000) (lf 729159) (lf 729159)) (node (lf 70926889558077) (lf 1098976173398392882) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 1351817) (lf 6862963493724590800912) (lf 1351817) (lf 1351817)) (node (lf 69823216705567) (lf 9371864819434403758126) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 8781505939988143390732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918813498284261508) (lf 3359063) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 7600770210677578252312) (lf 1433647) (lf 1433647)) (node (lf 5302181895) (lf 927851486883987514) (lf 5302181895) (lf 5302181895)) (node (lf 139104127590573) (lf 1153002877057728532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936828446616682632) (lf 109962102702096) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446912544912) (lf 900814494077648926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858300559) (lf 950367284923760682) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664576181) (lf 8707655929791062081578) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4093812749) (lf 109964250529850) (lf 4093812749) (lf 4093812749)) (node (lf 1482905) (lf 7527082324569524437036) (lf 1482905) (lf 1482905)) (node (lf 2023623) (lf 1071931485487333384) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 1098992666072973372) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188963496369373188) (lf 3211569) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 102816082665643) (lf 7084360451406527102992) (lf 102816082665643) (lf 102816082665643)) (node (lf 105015911309487) (lf 7822257255745224917044) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443547845) (lf 792711603769704462) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 3342701) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049777679) (lf 7084333434206809341976) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 9298077853035035983936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773452495) (lf 6567806592340562624548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704687637) (lf 878304192119652376) (lf 5704687637) (lf 5704687637)) (node (lf 8929061900174174208146) (lf 7084360459103108497438) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436448785) (lf 129756532932668) (lf 5436448785) (lf 5436448785)) (node (lf 17114783987) (lf 8707800044979138199594) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579601) (lf 1144019869408149568) (lf 2080579601) (lf 2080579601)) (node (lf 105015911276715) (lf 7822284272944942678060) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 8781289767206029213708) (lf 761883) (lf 761883)) (node (lf 1153061709118554302) (lf 8707908152260916215888) (lf 1153061709118554302) (lf 1153061709118554302)))))) (node (node (node (node (node (lf 155655) (lf 8658083965) (lf 9003083094431732973676) (lf 155655)) (node (lf 1297071879068254224) (lf 138551888470140) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 102816351084699) (lf 954873083708735532) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728715) (lf 9445399575458545303564) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3277107) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816082649227) (lf 9297969740255699828752) (lf 102816082649227) (lf 102816082649227)) (node (lf 140200551866527) (lf 7600923348458071916596) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274535) (lf 936826793187835918) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 6715425574329711493144) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443753096) (lf 9298113881832055013440) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1144045712696983726) (lf 8707628904894762926116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108257235077) (lf 918841536568459288) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325524299827) (lf 9297969747952281223198) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858284177) (lf 140746078969916) (lf 114912858284177) (lf 114912858284177)) (node (lf 1144050111280365750) (lf 9445804915917683802154) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 6346364587667236257808) (lf 11611185285) (lf 11611185285)) (node (lf 68723570860077) (lf 9297969756748374245422) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248755921) (lf 6567806579146423091212) (lf 17248755921) (lf 17248755921))) (node (node (lf 1006739467) (lf 3162431) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 9371783738148436525072) (lf 59926403964941) (lf 59926403964941)) (node (lf 12953575601) (lf 9371900851529957670964) (lf 12953575601) (lf 12953575601)) (node (lf 15638241481) (lf 747678906030800916) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3473789) (lf 1140973581) (lf 1140973581)) (node (lf 131404458745999) (lf 9371765728147973521432) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 950352988990685192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8657936433) (lf 1044925280483246116) (lf 8657936433) (lf 8657936433))) (node (node (lf 10671546515) (lf 1135014319085289502) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573461) (lf 7527136360068471586846) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 7674512142180183867400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114833147) (lf 8707800048277673082928) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221568645) (lf 3490065) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 6862900443329807499280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211759) (lf 9371783754641110941742) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876131) (lf 9445525676248111906828) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3490125) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 9298113855443775946768) (lf 130303739125901) (lf 130303739125901)) (node (lf 125908377215173) (lf 7822338321638029361206) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224444023324234301610) (lf 801722101559345172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 774698305241579536) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215908654132681342992) (lf 1135017067461705752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 936861435992506508) (lf 950357387842568212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224480056519836713138) (lf 792724797909237798) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 1144013272338382900) (lf 10671579275) (lf 10671579275)) (node (lf 16577388723) (lf 6641611587432091074604) (lf 16577388723) (lf 16577388723)) (node (lf 974919) (lf 7010555456314998652936) (lf 974919) (lf 974919)) (node (lf 114852675792889672121417788) (lf 1062953972912341052) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 13355786375) (lf 13355786375)) (node (lf 15637815433) (lf 9297933711458680799248) (lf 15637815433) (lf 15637815433)) (node (lf 96114251527134608856891438) (lf 9371900848231422787630) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7315693637) (lf 9003074034455920082956) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 6715389545532692463640) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165191) (lf 9371864826031473524794) (lf 13893165191) (lf 13893165191)) (node (lf 1067481769849749676) (lf 9445615752638705991700) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422724115) (lf 927820693310562320) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 9371720695450234617886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 1098994318964588586) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513980628) (lf 855777391849996330) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87421577519247) (lf 109964048203811) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638710399019) (lf 7527091331768779194412) (lf 34638710399019) (lf 34638710399019)) (node (lf 729173) (lf 8560226073697495678984) (lf 729173) (lf 729173)) (node (lf 115457101795695841518534718) (lf 1099008059235991612) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658083905) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 954875284275494988) (lf 417827) (lf 417827)) (node (lf 1126004372998078618) (lf 7822338316140471222316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1663131) (lf 738667308729532428) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3506485) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913990596238000266) (lf 900819990696345616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200551768223) (lf 918844287226576948) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257863) (lf 1098956382189092878) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955787) (lf 3252619) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221927) (lf 7527082313574408159256) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 954875284611039308) (lf 15772262603) (lf 15772262603)) (node (lf 7449976937) (lf 7010555471708161441828) (lf 7449976937) (lf 7449976937))) (node (node (lf 954846693886673028) (lf 1135014318682636312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661720085) (lf 900819991635869726) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 6493884492663606050824) (lf 14027432081) (lf 14027432081)) (node (lf 1693423836555280472) (lf 936845484885508144) (lf 1693423836555280472) (lf 1693423836555280472)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 6862873421732043227152) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362575917) (lf 900819992709611566) (lf 4362575917) (lf 4362575917)) (node (lf 2097360) (lf 8560054939110678544396) (lf 2097360) (lf 2097360))) (node (node (lf 9597722763) (lf 3440961) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 7822284257551779889168) (lf 33538393350157) (lf 33538393350157)) (node (lf 140750441922736) (lf 9297996782744185028662) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315742763) (lf 9445480644649884631060) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898505) (lf 3383707) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 7822257240352062128152) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 950337596096102412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047094321) (lf 1153011673150750756) (lf 7047094321) (lf 7047094321))) (node (node (lf 12282159239) (lf 810743601377476654) (lf 12282159239) (lf 12282159239)) (node (lf 134702322458773) (lf 9371810767442782191646) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109380) (lf 738665109706276872) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114816755) (lf 8781713125362212110384) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 11074183301) (lf 11074183301)) (node (lf 15637815463) (lf 7600770206279531741200) (lf 15637815463) (lf 15637815463)) (node (lf 69823350956079) (lf 7822284274044454305838) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892515) (lf 936825693676208140) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3490127) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 6420178589958019465240) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412670172896167502018) (lf 900825491073138746) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315497005) (lf 855765297222090772) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697059465) (lf 878301992559493136) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460911) (lf 9371864807339775852568) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 950357388916310052) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 1071947978161750054) (lf 8389566549) (lf 8389566549))) (node (node (lf 837756402512576650) (lf 927848737836482614) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1499317) (lf 7527055302971760164908) (lf 1499317) (lf 1499317)) (node (lf 1777875) (lf 9002803816279254106120) (lf 1777875) (lf 1777875)) (node (lf 139105067245805) (lf 1044942872669356092) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 7084333429808762830864) (lf 32438747504683) (lf 32438747504683)) (node (lf 140200686117051) (lf 900819993112264756) (lf 140200686117051) (lf 140200686117051)) (node (lf 6778560549) (lf 6272631653468280750094) (lf 6778560549) (lf 6778560549))) (node (node (lf 43432789794823) (lf 3195235) (lf 43432789794823) (lf 43432789794823)) (node (lf 25841409253391) (lf 7600833261072361553944) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 918844288031883328) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 9445777882225291624468) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1134986279256612880) (lf 12013723795) (lf 12013723795)) (node (lf 102816619585683) (lf 7084333437505344225310) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071971074416656526) (lf 1071972721602969648) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9298262528114529304756) (lf 1062942977796046890) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 104464276209814) (lf 918841539252813888) (lf 104464276209814) (lf 104464276209814)) (node (lf 34638576115755) (lf 7527109346167288709164) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 9445669789237164769288) (lf 14564368585) (lf 14564368585)) (node (lf 141304358953199) (lf 8707800055974254477374) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335429) (lf 1056833) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 1135020368882270286) (lf 1466531) (lf 1466531)) (node (lf 35738222026805) (lf 9298113870836938735660) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369941) (lf 8560027917512914272268) (lf 8389369941) (lf 8389369941))) (node (node (lf 110511187370117) (lf 3424567) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350187) (lf 9297978747454954586128) (lf 33538393350187) (lf 33538393350187)) (node (lf 9371810785588483047582) (lf 1144024268595511348) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911015) (lf 6272631656766815633428) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198828687) (lf 3449251) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218744414351) (lf 9371756720948718764056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1144030867007455316) (lf 1679437) (lf 1679437)) (node (lf 8657952873) (lf 9445525689442251440164) (lf 8657952873) (lf 8657952873))) (node (node (lf 3691192343) (lf 878304192522305566) (lf 3691192343) (lf 3691192343)) (node (lf 11363464594523139899412) (lf 9371765731446508404766) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 680003) (lf 7674476113383164837896) (lf 680003) (lf 680003)) (node (lf 2056315) (lf 1098975073886765104) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 7600743184681767469072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8389107765) (lf 9297978763947629002798) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 6567833600744187363340) (lf 942183) (lf 942183))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 59927477723173) (lf 954873081829687312) (lf 59927477723173) (lf 59927477723173)) (node (lf 1614019) (lf 7600923349557583544374) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 9002776801278559600660) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361882121) (lf 3506559) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189365777) (lf 7527136356769936703512) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871749) (lf 950356287794053132) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380159482921353264) (lf 8781587017975575740452) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10268876937) (lf 878307492130979886) (lf 10268876937) (lf 10268876937)) (node (lf 11437260579116744491030) (lf 1135017067864358942) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098995421161226388) (lf 9002749773083725561864) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 1044932977064640562) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3244321) (lf 1105927) (lf 1105927)) (node (lf 1450149) (lf 6420241635954756255760) (lf 1450149) (lf 1450149)) (node (lf 69823216705591) (lf 1144024268192858158) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 1098955282677465100) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3473749) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 7084261376612771282968) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8412670172895966150788) (lf 9298023806540972556346) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639725) (lf 1062930883168141332) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559501) (lf 864780748316999696) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879686289) (lf 9372080980121890029592) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 950356289807319082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329169461) (lf 792726996932493354) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 172045) (lf 864793393975787578) (lf 172045) (lf 172045)) (node (lf 1499289) (lf 9371729710346070769708) (lf 1499289) (lf 1499289)) (node (lf 1728711) (lf 936823494652952584) (lf 1728711) (lf 1728711)) (node (lf 140754468946156) (lf 1044949469739221052) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 9739988966106397196292) (lf 3457325) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 9371729694952907980816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106115691307167) (lf 9371765743541136310324) (lf 106115691307167) (lf 106115691307167)) (node (lf 16443613413) (lf 6494019603950962294798) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723245044590043142) (lf 3342691) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61026049810447) (lf 6641611576436974796824) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 1144024269400817728) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 747687702123823140) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3556974613) (lf 1144021517400522768) (lf 3556974613) (lf 3556974613)) (node (lf 6863008549520194945170) (lf 9297942726354516951070) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465229) (lf 104459175182396) (lf 5436465229) (lf 5436465229)) (node (lf 1040503) (lf 8707718980185845383210) (lf 1040503) (lf 1040503))) (node (node (lf 253977) (lf 954870336271843392) (lf 253977) (lf 253977)) (node (lf 94905178124558541550600218) (lf 900825490133614636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 639588116927201292) (lf 14564270233) (lf 14564270233)) (node (lf 140204310388927) (lf 9445804926912800079934) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 17249050817) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1135023667417153620) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 33539064504365) (lf 900818893197967406) (lf 33539064504365) (lf 33539064504365)) (node (lf 1024093) (lf 9445471633052583362572) (lf 1024093) (lf 1024093))) (node (node (lf 13490069641) (lf 3506491) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 7527109330774125920272) (lf 24741897609229) (lf 24741897609229)) (node (lf 4362592305) (lf 7822347327737772490804) (lf 4362592305) (lf 4362592305)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581174410) (lf 3375485) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971407) (lf 7527091320773662916632) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 9298113889528636407886) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449747505) (lf 9445534696641506197540) (lf 7449747505) (lf 7449747505))) (node (node (lf 10268893331) (lf 918841536971112478) (lf 10268893331) (lf 10268893331)) (node (lf 12148170901) (lf 7822257243650597011486) (lf 12148170901) (lf 12148170901)) (node (lf 1728659) (lf 6493893499862860808200) (lf 1728659) (lf 1728659)) (node (lf 8523833451) (lf 8707718983484380266544) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 6346391609265000529936) (lf 11745419399) (lf 11745419399)) (node (lf 35738356244535) (lf 7527109347266800336942) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892581) (lf 8560081960708442816524) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292621) (lf 9298077826646756917264) (lf 97318390292621) (lf 97318390292621)) (node (lf 11953940561512599404548) (lf 918844287360794678) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 7674638249566820237332) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 878285499884830736) (lf 5435957257) (lf 5435957257)) (node (lf 3288719377) (lf 9371810764144247308312) (lf 3288719377) (lf 3288719377)) (node (lf 114912724033677) (lf 950340894765252622) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846332147) (lf 9003074047650059616292) (lf 16846332147) (lf 16846332147))) (node (node (lf 253979) (lf 837768497676632116) (lf 253979) (lf 253979)) (node (lf 11437512784544503480342) (lf 7822347315643144585246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974937) (lf 7674611221371986198536) (lf 974937) (lf 974937)) (node (lf 68727329366077) (lf 1153019369732145202) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 2617434119) (lf 2617434119)) (node (lf 1908901) (lf 7084324422609508073488) (lf 1908901) (lf 1908901)) (node (lf 34638307647519) (lf 7822347324439237607470) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 8707800028486463782924) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046280383705464964) (lf 3408215) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 7822131139562495524888) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893181639) (lf 954873084648259642) (lf 13893181639) (lf 13893181639)) (node (lf 130307497500845) (lf 8781505944386189901844) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638247921714299016) (lf 109960827002896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 950373881993625642) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664461525) (lf 9002803834970951778346) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998019837231116) (lf 954870335869190202) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1581209) (lf 9297969755648862617644) (lf 1581209) (lf 1581209)) (node (lf 1630359) (lf 1098953083654209544) (lf 1630359) (lf 1630359)) (node (lf 115457138711704186634747998) (lf 1062977062656868412) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1188963496839159814) (lf 3244337) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 96218878664843) (lf 900818891184701456) (lf 96218878664843) (lf 96218878664843)) (node (lf 105015911309471) (lf 9297996781644673400884) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547813) (lf 8707655914397899292686) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431691) (lf 3285391) (lf 113809185431691) (lf 113809185431691)) (node (lf 61027123585039) (lf 900815593186639896) (lf 61027123585039) (lf 61027123585039)) (node (lf 7969930299079227113608) (lf 9371864829330008408128) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773452463) (lf 765702100633337892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 864780748853870616) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273685835922) (lf 900818892124225566) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 129749620613180) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880247) (lf 8707908131370195288106) (lf 16577880247) (lf 16577880247))) (node (node (lf 4362330137) (lf 1144021520621748288) (lf 4362330137) (lf 4362330137)) (node (lf 105015911276699) (lf 9298023798844391161900) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007691) (lf 6493920523659648335884) (lf 1007691) (lf 1007691)) (node (lf 1153061708850118846) (lf 8781695128555888640080) (lf 1153061708850118846) (lf 1153061708850118846)))))))
set_option maxRecDepth 524288 in
private def p31643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209c433890b04ae3724108800905ce0ba46d18deb01721b04847436389320f82004c24b1b72097c6f386871106209c433890b1102032c12b8dc9001237b41d58363178d00261258db91106209c433820b04be379c343823700ba368c05c80091216221c41588f304ae372410886610e7618f4355908f86c60a32485c20b05ba08d411b83b500ba378418d8da29103095c6e490b90526095c6e482111bae0abc6cb804b045622041d58dec91030a4c6eb82571b920ac46f482971b7e1aec10882af1b2e012c11580b3051e0f8c85f8de5019619ac125825f073a0ea46dc85011ba6369c105908f0e76059c1b388811046242c21c8758a17f012c2a180e2a17b1b0c30950bb8b4216946f290b7896e135e2a184d6a15312c433585a5098514de29b8612a1431fcc24950998c1a1522191c3231bc1404e03685e2935712dc26b48fd80e2178a32fc7f30e0d0d9616e82571b92084417482e71bd6368c05c870c819723f432f80cb07c60e0410883650cfe08ac00a804f210a369c85d8dd286cb097c6f388fd0cbe032c1088ded06ca374c6eb89ab072636fc8098da686cb097c6f38661049636e434388fd0cbe032c1c0825704220d941b0838d1b4e013c115867b0d0237a46f284b1202636fc82e86af046a41be31e8867123a23ba809c3812026013c32f80cb07c6084414780b3216e148a836c21120d923f632f80cb0422429c6df88fd1ba6375c4d5c3e307020f9c6f083c106f20ddc3a0816d1bda0e4c6d348fda14e36fc32f80cb11ef0fa46eb482f905e23f241ec91b10c9197e105824b1b71032e12b8dc904be379c4d580cb06c70b1483740cb9356428412f8de7049636e434390a92132374c6df909b212e0d8c437882710ce08dc00480cb1bd2197c47b40cb849636e412f8de70d0e42a44d58dbf212e21bc4138867046e0014000886d1046428412b8dc9059e375c6cb883d217a04e406550bd90f610ac0628346935742646e989ab009e369c85dc3851bad26ae12f8de70702095c6e4821120e121a641488688a47084411586811bca19ec6f482571b92365c2a68523135523de85a86af10eb21d431e882f11ed4286149838104ae372410890a1045642e633d8de90562375a85bc29304ae37241088013016608ac6cb867b056637a2854c2572152092c82e50a985ba095c6e482110496097c6dc82e905ce37ac6d186c101720a341628de720de3722852c4b900da15a434a84eaa1330e0410890991b4e013c854822b0c86384c0b68381214942d63578274a1670f046f050a9a132369c0b6804f0702095c6e48211214e36fc854824b04be426c6dc905d1bce0ecc84b86871c2621bc438864b0ca2195c39c87410f6a209c4148ded10ce23c433082370242002402b8da30c7a00b435881cd1bd6104419390b18e5a1c1c3f98deea15f1b8c856c6b721571ae430950978526095c84b8dc8a153429c84c8da702da0e0410883770766426e6df829304ae426c6e450a7858a37a412b90a71b9142961eb818ca133095c6e490991b7e42941628de9214f097c3928de6a14b429c33f90a4a14f08441c0822b0096427a851c1dd1bad42860258d9704ae37241578dd6a13342641d990a10702428c852cded0726375a851c2110cfe1d04115801506f5428612b8dc904be379c83782cf213f375c84ec1dd1b2d426613682571b924264149909b8496097c6dc905d1bce1a1c11a8867104e21bc84bd09704ea365c35782cf1bd142661c0826d04ae3724108824b04be36e482e8de70d0e08d4433882710de425c6cb804b045619ec6f486af053609d284bc0a9053209ca84ac86721272474437507585da36fc16e82fb05f241d2848c4b700a61a04269508f8b4216946f2908d896e014c34084d4a117246c43650898d761b9a843c867123a220a45dc90f117542163a0837ca107012c06d508191f641fe487885ca0fb19a401d8222a0f71b1405f828e935726ac838d071045541e638d8deaa0ef0b9c17490759b4637ac05c90738d820a32838c67b20df1c946f4506d86ee0de400a864304551bb62f6862a8dd31ba432086ec8243083402e82ef046d047e08f801b024141ae3a083a50ed941a66d98dd7071e369a833c05b0d0e08da832c4b1007e12fa831c0bf0c25418648a8917115d417e14b83e9179541766dc8dc905be36fa82dc5f30b2218aa82cc5990bda178a82bc5810a1a15b282ac0b3057e036a27bc31920a513be27b84ef0bc5414e3608708a0a31b0c146504f8d7a1c12826c41320971edc3da865ca09340c40fa8507838e00b2280c5070ba2140235fc4b70b5a19f426b46bd8d7e1af430950479246234a822c8d5122e2132293c50b0a4d233e2898572906320c4467504389be14342bf856ca0831eb481fc27d082140f62c2903b89be15c281cc4df0b0a15b281bc7b30ff940d62c58628a0671eb43ec470d8d820a42385c70d0c921c2a206c1c108420fd2205c40d0c22102a818c1a7038a07d2817c325048d40b633986a8a0571b5c36e865ca05307240f75027887e40961b083baa04717742e990218142140a80fc361082e0e6280ec5eb0f1d406e38c87131fbd406604d81baa02f37ac6f487151b91405605880b50c25404e32a8641009e08aa808c20d05ea0f9c13a4e1382da0dea6d8c209043d36566d88039006636526d8ce13006236c2807c04901b9) (ReplayFast.packedGroup 6 0x1b0418f80b905220f8c6eb849b08ce1f7438346bf800e1afc6d946619b72372410b80071b6620941bb837b0c8619443a08ded0d7e001c6d9866d07c621b4104882b1b7e0ff46f08dd709360e4410e885b10ba2474487887d114a0d1c413843b1bd21eec37282c70cc120ae436886504ea09cc31a8005046d20a61f183fd1bc2126c21d81dd0f761b941638d96904f0f8c0038db3041242d46df83fd1bc2375c24d87bf087520960b686aa90470c9c850473b800e36cc1498295051e36fa35fc2a91bad1aae6d381d91bad197e104829504e518ee1488dbe876b001c6d9820907660f0c11a8db887470e841e2816f06f50d9e2f785e286cb082410d422784a6379a065c0510d7d00de1c08213000e36cc6eb906907060e446e98ded07861d0470940078496001a006c277001a18f2005c6b50dc900260e681cb0059001e12b8dc91bae12846eb8881001236fc6dc825720ba097c6f38687006e220c411887b1b920d1c38d87251bd637a400382cf1b2e002c09482271b460c9c6f0400784be379c12b8dc9110200246df8db920ba1a1c01b888310461c6c6f587251bd21ad433d88a3000e0e740658bd90dca0f4c1b2906c806f001c1ce80091b7e08443578de90cf600dc115804b009e1aaa01bc0091b7e1ac46f586af1bd218ec0038db904be379c343825720ba08341678dd71b2e02a400582271bc20c9c6d1805d0242219c478882702ca05b44128036844f089c003839d1b72097c6f386870746002412b905d1b7e083410883e7212e426c0ee886f0766369c413816d1c26219c32b823700ae00b2005cd97000e0e74004825720ba032c4438dc8800f36e46e980091b7e083412b905d04be379c343800b10de209c4338235076a37840908da31b92197c47b8225044e08a4004825720ba36fc1068db904be379c3438dd3001621bc4138867046e015c0038871105222141d180cb042226cc6eb802d07d20d9c60d87390e76072c6f684130f5a1da232fc00b10e220a4442800904ae417444080cb12162f1c32f83e31055242e6dc80091b7e083412b905d04be379c343800b10de209c4338235076a37840908da31b9223de1939078801736e412f8de70d0e002412b905d1b7e220406588f7041a09d41398639000a002c11b908706cd220e106886510da08dc00282768cc304e46cb4037801e00dc6d343a38cc20e8c6e988830046004c004825720ba36e46df820d0422097c1ce8de704561a1c321823507660dea330c3a31ba6220c05280130012095c82e8dbf041a22041088867104e21bc13b86af1bd219ec1ce822a87470294004825720ba36fc10688810746219c413886f11ee09ca1d1c6610746002412b905d2099220e6dc88830012095c82e890b1ba6251c437882710ce0e8c826cdb91b7e08346e4823502420ed46d18de104be0c9c4d8d0791bcd251e0048dbf041a23dc84b490b8cc2375c11280230012095c82e8db91b7e08341088d2b11e208d409083b31b460ddc1bd80bb016e1ed430948f1844a00246df820d0422219c413886f11e119864418db88747375c48583a3044a008c004825720ba36fc10682110cc223c684b83e307ce42cc1bb4661921636e412f8de70d0e002412b905d01960e8c11289b1004636fc1068dc9042221bc43888271052219c478823502420ecc6d1837706f602dc32586510e721ed43a084111bda198431e86b1216237aa485cdb904be379c34383a3044a08a405280270012095c82e8dbf041a220406582111ba6375c1f48c1b04e60734826886f10e2104c325882710521eb44338885046e001c1b3873b0ed237b21d1cdb90746220e343825f1bcd0e8e05280091b7e0834440825720ba0e8c1f1827310de209c43380cb178e36e40908da3015e0ea4355d09f1b4d0e8e12b800920ba0e8c6d1888104ae3724098816114ad0e8e0048dbf1102032c5e382571b9202bc6cb8dd720be374c1d181dd1b4d197e44080cb178e00246df82571b920e746eb905f1ba5148e18b806b051a192412343658f76220406583e30876375a0b3c1cb081d057e345865e8013220412b8dc90422092c12f8db91bce082c343800907c60d9435586c102ce0b0c6eb8d9702be0a4418e831f1bc2368c24d805d025208dc13fc865123621ec1a3415f82ce0b0c35586c102be092c6dc827f0172220a0b3c6ab0d82057c00483e304be379c4408211051e004c059852282bf375c004839d1ba60f946f083a91b4e059c11283e304be379c1258db90d0e082c44082571b920844145828f12160c6c05280b310ce368c0af8d97104e01740948947006e41c6412800e91e71d046f6400980121aae12f8de704ae41e46e440098012374c1ce825f1bce092c6dc86870416220406582571b921b044798da300ba0b9c11b88651046228c355831d1bc241c46eb849b08761c943dd8de920ef19ec37250719b46032c12b8dc9058609f46cb815f025229ea355c6ab0586220a479c6c1073a092c6dc80cb04ae372410880b9063e0a3438682c307fa365c6f082e5110f058c09c8a6a9107365c06582571b92368c0af812905ce29aa355c8810196095c6e4821120ee2f1a004c0091056097c6f382571b92084485386ab009641c2415c24b1b72082c06583ab075237b46d3873b02ce0d9a355cd971bce2204291804f2146369a004c24b1b72097c6f386871106)) (q (ReplayFast.packedGroup 6 0x89e1f68de9000e36cc41284d71bda19b402f83e30412088c42e890f114a089c6df83fd1bae37843df849d0875089e42c891b10da0fb46f480071b66017c1f1800d04121abc85a827905ba089c0558de11b46129c0a4835c84eb0fb46f480071b66209426b8ded0cda017c1f1800d0412101c1ff8dd71b7e378431d86af044e088c13a908b10b10fb60038db3104a135c6f6866d00be0f8c00682090802126c0e6840703920ffc6eb8dbf1bc218ec14e82270cc2088c42c891b10da0fb41398deb015202ac6cb8da3059a052418a80db00220462330c0071b6600bc01f80391bca365c2a182cd01c5135e10b83a10e820dea200c82500be0f8c0068217000e36cc10486b70e8a10243d6840106f6375c6df8de107020e7c1d0829d1b4e37b401d866d04462164430891b11d221b445e84d7059a365c330822704e5135e0038db31bda19b437286e90cf2145c8328de4893734ac24d83a309ad1a4647488bc8d0b001c6d982b51bad198605280a9014e36fc6d182c10d76197e183828c8937003424d82cd09ad18ee10b80071b660e041c888f306f518e641e88588c6f0ed40038db309df19946d844d79b2e076c6eb449b9bae34ac24d90ab0dcd126e41282170c860dec1cf82fa88cf190c32886e687d7038c1d1c53b0c25089e176824d1b71017e6eb8227042e017c1bb816d05f707646d3405f878636e41e08de10766017c113800d042e001c6d98dd7074637b4842802302da369c834803b05f60ed61328de685f7001c6d982090cca1a1c11182fb123621621d1c3c11bc2017c113800d07a6375c0038db30722127463c8bd907ce36fc15f837583b6365a190c04903190bee0038db304122194436823501f20b7417d8dbf0e1a37aa171c1b107c1017e0068217000e36cc02f8dbf053a375a02fcdd7000e36cc15a82b71b2e37a405986bb00bd089e1cf86aa84370c1c6f58da30d12017411d40f985da0f9c13a82730c6a001411d40718d5e1b4a02fc2bf051d015e271802c806f12c42d284c0801b372402f83c3001a0f8c01b82dd044e36fc02b8321000e36cc32586970d2237ac6f386650435015e1f18d2b00220074038806f00d603e46d187430e820db42f180571bd9089e6e4805f001a00dc18c8deb0e36089a01bc3c3042e00dc07c84668437085c0038db304120a5417186b104ea21c4487885d043a087c1c0803b1c26369a07cc3e30786085c0038db30022006c00e806b06f6368c1c083a11bae37b410d885910b6217448d891d121e21b443e88a501f236fc17080ab0cbd03e60038db305520ff46f082eb0936209c1a38de9024604a46cb82c701b500de1f183c3042e34ac32583750e861d041b682471bda0044038806f00d6178c6d180571b7e0ff420380371bc207d417581e316d1015e0038db30cda08241708295015609cc438890f10ba08741ca8da703720632006c05f0786372410b80071b6608241d183b507d6135c39d82911b7e13bc32587390e82091c6f6801d00ae01ac129866d06ee368c6f3838107b202ac10e8dd710b2246c436883f11da197c00683e71bd63784248870903c2153c07c44ef842e0f0c1bf801d08cf119c12344d7842e19243288247003a0dfa1f5c05f09ae08fc1f544d79b92017c233c6970d2226c21f5cdc900be0f0c1d1825307d636fc190c3211bad0c8e221843f16f10036358868500190c860038db3052a0f0c10b821b10b2246c43683230156368c81783211bd637841f6c6b120210fae6f38dc900be0c6483c43b587860e8c10b801b004602941bb837f073e192c6d38dd7048e086c42c891b10da0c8c6df80b321390c8e0038db30552082413b865f0d620f9c1918dea8747085c16e83a30036008c123864b06fd0e8e16e82170746091c00e806b06fe368c32882e10c750e8e16e86490d2e0a446f582e31b7d017e6e482171b72017c16e82e720ba0ba41728da31bd6378405c86c107fa0a4202fcdc900be246c42c8dd70437001c6d9820905520ed46f683a10e82086c6f48669043a087c834803f1bca19f42d6876c8437085c3a083a30742001c6d982091a5619dc1f5821b043e41a433786651c2637946f383c7096e01442d684ef09a90fae33b80071b6600bc01f803b007237946d38d97096e16b426b43b5841219b41c8821c80bf36e46e4835f042e001c6d9820910ca21b41da866107020e7c1d08da71bae37b415484670d7e36fc41583ed07ce0fac6f0872700be1eec3de8def0c6e37ac34486b1110518de25485a38fe6208202fc0071b66082401d821b10be23fc486866d1a5a34a431b82770c6a18e43598235046e1d6402f87790b460eec30288951246239231bc0071b6619b41048005015208dc6cb86370d0e1d646f385a50ce2379402690ba8e4f001c6d98dc9055208246f486af202e09dc39380ab1bde368c25488228d7f1afc36086bb202d1afe6eb909d000e36cc1048dc9055200ec10d885f11fe243442e890f11f6216c48e887d0cda02cc1478291058e37a43df9017063a0c7c6f08da3093601741a38237024618d431b86d30eb2145c2d280dd009a3792233c0071b6608246e482a91b4e00ec10d885d121e22946f6886d1b720f8c413882b1bd236fc35d88290ce209aa1dac8a710da219410b80071b6608241d983b5078208cc34186350d123784002805d1bd6368c35f82771b7e) (ReplayFast.packedGroup 6 0x17bc45150fb834207ba3f2c6230fc940763bc901ca18f17dc8634881842e2202854c03d215109d61068274801b08540064661842a1982835c67f20d5421610b908489ef1a5c27b5051842a4142386c2150e1908ae108822a899f12dc26744d5896e13523a3c59d0e8d05ce2cf8172848f084c1234289842a0a222dbc5990b6d16c62cc85b08b6b16642da451589761452268c4b709a1134e25b84d289d712e42754291842a0a42145c21505150a3e10a828e851b0854146437d842e0df21bfc21706fd0dee10b837a86ef085c1bb4379842e0de2709c2171c25436e2f990daa0bb11d482e507b842a41ea81ac5f3206943e60cf81baa1ef17cc31650f589c2178a879c50d0a9143c608390ef8392120c0f850ed9bc21e3a875c7d10a9943a60cb83bea13f16643af909e8e731e0439c50e78f4e1002404c757101143963788bfb21c7161431550e19252231e47588c69013165430f84371011437e46c892890131f140be8808a1bb37bc3c840fb81f60404016502f8bd6187c81750db8b1618aa86cc5df0a09435e3bc878ea1ab1434695c5810a8924863bb88050f32187c21b875121361f12469c777100a1e642f3874f0f1e244c49188d3124234aa830d0610949434e35f84a4a1a312240f950cf8c461ddc3f050cd8f561ea432e50cb8c221f62429c8b510a543261028203144d431e0d0809d037524b63c98911125e188c49687e091371e8431184570ef61f8239dc73b113543163d08457178d430e40c90b2a1831de43c949478be2251a200c48d080142fe060852aa177035401650b9822e40ea2d4c5950b5116be2d788a3098e1b9a416c6b51ba5003e00788e91059251e3b18946a16b17dc04e816302c202bc071804d009213fc2ef81ba91b323ac46c50b38bea18b2858c06d0239232649788c886d31eb41b450ab8082036a415c21510552ba6574820114be429e82d8bf6a14716542f3817d0eaa18642d548a38b32228a850c69f0f191a162cc8684920b241c482509f898e16ba84ec4870d3521e649a890710f1426e3c7906da0da248284bc8231159423e2f5861f0b2a05e43a785ab210f37bc3c7502f8b2a05e48175079839207d283ac50d0c2541ce3ad865ca023185c808506d9246244a834c85111d624a2808c7990eee16542f3874f202141963cd875120bf108c3e2505d8f06206e40d8db2a09b1654817c74f0b5516ce2cc87630b65409608181608877120421d50178ac6047a808c5ab11a6236449188eb122624c4494878b0fbe1c3c3e04defa08e244a041c08f010600b26f6c7550f1d37ae1dd889587ea22546f4c9231135379e3cc88269bcb010406f4893925e224a37dc6fb1ba53786414891091bb24bc46e85cc9ba71df43c0865c9b7f0d7c1dd48b3916a22ca6dcc935119b241c4664db38f4e1fea6d1c7510f1d365e3bc90249a5b179c695c61f0b2a1d3c3e281d90b5534a640f862c978f0d8420649b3890e40a24d8c8190c59251e2cc81890b6524362ce86129217405401648ff88da40a247bc58f0c5523ce1dd8897922e225a478c7ad0fa91afe35f892c91db11ec3fd861103dd2356024818d0046038a45ec7b3090e2002452c5990b65228e26285ae8b07160c2868546910f19c437248858b3216ba441c6b506e922060b6837690fb1bec37f865c90df1e6c20e87c490db0d847d9436986d2103a432c47310bf06b40f7485d838e03ec0f6484b8e76234a415c6bb051920a6497892c8d5f10c435748278c461dec23187e0904b137c282482392462482404c9250f7a16aa3dfc36107311ef648b88d48eb311fc0d690288e77248c49847398d161fe2393c92310951afe49788aa8d5f2024355c7990f891a6e0d090288d33071c0f7421f807e087a342c4c50b61144e28990388cc302cc18c90728cbf01ec31dc865123620ca31bc69b0d32178a24dc6c10e0d10ee3d984018f061fea1fec04901c50fb61d68768878702cc06d43b58092405406d43758ce21b9a072c0bd0c250386070801301c903e610b80f885f719f43b442798d6a0b6213ac6b105ee02ac13b421d8232086e03485e281f305b41d39084814b02ac177827680bf00440c6400d8172197a003cdd7014a0f0c6dc83c11bc2017c1b483b3001a085c0038db3041208746d39069007603e46df827904360a4c34282b720ea365c6f480b30d760a3418483071bd6368c344805d0476219448d88590441086e07c8dbf000e41a46d38dd71b66082413a88591236219417d9075178e0c2410d42fb857e427213cc0071b6619941da4275800e36cc6d3803b0c6d03e60038db31b4e00ec6eb8209053a03e448d88590c6d03e6432886d01f108760528dd700be0da41b7821d06e9089e3348db0843b01243768192814b001c6d983ed1bd2029415b8dd6814b375c1ba83ed1bd2001c6d9882509ae37b4336805f07c600341048227057e375c6df863b0f7e1abc10e822310b2217448d890f10da23ec13c86d3014a02ac28b8da30292037402482fa843b0fb46f4800d044e0afc6df86af104a135c6f68dd70c76001c6d9866d00be0f8c104800304f221c4487885d0439089e1f68de9104a135c6f68217000e36cc113803b1b4e0e7c70987451bae18ec3df87d917bd089e41284d71bda085c0038db31a5609d41138381072a0dec6d387450092064c0c681b90c2640542d7853901c5))) (q (q (ReplayFast.packedGroup 6 0xa6414b8e0ea3b7192c3b651d9809e475e33f822aa3ab202c66251d390162ee28e8c09f0a01473e02889aaa39b042c0b050e5901643928e5c68f0d1a178a8e4c7050659471e4058b8891af185429588d70b55471614e82a91ec1470e33d82cf045547063bb8779153146fe2f391bd8eaa18548a851bba1be1aaa876c79921da1f82665c7770ef2332a666c5e718ea33343aa877722a146de8a891b70eaa2c528dcc7770ef22c9a8dbc74f22a146d62079051081546ce1ef83d9032146c6163882aa35f11ac81f51ad86aa0b6a8d2d1a5194946ae2f3874f0c2e4542447c8d9111d1efe21187bea3531d543a88b52a34f1d3c63a509ba13641928d2cb531992349467588f3832e1de444d845706c223cc49951a3900a2d528d0c8051665467e58a8201233b2a1c82d8c94a1cb43b444d4195a1ca13f20c8c195002a06428cdc74f0f1d20b63d3846f105a23c2051c0130145460e8c18b5ea3331bcc3f25197817200b28c7c08d0059148e05c8522a0ef1aec83b51618f42116c3f0513786da197288ac8e32039444e059828ca1cb011c4d550a78976184a82fc4bd0a8d30062f081f497ff116c89b436983920da25fec04b04552fee3bb878e8d4b1a94353865c905b1f5c33b881b105a1ff25fcc79b20bd2fde3d9840e97c70c943844ae99152218a52fca5f100642cc57446fd8dfa1be432e4bd98cf2134a3c8c7790f212d6e0e3810f03d9297e5fb8ae90bea2ff45ec89b1180244545fc86ed0aea16148728bfb0a160f5c52f8be30b7a444c5ad4a5fa22a2fe45748bfd20b6297c06286ed0b0a2fec2fa8bd91362300430e857507ae2f8c5ad89311266230c471852722ae45825ecd0a7222a1ba45ff8bf90d962ba45fe918f03122f6421b8a5f01c2031472951598de21e6441491590fc6039c21e81f2a32b04d40ef518f97ee2ba42fa8bfd231e26c4600911517f218742d884bd0dda15d482d858514be2fec062852707ae23045f1882916b5463e5fb9115231e2f645ff843717f2416c52f80e10dd203143658e52a32713ac2f1518d8ed63fb25fecbfd231a2ba42fa89b118021ddc2f3918f17b21d5484390a2a31b2ffc88a8bf917fa46340ba918f17b2179c21b87570c2a16ac3de89250d961f228c8c8c7126d37be2d38def0f15463e1ee8ae8a31b2ffc5fe8ae907ba2f643b5918b8eae05f48c4c4371db5461e339902d230b192c3b45183818a1b2c734518187ea2286450892aa2ff1cfc3b4517d815e036a8bdc7b3100145868b08ae8a2f3137c2b551778112068c0dd51618f1e1de48b051758bfe14aa8b9c31f20a545c628588bea2df174c2f081baa2db0134268516b809a45a633e84d4a2cf135433c8548a2cb07d48b1c10d022600b28b0c3d717c5457e04d835102b545761b88746a20f1dec883515b8d0226aa8acc82911921e6437887df0b8e15625f5c6b50dcd2d6e57486f10ef6226c3f28beb087a118c34d8b5aa2af12f43a48884a1cf20648735155891a07ba8a5d14b0fc9454e46689350fc9454684385aaa29f0134269514da1be1f028a5c0e7087a07c2890d121126945262a98db90fbd451e05780dea28b17cc31551438f061234400514180c2028a89fc8110f3244c63bb9130a27b121c89c513b803a063289cc7b30ff521564668854a26f1bcc3f151358f321f7a899c5cb0f1d44c637887dea25f151402684d4a25b012406d512b8a1e1512894c5ff0fbd449e1438410a24b17b431451238bd624823dbc7b7001944864668556a23f1e643bb87de88131024309511d8b2a141428084d9097a237c82385a6a237008c0c651198ce640b432587668acf1af42b38514a22f011c26848ef8cee1b92289c1af11dd03fe07f8512a22b436c5fb50eb9146131487551139b72154a46bc8c511ad44464498d96a21f181449b510d8bda26c2418c8311211442e0d3802ca2131ddc883c7990fc144163078572a20707b40e48492a2031b2c39b50ff8cfa134a87ec0e702b91dc6286856a8ed71dc4321876a8c7b069c0b9400f801e18f22d9c5ed0b65248e40c8922a0fb206421d50718cea134a808c61f0f3610a43e2492f80a61a0411549238f0636ca48ec7a70ff1246e2858552922f014426949158de611843f2490f8a66184a483c043008e16c247ac0670bc523be0d4802c91d714942a988c9118116be2cc85ae91d3202c808421f8cde087a357c61f0d5d148e10a8522814b082c05248b5841241f2119c20b046508de10582368477082c11d4235841608d213bc20d04ed09ce106827284f7083413d44bf896212fa260c4b10981130e25884c28447082411145558c4215522d5c5950b55169e2ca85a68fc3188c3f041e58c4a07923f1c6230fc51f7e31187de8fcf188c3f345598c4215622a9c6210aa5155e31085568443082411048a1916a2282448c8b5112118164758604908f23ac423485191d6214241bc90f106d239648e88e491cf247483848b9923a22e242dc91d10b5231648388c490ef241c43b45cd922e1732471c9171229223648b888c91c3248c47048c39246230a445c923111522fe49788e2913324bc44c48a9915222fa422c8e9108920e64748838914f246c453483f923620fa31ec8f50c792396477863c8c0b239c30248e391c61812470c8e50c09173647085cc91bf237c2e64239841608e21e2c3a10e8205bc1e2837a9147) (ReplayFast.packedGroup 6 0x3ea758cdbb03663ac207dc0fb0a0f3b040f981f10356141a081cdd30ffd03f607e81030059024604880850059436602591c2a1431e6c3e24fed815e047237dc7fb0df61ff2762c60d0a893b0e0e481f0820b139c082856c9d8307140d381ee9d7f200c2574de7870e0eea6cbcae9097d18f60e2863c9a430a547c44d1f88da07c2665c1a711fd31be3c7906d0f912d5613e82d696a71b843eb488f8eaa428c0be842106c2223a591d0c50e76226a4c5c1c50c252486285855691e309f420548ed83960dea3c4c74506f51cae0d5910a87330f7c1ec83d30f120e6447889210eaa18640be90a318de23444498d2111da262c69487a70c5e43dc2e9872b10361fe423c87d70cee1ad43b6864b0e12162458e8ad91b2e07e4517498b8f120f4c1ec83df073223c449087550c3205f463791b30ed63bd44c588111649262e3c483d307b20f7c1cc88f112421d5430c817d18de1dac69088ed21462344449898b23de2cc24c5c78907a60f7c1cc88f112421d548d9861902fa31bc6f3492196462cbc49087492352207c3958b55218a37a44988cca92432c8c4908b53103e43dc5a24921884207043cd889515be24844988c6516aa468c44d49219bd2208c862901116aa200c476489586c2115444a8d9691e30e643c491b307be0f641e988f11d7e2c8c56f898b131a1de447f846d039217542ef81ab034e07c4694876b23522d4c21b8edb03ae395c057802d0082013463284370c3e2d548d189210d56347c492850311c6428275fc8f107321e241ef83d30bce1d5430c817d18de3afc47687b308de2b4c3fd87790ba64544694881115c13afe1e983df07321e24690c7550c3205f463785e72372454487b8d2098df179c401881d23724542478c3990f120f7c1ec83d311e2200c254881d103e46e43b591a918de179c30c817d236d31be5918b5516a6118c21b8fca91e30e641ef88f1168a17cc318859118dd23c61ef8789073223c48d983d902fa3afc2f98d290c621dac2c88ef503f2204451d4ebf8f1205f430c85e707be0e6447883d3192646e469091509a4b16243174d2190162d2268fc5e7168923c63a488f1235131be0fc8a3898cb207447647918ef24392395c7a70fa90e663c491b307b205dc1cc872b0f22200c254881d103e1dac6328d250ea24622632c3d302ee46cc1ef83d92246469466481c903e231941008ac698cb04240838d1f18ca1c2c8fa47918e560e643c4817723661e44100862f0c5a175447f8c6f1546108476e4c6f91da1624666870b18de3bcc68bcd210dea319a666c477020e07ca637c70b1de62f0e37986f118bd23b631685d30baa23b23c8c72b0732202c31685d30baa23b487b8d168e570e643c481770bd646cc1ec81f7176a17cc694876b178224843a888111786207477a43998f1205dc2f591b307b20f4c3aa90a3208e244c637839903ee33343c8901d04021c8439687170e563afc87b8a4a9d7f46cc1ec835b1d823afc7628ec30d6a19dc2c885890eda474c32584af08f21c22666c1f721ee2e3a637d0a3208e244c30c875502ee200c40e881f203a1dac8c48ccc87331e240bb91b307b20f4c63787550ee61de43bb83991dea1dac69490f70baa23b46624c6f8f1217ac0bb86190eaa0f4c8a88399a146236c448875521ee18b42e985d511da23fc8ea880b19c60d84210839891a717cc2c885048fc3188c3108ac48f13234c2f387e123660f7c1ec83d30f121dac30c8c6f162a2c1c3a788110ef245440ec8fec98df0f641e9817918de31d48d38de790223bd2637c779193e08046374c9f9022423a637cc95150e20b62f985910c611e263f08d290baa43dc46983df07b20f4c4168c6f161a34a42ea85d321ee18bc1ec8c9f040205e430c85e70b2a436486e8c971bce16ac3c4862318f629fc0e0889b0f42163c2c48931191e324428588e09bcf23444148de6a1bb179c860880b192d43664888829192e379e63d8ccb9016226a653c5e721ba16aa64fc8ed03ee2dfa416c6190bce1eb447888ff0fae1d2433b876d0cb2195c4168c9f160e31dc0bc87771016454264fcb0d0ef218642f3817922a207dc8e34c9388de1ecc3fd85d30c5931ce2c7862e96271e6c36587c691a70f641ef8b1323c6327a3f0d1b307be0f641e98803095212b440e881f11a631cc5898ca5194e332c30f85eb0f321f8463e842908ae226c7c589311266208c47187c70e4a1e4a3f0c3d9103a46cc40f88d3194e32941e98c7307be2c4c2f58ccb0952200c3f0893311c61e4c34f8c931bce17cc0fb8201170a2a1447f859121b1379e04f8c9f84022a123f0c7991bce1f8489f8b8508c2327c0e48c251943045c0f848d3903e207440183df07b20f4c4698b0718ea31dc3bb908e91a7207c40e84a910060f7c1ec877923e247cc46983d907be1de48f88c7f162a05e40fb8201170e2a1c0e481f1020e0424613870b194247d623086f51dbd47ce401877923e2179c44d893311c61e3c3a7919ea3e32c5c8478ca8a3df2b846cbc19b1b2d47b628a86129b2f11546cb51eb8c0a24a28f4c7792355479e3d88800911f223c1cc51e58baa18b28f1d05b1925426e3a8909aa3bb47748f291e31eae0ad471251e5852a0aac1548e28a3c70a7414f8e38a3bb47747868e0b05463bea8eed1dd1c120abc77f51e1852a0ab41548f6ea3bf0a741508f92a3bb)) (q (ReplayFast.packedGroup 6 0x401e2bb91c694034a6c25b86570c8a280480387670ed217b495185b0a29b20748594e939262208c35540eb81d63a4a695c4b7097634aa803c4b725660e62500d14d25364aa440e929f255e4aac9588a01096e401c94c8a05256717b444252998c8a12dc32b87670ed217b42d881892531401e32b86450b421d9c803529f8976194c25c864d0b124a7c2b650078d96193432987051416280c3a786f1200d4ac69558a06a55f12dc25d858f0a894ab60fb898ea55712dc25c85f30b22027c27f52a98cae19148fe8c73105a1d9c5038a010d9628143a7881120154a9e25b86570c8a17c42d8888503121da2952d0df0f854536322865325361b9437184b70976453491380d72543163c2a3514da29a12dc2fa85b10731453694d86530c8a1b8c25b8657254220748a685ed110a23dc3b492a38312489a8a6c17521b618948a68a06a543006401590b323fa063a8a6ca0511d2282a7ffc74f22993ff67fe8fa50e2a3ffa94fc10b0e0e15aa94ec7070ae54a6e69485ed07314a660fb8982a44f07dc0fc893ea44b489c9125297853a363294ac219241a0adc91144038806184a949c85303bd4a4623884aea51f1eb43eb4d219a423c62946c59b09724a263c19288a5171eb43095289834a178a943c2c10dcd4a1623584aea29b185c8a685aaa20315f488043f384fa0b4c1d2840a87e30fcc30183f08f930d0c94247c38f8617ec3e452858d9a1cda926c0b90d824932941c4d50a894a0600d80daa16f013433c90b6a36302cc8d85067842e0854209420b8416419a93fc23f00e549f610a828f0ca600b293dc01701c508ce31c8232a4f301ec93bc83910c149d632486e6a4e707dc4d3527183f22aca92dd25b175d49be22e8caaa4db1bc4630526b989a03ac537526980b201ea933c12500b201da932c63924ad498e228844b088a2e2a930c46308ae2e6292fc1e301e5497602d9254a4b7115466c423980b608e292cc12301b9495e02e82fd24ab1a2411b525383f22eba928c6d90cb9172e057811a877328c40fb8a48876f0ee42e583b6801b1aec160800c97c71ad434b856317c5493e27a9090a49b0c7c146524b915220ea924c5f511ed491e37b87e2a48b1ddc40587dea4871d041bd51f58082051c8fa52418d6a1b8a884c805221148fe0b580b700592ffe3d08bfe993701ac64d523d9866226c620523b8be2023c0c381baa47338e478682b91f2548de145829101660b6a27dc0470cea13ec26952358d7619ec16286e6a4670b0c02580e29bc31ddc6f0523186120a32917c6790cfa1f6a916cf15056a3912915c67f07561db2914c01501b93bf636091129c4f1b6c3eb4e0d9c1a3bf47b182b51c4d3bf614e829f1c91383677e8f1905463832913d2271e4a0a7c727522785460a7470a52259ed638b415a8f02a41b48949068e290542383a906c2a7241948967298f29053e3dba911d22305460ad478352239c620a7470c5221854e3f6290fc14902ae15b290ec0130046063a90dc0270032038a90cca5d018a2fba90bc01f0042374a787cf591e1e0a747c55215a42a485c79882b11e41485e15482ad1f8d48567878f9f056e3e2a909c5810c51484606480c3153d22463aa8890a41f3c9472782ab1f1d483615c8efea4170fbc7255209802e036a40dc81b0ba634a2448d0a302fa236c448839aa40f0c24360828aa40b008c0c95203a02a437406d4ca78eaa329a900c049032547fe30e80c903bd47f62f6862c8d1b1a343c351fb8fba46e28fcc75116611ede0e4840f08161edc0f8410f822a043c01651f7809a47d605780dca3e702cc06e51ef8426084413551e3809e014c2d851af8c8e005c32c818d0ed222928cfc68b0d52455e32087089937091c3c0869710012f7e5ef86cd0d962f725efcc9b0d9e2f7a63ac217042a102c4df4c718c36455a588c5ff0aa5135e1cc85ed0c5a207469483df07b20f4c26b8b0718ea31dc30f82010dda29e482d858923c631c226bd19f0c3e0e642f6862d103a12b425488030dda0f7c1ec83d309ae08040fc91b9162e2b4476091c30e9246bc8f786ef0de22c4408b81f123e307cc30785df0ae547be3cc87df1262208c58687c121b61b2c58751af962e2bdc19f84610de63e8438585851619135e1cc85ed0c5a20741ec84d71512416c64b44d787b20e642f6919f0ef218b425483df23de28ac2f581f714863b048e187490f22469453d86f3235e135c53551efa33e0f641cc86ed0c3e416c2c48c9123c717b48ab91e2a33f0e642f68d2907be0f648cf51e394fe23dc64751578f321b2c2f6862d10061bb42ba850b227e24c446188230a4a455c3e051c78a161bc429591910fbd46de2f691b30e82384c8db44d7873217b431684ad095234a41ef83d907a63b0447f81c909ae470c0d581f10816103c08682150a4645fc322867d0cfe19cc8e351d58e82474e33b8768a35f0e642f6862d095a12a469483df07b20f4c76088ff039206ac8d784d70816103c10a8283238645fc31f8645045219f43398247238f00b42d8804304d5470e2f691a9910a46a445244d78bda135a8d7c27d235e102c3da837a89af135c8d951b78ed219f42d851b3914a22140b691a980a206328d3c27d05a5469640287991bc31e3c6f087dea347004406e51898c6e091a342c5ef0d09442e35c8514a1cb192435450dd809201342d840fb9d82) (ReplayFast.packedGroup 6 0x8948d353bf8d0a0eb445152c788ca3122884c6c9097a4b1a425d109109641329d6c6470dc910d621a93aca77b109c3e3421b80da086a9ddc821105941b6030802c90df179c30b874f21ae41b4437427b85ee09ea0b9c1cb02e5459e8b38546a7730cf41a28a74a2db14fc8b653b78b1e1bb29dac74f10dd4ece2268c2aa7631214478519b8bce466a9d7c66f04454eb636687c2a757437406e53a98a4a4d8c3e053a78992241c86e91e300a94bb64278853118a24ac976536d90fa4db29d2c345067a28a2826c61720994e8e41090b2a743035c2a6539f8c2e21ba9cec33d09494e6e2c092c50ee14e662c0862aa72f164437653958bea18aa265c4cb25654c8e2c7932285f716c417d88a4a727230c411939126c61f0a9c8c61b0f8e17fc292538f920a249a899c5c122654e360ba81baa71705d43ca538988861124635526f88c649ba9c3c42d25d143d60d183668f0b1e1487a53858f0612048bd48798ef231ba180c87906014dbe26f85850be6065427e867d26de1f626f7c5e71bdd4e0e2f985850c5142fe16982d10d9242fa9c0c41126ff1b1428a537d8af2149a899c8e322654b1e96387c2a6f74d8c29652db80ae4b6a9bcc6cb0d9e299a9bbc5ed11494dd62f984df0b0a13fa02bc4b900ad4dce2be833f10614dc62f690dd26694d568669354832b161426f85f3032a20929b7c6790ce213f29b6c783091620029b5c57d018e4da6367852aa6cf170c47053659226230c2925363897a1d2495953618b121bb29afc2951e5d0cbe0ab814b065d4d7641091fc8d5319c4354407f8a1601fa9adc05b0cbd4d663a787c48ec308fc135475d8ec21d7443e53578ebe229242ac57701e24bba0f2c57701e2079442a92eea6ab1f5c3ea875b2055027e04f8504a6a7142c46488bf26a3170c48d534f8c8e19643b451858c7e46129a6d18117f14d2e32286570ed14d2632686570f0e4b921f4c21307d14d1e323864f0d514d16322864d0d514a7632684b90ca612ec94e51518bce45428adc0af00c204621fdc05322b5083e285807f12610836106820f07f54d0e027822aa68302bc08c533f82da0df299ec6470caa1b9a99dc3af2673424495953379fce3ec41548f3ea66b17b487fc8a521fe4ae2999c6cf0686031c7205331817e0a421b3c4e306cd4cbe35d828e8a5f084410a82d08a5314a42fc852e99272074649507189e641c2996c16d073e0dea995c16d081d41362f3904ca653157430953278d761b8a992c4e3011a140a991c5890a294c8632086510ed14c7e98791d2a63b1cfc3dc864122fd4c5e3cc9316a63719043288766a60f4c3c98353198f061ffa98bd29922114c5683d80b30c261ec414753138e824bea988c6770cf216da987c6430ca21b8a986c6bb051508ae33d822aa61702cc06f53098506104288ad11512494c1e33b8766a60b3dd47b082a91e154c0e3d387d6a60309f419552ff88de40da6dfc8971b7d4bf616980dea39f19e48e7451b9046411c30d85e70e9e169c28d807ea5f719fc3b451e7a482479c371451b8a361f0223cc47910354be613783f68b5f17bc2d752f7920e06ea97ad06d0b7d22c648288b0a4c711242218cb0a423498c9088ba2a5e710b43a887c4a12f129484b87c290631bd497788310e6d4bc62be86f525de20c488052ef8dea2482412c5f30b0a2092976c7c722eb17ec8ba52eb8d4a463e2f9858509be13f42828047231d4ba63a886cb0f85248e24589229213231c4844db3903236ca8e4c78b20da1f022b8c62b0ba215c27e0cf1323be3d727bbc7790eee32f27b2cf650ea21d3c6444f6599161d546834e7b9d1639cc14e8e7a87d3193c10a865523910f961f28f771f820fa47e343e5a5d23dbc1f28f64a5d30fbc1f38fb8a5cf0a3c320822aa5cb12e42cd85e2a5c71b3c39b51ef8c8e193c35491eea5c316643d39014a1f317c40c090f882e70dac0b9527f8b9e176c0dd4173833e05ca7cdc1a300e53e36271927e9d7b3af424f849d1f1a3e5c2d28eba9d7b4b7c2508fa31d7a16947cd52df9d9e3f142d28fcaa5bb138c03952118886484296dc50509fe37b633a89aa8f2b17dc05081ba8f1b179c6f64081926237a41fa407f8b2a1854470400180fe000404045bf8f1a16fc3ca52d98eee4b5e3788fff8fca36e449048cf8bce3ffa088c111119d26964d289a700594b560d1808b03754b4631685d325a14b4e2419028a3cb47940f952d18f4e123c3fd52cf8eee1e843789148883310641a084a4a59b17cc87152cb8bd605ec8de52c983e6175431550d1835a4342963d0df0b4d4b0e2c492c3258b174431552c382161c0c2b8506fa0de08da960c5890c5617442ea856d0c1e07b290cc64f0426085432a87050655484621f8445172d4696908921896271ddc8d248958c362c4a0e1c1c311294a1e35d9286a4c3112c93052bf8ef6245295ec1a703d9477e14a91dea18317ac8604b11901a2c42918c6c1246148ce0599232a2ab06b48aa436988fe0da210fc209043d1d163a186510c961c243a2880091d3188c47452bb834223fa95cc5ed0b6147662fa8d28875f0ebc8ec509f8bde427a588c7a1088a433a3f1c6f116221f8a1b3c59906cd421e3a790870b4d159e30980bb0acd23ae28588eaa56f072494552b5839207b2954c41d16254a8e40f91fc935b1b2c36689aca53324c48e3c8230f81)))) (q (q (q (ReplayFast.packedGroup 6 0x45545e886990c1618ac2f18561216129ce0e083f6883b50d454a843f083a50dc55e92a9125622cc252833d03f629cc528848f269a0f745425437a1b62adaa1ac7bb0932080c9d18a38a69b080c51c4a85950a1eec3b587511f9546063cd91810f89108e3cd836108464d329eecfe91e5e0a847ba53119ba62472932c0b32105488e06880d90059453e20d93dc8b6f4c442db88a50a8617bc8a74f1d8fe60c9c3854ecb8cea1352763c51f097d18c62fa86309d370a4c37348b5856e22d21c9d26504410e361c692231d8e0e441c18eca871b3a6c1c98f2d071a3c621c9c38507263c7274dce9b1d3a0e1c7514ec7a4463b1c1c58edaa4470e541c783891f794836906922305760a947044ee7807e00ec77354338cda0e5401d8220a49700d4925807aa8631994110542f846e001413b52478bee015c016808b09fd328623b8ca09b7336e4923542d88f6206aa15c82911921bc42ac81e30fc550a64988823112920c6365833d1061509e0308feca84b123c4105423829e07140f652d7834604040f64fbf8aee4b5a78fc2a100e13b361e083769d4b3efc7668ea5070a3c7a766c38f07063b327dfcf2f1dba0e247df5421804e006406f43a7874e384aa0fc01d00460472a0ec011003a064c96a51538aee454a96cc57725b14a4e94988daa8370ddc440816f037550660b581cea82f1bc42ac5415912a142c2ca91eaa49749dc10f509581720a42032c065048d09ce92584be846b09cc84a8234a82740448cdc92511c6466aa08c0b90511503e2cf85990325503629e82d6a5ef17c40c392f6a81703540b1540980b200c4092807aa80f198c10584bf1172219a9f6c013023948e691c93ec9803159c60053a78bde4e9aa02c6c3051d156646488290ab1500e40e91fca80301741738236a473500491c82a90556394a91cd4011c820ad491c5401856e0ae41568e38a7db50049f68e0b057648e29f6c2b127d950067898e19055e3ca29ffc63723254ff63d388190fa90efe3bd83bea7f71b0c14553f982d60632960c44f2331440e0d0910317a144a6050882497ab135c1f045598ab2155c2e3912897a704249604bd1834207ca5e7c0ab04e52f360be84331c012f2e1008a569793416c5e646c58d8a0a325acc18926ed1e469fc91d917aa1e445e986ed179e31c45e8858517991e468ec8bd50c2e1d3c2f383d517924fec5ac92bb0f222f2a9fdc80708c64c5c3658bcf27f3436c5e653f78de233629fac01f004a0462977c39907c13e360468f8ca5a3206496852638aee4bba908d26324214aa640a92a8a2bb1dfc8ae52d58bee4b5295ec1c525794cc63629330a407166490151af805246ba8acc80722b14aa630d92a88d8f143c36353f3890a45ea088c4e502214fb61598e0e886b1d5c21a45ad8b5a4fb29a1c3af26861f622a5c4bb096e152a9f8c7990f8d410e2cf859d06f51f8e3f285c70fc515fe82183150afd4fbe36687c6a7db23bc2a553eb8d261e1a22cc45919554f9e66890651909429e2cd90a69ec30a8c7b053bd8d2a1c22971cab1128e2aba8dec50d0add45d637087d8a04317dc810515f8f361b349de504b847e3e6a266c4cd0b6140961a192e28aff14342bf9178921b121437d47ff8cba412c48644758f0611d43ff44dda2be492426e49eb8eaa428c82389130b7d279e1a890248f3b0d4407ec0fd02b5137626e915f03f615542fa90c320b618ac67b8cef19e616243bb8cf10de21e7465984630fca24c482390a307ba320a485c5db0346242a3cec5e70eee0f448de8c8289bb45d42aa81fb22be4f9c31290c320b61bb47bb8cf719de279c4f58cb30aea1624231819b19e2454c96c81bf0c3a1bc428585bd0b86136c26e80f10fca24c449988e111c6225c3cf879d21ae0efc3a9906ea34f0d348d353e9886647fa9f3c94727cb416c64151538de2454c48d51bd82fa46f29f1c34d14bd4f86643842119a54f7e2108c3aa24f0024893802ca7bb109452f53db82f216aa9e1c6e101ae4f0a9d9c01700520632816c1f7166926ae45285b70bde42423e9c67913551ce639c86a9205a1f4a120c24100e5112622493b2a7b317442b6492d8eee24b20b9c17f02e54f5e2fb8187274d4f5610b82130795498e2289262a7a712146d9c9b10ba636ca9e8c24125b94f3e10b821508154f363b187d88aab07ec2aa905b19e937be2c88cf48aab15549248deea797244486b4def8aaa07dc0fd878ba1b62cd22aac1f703f615546f78b3719f61e2c67753938b1218aa9b2c931208e208c696478b8e9e185c3c583d7196937be82d8dee8f1702742c885e70b2a17d4312819b0ef21e2a6f7d36522ea07ec3658def19654d962aa81fb2357416c679517587ae457e0fb81fb223b416c59a455583f61bb42c88cef0dda16242c8857503ee07ec312861b235644742dc85bd19e206fc365850b07ba320c21b92e92726247c49488cb117e231c42a855522ea312407380c122bd44760fd81f723561bb42c8911d07ae4d9430d8cb319061b2c3bc843718dd4d9637685890b2215d40c492b9097a186c6598cf10d96142c9b290d6a3571bb42c88b34a23b17b43a48751114a2cd40c48c829bdf1de42f3874f0c3e31bc0ec91aa8f17447434f878b1bde244425e88dd09b213fa9e4d0f900594f1e33c867711094f16024818ea3931e643bb91c8a78708941ab82daa783) (ReplayFast.packedGroup 6 0x35fc6bd8e5312521814285851914ca16147ec4a5994be2c444988de907ae0f7452d90c514b1146e49094650a36297c5758c0b0c462bbc601861d03f608145ae8a6117a62bcc6028bed0aee142c58887a103822f6e9678b63a6ce24c2579c77728ca13745ae869b157a2f4c21e80e71f7e3012577c51b14be2bbc4904aeb8a36297c4908aeb18062bbe9248aee95d724848618c090a36297c0fd8b5d213a2fb4575891f0f360704218861f0a2e1b2c3748d7f1af622fc102850b14c22f4c6024aef840a298228dc92123b23024a32851b16ba319495d8c0b17da2bac48f882911360f545f24aeb8c3e519480890650e921d3c5ed8b59180d146e490851b229a302a28dc92123b23024575851b18092baea36892123b2302430f94652492162460186ed0d96301c3a7931707aa118c5f2451b8f3206fc312892128ca44fc49881f914c24924601851b18e2301a490c92115de2baa578c11721dd24864908a5f20b6432243cc5e70e9e21e2577c9210406297a576c639041524864908ccc8813142c3bb87990c46447c8a48931126a170c20449218be634a45768af320b617cc69494788813238446681bd08122482576caed0c3a17cc69490db0dd22d8c63294650d9642e457a87990eee2bc40708a27018a15f48038e5f0b0a2bba578c7770f321b2c30e9465272e2f4c5788aef11d2075c80350b998ca416c1008a69221e10746388c0fa59a2992576cb6321b62bb463290db182617cc6948c1128ca303c89f911f181a1bbc379858521721e42607c5f31a52436c6088931208e40bc607939728e1471e3a791c696c72d8c566905b28d52d8e10081f7147e2d8c416881d16cd2d8e2f98d29147e2d949cb8b63221f05e44744ccd95d651f40fb8b5d18ca2f4c6058c05199a302489f8931208e40bc6038c71276e300a666cc651816188c5e98c0528ca34a440f85d50bda31cc3bb88ff199a301c6018bed0f22165430c850b03821e848879160a8fb08045305319891a4c629ffc5890c61475e8f191d69e8f23f49ff498b860e50423f3c59f13151cee3bd87a1218a1cec3f343a78e820e9a25fc035097d0bbe7a38e7d05de3d5aa3dc05109a151e61008a66837306e40da85e2a8ef227444b83b6a8eb009c01581cf214d51ce3a493fca8e30804531546f83f21072a36c1f914c1329e0be8619194d51ae0fc8a2690db10fc4365469a8060e62a33d1fd25dd51964019461102e297aa31c803216551868fe8398a8bf0bbc02e812128bb03cc422886aa8b714fc838545982ae14fc07054578be2221201ec0350d9e501a01bc03d006d5156189891ca8a7011c5ec54518186032451a544f8e361292824d16320914e76a27905b1a25246686b891911664e72a27c20515812ba633784c115d2087aa26d1550c22450aa25c10721a1512639585e28b9b1dec44b85cd077e1364116869ca1db1d3c3bb90eca88f120c34d54458dc24a3a9bdc1790b51438640191fca163041c07d90dd120e056a462c9b3090e1ecc2f090b103e1213e87087c68bff213c42988c512561f1c3e185ff26f5102607381f0880f101c20453db8c324f6aa21c60111ad4e9e0c593a6a88316042a3543f903e18ba9bec61d018a4df2834d06903bd508e0d0885d2846020a9cfc79b0b2a1d3c3028929273d50f629f91f6a877158c38554399032209438544bf8cc612faa1bc1c90f66121c208542f8d121ac4178942ea7df20f484581210c6a02926cac0351b293d4e7f58f7505e23d4a400c48f022e200430686110ae6177c0fa53bda3ba0b4452f534da2c60c6c76053298eaa454283dd07b0d7603941474dcf816203725c2cdcf17094c6e10b8215082944ce13181baa22306840f64f9f83f629121fac79b0ea210b41b0877907ea17f4979909b123e170488843f58ef20fd46f5913311390cb63f9832c970b2e145c34dcd9c8604d46e64e45817604726e7c7510eaa2f025c5ce45026a373a224c4491f3e2e2c2208b6a9f3f10fc2238b6c9f3b3e747d0870f1f3d4c2609581271b1d2e163a78b849b3f1e0c2f14b9d8d962e72224c44308912f5e1538efa89d74c6c477406789e2019c2754bcb9b3e04d46fa445598762dbc22a8c2c9793178c35e93bc95cb06940d084909217067c485455b8d7a156c28a4a5783d64ca23c8c79115ca2f245e547919792295c2fa862d0f222f5a97cc0e722052f5e1028a5e8f231e4440e8bd6899f19e429e86e917b2133c02891fd0fa24dda8efd1df2037406c7eb870f1fb1477e7ed8fe10e463f92786cf0d23c2477c7ab4f0d9e1a3ca414d8efea1bf1d3c80890df209941060e381ec959311bc40d4ac7805a002498445698ad2047a561c033047218e46d84abd83424ad255bc6f701da44843ef4aaf8de215ec3cc910112022a8e46488291236171e2e387de952b187c21c93ee883b10741cc8aae81030d84040889a884f1e6c21392f894a307245634a39880218448aa441d883a07ec528441d883a28e2542c5f3136128e65648a85152a112c31188170ef22adc51c81bd03922a8c58887a1126e436c9668abd1586187428591530b86181251cca85152a112c40b8ab7040628e486d92cd03422af456181ed01ce4b62563c4832081107640b8a85286e2b1c20e8aa3090e1a6c9a65437903242cc9a654358b0246f2858c56710012a161eb934c8ac317d40d68783091a)) (q (ReplayFast.packedGroup 6 0x273452e4c118976166c9454c0d8de2203c3f24c09818e397a49bc807126d2fce0bc8e0297d3267c36589a696c31ecc8534a5d896e12ec9504a1f8392347a505c5f7096e12e405084fe8f731e8489841e983d21ee4a31880b10060f8c50f894f21ee282a511c20112ed287e4058811131e288c63292728f7325a40f487b917d20064329802b0c9a29745b0870517e6287c0c78a21103e1bc477981d91fd52fce4b481e90f722fa425b8019005630225b0ca5d12d207a43dc8be916c20f8c632894f24e529764b481e90f722fa45b08a5d18ca500c0fb89a294bb10a43cd81c116c212dc00c802b14ba4ae41ec818c94bb187c3108a21227e29744988a0f10461f1c3648201255e10725f4c62123b24a9c50f81c10c3e2fa45108a5d141e436c5024be998ca28044d14b61896e26349598aef0e92263c808879b123e20a4898940313251ee60f489690b2a1ee430c8b610f361d3c5f481c108524044501891f130e20a48988993103a40d44c14be997ea2d863dc8b61131e4ac45f2c20112e12d8600c85a100561ee40c781e907c625a4329864d103e253c3828b61143328640bc898294333bcc3788a0a8f7307a432b91d90bea0f8c32983d5229a1ee49a481a128e9273606b86e4929f50b45f9447b88f643ea437cf6b1eb60aa4781420fa3364ed20f4c1e9255607a45f28969139a070410288170be6083c4378be8841f18844bb8a190f422c44107896490df4a34861894f10de25c24e6cbe5139a27ce102841c939b2f944e692a713e52fa6101893e939b07a42f781c117ca106c4b48621096e0064329802b0c9a16c44428763031a08148618a190e0a25dc4b287a116221bc4285861d1262360447041e997ca07a44e68be898134ae495983ad03192bbe25b801900564ae49598763031927368618817254e2732501c79b0c42142c57749cd8972166c2fa92892186281c4e6886f140907a65f281e91812205c26e899c83d32f940f488211406282c40b8b111262411c41191fd140e34b450241e98ca61934382934512d212ec2cd8c0d0c26282c22286f108363f240f48203130617d41eb9348981f080c4c94c0d9416111458886f1127222cc20d8fe1181a42cc5f44c0d902e1f347f28725094930261028960980b041c88849f3840627ca5f4c20313052f965f2880317cf2fa44ad90b317cd2f966028be5181206842fa92e521861dcc4fd92a713ee302e3a7941298132fa4603cbe712b52f965f48be512b530164cd8be903f2256a601c74f13ed2fd60bc90de97e71e9ca3a4bf1901613725f6d2b9075e4aca5f4d2ab13d92f9e100898097cb25a44ff86f10f4249144f689310ca6193438281230c42006401381c1143227bc06e850b018a187469e88e0943312dc00c84bb004e40d42c588210a8e151437080da864b0c9408e4a17a52a483250ac4291129280e3d0879b144527ce102893e939f203c40a8a2293131eb44d04969931227cc1028a03255625a24e1c5f10b6126860e490a69313273c4d081f713122f941ed89c2939f2fb450b89cf100a28624e7cbe513862fa45f68a1717ce273c3bc8be5138612dc8478a1517df4ae41d692b297db207c87b8a0297d30f6c4c44a1998ca28625f3cbe5079a270a5f2c6570c8a0e045f28a1517ce4a8c3b44be7896e4aca5f2c5a107312f8623b811c97bb341437a8c5297b743748be4b678d96186c285857716ce155c46588c91186240429581390e6d2d9e365861b024e04c488089090a552d9629f80dc96c317cc6944b5d815e468c7f64af3832600449f64aeb89525182557c80521d929a68da828d0ca20dea533c6f11545299669485d511fd298e2438db2916322c439b47398f4e1ce2530c1770c324ca252dc17d0c321ddc9944a598c1e1512490c48f0fc7041c5e8473b90522324378857b0fc5146e18a835c8a33146c49085190e76297c102873b14be07ec52c909d0d362af43ac843d01ce416c86d946514c629a452d877b1f7e303a52cd05b147d1cee95d873b14b22bac51f4a59a1b64aec39d8b5f23b22d94a32812301c22964966881d16c224dc5b3473b8c4a476486d946515d607e45318a670c3a06fc39d881d14d2303c52ec7990eee15dc285913f0de22d8c8a4473ba3b2436c57581f914c64de407086e928ca39a40ed8fe88a33146c490873b0a3124de3cc861b0d9615f428586f1155e2a8c09c87e1918214aa39dca610fc2436c57580e123b21ba4a32873b17ea2fcc5f791a50c3e1b2c3cc857d07aa397c5f085850ef6401c5f8473b83f2476486d9465126e1bb4966857514ba30446098b5f181a06841ea86f122b22f9c48f84570e7640445ee874916b1297649b86ed0aea4b340e090db23b21ba4a32861d14ca306460a86230f42142c3788bdb248924de0e090db23b21ba4a3292cd14ba18745328c19182a305c31187a10a1616541ea860517d224dc44d4a65818a1b2c2148e5294bb436c6098c0d07aa1bc45f384570e760f6c5ee47e195d6297496691d921b61f849cb8a6314d2299c6388a648fc307048ec90db28ca2bac5318a6914ce29943f0841d0c3a1e84214941495df47ac44a4aeba1b6164441684ad2169298640e90f694b31ba4a3281f923062d9228cc51b1242416c52f90db0bea08145318a5d0c3a07048a7851913622964534451994ba298c070946514ce1ba49bc88950f36) (ReplayFast.packedGroup 6 0x35961288140806f2974149803b137235843328395044621843488036937309a40a046d38b32167c0db8043031d0c96430869121510506693803304321b4c6ab836510c220e40a089b91ac236546a0826b1ad20c946b24d699aae297410c82d517c6359638d8d649373355c019836510c220e41298d5500b604f403d472185d249720a0cd5f0e5e35840a0803306ca218441c807b00b6094c6aa46d39a4e00cc52e826506920d5c12683651ac23554430805b10721b4c6af87231372358c1668d348da71c84019836510c220e452e86d31ac6182c304860700f61c3c0958d651a82158c78e8997023d1c86019836510c220e452e8d690e42358c369c2cd1a6a04d403d436594ba0a4c6d883650cda19941c08d670da635826bfc1590c5529766d18a5d0066098c6934aed80b601ea52ecda30a32382469a8aed04c6349c1328a5d1ac12bb62e781570c5529767018d7f0cda368c1ae824d14ba0b746aa8aed0441382615a8d5a9c07368c2e784ad0c5935fe6bf8d670b32173c31687d109d535fe28c8d7f1ab51b4e2ce85990da5368e6d18d5694bb16641c0838b072a35646a28a5d2085368e6ad82a90a31365e35a87089b2b0164096807a8c670b9c319459b8082166c2cf80af20d936066bf8d53054a352a6bfc2b7053a358a6bdc5cf0c2534f6435884501e934b614b8e52854f34b41538e25054a38e2153c2bb054e3d5a696ce411eba0a8c7c94d2b9a560aac15982991e0d34ae6958e19052a38c2695c29b055a382268fc63f0c821c1a666c021004e04625fbc67705b115962eb85650c2520be64281fb170109e6383849b04f11b4e339876c880b20bc3694403880a100a4dcc031026e01ea4dbc1c917ed252606e92cd13710d161a289b7067e256a1a2c33d068a2522192c0af0296158c0358324921b1ecc4864455889211521fac81307e9327e01a940694330cfc50c4a0f8c2e283a119c03f0465324e0189266934f0c9c4d3487f827e21fa3dcc80b0f712b264059130929f2b244a740898112412a574c03f15d117a62f4937a9833199c7634c178cd23c7a60ac80f2581304e1629076982301d46ca4c0f829650f2603c14722b522d62f493da8cd70e3c45a40378cd600da5f9c805223d02360d7808c97e34a7406e4be9a53e03725f2c0bf26fd1b1605f86c496c334ac06e4a5d87ae0642511c62126a5288640592ce943303b49784a0f8bce421a502c57d204928062f58da293cf03b49b949e190224e1a4efc80b25b1277640992f293ab204497449d1810a279a046c08d27a1091e228926e80df091c03788fc939f068491d80fa939b01048be49a982f22c5a3dac7b522b908ce3378d97043d001657584928007001400182331b61269e3f9943a933f0854760898f24fa0a2401081130a0d265e30985db03dd263e10a8013004e02e4283498da8220a240e381f08bef17dc04b81ba90ff04f409a8e3c8c6704c41a3887f20fe21a46d886332801261e9db90db2505260e1a493c090031c0c40045558e0606842478117100207d42ee91048813163c96441e9a8c6137206ec0dd03d210240fd81f903ee256c4c094630aa924fe3298645139907a60f4893f01ba4a6c0fc89ff17e2256a0f4c1e90ca619349e989b110321c244bec5d3123925a628590be83d307a420489d9127f07ec06e4409940203760f489690032194c015864d01ba26a4204898313ca261c57789df031e24fc87b899e927f26a40f4840912fa261c40f893e930f10240f480dd1352260c4f2897d13c2261c88789de930f07a4204896901ba26a44c189e512fa17ac25b92b30e921bc4589498392fa319449fc20313b1102606e875912d203744d489dd0baa07246088997131a319423689a7127e102486d89831446443c502493f97ca263a204c811139e264c49f89870de215ec30f8408939f273c4ea910f13a1273e3bc88110c3e327c5108a0f083a1bc42bc8408934f12dc50c498d932e26344d48c06932f263406e89a9255627b452e83d925dd26364d480dd039230445b089cf093225a425b80190ca6195c015864d0c8a0f845f787670e0a20840c789a7131a1bc480689971ff52d8606e81c916c1277606e89b301ba072460893490bca17b44ee88ff205227ec4fb89ff087a2aba4eec0dd269217b42f985e5039230444d49029140e10f424c89a7102643b44c6c203131926a606e81a113ba2fa42fa89a897d3037484e89dd81ba07a45f489d913ba416c102895297d306842fa92e50cae193463283d50f0d23763bc819711b9297647f85d5096e262450cc5b5143212dc4424a19875a16c22dac4b7003200ac0c6934b0b6926a63ac9348934f303c4ff49978b4a3bca45ec9971179268e89e89978bc226ca06ec0dd0d5f266c102894520b626721f6c74f10261ddc8cd86ae81bb03744d183ed134e25e68ec8aee87db03744d184b725664ae432b86450f760fb206ec0dd12f2269a06ec0dd0b4207a44cb89690032194c015864d23b2207c564818f206a26a44cfc705101628624bcc1e9132e25a44088c9313521e649b2913e81bb168400c86530cae009c322899f133a4aac4a280dd018a25e44d386e317d21d9c3a78e6692f3267c4b481e9132e29744ce92ab128a031400c802701ba1684329802b0c9a47645648979031e1c145f94a5d8dde297437889a894bb207497f49cda55e))) (q (q (ReplayFast.packedGroup 6 0x19ce009911a8c0b0ee48aa8b1b04022a321dcc3b9040214760fc8ad685eb1e9c3d981c3085a10a40e0861f06461ebc30887970c1219cc3ab8d5b02ea4cfc8fe88030fd61fa43f690fb05ea1d448328d55123e0304197889907f20d8428e81f907ae2e3228ec3d7151911ee7b98eff0ed219dc23d432f84da0cbc1f78fcb0ed24bec33b8f2108f70b6494a8a5e865f3ef43b492fb1c1a2fdc52f42f5a3fa200c2f8862b1ab64cfc0ba84290382492482d85891256277456f8d751f6635c47dd8f1908f60fe413682f508aa14741978e488a3b09b4060829f27c64ef223dc61f113e22644288605123e077c3e3851d08f52b7e1b084dd1719277697d93389257069444ecf4707951d5e33987a7038610b41918f650852187c30890b310061fb485090fb125223648518bab03f207a420e46738646184485987ed21f62df40fc81e914f911ee40893e6885b070c30f83230f661e5c2168c790ea2204421b87c51252249446c88e32146335423d8b990bda1ecc308862d22aa1fb465590fb203a2ca223dc1f7165207e40f48a9a885b10b43d98c65229a2dec0fb8b08885b070c8a684370c3e1ecc3cb875110221f1449488d9214610b46329403173d10b63d981f728062cba206c1b117a90bc637a8fc2838718440e1867308f6070c33981a10c2234d421683230f4e1ecc66b84210ce61d5c3d787b10f2e4c641bc8cbb06c23eec44e843d091e10341788c50913b19cc6a581c28ce7070c3d383230ce645340f487f583f22ac2339c7a7229a2eb223ac6750ce622120e1c1c30eae207423a940325dd070e3fa81c306461e9c417c1f717591fd6632861122aa0f820e1c757085a0c8c3d38b3d0386319457041c38f4e1ecc59884210f2e207423a81c316491d5e3d387eb0eae42cc87b8b468eaf0c8c3d387b30eae335c63281f717411d5e3f591fd0ead131e31f86092352221400e8169098e464a3abc7eb03620644216842102ee0c8c3d3844307a6519a31bc20103ee294a221c76b1eca3b6a216c3230f4e322c2168c65170d10b63d3842d0f4e0c8c8a68c8a885b07dc58a4323885a0c8c3d3820523390c8e308875706461fd43f690fa864722743d98443085a0c8c31b87ed0feb42cc3ab46378f66126421684311aee18dc3ab861f03f608145bd8b691486070496192491706280c4174637913a1d5c221842d086217d43d986370fea18440fd8205216618ac3f68fc921f6290c37a858917052276a31875788860d8a31bc441088e31aa191c32327122dea221c61122aa10b41eb81fb04062b42037c63700dd10b6216861122aa35041b142f185e251da216c443113a10b43cb861f03f6204c3a889dd125224ac46c88b32146129410182051ab21d5c56f4d59866a1ebc3d390b30bea1fb47e5876b0ed24bec33e93c71e4248545748fc490db020c0dd444383f6110c308886d22aa35646afc203040a1d5e3768a250b222b62221c61110da45546ac889d0f4e1ecc0c884430ed61d5a221c20315be110c5974757885a1d5c0be8eda9abb17b417d4d5b8be20bea6acc3d710d9355630f81c120d24042436c43d113a10b43d987af0c220de40fd8d5510da0d8c87d8205148a416c5c74d5583f61ecc3088d551aaf2e6c82d8205148d355621e81ef03420d8a6a5c61121f5227644e81fb0f4e080c57085f5040a18ac5298591176d1fd63fa87eb1f9935161018ae0913b1ecc3d38611113a35140f781a104062cc26a2c7a70f661fb410190b3166122763d987af0c2245541bc87a7085622741b08d4b0fda07bc0d08d449a9742cc6a2c2031649227630891550f4e080c44e8b251a8306848598d358fda07ba44ec7b10f4e1ecc3cb843f178e3ecc44e87ed0fea123c44b8fbb076e0bc48598b0285e30bf41788e81212a3d8a693c5810a1a44bc8794cdf8b12473252ec6dd0a3126e61e784928da713d488b459ba6b61c821b2c2db0a310b5e3f9870a84a30b5c28c414183b6075c6a44037806e352c12883a9006e352c12881411aae356c1b28d6305620df6112851886cb166c6a2837d04a2356c01b8d4b0c1618242cc82cf216e35741ce83ab04ba097c2098d6706ca16948a78cde8b3716641cc44a18e420ba413f437d9ab634d41be81dd1a890df612880370752352a128c60b0c1216742cf82510822104c1e0837a84a3094469a80371a96097c0a08d57006e352c86c8d630e4a35821b2c5990bae173c28185050a7e0fea128c0371a96094412e8d2684a3356c060859d0b3e0df46ac80371a96166412883872456359a128c14100ea356c01b8d4b0b32175c2e7825107320d941fd908d125e503428243658282355c03a85d70b9e140c2508c8284a300dc12f8d4a828300dc12b8d4a806f00dc6a286d3028100de4dc8d61028200ec01b8d410b36355c1b28859107a147c128459b84c6050228fc687280100de01b814114ba086413182d105a615048fa40378b36357401b8d67137205042eb85cf1abe13f428f804103ae34d228fc21914ba05046b282930b3a16648a083dd04661db428f86771ac5166e0a0803b04c605041b2859b04a309446aa4d65829a051c1684223808e1f4a01bca5d052600ec4dc8d610cca0e541118141006e35746b28d5504c6166e4dc8d610d0e05040238859107a297410c85991aae50046a0859b09aa13d43978d5e8b37191c33c859b05a9) (ReplayFast.packedGroup 6 0xd643e0892511c628045a149dda2462d0242ad397276e47f440186ed0b12209c19187510d9621543878b130bd60f7c5a048558d961d443cc85bf122220a45648d0c904f0f4c1919403276e4e5c41386cb1a25209e9cb9403198a0f7c9cb9403169247f41918751100640744898823086e1f0a3e3c5ed230e11d456f47978f321dec0cd8463104e24c44998823112e1f046f387c686b31bc43cc861b0d96142c55188c1123e4ea2191d3b725464e5c68893970bda4a8c9db94030dda16246b38ce1070235a46b28be90b320f7c4ee8d7106b2469c19182d305b60a140699371170e1e5c6918d77248a24d44668d15176e215462a4d77978a07dc5ab4d239aee348c37a8c689aef1bcc9364d7187be146495193b7070227749cb8d6523fa12b46b888d5247135d65f286129ae34dc491c49dd8dda16242f693970b3242448f189dd25724acc328873f170d359e1f1905b25464edca0186ed0aea16246b38ce09ad3191c9a78ade9acf070468c8d111a2a2d8e31187a10c3a28863dc850b16c628826b2c5ed263e4f1c56f43238eb211b419180fa9ac70e049774ba18bea2e822b2c06d0bae184c2b28e449a5b085410b846b081531fe95c853f224905760ae8431083631fa0aecc790852322a021c04900860572082c1050a1a358a61bcc37240134ae6958d2d05520aac72b4d2da45a3e5a695cf2d1e2a0abc70e486f90de34b414e8d2a9a5b34b47924d638022006c0714d619b8a0a746dd4d599d760a547594d4b8ba2174c34e4d418f5a104a69acd351eea0abc71a4d3585320a5c72c4d2d90de0a5c7884d2b9ed60a547c74c9ba60a326c9af8f989937471414b8f168ad712e425d856b01b931867868c6119360a5c1588f0699373c4c1528efa98c33c348f082b71f81316e1b692ee988b0dac0b34c4381660a3a620c02524f501fe310807e854f0a9c6208c43053234b2621cc411ede0abc7184c4185620acc14d8e28986f008c00a80e298670b9c7a24c318b32184a1b9c6590efe00b41b98746985f005c0148192985705f4851904527d1309e3798f78984b0074008819298434a4c8514c1fa2c6141a600c5f108b10fae69583ea97af0a24a0880bd03d9116649791d711090fae22c83eb05722f5a1f5ce0b054238920b8c01502e20faa5fec023002a036a5fbc013240919fe33f8bfc970f19cc9fc91ec8f031bfc3c093f292fb25f43164b77839210425b8c0ed24c52dae011922895e747f40c94ae58c222d4a467c9010e6d1ec63cc8e93219d1e26205878908211ebe3d691748f2307048c04417904218ba1adc89b085250a2027d41f15e500161eb804f000a430c1ef87af0bea0f5c04d804f09220f74a0d8bd3000a430c21e924906b6105c61f8c3118960fd4610441787ae013c00290c30bea2b942488bd301360f74a0d835b037605d421e86cb170e1e6c4678791082e1bb23c8cc4f184a0fd461a44178b22307c62483f5185d0d6e9248c4518a2309c62d8c3718c2105c1b085771f6a164462a404f8bea013c1ad862d1a52416c40184dd16e10d6e1ee804f07ae0f7c1ad87af09b90d6e22a8b6d16de2dac5bb83f516d1013e1ad83d7013617d44a481a121f62f441ef81bb0c16184482d90b30c56052c8f780fb009e1ec44108c9b04d6472c354923905b61e423d8c94906b6416c04d91ef139e42cc40183dd07ae49248618c2b0f62300485988030bea026c0d081bb07be0f5c5fb844508ae30b2615cc3f18ba30c45918c208f63430c4a4835b20b6026c8f789cf07ba0f5c3d88c01988e30e4614888f18cd1ec6859880317a2039c2fa809b07ba06840dd8bd307ae2fdc4ef8c23164630ca1adc5f506b61ec45e8435b86b6416c0f48b7097ef0f5c615877b07be492461f89b5129205d41ee8c1b09ba46fc5b689cf18852e1e1eb8c2b0bea026c0d08b87037630ec1ee8175102e1de460d91bf18864e5c61e4bd58afa1b2c3004b8797a631045c38c3f18ca311c5ea882d18792f56401881f188a1b2c89f8c710f32186c49891c718852e860d081ba973f2bac87d4b87a1b630f25c1c5810c5d11666958f131eba0a7c720428b851a1b1414581cd0c251156224845508b2114c22f8b9888b311645c64b2f8bb2300256fd2b3122e4dda4dbc6cb102a1f0a495c487136d213e18f80610ac6053c228c0b902391136226844f08a22dc2226cc57089a2ee231dc0770c7649723f6c29f054635423f4c63f24e91ec60a8862a8f5f205c4088c508c031804301884f0a55181618b815a86474bbc8f190dd2359070e0e183230c0a070c3d787a71aba0e62081c7af0f6221f40814769842608541954757a2fa00447f64605a8060642263c011227510b60fb81f914550cbe1008a42864745340e142f5a5ea40420e1c3230c220bd40e18b0b03ee2df48aa8bd483870bd43d381c3085a10a419187af0c221fb43b4832f0c0a1d247b2905b0eae4acc8fe86ed0bda4edc02884d30fd2162426347ed85ea070c216842906461ebc3d387b3267e1d5a197c2f50f4e070c216842906461ebc3b4832f0eae1fb444fd1fd03211da61d983e0865f0bd40e1842d08520c8c3d787a70c2218143ab8191065e47f23abcd5d088611ee0be817716750cbe17a8673032205d43d387b3038610b421483230f5e1ec44018d5501820cbc2f688f720b6277423d8291280a0d3416d93c70dc5)) (q (ReplayFast.packedGroup 6 0x1b2c46188230a4a4d8c4db4cc9891e0d4485847918c3e1e42656c33d212d03f604180fc994b061c26648ed881623b42084c7da83e40c2633cae90735317e3a48ade989f06040c39162970f16649e390ae901f068442e81c90f5a203c96b8613170e145261cc56d01b930d6640901119511e9685686e4830b080c3d2417382e62af40e4810120ce06125e3c101030b068442e8bd301ba06125e1c62122e10616041802d030a2e825e0cbc11962110461c4bc1888e10fc6234bbf840a28aa5dac5650bc5203e0848abc8d7f113c407833d0d7d2e4e1018a2e919f15ec378873b119d1afe35f84a4970b07ec52947718b021dc25bac20514792dc61018a3a96cf045c8de4b4f840a080c51e4b458392120c81f485f8b1e4e822aac48910bd069e227844b15f1010e2d08ae3169e20545e990f10d962d443858b050aee1bd419e88310e6e039c4818b49256a15542c881a71dd6010c0c745aba37616aa36fc6df24a12c4e45684a4885f10bc28c475d8f4e389c3eb87d50daa1d749884a1d8cf2140250dc48f10023b0406e8c1e9003123c40081170bc207ca502cd351f31247648e86d71ba527de24381c9082927ce29a86128bf7192c2fd487d8e06037443e432b84da0caa4c1c6fd023d22c68408c16908f1264215815c8f4b081433647a38406081451d4735883610c4552466d83f628922fdc6510e11169636587348aab208c46186cb136e16949c8411596b6045401643f18b9e41d21dbc5f5091a4554a268bd120b6182c85292888463142c2bb861d0de6188c0e08bff0f4233ea0a2ca050732051411883f113e617d49c981fb076e49240bf85f50e162f0c2aa833d176a440c31581510296390c0ed8f948aab319c62f8b7513064be44ef43b7a49205fc2fa881713620edc5e98b7517262f0419e844708621b2c84b83dd17090ede2fa89b1249205fc2aa85fb213a0edc19e924902fe205c04d8ba107ba05d43368cad19d631f422386cb0ea2425a336c33d102e110425288ab115a224c44c87271116208c9548cc9143628746528779001d17ee19e881717262f045df844708621b2c2bb86f5116212922aacb75213a00121f8c3d714090ede20d855484630514502823113e509c62ba8a20846307ec5da819d81360d440d08107174207b40ad83dd038a48020cccd150c55003e20d81c1088e0d848138bc7072e407c1db83f1033206742fd87a30f4a19b4118827103be00e40074073820201ca2aac43119d505165028399028a34243bb880b0aaa313c8d5841d16ce05fc0fc8bab108e466449a8cf3119a4b345b88d00908f10f422d869b19a9155650285f50732051468485551756511c3158cd50aea07045b3817f0c3a288468092cd19e515561cc81451a12202c5a24145828a430c5024145940a0e649d18a050732359c5d58d071a2e427466a81c116261e6c2aa8c4f13ee107419f85611972114c5b3817f0afa031450a8d11123e24a449381751132211c4828ba107ee440403a82f702892d9e86d8cf293ef1e6c0e0861f24922f4c0bf8d0113eb15dc50a85f78dea346a2aac399140a359c5d5909d19aa2c4c0d085f51a0e345c4fb89f50aaa24842478d01083a2eec760862b16ce32e42fb876b19123d9461a45f7834206142fb8cf296cf3454a26817f0dde2d9a6b3c3991a2e2d1626e946e940b359c5028205168a416c20e4da3a7861462502c2031acd2426502890926d535de40c862e9ae320f41054d6787322cec10091ab083928863d086231441348e4d985d511ed347624381c90f663b0c4d988bd0baa176c47b85669a37288c48f4d17902e20446834d15891a06b43c1858b22aa51340f9860b0c22429420086270bc5283650690329a2747cc1694d118382187421486cb1a1f4bb40ef4bc39786345a5dad05b1769343623b811723c933ee498893511c223349a84ce58af2288a663c4391ca53266064936898b3041c20447c9952a4e3c3e44c5595d62f4261ac37706c23ef25ddcec122c607ca5c3c65500592d2e23b84ae962710a420d8d069143457c45084268d7f1afc95f49838896113c61a47818ae6037236cc78113064ec436f86d9226d2a8e37b8bf2941b41ac16949dd819e42ea479c53f05b50f6e13e943682ff23cc5518bbb1626346c50683db103a33ec4ee8b4b0bea0f5c0d0909d198e339421f83f51932081420e885d1a1e431c04e8591030a05fc96d49dd91e60f6c40e8b8687b70f6c5a589dd19f62c4c68d8d1d224634321edc8f313ba33ec68e880315462eec1eb92bb198e339459183db1931277658989dc965f1ecc59748f3a1662d2c5c3862f15462eec8598b4b11e6316457591e5020e3152479cb131a362a8c5dd8c651a3a201c8598b4b1a22287c8f288f319c934465518bbb18ca347437982dd1626346c403943b1a2233943ac846d198e11847fb4d1195462eec5898d1b18ca347440386f305ba50ec8598b4b08b63fdc479c473198e23cc686c3d919313156100841c95472a8ca374b13962631541008b4a98ab476467d8aa313e52e1e1018cfa965f0724243913d165e40da589c41d1547416c68749dd8932080c9d18b4a90ab21544ee8f270576385a4eec2b70572394242ace611e720ad47ef482785b60b449e393268f832f94201432389ae2154413877706461d443cc9397276e1bb42c4857523fa200c1ef89dd0c36) (q (ReplayFast.packedGroup 6 0x143c00785b3031617b43b18885206616bc0c288f720b62f622d7c00f0a1e1d8c81986c90f5a185c3bb85ed110a12f42d9818b0b3207241b48607215a2f642d7905b168a069c10292cd146a28dc30e8e0a8c2f003c8868205147a416c5a4460783921d92287c2030c0e416c5df86070a1e416c0c2450f8406181c82d850f0c2e1afc5ba82050dda4b3451a8a2f146e15d4456c61d11b91afe886800e8c2f205c303905b0856143c007861716ea1ddc10292cd0eb228d451b8a2d08961afc7df8a2901ce43ba303c2030c0d185e40c8b2e8c0f181c0fd8ad88c0f2c34287842b0c0e2f4c37685750c2e2d045a1861d115a2cac46ec1c1144122b6878875915fe1afc58e4617801e17b44d88b488c0f0814519450f801e2bbc2f685990c2e40d42c5909f0d0a228c26290eb0ce6131c9d9875b0fa2151486e802d0a1e05a43034617840a4edc1018a328c0f197427091cb09f9122e2f6888515be424433a826a83af06941db848d1775003e00783d703f6075c245855fa0b607c2245c18503af47f400785ed0b3212640d681d71042359c6cf41d7801e06b48fe86ed03ae17b42cc8499104245542468783289a071c0f985e30abe01b4245811c8bef15dc2fb4561809a2d92107c617041d02063d080808ab7181c2ad43b7876e1582331c63f23b5130633184c086d7185c1b548ab8bce2aba44ac7b313ed222e40c897c90f300cc2774831828e2732411c3a5262517a630c85e8902b00d460c47f18be232923e3c04d28b5173631185cc8bff186c2ff4735a79e449a336c61b25d917de40a8830882b163c4c3420f9026083a1fec61710f1020622b808087eb17ac46e436b90264ed21b1c0ab28bd020e10a934c80df05ec994400fa3fa200c24c800f00de4e5c26e8bb7001e12648fe880300de13749cb8b8f0106003c0eb849923fa200c03784dd272e39a421f83f507ba2dfa041c00f093247f4401806f09ba4e5c0f8406f801e075c1028f9f03f6294c523843f07ea080c52183dd0cd9003e0eb91fd0bda166424c8363254e068497b800f276e4e5c42e90ff104206240c088811242211c6b48d650f8e020c01689cf020210f43f887f3000a01bc1b58ce107fa32541b08cc287fb3d2474082fd1f750dae0ba885d272e4edc8fe880306d610545eb83fd267616fe50b8518882b4e5c9db91fd10060d5c0ad826b018208a462f8d5486d70cf425288ad104631ec4ea8cda801f075c102873506c6068497b91fd1006126441083dd06d62a5c4b6896b12de2a945438779143610fc9dc8a75094a22ac456889311321c9c445800f27162ae21b5c363093247f441083dd03ae081439a81a125ee200c37685750c3e0dac86d92cd082a2a2c5488a9314f207043658a030ea216e42e28c6e882b187c20a81c10f3610fc1fa894b15022a0c50d88950bee29aa20ac951153e29ec50d86cb0ea23b1c6568a6c86d70d8c1ee81d7040a2a3c54e8a7f087e0fd21b1c20306d60d8c9cb8b4686d712648fe836310424e5c0eb8203163a080c218861f0dda162406e9397276e47f440185750bda1de459581c10f3610fc1b588e316822d0c28588951406335448f85b9115a288ca27879286d710fc4578925094a4aa419e898519922c021b1c20516e20d8c0eb82050e6a47f440186ed0aea126430f8821040628bc516893b087e28cc86d92cd274e28d451b8a1b0a164e9466a8b1283af075c1eb836a83e3080c56c41d78932075c0f884150b7e4e5c0f48bb68b7f08145c2441583ae07c48fe88030932105426e8d44882b081452981f71475075e1b5841526c208140f88d5f07ba4e5c21881fb0c3e1bb42ba85a117622ecc5bf86cb0a161d444f08929124a231c446852b0a4a075c0648c66882b081430f843103e20dac6af849923fa20840fd88030dda15d47308f9f0ef21b2c20a89b718de247c49489250b7a232446388e3149616fc966869f149e142c48d85250dde1bd425e8a4120464fca6afc1fb0a23492486d8a4a882b1d243a88b5914850dae0f881fb1abd07c68fe84991c1247f42cc849903e2231441041f1a3fa1bb42f693990b1e208428887b303921d641b589b3090e07c48db81ab08a2105277dc5ed05b60b4c05993aa86d71664462875906d5356e02b850498fb1d046ad489da02a4eaa19dcaa70676311a02fc67318fa017c08e45138bda16649bb8d5d099a1dfc3a0851311393b1e21f844714d939a60fd8b9a928307ec4a04e6183f62932722c1fb15a938c65418a8106b22a22713c53f17dd38764978bec8a230f3c24381c90f661664288907506d631f270cc6cb1501382684e88209c0705d499a4863891e040a202c40510c51d963d685990ec64f3429b92b28a2316640e487b30c26143c2888487263626842f68e030e5600b483c806d20b2485c3b284ca86d7120c0e487b313424c6c2419447039217b42cc87b31c12184c70185110e5645940c1836a918b0724462436b86d618f2704d1b71c11382e2bb850b181a46442924e098f6612142074e03831613326f3c599206a13149eb858b21d64054923448b847a122c3c183cb079e03e68d9874101f20bea6b3c48d035a416ca2690a503e5346e0d28d1789122eea688c5f103122d6443683a10c7921b60d0885d10d91e0625c84bb0f0134060d090188df714f47f4410382061bea67dd1fd083933ae62790d099ab) (ReplayFast.packedGroup 6 0x31aa047cbd301ba4924409874f0bce1de41fe9151041e05d45d0808f0b4e10d419e86cb187d169e21e844701f61b2c4dd442b87d210c4002842b094b0f7453c442b90261d3c2f387791d8e10d4107833d14d90fa6101848b085639141f48ad28857080c215833d094910ae2158af88b4b1de41078b2a894b2f4c218820310261d3c30c85e70b2a169458c8af9164207041b58441114218844948ae7273e236450185090b4e129458f45a590261d3c2f38779086a083c2238afa891728b41f48a2e8677010c21880fd0406081430c800506760f5c9c286ef10261d3c2f384270eb22b3c19e848b15b626dc494892715b2236448285910b4e1694288c4bd0d3e4742245c75921b62b62213c3cf14550cee2188203000a0cec84e84272492143c24583dd067a2da2287c3dd16f1122e409874f0bce0ff421a84470d962dca213c005040610c419d909d07ba290a19dc8130e9e179c19d8d1d159e2b4c2238918867728b45148447274a10d2021c20501fa0014021833b084e143c24580fd000a144449488d9209a05d41e890c7192d1446409874f07a230d2287c3d11511109e02180fd04061d3c10286190bce165451e8239160a2ccc5e981c10f360dac2208b51123e24a43108899178622fc46c8427273a14242d38af5094b163c06b905e867710c4409874f0c32179c002849906022f0424985f5094a1de421a9151041e0cec0ba8ba313c62794760886c894b2a645cb8c7713a6440c7608bc68087126441090b30932208421880fd0406081451e8c730085122e1e88b88886b418486b442b95f60fa63bc820e8603080c8dc820f166508e61018ae2800b07ec00782050602205c0a2809b0ef2001410182390ef2430c1f4905b07ae33121f4c3d7238108e611c8ae3150a2b6211cc23920b62c748738b488473358c8738a3c800b0c04007814521461ef4492881701361de44f586a102fa10ac4488665040a0fa4002823924920f5c5ca89e1172108e61eb8a44800b06c41c0876b0eaa126421a819d09163b6c0db8ddf000220cc002883d067a08e47cb824d1ea1122e3ac909d2776331221ac1b10eaa205c76d81b71bbe00cc000883510b636c421a83d7152d0fa61c0800f0ed605143aa817d0856064476d4301801e20343bb823f8136051207ec00f0289026e30c817d2651003e0fd8205047e03f404d800f0a1e251c18083e90382122c82d8a810c3a1bb4966857514422a0a245c50f001e251c07e820516fe122c5e98a7e8917143c0078947040a08fc07e86ed0aea026c18083e90382323c30e8a2119210fa653d905b18f50c064a3924921b629fa11fc00f0a1e251c07e823f20b642cc40c8205151108fe07e800f0a1e251c8598819192d03f60fd80fd101a10ac2878205047e416c18081c101021bb486d92cd0aea0f5c0e08a9116c62a4a180c0fd0eee2034215844f0a1e08fc82d93d7040a026c4a98a4712a229b40d082f18f2a0604178423f840a03f43bb880d0856143c227823f0602070404083e907ae2e3a1f4c6ed0aea068497b933507d24d841eb81c1197e2d8c66043e9951e25844ae8ceb14e10c0611f820501362e6c07e8777101a10ac22787dd0136143c0d092f7266a060454e936117d20c04a258c3c86031ddc406842b089e1f7424c83010fc610f424c87dd0eee2034215844f0602041c0d0885d25ee276c66d8cdd005a454c26c80888603124c4da89ce847f03f43bb880d0856113c102809b0a1e003c92487f1060208fc0e080810a220684547895d1a2e29c211fd249153903f60fd809b0a1e003c2f6820501fa416c303905b27ae251c8598819259a0f5c4bb8973154e068424c8795153206044408361087e08fc178cc4f03da071c02b8089005908fe5628a7709261c2c17840fd840a003c28785af01fa430c5dc40fd8a1e003c859881901fa2f4c55d40fd8a1e0f5c28781a10dda164c42e80dd25ee4cd40c08175001e42cc40c939d0c3a026c30b8c05020e1f8c0de843d01fa22345048ce3198a508c016901f0e920d4411f848a81fb037440b842b115e213425281df066a03041f480fc8c2f037424c84931412273a2d7c2050b5d181e4d88a548b5f003c28792492166206455d409b8a1e0f5c04d444f867a305422790d2860317b425b80dd16c222143e89212813707ec180800f0a1e251c102809b0a63290c82d8b7e8137143c1808817040a14c428887770bda10ac04d905b259a39845228a4f0c3a112c8a98c0d0b7a24cc49c88e311661e3c3c984a50e921c9444284bd1c15026e215850f0602081429885110b5e2e3c9b08777102e112c5d88bb322a630342e485bd126624e4471889711661e3c1df84a50e9208b419a809b091516be1808205149514c600785ed136208141808a5520b62ee2180c00f0f5a143c2f68599131206840e487590d36511c55e909d25ee184c376843d01ce295c05d8067264614542b290db0a62178c2d88885074e35041368773040a2aec538833d182a1bcc18040678b32192432a86510f0e178c03680672791143e101800f0a1e1d8c30b85af03f6081437685750c0e1afc0c28ad515b616240e0861d14422b7235fc00f0a1e1d8c30b82050c0e1bb42ba85af0d7e416c9668a35145e22b451b46bf801e143c3b186ed0c2e081430385750b5e28cc5e98b41165622b45a146078bda228c47b8a328b5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac20591b707310c060028b3f16361dec585809b041b4d7459d4185830a08341ea93a2847333640028d0b00fe24a446c90a326ba3422106c239000a0c045858ad115ee2c2458b8b1510ca116c0e2833d04190c0611c83d306010cf63a491c307310c060028b29167a2bf41f48b3e8473001411c875906020f545be430187aa1d640028b6f175e00143ac8225175908e611c875915a108e63ac8ae115c62b3c112c61f0ea21aac48f88290de62fca0c2c18506020f7c19e420f844a32a46408c29038206841cc861f06461bb497b8a890aea083c64e86cb143203143368ca303be16147014225834217d49a4839923fa0c8c11c8acb19da31a419f84530952089211cc1a125ee1bb43bc861f0ea208e41f981c10f3601fc84d8423123e16ec2dc843d08a622fc5e88ec118ba26f4285811518c50fce5538c4719ce2864674858519c508e63a8861f21b608e40e0842308a6315a19ec18506790fb65698ae315a22c8c56a433d867a0d6e1ad8b1915f22c1c59283e988b60dae3a8820c86b70dac5848b1506b62c3c86d8b0c86d72c8c8fc8b3115f61184106433d96ae2c145938b33162e187c0e0845306771d442114301a746069a040cc2d1876020460e41a7800a2ca45858b1b16462cfa0c2c1a707be061213bc323073107ee86d8bb8830b069c0c2846d0392287c47f8ccb279e1e2414181fb04e30c8c97741fb835607ec2284225895a3e2a0fdd2ef0baa4e642da93ab170e1cac8f191ac834f07ec0d3869b087a4d740028f771eca08141068d070136322a106c61f0f6108160028f77191a026c68442039b72498a0c2cae115a62b8c5688185159d07ee0028b8d16de2eb45d7818516f9069e0028b3d16162bf458d8b3f030b187c3a884611d26441a0bfc7490e9e2d640a24173806601f493b887881fb06f40ef40ad804a482204ec1a10b3217c45da407f8c3e4192027c799152900160fd80048087186430e817e801f347c6934005813a010c002800f040a0f74298404380860274007855e808702740c2800f8c460014007807f028a165430c8043009e416c0b9841b03821e845888445126237a4470820d07ee12d435980ad162224e4459893311c611142f38777101a1e4c2278bfb08321a8c35080fc82e70f7463d404f800a01fc00781450086081402782dd0c32179c2ca880d0c460c0420d81c10f422c44222892d126224cc49c86a30d4237a447088e3116608341fb84b50d6602b45fd841901fb1d2c43a8276809f0c0420d8777101a113c1ee8a6a8087010c03f8777101a001434d8abd087a039c027905b17a649240b98c8f1f7e3242027c00f000a01fc0d08abd288e08141ee8a7f259a013c3ca407f801e051430c8205040603f40d3905b17a62cac5a181c10f422c44498807f16822c4449c88b3088a0014586880d008610646d141a7946628bc2f992cd21b607043158a3704e228d207ec203040a003c0a286190eee20343ee8043000a1d6407e905b17a643c45868b4315fe1c2c0d386f1182a0cf42278931085e230c112835727863e846b78b410f8215dc4b440fd8eb207243d68777101a28cc51692cd21b6112c51b8a35181a3efc8a9893301ce172444b8ec3256a0eec2ed835f0f82104a04ec09d01fa010c861905b000a0f7464b41738f5a05ca0f8d11728f62e8207ec09d008603f419d8819105a07c207ec00f028a179c04e804320b60fa420d80fd10321e9c2008db325a210f440b8203163a2bfc19e836a87d30274021905b0676298c1018b2a8677027407ed05b04062d2204ec043013a03f4861820507d20cec101804325a228921f4c04321ce061219dc33b0836081400781450086080c2f38a29274a28b4220881706d751cc21a433b840a2e4a07ec005169e081407e4239a1b6338a107d0db192d02760218005040a027486180fd87ba2a2204ec203040a010c0c28a631479023e2f3874f0b55010e04780430fba0272047c08f01fa1e8c047c043001e0fb40a24043841e416c0478043000a0f7464a420f800a0814021808f07ba2a1a047c08f008603f6101905b168d023e3d1804383f603f41028043011e08e41eb843110261d3c30c800506764924490850f0ef20ff45079151041e05d45ce84bd0d92121436586cd17022d7c1a683f31d790cee2188813000a0cec52289451282290c3bc83fd041e291c36586cd149a1b6451f433b90261d3c2f3909d06020dac49288e321ae1292180c3dd14f508e60478043086203f41018205000a08e4213944b089108e6409823906022b4c3bc83fd141e1b2425e86cb0d9a2b6c42f8acc8603123c8788107259216442d28b1c8473204c5128a2d09160f6c1fe86cd144d023e047809d89324e8a047c04301fa080c1028a3d047243c4a2583008087204c07e8205000a010c19d808f07d217d41db81a50856169c86f817507a206ec04e8b7e8b4f0f445bd442b81fa0814021833b011e0fa41db800507a2290a1f4c0fd040a010c19d808f040600141f4842b08930f3c568442b8f0610c410188130e9e18642f381ad091a2f4c9ea80dd22aa28e40f980fb0c16183c82d8d6701ce178c313842b15fe2d042fb8b42885703542a391090a910fa61018426811f10c4409874f0bce00141f4842b011e112428784350ef2083c19e8b6c811f17d42188619000a023c40985a721be05d468045a787ba) (ReplayFast.packedGroup 6 0xd9e2178366883715dc510440d8de61bc462643f7a7ee334a1b3c00504022aca180c0050402292202fc08100be0c02138c6f30de2308a02fc05f04e20e64197c323065d09c602f827107320c8c1008a5284e30e6402f83232246080452a405f836209c41b38519081a0e6402f8c9486cf09c41b3839921b60c8c37692cd0aea080471843c586464ddc8e18673098e4af45f08ec086cf09c41008399064629fa138c1b104e214641e283f70732017e23992cd20b606b434c81f30eb2106c08e805f06ce1dfc6ae43f7878a06c41fb820125de0c8c9668a9716462a9423681c9143e23fc665878900d2108e13e845087ef08041fb43c58402108c68c83c5073110be3bb8a60884706c4977832315710fde13b8aca878b11cc760875903620c8c20d91c3154a29d43a485eb0f421bcc6f04397952e2c8c55242718c3e0e5c86d85190402448c138875910ca06f482d92cd154e2b0456285eb2136171450143978402448c1cc8323157509c630f81b1072e09c48e08aa70bd6426a1cbc61f08da072450f88ff19961e24034827d073206c419186ed2386470422887490bd6160463786cb158105a60b491a886b315dc1ac4301810200140d8935d028a06447b2876b02f23b6a0c2c20114f90206040818485e311dc5dd41a78dee15e40768ffe8103146400281a723b202041788baf060247640028b99038217d43158575174a4b3486d8ba916c62e9a180c00523b21ddc5be83010bea146431585750b4200148ec87ad04fa26644cd8ba520b64f5c96690db14922ea45d38349014243e41cb81a3121600249de8d41078a06d44d54397800a2df45d2879502ea031430e8005174a1eb44cd83f71112212446081df0a4e06f45748d4106be0e5a1fbc6f10ab21cec073843d1f1a1cd2178c51914a203f40a2851914a247641f686190bea18ac2ba91d9000a296c63c81c119064b3486d8c871442321207ec1a125ee4764002809d01fa108c17883f7164610d21fbccb7259a32ca07ec5f50c5615d400283d701fa31e464181c121b62d8c64240fd8a9e0374378877703424bdc2fa862b0aea00141fb8bbb087a1f944988727085e333c07e905b153510be00281c1164632cc86d8b63196903f60d08005199e436c3ca8cd102ea313c30e80c501fa07b2213cb2315190bc624490d11d82045c08980dd13e2412204ec1a125ee00144fe89ff05e233da040d1d9000a02045be91d9000a2ebc3bb809d0603026c5d5409d800a476404e8ba9259a2e9204ecb6f175e1bcc5d293971492153c076811f0e163a32040c09d06ee02040a291d9000a1ddc18091d9000a109c2178bff1262411c8518435990e10c69668c82885f001421144278bea18ac002842717fe08c44989047214632142c58c82884f1ddc002809b18f1020604e837723b20f5c040442399a64b3466741159552436c555408183424bdc2fa862b000a440c249934907ee039ca1d90fb1d821a644e781bd022a0474040806122ee05d42118c87196e2c8c66944238de61ddc2ba80050ab2212421187a108b608c46f18427155610ae2c58aa8884f2adc2fc9194884732ac667846121b6277c6684377a3b20ddc1f6c3d704090dde8ec80050bea18ac0d092f707ae33644ff89fd191a314c0d09103092632f4a1d8ec108a60d841bb81151f861bd4682409d8bea18ac85991d9000a1eb434d81c9157a269c101809d028a039c21e8575000a1ddc1f686f32332360c49889350c26295c82388cd0a12428c2ab8c8687db0014180c09b1839027634d85f50c562af4073843d0eb207243d689a10aea06848ec859925ee30c452b85090176019c28a93230b1602743b98c4919e21bcc890919884071d6455e81c90f5a268434d85f50c5606848ec8005040a166497b8c3114ae02ec03385150b1633da0d3c203034e207c1a58b4b06024a441f64301903e0d2c94241a7840600145858b3f15ae1ddc52881a70602106604d8b3a8603001424481ad12fe26042cc85ed0c5a2eec76090dd23c646a459a87d10ebe1d6c3c2865d05020b62101c00504062b5c40f8ae3159e1bcc7f5870b27062b62101d29b000a2bf45858b3f0eee0c0459487a108b64584498904721462cec59a92cd272e436c59c8a31166e03b410143018eb20f820c2c51906020612195c1a125ee346a180c30106560f4c20c441ba1a2045c06e84711d820f540d6834b0bda46bc8e18bbb230a421486e91e305a2209c16d83170dbe1dfc1e54419800a10649d18ad6883300140d6841913f627e46858c8b167a1ddc68d809b25ee341a20cd3a3000a2ca4585807f041b24a446c90a304190fa62be8bd51a1d0cae180841906961d641ea8ae115c62b443bb879908fa1d441f4891f10521f7c377832a883311f4002875916fa2eb45d787990eee1d441f4891f10521f7c3778349065708f4980430186020fcc1a583df07da0cac1fc83bd07310fe65988b2516462c521dec4771d82470c3a491fb0f320fa448f88290fbe1bbc1fc841911360ef45844419a27e2c821fcc4771942045c8f843bd964644fc59592cd16590cae23b8ec116ae2c9c5998b170c3e07043cd8361237201fc84d8399123e17048e1889311320ef45a4918526420fe411692cd0e0a0caa1fbc00513ae272c59189c087e700149ae8f65104246321f4c61f0d550c06180833d87be4e8a180c27d0602)) (q (ReplayFast.packedGroup 6 0xa8475d8e0120aa3aca03fc1f70601019e03f805f01024a6c03381f104720bc41cc82930646038437481f9150e2a041acc6cd0192394a178c2390bea492486d9399192a1e6454a891f105207e45648a8284730e6411c82930646038437481f905e22afc06486cf1ca50bc630f87990d9a2a543cb891f10520bc496683d515922a4a178c3d5151d08e686d9249047207e455c42398bea18ac2ba939921b649243cc8a95123e07e4a158ab483e30e640f8829306460384374822505e228cc51a8a3b259a0d6451b41f187320c8c86d81f91465019e94d81f1073247f41498e1d0646019c07086e904721bb41ad8a53177a1b3c178435b8f321b3454a891f10520bc45648a4b0b0a293a178c0c31ca508e614981a125764bdc91c8a170956267a033d0db0472325411c85f52732436c37685750646019c1788a4280cf1e6454a891f0bea4e643768575064606848ac8067150508e686d8239176e436c95d83d519862c8c670423986461bb42ba90db0bea4e643cc8a95123e20a411c82f11592293a178c7990f921bc45d942398f322a5448f85f527321bb42ba832303424aec1ea915900ce2a4c5918aa080cf1bb42ba8799152a247c0d09159254e0f5495d88290d9a1fc42fa939906460a4c06187c90de62e7c62a923d038e07148be806722c64eb472941f183e20e62112c6cd0d9e2d320f8c323052608e407094510dd208940f88bdf1ca5089614980e11c3a0cd491c41f1864608e414986e928a203840f88ae1044a1b34567834f1c8107c61498e1d03e2285c71c84730eb206b44c581f284730c8c11c90db146508e614985ed0b6a46bc19180c30686436c9cc8ad9078a4c840f884730eb2219498e860f038e480c2d6851283e346dc0f883f9077a0d6a0f8c3230bda11b43db8a1f17b638e2040c07f00be02040f8823905e2010c0a284dd000a111410681bf02fa3082178c4dd041a0a4c07085ed000a18b40fc8aab0d9e394c3e893c717d62b7c72a92cd0de22ab215ec6b922f108e626e800521b6081e0fc8aa883e32084859836a833b394c07ec6cd0d9e33f2040c07f00be001404085f501fa18ac0a28575057a06745be8ba702fa179c3aa80c918561b3ca21419d80be01fc04082bd01fa17d40a2862b0526001411c812317d216442c4819d03e210343858fd31906081c0be88571db222ec6178c3728460bc46ee80c9097e1ddc6534239828a0a4c070820d0c32001411c92cd05e2511c52d8c85190e31e419bc1c108350bc6206870b1ca908e60028238841b001410642bd81fa051400290db0473296c641420d8186032455540fd8bea0a4c00285991c3a4d74106924917d24d849cb8ba5034203f442e92f7081a1c2c07190ff0302203c5eb820f9e56395414f8f70841b17d49ae829323fa001410680e1041e29245d380c30d9e394c3e893c717d62b7c72a92cd0de22ea2107c29301c217d49ae8e1d01fa0d7491c91dd278e4222106c5f526ba0a4c00290db27322e94554834301fa0d74206870b1f2903f6a2380fc81030014585877708320204002911d000a17b4316829308b22c2c518809d01860d0c7078e390f162cdc3678e530fa24f1c94391b31cae0e2c7064203a15a1b9a04ec5ed17fa480c3e591c2810300145858b3d0c3e1e643a8820d0f8901fe03f808107be1124040408f8da217fa03fc07f162e2e240028c8d0732001464692bb13920f5463b91d90342271c97b809c80ff017c0478399011e0f7c03f409d85e2083a03fc08f064617b404e8293166628f469480c316ae1d4403f8d55124e05d443b86cd06864ddc17d82bd26421d041c488ef1f7107ee30091fe813b023c1cc808f040607ec04e83df064617b410181fb05262b8c4c98991147a287c66580c322c6470c86e932111de1b347294203a3b2299457141fb978a4aec5ab409d811e0c8c14987bb013a4aec52a80c30d9a07ec37480e11ca502763dd832305262b8c51e8b0519960cdc8fe91c3264223bc36684ad1f25023e0028b3f000a2ebc047820306ee02741f64203800a08e4047c75904064d74102405f80be07dc04740ef8be231f4452408f80be023c94d80ef07ae0daa1dfd0db15510796555861d08362ab49668aa88337166444e40ef800a11141b58081000a07e4220877b08c6066c2fa862b0aea06fc312800509ba10ac4ac89551556187455492cd155a1bc44ef80ef0a1650ac0f291530fca24442de85c309b624c44998bfb11c2225c3a9874d0f3e41bc1df436b800a13740fc8a308697379c0c08684811f017c047844b07be023c1a58399064610b21a5c08f0a3207e41cc85ed064628ec1b5843d08ba11942318a2f145228b41a5827d08160dc48d9882323a60b4a225c05f011e0f7c047844983f209dc51e408f811e0014222c4dd03f229f2047c00501022084222861f23fa05140be808e888b13743fa444189ba2a321b3c1f915190b8e00287f48103001426e927080bf017c94d8081000a0b8c9f2800503090b8e02f808105c60c04002905b17490b8e1b3800505c61d642208bd320b64edc67b800519de187466781c1083633c2220c00514be06c417187590bda16640d6800508821e14222820115562acc54d861d0382106c9668aac888b427c57786e10d0a228c22293b320e51116262858b22551106002820115510d9e0a28367086b416c217800519ed) (ReplayFast.packedGroup 6 0x5e425a477f83ee1b723b9c80b15651d960028d028eaf00145d64753901633da123d211048d1d3681a8a328e970c441ae474789ea1bb2350c74f0d411cfe0fc86dc8e4f181c558470d83f22e9237dc00517551bde0028a9a8dbf001452446dd800a2e9236cc00515511b46368930917951b4609e813102723622361c64121c910362068bdc8d7f1afc09c813d1b251afe71d81351b8d1ace0ab835c8d0b2ca422b8b1a848f091c92d8cbc848f091c34246ab905e2cf2351d24d1d851a86952902e8d333b0460f46958b1e502a342d261171919b63bc90e88ca315eca0b46498afa1b3c60446438be613fa312c87f1b9204ec6c746178c022ac2303c1f91759180e1008b3e8c03080459e427f84fe08da2d6c0250b5917fe7958e7105ee3bfa2fcce79053e39c22e4c5c91b21130601a84c0899b17e409d84cc8a0b1a542824147828e509a2fcce4f026a375a2fbd0cd0e8e40aa2e4cdbd053e36ba2e3ce211ca2364464f8e4c8b873db414f8f268b8312e425d8c388b731aec2dc930c8147006c05145bb81663792155cd511ad60aac69c45b98f5a0a2a2d7c2991cf116b601481ce8b5700dc3f68d388b4f3c9c728829f1ed916967908f67053e392a20cc541083115e636e891c8abf1cf497d45538d2e0c6424d401180224a02298c0b30586420a293c613080602f4386451d9ed6488472745158f4e2d4a289c68b0ac6414a287c00514dd0bbe0ab83150ac61d5a031c06311e90b7e16f82ee89b70a4c06d403180b600c2244c4891bee04ac6c844a58d8a1c2c24d924d0949133609f8d90896b11ec58544a58d2a15b210ed44904391146035845089333cac1508f7088eb11d47ef448b9b5e376c1508dbc88cb11947ec4489824e04d46d0447d9d1637dc15c8e7088ef0ae4725445d88ba3d3223acf2705423db2239ce71054239e2238cfd91e4a0ae4727446b9e460a847b444659ed60a84792445d9dee0a847a24445888a204c4068aca889f2044558444b9f6a3c941c48ed288930c7c80b42e185863bf216fc2e11cf20b7c73a42e185c230ca222cab3100a2ac2034c11b00d2404a221c5d90c121fe2018c03100f505060a08d3880d301a408d4441a11650ba21ac1431fb110be1749254885b0c24360842a81eb016409780f488570afc889441982ae0b3407043f9a7de216410f43f3814e147c02e8d3c87db292419f8b6e87d32e949638cf687ab158c8b943c58d8642521dec3bd24d603a40788aac877b29245d480ed16dd0dde14f8e5886d71aec99880e505210d9e5d386cb17590d6e99890bc865f4acc29e86ec8603190c32886e485e3263c9974239800a187430f8cfc840b13745d6420389ba2b5a0fdc619209a236c3de8853124a077c301935882ef142c378857702ed07c630f86cb018a0fa20c2c00506ce2e320bbc62311c2232c49885c70aa501fe002851d1461019e0028a49018a2e9a02fc0670362017c44f807f00be019c76e817923fa0014047c399191101fe02f80670362023a02fc08100be01fc40f809d800a4f9203fc05f0102019c002881f0309017e02f80670102027403f40c9831a4fe4995409d83620a4c40f8177032219cc10180c9013a4edc46a40c98362064406481570dd9032614981b10322387433980c90526285c9188e5503f6394a064c1b10322001406481f083f70994387885483e34edc82d8cee82ef05dc0f88ebb03f6051410282931dae0ab4159829b1d3a2f34759804b0cfe02cc81992e683f70a4c70e93771d3a1f441568ed683e3207c0bb81f1086a05120f8c2931c3a4ae40f894590dd901fe033808100fe017a04ec293054e48e49a187ad280901fe0bb81b1103e02740c8814500fe07ec75d8239040a3b5a11cc293055a0acc14d8e9d179a499475941fb903e0a4c1ae81b1013a05140c8817703f608163e8835a83f70b740d8819102ee0a4c76b81fb125e096c12482591da23b54753803d1b4907ee0d8819102ee3b5c0a28e9d05423acc18390d1085e081204ec81f02ee06c41498e1d013a07c4101807f03f648e2101c5ed0b321f343e893c72566470c0b58537040507ee40f8293036202741f0881f05260d7470e8a17060e43420f8d3770fa20daa040c1f107e6019c040839900be0c8c0d88293224a387479782390ce644b472c82b9053e07ec7f48f7525661aec4774239852638747979125257207ec72c8c7f01c107ee06180c905721bec54041f180ce06c4040808f82ee227c76e408180be019c410827710420e64410808105e205d40f886ed0aea08045438a811c32187c064808f03f507c614981b101022084178817503ee0cbc1de81f104710bc61498e1d0bda4ddc17d93210e7e23bc90182f0810302041cc830086b71d5476d430183620ddc040c2931c3a20841918301036205dc41083230526387437680810ce644b41e282931c3a0d6a1e2c1b1052619cc896932111de16b491c8a17069e1b121dec3230526387423981ad0eb23b0434c823923861ba40709321051e285a1bbc19102ee0014221436b9d3a3b5c15c8e0086b74acc29e82f086031ba407082f1895a48e211cc6ed06460a4c70e85ed273202041e28673225a4c8414788ef142d07c62f685b5235e46dc70e81c908da287c66588ff0f6e102c20791c30356263c291917f005a11d4483826a810317b495c853d1d3a3b5c26682ad0572))) (q (q (ReplayFast.packedGroup 6 0x8540568425018638a2124c7af0a3106563bd83d2822f18fc8ab40df803208548cb40dd800a307206dc7ad27f5027615a8f048057476404e4027800a320a00cc0190056196a010c43300bd006600c802125562462010c021254e006447f820111e9006600c81670ca61914375921b004212dc5f682828033059c0108019004e037419180da81bb194c32282a6805725e4010c00504920374329864501be27ec0b3851900561bac5088021103a2fa44b894210c921614503402b8492194c32283448043092406f80dd003200ac0138021022e2f4c9ff92ad1349045e06f824912e227ec0b385190ca619143728b611422508414182572665037e1cc8c031022065432b864504921d9c329811717d20b344f786e312ca059c28c80df068626b418f42cd84920374329864516c216043728167082d045e32b864504921d9c06e8653097215ac49f84d716c223cc3b890570976045c63286e523621fcc47082cd286e3e5c7d18f5f07ce27622b5c811032a195c32282490ece194c4f786e302ce20744d6900a8977092449f84d7206a31944f643458dca2d820cac8110a2e195c32282490ece194c3718345032a27b40b38519135a402c7f3881d17d2508473382af063f0d3c7d841958c8a092432986e301ba12dc00c84bb004e4aac9ba8585207206542b58315063e094413092fc868b191412485170ca61b8c32b876701ba12dc06f89ed0d964aac9ba8195068a099c7d840df8c8a092432986e30cae1d9c00c802702ce14644d6828d1fce3e0c1518e672016037c40e8be88493092406e85c10b02249c5f488f512ca207c482424983f203742e08585049226722e0c92717d2092444a891d0b8215ac18f83150dce1abc002892717d2193491346e78032009c0b38519103e036c2a5464da3b2282c4f642498cb6059c28c8927123a037400c86530056009c32686450042207c8ec8d2514ca18bc686818f01b649f42c089490e0e152c37388d5049221b47a9465b81ba4b3448c454b8a96281226bc0dd0cae196c25c86450ee2415c43e84d6924f253c40c800517cd247648e880301ba202c4968b83124d24b606e8019004e059c692894f01b623cc5094927902e27ba48ec0dd10064e0c4828919800a27b2482c0dd0a2e00643298657004e19140b38d250dce037c3ed922b050523fe002898091eb00144ad454b9a6a3d8472342a78dca152a141c5190ca6009c16c923905060a32128c2a704a123ce06e84b709765102470c949068a059c19c85188b7f150431442d985b216fa46ec1d911d1236e23188aa8f03068497b4335866a1e0444c48d5a7ba23547a082a51e15235614e82b71f0915962b280b700da046245fc1f903d2255a45dc9fd0de227c2459c3c9078e102a457c41107823502456cc610a3121d643a8fa51f561c4c7d6487590ea1c8c38c8fae90eb21d47d348999ffa1c7c39490048f031c6c39790008d7b0a9473745b58b6a37c415d8e728b6b0adc15a8dfa8ab70a8c7ac43c3a4720f0c630428386120c1c3c041cd839a0a0c6a04533a1ee164a26bd3f5199a260a1e9c461034d0206401881d01010d6e1ad8290872f1c8c7c842298f660024208416784ee0e6495183990dda2bac1ef84d707b20f4c1cb8167045214cc21090e1010114ce6588b19224632ba1cbc39925460e643768aeb07be135c1ec816704520e5c21090e100bd0e5e1d9853323fa200c0408201072d14ce44c8b30845317b48d785b50b32319440e81c30ff61ff42e986732832184c35e855b0a66374c29a822923592276210805e913346841aa8b08895f1f4425744e58ada15bc272849a91270ea44d5482389c213942c9474390164afa384c53d11e518de9668d748abf1d0c9964355886e0202011c0270036004c011889282cf0e649518aeb06aa3afc9e7889906aa0f7c26b83d907a60e648db86ed081609f4141828502ce020421b85ed0b6a0c8c2af820103b618dc47f8ec3159629d454b872b28761bcc23090dd1cb9157e5708b57164a2c0c4118a1f0de61184a1d8fa082cf17b42da93cf06aa1ecc40e81670ffa44e48c287090abe22746e94899a5362bac1aa8ebf113122761919213278e3bea44cc3df09ae0f641cc81f703f251a40408437064628ea0b3d1b302ce46a244acccd17e1224e9e78ac6912315148d88546911310dc4ea40e185260382442c759151921de2858aac8fef139c2f187f70ae5109e2138ab285b7344c16d48758e1e3ea21cbc397150e10a453d4397886e0e5a436c1d903b6381a1cbc3971595174e2e9877d05f521962108cd690af1034775485394d21e22426c005165210a459e4849800a333c2148cf4906b001467e842919a11a8e24388bd0d4650da3d1c61f0f45201e2bb8a6687e704a41f94513863e144a027c807009d09060d78240820b041400846fb87321bea228c31708a120be4a38c0082e3008c0b845fd8bfa2f523c8c4290f210dce32b8372904f045c06e916290472c0c19f8a3a902700145d7480f800a342a406c217042a22544eb47f983821e6c30f89f48feb445480847f18c36280a3f6c77901351f9653e87e384022c2a3efc0050d551f260028cf48f8b43dc55447b79022279a3d8c1b10b424bba3d1c79b038222fa318c5910c611e7e0fc8b7c85c70b8c3ab47978db21e3e1008b348f1707dc3ab43b9800a0ee225ac5a1000a) (ReplayFast.packedGroup 6 0xe9e01683a9073a18f2199c3f127310cc61d38d4085830cc419988ab05810a4e14986568d670a4c62142d385260b4a06dc29301b51a8e14986b28a330a4c351400b8526002a0e6c1cd0a31006600c851887870a4c1e1485f90be1462478c8f10a311916322851885b70b6c28c47098e121462011c0230a31059e0b38518923b0a4c8a348538526214a3a5c2930e95246614990aa894b0a4c25245f78bee1462008c293002116e614985b88b770a4c2dd42ef85260bba28ac5150a31220e149888286030a4c180482f852620ba211c4230a312436149912c85e30a4c178490b8526480a482cefb0a311e9614987a491ff2d1428c44d789ae1462415c293105523d6506851887b70f6c28c48f385263102082c29302091fa614987e8876b0a4c1da48ef85262fb233fc2930cfd2386149908285170a4c1454831852620c222cc29308b122fe1498bfc82e30a4c0b848ad85262632455c29320f5221e149888684f309e428c489596aa14621bac29306e921f61498bea90db0a4ca2c4863852624ba28dc2930a35206ea228518899f0a4c26744eb852613aa406ca510a311ffe14994048f5f0a4c9fd479d85265042362c2930d891dbe14988ee84570a4c11544678526119a3b6c29326791da6149930a8ecf0a4c98a475d85263bf239ac293240d1cae14992308e0f0a4c92646fd852645f21d7c293075d148e14985228cc30a4c33046eb852641421bbc3770a311b5e36b8518859f0b3c28c42cb85961462161c2c30a310b261648518858f0b1c28c40d981b21462162c2c50a310b061608518857f0afc28c428185021462142c2850a310346068851885130a4c144435d85260d721a6c34d0a311ba614986e881c70a4c071428f85260a3a146c29305190b5616a851885a30b4428c46e585261b921abc3570a310d261a4851884fb09f428c40cd819a1462069c0d30a311b9e8ba85188dc31b8428c46af887a22aa352d22f0ebe4aca06bc0d70a311a6602080491bb619760d98ed689eb1bb40c48bef09ea2e8232dd0410059196601b8659052e0a546a846599ad60a746a6465782a642aa32ac3d90732194e1498e1c8c9b193415782971b1919366c782a31b75110641e84408c9349e411046478d820d4a00cc01926a9191600c9222821f0064087463f80321a622fbc0190bed087600c821c8657006419545c18032218a0ebc01903ad0d2e00c834a8af30064664456b80323442297c019189d141e00c875c89af00642bc44bb80322772081c019020512e600c89ce8123006404844b780321caa041c019010512be00c890a8957006448644a980321cd2253c01926d911e600c87fe88e300643ce446f8032463a236c01925d5113600c923e8013006400440fb803203ea20fc0190a0d0fbe00c86a487d3006437e43e5803243321e9c0191ba50dde00c902a86a7006432e402d803200b20fec1fd1eea38d415a8f0a869f076c7314345868a3ce414e8f7e868b0adc1528f04823304642384229803208a208cc119056e0aec70a431f852e36a2176cf2d1e7e0ac478a402187020082169c51905b248c491c42cd800a2e9a0f3cec3132e079c8144283889a0fa2137cf09056a38ca0fec1fd053a0dda0fecf2f0546387a08ccf35056a397a012c7830426085c24681ad0795007e0028119003e2704012895704de0a0c0fe42a795ca1462141c01f1382085c40c89f9269e10dc3a88fbd03f20f5c4cc89cb06c22032137c01f12ae08044bf40258232007c4e086590052005c141826f004a063440c8d5c850717d492489b1004a4e5c6b44119803e00144e08215042e04644cc826f1006017c21b842113f2275c0e48d4084df007c4e081fda3fa009208cc01f000a07dc45f897e804b08440148017042e064c012838c81d30854108852f23ba1462056c2d31159009632c86470ed9007e32c82110052005c3238217003e009405691fd15e61dbc1c640ad804a12b40b385190caa085410886470dca3182012c025094e059c28c82150422477408c8c60804b007c0b38519004a10cc10a82170816206c4f186550c9e03a438389b5015a1bcc7b840e9842a206c109834f24320ca43b48563287d02b610a82170816278c32a82130c9e1c1c4da86f31f920bb47a74025803e059c28c82150422085c20f8025015a03a47068f1905420f9408cd33d0a8250fa074c0ad003e059c28c841f042200a400b83ef1e4212b41c48af31d9d02b600f81670a32107c10a82110052005c10b8f631dfe0e2475984ad15e5009600f81670a32107c10a8211042e31840128f631dfe0e2c2578f72804b0854108802507de3c3c14a8f20804b084410b8d20803f059c28c82150426007c0128c75015a206c07483532432042c19440e9938e195410a864f135e1c1c137845b184d02b60128c7502ce146432a82150c8e085c4e286e50d9a0f92012c1670a32195410a82110c8e00944e286e518c212ac40888d4804b059c28c8215004a271c23c846f135e26fc19c826f094e10947ab4025901612a40b38519042a08442538c9a803f007c4d78d2d137e252c0b38519042a084410b8aeb015a0a0c21280c32416383200fc01f054e26fc2368c74803f0b744a58025003e265408c80e903fa059c28c8655042a084432389c50dca1b3473d41fd929626540fe91d912f50a9e0b3851904de0a0e4a581670a32)) (q (ReplayFast.packedGroup 6 0x10c413c831305a100ae0158a7d018a187421891fd1032323428b88030dda15d4643850b0de224240fc8b7d08b2230429586c9120a0f5c1a48c6d032a1e2222cc8290ca21ee40738abd07e110c60158a7d23fa2064646851710061bb42f6845923c610c4643859307ae028463681950f120d242978ba10f3d14be53e8517003e07e45be852f2222373c36848238a2e007c4628a1b07e21fe43c447ff90324c0a35ec94f09320a9415b8f0889171eb43ff429d89161af415b829d1b8120766cd82b71b151f9615b8e1a8bf306840f6831121f5071e0e3810d03d9126624c894e88ef17e423b82bb056e384223bc4771e411d36256835c8d9f3f7c64f8fd0864b3c9c7e78fe31daa0c94a1946b79bea37dc14b8df28c47055c07043cd879a188c6a3838f1a9d188e1c283831a850d6600283588bd300143f2459790461a72259c1c303350aae35b82ab055e0ad46a64323864610a636086b501590fd600289f8879b35cc6a883891a910d6637b8429156103e62f680f8844b0d641fa8a3d103a0f3451d816708721d3411243f5800a28c40b383cd147610e40028a3102ce0f3451d86cd07ea12cc51b891f10520f3451d8bf30dde00145188167079a4e6c11244b387ea247c41483cd227e28ea1fac3cd1476202c30f93f0879b0014518881f21ee28ca1acc00514610206030802c809f013c0028958809f013c4a683f512de0d64040896d127902060b386cd087212c440886a1083a12cc1e6808089673f547f4853d22490fd6027894d103e41744af897502ce12c425990352706258c4b386cf0c3a1bc42bb88ea809f250c4ba86230ef625b449e804f12de17ac0cb84b10b2e12cc46f90470bd24a8c20e404f928625d44b6893d0c46059c2cb84b3009e0fd448f496da3b225bc1ac90db12bd0d660b3843904de03841ac8962928720744a190b31279250e63281f7128516362cc896d21b60fea04fc5d70b9e163404f40dd800a4f7c06e4973862607d24b8c591077125b62eb85cf04ba097c2814299806e0a6469c82971a6d0a6615182991ad50ea696a83a9283925ae1cc8005167525a60028b0a92c30a74699495392c23c0415a89528d6f1adc155496588ea0ad473749618b4a0a8c4a9455b8ab60a7c1518e9c8ab73acc15a8e9689d713ac2ad427184e226a24aec95d1c7e1c5c721495d92ba0a5c728871b1ca92576719871b1c5d256e32b84eb1c75254e2d28e2b053a384235bcd37055234ca18fcf8f056a3c42137c31f28c1083e107826f05460a7470d431f82ce207c3744295852a254c35b81b3063e36aa14ac955052a06cc6ac42959ac20a546de49559d3a06cc6d7495385520a7475846b79d320a5c74b44eb855e0a5c71543b584ee12b40b382d112a625543e886e90a861dbc35b8659076a4ae4275495587b2059c25682d104ee22fc4a9895b064225524adc27702ce12b44a982d101c215049ca495585a216dc1cc4953895a02b2007c58127361bb400744ff89fe099c27e48ad9d82043c20f45f99e62396c15a8fc683cf1b14456898f0dd6079a178c3071d860bc2239ce7b08e60adc2fc446588ca1e963d282a5056e3c0a3d2cf7d053a3cd235ecda9054a36d22fcc6bd1cf5169e72f82a31ef9136e2fc8474868b136c05890150f9a1e9204ec5a7013a0a8c1a249518cee21f24a7cf811fca0a7479e47af9cca3f9415a8f3c8b6b35f469d82b51aa511d66f98df1053a37da1a2c29d1c2d0396362840301c90a261a28474844b1ba40709451044a394a072c6c50f5e0394144409d813a38ba23ec5b508f9252e05989189293150407048af82ba017a2e9c77d1c26174a3c4c78914d6001413b8c1c8f131e240b380dc9133048c070478981ba1e2460d8425010208048598af68f131e240fc8b6890a74a5c6c547898392037457587591996214c4c7878887e71eb44574323a46e02b20f4c32303d1020640f808083af0b9c1f94025804a075a1efc3df03d1191e1ef84dc8abf00fc9d74213842622621f5c2150c8d0b561f582d485a3477416843c7878e157a4a2c2170e820d4a2fbca5d0bed149e18e852682e3167c0b84365a4720d92357c6af0d35212e67b8cf5109633ca407c00519e10d561aa880e928335846d5429b806e0a6c14b82a51ad90a6e6b5829b1af924fe0c783b09277001421c843319150d56002835519191f8e00287e2927324e46a68d530562354249cc93905520adc6b649399afa0ab46b5492f9b0200dc6be82a11aa124b621b8cfc924f0d5467a444594fa2ac42228354922f0f741dc48a582ce0ee213dc6b1015609ea44cc0af00d600b234ac0090825191e34586468cff10cc21283f088772e3421d8b988cab17c4a2b8917114918f603591888ba31e0c1e545458fda2e3223fc18100590fc60028c7880e712dc039802c808b011463943a78cf6002a038c66700e108ae6a0841108fe490a080c76307c1011613b8044810b19540b34045810a011412b8694810b208482d88750422163c31580fb0b9e17442ea885d10be15143e681011af60fc495b81eb010a27441208492820308ac2ea885d0422183c0f68101074d151642f858f0c561754108854d0a8a3b143ec860f0cfe0ebc1d281ed0c7a040425d485f8dc2217a43ad3b721190cd643a83350e4a22623f3c69d06a5195e7c58e4b05323d9a1f8c7e7042200b425d80530a8d) (q (ReplayFast.packedGroup 6 0x3bb40c88bf7184a42743ab811b01d507ce64581e90842335c0f98cfd2492348c35541f3991607a42108cd7004a1bb468382e30eca05f47b2876b0aee3bb43e481910c624274401820483d300943768d0705c61d94645817d1eca1dac7ee8edb032215ec55892490aee33f2012c0250b0a33d2012c1c319161d940128d070ed63d940be81e9167a06443d88edb09ce21920f4c1e91bde1c9a0f4c5f5214623444648575213a335c210888f1b0a32ec94491431a2a1364377891b19f900963b28c8b07ea17b429581f30646335c0f490b303424bdc0128a1b197631441b086f507962ac425c8d010fe622047dd43cb99160c8c66b8cbb06c207cc29585ed0386048c3e4858b0f2a33f40cd8881018a39220f4c1e903e50c8e23c81f3967a0f8427380f90f161e0c0e181ad228612340f983cb17c60934125823d064514ae645842119ae11e459e84e7236e24ac3c544e78eb21e2a23cd09d03d31d5c0f4872685c7322c23c82e319ae223c65d83d709cd11e6645875502fa16843b5882107223bd423c819127fe2ac2171cc8b0a5a341c2958cbb0f621fb459e8803213a4ffc171452b8eb214aa296c5990dda16242c088c505c514ae3ab87df05c64ffc40186468a4f0e4402f44e7800a2cf43c5800517a6185a23cc0051916017c2108cd71a0e1fb465d87590c0d032602493f9281e070c3b3861301921214362446395fa2ca422d8b3e85ab02e405782d488b30b6412883af0691111601680bd20c50f4e33b87d102060f4ca2a443190d6211492f4423842e005c014893e877f083c38b809c8723200c87b88170ea50e2e81a90d50b0244948b54359883218ba1a5c5410c5d0d067b9829f1cad0cce4a985a486630cc46d78db7070e36b2198c3311baa0e446e8433187060e2c6ef431f86860d04087427984220854056422da702184a0f2c1e30256292a07ec00501f906fe18f8e3c835715ec6784115951a06ac5588101149207dc112861f272a42cc08a88030fda10741df8aab11121b2c49488c708b104560ba81ab1562040452481f7044a2a340df9395216615d440187ed022a1d4421b861f11121b2c494892510a2231c44691ff07362aa457492cd10ee14920d5c479021d066681b87fb0d6a0f4a087c10107721dcc0878199151a1fb413c4199821e2acc3bb87730136118a087c3bf07ae043c3dd92e314fa1dcc02f8421153610745598aa9066208b4819410f821e4d7420e410f95622acc0808a4911b611145464101821e2acc0808a9b08620f740808a9b021e08940f2852a82032214080841d021e1dcc3f68a7d07ba066408781e48333043c5598101083a2ac4357910f0449043e080841d0a4e2ac4213874f213a089481790471226268c401901d110904062f6810f15660404112909d1362109a087c10f03321d6454d410f90161f74546810f1536226c218893309ce238c29581ab16b20892087c7dd021e139c9ae41ab90161f743a48821203a42cc112410f951a202c3ee895714fa017c010843715621eb44068a6f0e86043c499874911c6407411286d906960cc20ccc7dd0862139c29583d1044904062f68101151a439c55881ad033226cc5558359153504060d88101286e121c0e487b30b3223144d9851906663b0c0d584228a5706c4410852a82030ecc213810127f907963b981e48a571dcc0f28773156208945fa8cfa8a4f206487b86d889cf1d8c087444587a21112231c3d114f9109e54d8ab106b20452198c5ed0c56202c3ee874915562a342cc85a10aea16145568c7115624b8c53e84270dee1eb42318a490392068431b83310f29118e3bd846322a650ac2de93ca845b2aac2f693c70d924ff4959865515661dcc25e810f149218ac30e85750b0a2ab4285852528562302087c80b0fba08b495988a3097a2aac08786c909ce29f402f843100421bdc40681c90f5a29bc6188509110a18743a189311186076c29644e7a6ee202c273410f91462aac30e895726ee4acc02890330fb22a6c30681c10862106c0c18aad021e40e2116d377101608b48198a9b0862139e0c481e48863202c3ee889d14f908b69bb92b300a20cbc5ec41e5844a0ee423c8ab30eee079437b87590f5a08b454686c920661d2480e8911122620a48238431116a008420e93cd14f911e640c87c483cb07041df81e4845b04543ac8a631eee2acc0e485170c3a08b41068aa90be64b343158aad0aea142c378852b118220a48a58558845b1d64546819714c63ddc55987ad039217ac4ab880d086229bc499846111c6225c1dd866d21822fec1af822d0db21a7c3a4840f1a8217cc96687d90f822f94142862b0e1629742ec859708f110c6406875914de2454546435987c6255c3dd88110d96186c1ac81c1142a24a449288c711c610c41128bf5083a1bb48fe845910420ee45548585155a1fc43fc85c514de280450d818b14f910c64088a15124a223449488c70c361b2c3cd8431083a1bb422c8175031229f43a883d714fa1efc54644598aea4ae425e85250db2142c2c28aac886320442f3880904f30f7453e402b8b3209e46438c8320b64f5c53e90b31006436c64281f916fa00ac6458c711046323213cd36114fa1e7c9b0801f0bda16640d090b3259a4e6497b8b5b1006321487f88ad201e0604087802d157a4444273860f0c22178c2b987f70a4e1a4c02f88af0cfe) (ReplayFast.packedGroup 6 0x1d403b8f29015a0d9406b80f70c6600cc01f8ddb09f63f4207bc4a3093e3fa47e3831d02bd01de03a8001020e3a2c7c980771bb605840ad87c705863f447b7803527de20cc6ca407784c2000203ac00100ea09a46ed407580021a2c0838e8b1f260b9c02e812300ea05840ad87c71fa200d40848077036206cc76b825f1e5202b421484ad0cde1d741f1831d1f8e127c0f180f710b208841c080c919be1c1207bc83f114e03da084c001020e01d40ad868b1d163e4c173805d024620cc41f88a704be02b421484ad0eba0f8c18e8fc7093e078c07bc46901ee1f742a787048003041c7458f9305ce3f7c28f886b024604247b7868706c60944056883d10f620e40a081551bb6052c1a381ff0001052e0aa8ddb00963e4c7ef8123078e3f4434085a48283052c7c941099f263f7c0848ddb028205540a5c72f1fb105067c981071d16147c435884505ce01740918e53014e075c079854f03c63f1c18e870b0fe61cb47f4410980ea1b047c981071d16147c433885b02b605840598109093e3f1c18e828d05c221e479441098166041c745851f107a21ec1738123068e0f1c7e8853f0281041e091814d1f26041c0a7814b1bb60944084828707aa269c383856309ee1a0c7e38f4d093e016c172827e850f041c0a5814d06ca09de12f852e83cb016c174863a8213041c0a6814b04a23e4c7f481090e3a3f92084cfe90a261cb47ef4107a0b63f640a684dd1fbe3e4c38f8fe503ca021440183f50212041c8cf41e59fb23e4c3988fe8829b05340a883570e0e09948ef41dd849a3d320a6c14905b205340a881e503ba096c28041dd82920b640a881dd02a2052486d81e585b207947e88875212107967298fd9097a14842a680050b7a33ba0eec6ed07f506760aa924f06c9050602680e281d3001410680e10dd2067204acc730faa25443ff408983ca022404a8141000a03a41b281dd0ca63d943b582771fcd03a600282a90282146404a808903ca03a42fa8c130c0e17449e38d2b07ba3d92074c0e90f660944168867b050e121418084110816129c0e5839d06f50a1e1688251050e047c1de86b70b5e0ed2143c6e9074e1dc42b2943483cb14640a0800503c9022615483dd0111079621c87268113050449d8005004a0a6c0f2821505520d741438309060e4fcc2ee877d01120ab47b2876b0d9a3f9a156c5f506520bea14dc1e5012a050415480050d76077449d835d0dd2181c2e8888707ae0c24265867927e63d948118e570186045464141e5812a0aa40a087b304ae0b641ae8301090a0f5c1ee88ec83bb0f74154409585521ecc9ca8949012a077429888e10536405204ac2a90bea1ecc48580e121b64e548b680110a324e642e58145117e0504002835d090a12a41ee8095009224ec7b2876b25be3a3c0f28dde83bb0aa40709395129214d486d85f527321ecc4858141000a0f0c49c80ad00820124201916f22f613dc135911907ba3d94156414185521ecc2fa909d10321f5431487ff0cee0ce44a488190faa1ffc1ae866d0cee18a400280e9055e167414c8443028211241f483bd1a7e077469742af86ba20643ff87d50cee0abc2dc93832426152c39c820d10fa257219cc485279e12aa157c00506ba0ef408f85b90d6e0ed406183390a1d0aa628c83b8837f483c0df82a9055e3852336c7d1075a42cc44f444b816602c432c83a281d703ac22546378e0e05820aec15d108e18da2dac00527c10aee760837e856f16d415b82bb1a650dc61b88c5a8be317c486e84ae8caf369c7708ee9193e3aa2246c0fb0919195625b92b481030104057808085d70bac0f1849f16dd19467788ef30e1e3bba31bc43710c918c62c485850db1186e7ed82b71e6d185e29f804d0ed1183649d85268c0f19dc2e843bf877e07f2302c0c3198d174635d86e48b8b1b1444845bd810a518228ec0050055133e28e86ed0b22133a2d3c70b041e001420645a58b22163c269451d8bda242c1ae82d086df17b413e88f1236e0dc41b791b31aba47541908458897314742d382bb054a38b20dbc1b70d7d12b6359873506c90e660d5810e85671d742b742779f2e0acc72b408584ee0212137c75b0ebe0d4a042c39904de12b404283650166059c486826f095a02141b284b902cd057e360815e8b2f0abc6cd457385620aec6c74297852e37021cbc5730e520e5a2b9cfd70e4a3e3a297cf931fbe1c6c7f2439984ee0e640b384ad04de094405680e10dda14fc477426f84de0e621dac6b71cee0a8c73e426f84de059c1da86bb103e1b943b784ca876b059c13783b5095a0b44376853d11dd14b61a186248a570ec400f448d8dfa107a1dac26f0a8218ac2e7816704ee12341da8345809619ec1a2448d84de150c24680b302ce09dc486406b80d64d02275c3fb21b64232273c65709d6256a26ec7230e5e3e4a176c13f04490ab699b82ed056e0ab47cb44b987860134246d2b907310e167ce83850e4a1c547f94385870a3fc223fc5d70b3a1f9a23cc17d02890fd626e86dc87970c0c30243c780b600d403d83391ae220ca1c2c71b1fe90e0e2c791248653061c23f432387ae2202171c3c722dd07ce24681f2840b0d2419441f3835a17420f4d3950c5e0ee4401820281d703ac764838f1e3503ae1c283831d3d009664580250dda341c3b58f6502fa0b8c3b281e90842335c0f98ab10af6))))) (q (q (q (ReplayFast.packedGroup 6 0x1084667407780d2013c37082d901b202b40b387ff075a09248658077031e2fbc29f86ec80ef0f4487d85f9092501ae29f939480d3059c86d86e10ffe0b64020c0d7008101963769395278901863ff800e809f1b8405687ff001e1b8416c80ad01ae00e437087ff02ce436c020c0050e1a043a01cc01d257a3fb495e83111d81003e86d85810a1a4e6c9cc800f062a4f62019c2d901ae163c14486bd0e321192008c1c9090643bc57892d3021a176c1164001800216f401c80111fca01047e3806500c23fa441087eb0fde00cc0278703000216f401c81010dbe3f1c0328d7d03c60ee474585f5084e01a40448022809f00042de803902021b7c7f480111fca35f4287845f151a078c1dc8e8b034a013a019c5bd0066010600085bd00720104032c7ff000a043a020c0010b7a00e40088fe50082018640b844e80bb021441040418b463fa2019cfc70002127c7c9804106ba0994131824d04ae3f7c6ed8f4d1e521a1c02d803309de199442c8ac3107a111c11b4041893e3e4c01c80111fca0b7418a830f06123a2c7a68f6f03c60174055804101e6210c4208869212602945e78635087e08ea027c7ef0ad217d42f1404180223f94000851b1d160d741848f6f061e3d3401c83630d0e03da01cc0391f2601ac03280391f2600447f280410ac6013a020c0770082019401c827900223f9400080a71d16018404091f5028e172c0e2858b064e43ec8a040a7807204c47c9407780ca00e47c980111fca394c1288129109e3a2a035c13d1bb5019601c84351f25013e0988e8a807f0c54a1d4039807200fc6ed4039807204d4729403f807e3a2c01c80111fca013c427825905b1013e01c8e5302763f6201cc0391d1600fe0958064807300e40088fe505de3f6409f88311bb500e603282c91e5200447f28001027e04ac7ec8e8b062a158c6078b5d1fa2145c11940118072004437782768073095c008c0a706ca02b47c98279009e00e40008d7d00ee00447a6806b007e02041098ddb00921a6409e8ba1044900fe228855d00d604b4760401180ee00440538365007203246ed803f180d032605383651f26013c79487210c7203d201fc0a7002201dc01c82791f260d9401f8fc7015a013c6be81470aba04b201fc43d093e00fc6ed80811d82301a03bc011014e02b401c831706363d347e38f93093e00fc6ed86ef04d214ba01fc13d0941004601c80a706ca02b47c9804f1e52000403b8fd1007e19bc00883171e9a20c46ed8721027a219c0f2885b036206cc38e82211dae3fa41c0808501920c7a008cf29000200e4027836500ee3f4401f82d5015a3e4c6be879d0dd600449a081c90eb227cc291891d0b763d3434c8ddb027a0792053c0a70212048407b412d817207ac201835a8243098c6ed8f2910f2218441c812103ba394c09a80308243029c1318ddb009e3ca408480f5057e21647b7844103b9042600081078b7a0d72053cf2905ba098c6ed8039061a3d3492e886710b60004027830705b203d403b886b10723dbc3588689014e3fa438b80f784ca3f7a053cfd1096222e442d805b0066082440182651fbe1994a1886cf09821854472807d0eea01ba03bc53f009a2472027c0f71f26099480d4039809e3e4c07b8e8b009e3e4c0538ddb025a3ca40198039036207940838f4c80733a2c0278f93014e376c0968f29006600e405680b30002089403b86171fa219bc0838f4d072624340008ed702f64ae420e4107809e3e4c38d82531fbd01de7c980590dde03d442c883d085e01dc7a640f590f2087c7ef87c71fa1029e0278f9301ee00e4020804f015a02cc7c98e8b1e5200040538f4d00ba10bc433885b01ea087c2b08fd081eb013c00083c2814f013c37782550a5d013e03280391d163ca400085bd014e038428b80f504ca21b47ef8fd1097e013c45b40f59d161bbc0008fd9237a04bc2a880051559029e15f8f6f01560bdc13a887110e641fc42288791fbe087c7e887c71fb201d62a880f480733a2c729836505b200e403a8ddb0b7a049400080a7049e3d3417e850e814f016409280a705ba0c141818fc702423d3203ac36504ce00e601c8fd11e52394c16c8365000201d46ed812500b250249258833107a16f492b8f4d06060d7203ac26306c900e67ef8365007201961318dda80730d9401c8833009f20f492b81dc8073394c649865d1e52394c64981b1024a016401c8001009e1994053820900a201947a692570726219c1c088e702ca0632032c24d06c9000600081dd1afa00041ab814d1bb60504032807505b2048c0838e8b1ca6029c0848fdf029e03947e3414f80b20be40f1945d0415053613180008297148413994088283041c745806500ea0b6400083031e9a01741828fc706123f9416e8e53014e048c090c43124b90426132800081a7210c41b807a80eb095c00040658002095c794800102a6376c01981071d1601640ab812306a20d5c13291df049a1d747ef8f4d1ede1a1c32f81208003048c7c980011fca034c7a680651e5201d46ed80330b3503de38f8fd881a7000403bc2530a5d01d67c980011fca1c7c7ec815506ca019613b800180ca00041258f4c80cb00047a686971f2609e40838e8b015a0d9421483190166154c33080d30522059c32a807505d601942408fc680eb00047a680ad09ee041c2c4816080033e4c0838e8b0002) (ReplayFast.packedGroup 6 0x1094539401d9cfe0a9473b400f801e0f64013400f800e00dc06780d50066150c29d8541003a00e43e687d10db61b54013800f24924ff495984230c5635ec014802d00ca04141d88057039e12341e089d10925015e1b8835313a209143858d4a806f00cc01c87cd0fa2001c013800f006e436c02b8061002600549fe85a70b062f4c83a8051039e0ec41ff82830665018602b800f006600e43e68061099e00cc01c87d125650186007805721b600cc01c80070db613542c188190b4d015e1688351000d0076132801c807f11d426d82a312c9007601980390f9a1f444018007004e003c1688659007e112c2a180d50746007401484bb00ae1aa404882450d1e01cc1ee81cf00c21bb40c7406185a216dc1d883ff052a080c75e896a80af1f4406a801d0f9a00a425d854300ae021c321402982d605c41d8401d80524d1c00e93bf07ba063a01ccc73000f00cc36d8027001e001c01c806105a207f401b835d00d60e443d383390a0e16b4487406b800e18ba030c007069600ca01cc0070c5e001c81a80330db6003c01f854106ba07f41c885c1102e27a2003c0270072001c2c583dd000a1e3c0804007800e0b441318061000e00cc01c87d1004e01ac30781c50a8e01441ee832f031d01ae40c8033001e001c01b87cd0a6e41d4168922504ca1404002839880c70724241841080c3003c00382d106ba489401b881900661f3401c87d10daa009c1d8826504c60f741e7809d0e32083c28d831300d640c45bb835f06fe192c002870520ea06f403140079032003c01987cd00720c7c3e886db0daa1b24013853b0a8622fc03283b100c2405495b89191742001c4378941052a0bb2003cba11006145c1ae8265049a0f3c16e806d16ce0014280831f02020e64003865719e206cc59f8685119d01b61ae851b06264b22031cb35199e32cc67b8f77084a1e8422b81971bd501862ed85d90c1619641ae80610a3625ca030c01d04ca093423f4039922e009a019c0ad00c2001401987ff015a0b6486d8063001e436c3ff8039125e02b416c802706ba043c45f806d0f9640541ee8293053a33c409584730a361af43788602806700143ff8033021e436c3864033815a099401983510e15018e06a814902ae4edc47b84090baa018c0f680331d962962036c7d9219640cc3d485550bf20dfc1d893c51c4e019201cc00f26060e4446a4027807216f41c8802680d715fc2f985050e09013e1328288804f009c01c8021001d0106000845d193e11aa01fc2d10a8202b201bc0370b560a8c4b04027a1b616f40134039a8d200e405682d10a8235da01cc039003e003c3ff93fd0daa0f4c1ae924907c100e601c800f00771e9c40c8095111500e6007892306b9003e00788190075007610b852a801f003c37387a90dc2432c01c801d009e0b6406b816700820ee437082d9009e007401c800f0dce1ea406c80d1007e0ec41e782ba807f1b84865801f007d01060b383dd0082001453e90fb0f3d01061c683d706f1003e02786e105b2034406b80ad0692010403585f5001e45dc08e406b8dc202b41a48039003a013c16c80d702ce0014087800f0e16103410084631f92076476f404180821b8401c82d901ae059c1dc80d902ce107c86d800513d1010637082d9007602b402783dd0f96036400f84af00ed00ee0b38515072200ea01fc4b703dd00ee37087db05b20e2c3dd85170dc2013c01c87d70c121f6c153851505b2036406880d7015a31fc81a916b1d8a42cc452803b03ea00fc020806d000a059c1a4840c8077059c25b864f000a413c45d806d008100e601c90b30dc200e428a82d90fb60e2c81a804f18fe45ac0b3801d0a2e0e4405680630f760104036806b1dce01c401d8001182e23ec83f822680e31eec7788651182e093c47c84411d5d01ae3dd8f331e8201c438788f91e76093c2208ef88077059c01d838f00d63fe4337855f10b22184845869104ea130c74a8311137209c2036cfeb1e8640240358ef280833dd40208f8680c70c4c38540419e163ae47bd8f850cd6199c35684048073206401c801d0dc20f3c0b380ad0692124a01cc6e105b200e40b390db0dc21ffc0204039803e013c37082d901ae02b40b38819001e00e432280a50bd21b8416c80ad01ae013c00e8819001e00e400f8645014a018c05381671032007c06c80d70dc2003c01c88270926191403680a500c6436c06884b71d9a0f241e69059043a001423d86270732215a053c6e105b2007c05680d7001e00e432290db01a2036425b801d009e059c0f6861121961b1c84283e1000a0d24131824d04820e6420684e901d609bc29f847b1dc639b47558ea107f23ad2052c5f522ed007600e8249074235040e486e105b2035c0b3891680d722c4335406386260b5a00ec7ad009e1b8416c80d9003e018c00e869502de01ac05680778bea44ca035c7ad00c6072c37082d90b3e41d406b80ad02ce00e41dc406384921b8416c80d702ce01a41dc86e105b2007c322804f00d617d41f981a30c1606ec459806280d701ac12486e105b2007c322804f2486350496a881b04920364370916914b2189c8bb406b8dc20b64124804f00d201dc03589c280ef035c45240698f5a0724115404f80d201dc37082d9009e0364190819301b2503c9ca8535256e436c0b3851d0dc21ffc0b3800501130e44042c05f0103)) (q (ReplayFast.packedGroup 6 0x16f412342178b7a1032109c5bd0c01081e2de83ec83ff16f41b340678b7a019a0fac5bd047107be2de83bc830b16f40c2407f8b7a01fa0f4c5bd07ed05762de815c83cb16f423d41dd8b7a11520ebc5bd0a35072e2de9102838b16f47b241c38b7a25fa0d9c5bd197906c62de89ca835716f467f41a58b7a33e20ccc5bd1909065e2de8ba6832716f465a418f8b7a29220bdc5bd190d05c62de8d0482df16f459c41678b7a334a0b2c5bd175105862de8cb682bf16f468441558b7a32e20a7c5bd166d05362de8b3c828f16f458d41418b7a2cfa09dc5bd195504b62de8cd0825316f459441218b7a275a08ec5bd14f9043e2de8c6c821b16f458541098b7a30ea082c5bd1895040e2de8c2c81ef16f457e40f58b7a2e32075c5bd173103a62de8b6e81b316f45be40d78b7a2b5a06ac5bd092d03462de8490819f16f424a40c98b7a3232061c5bd18a5029e2de8cd8814b1e6494c9134812b16642c6908c8123140401040898b7a0014669408781420082042c5bd03c207dc0f44081a0b6008203bc82d004101ce2de83e080e3436c0104045a7fa1ffc40c86770205008600280208053206428a40218b7a01cc36c807717a601c40148cf70102011459a924919de0084859880313be08c40738abd199d01de2de8029072216f436e80730db201143238b34805316f403986d9008a2cd48618cf5102200a432386dc808b16f403986d90042011467a807719de07dc5d28bd300e20214679859923fa200c63887f919ee231466740858b7a07dc5d280450b4205e40428cf70102212a042c5bd02f2165403b8cef00e61b640fb8ba517a601c42858621008a33d481788d10f46333c3ac89a31966200c8f440818b7a008422d8461010901de2de877f0b7a01cc36c858f008a33d463993b7082e200c6798d2317ea333a022c5bd00e61b6401082dd00ee200c40c8cf70eee17ac0fb8ba517a601c40408cf30c3205e40378c83010e33bc022800f012212f42d488d110524afc0448cb28123163c2e2885e810f16f40408cf302f218642ca80771032008416e80730db233dc401877703ee2e945e9870b00e217ac4f485770462142c6678759196611840cb874313be4544498893301ce1d2446188e3112e4ad48198c990f260eec2f0869f06be17342fb40818b7a01cc36c802100ee206467b88030eee07dc5d28bd300e24edc6778231199e1eb43ac81c9196630c423081970e862f944998dbf082501de2de807723fa33ca03bc5bd00ee1eb43ea8749116a2344414877f0b7a00844d1875919ee1d0c65940778b7a01cc36c802105ba333c0e081f70c5a47f4639862f174a173c2ea85e519e633bc02185750b1221740bc80710a16106c67b93fd0ffe1e9c01d8db311161d24364910b06d6365c34b88d71af6076c0f5835705bd01ce2de80950b7a01dc679807303f22e9440180871906017c2108ccf0fda0202044c5bd15461ddc67a916106d2333a043c5bd07ba1e3a042cccf01031d6465940778b7a01cc9ae85bd0f1e16f403b807303f22e9485989470eb2200c0428c8280ef16f42cc807319ee07e45d2802105ba32cc04390b3128e440c40186ed1906039c2ba8b230de64afc66789350f5a072434d88cd1862295c284855700e101ce2de807319ea206404a40738b7a07e45d2878f005316f4408861f00420b741db909d1966333c3bc8453038222846058cf30052062419d8c828053068497b86ed0bea2e842d8933504ba44cc38440218b7a00a4554873f00420f7403940218b7a02240528077189227a4641805f00420202044c07710320242010c03900422032039c5bd0f2e00a62de8077189201cc5d290f117a602249688ccf00e233dc0e080c3005231cc8fe80a6818716f46248073174a43c466781c100ee4b4467b8bd300e202244f492490ad6029e6778043083501ce052864700e502262de8c8300ee312487892d1011102962de8803072202462de8077189227a49fe93030cee170436e90c300e501de2de8cf5102201da043c5bd0f1d01de2de8c49014a16f404880a7196601dc1ee802880ef16f40438077174a33d44f48c83124e123c0e188ff0ea21fb466787f50c7e33cc3c08b34814f16f4554808700ee2e9467a861f014e320c4938801038601c447f91430ea2333c3778bf903821e6c48f892919ca236467790a31a2a1bb467940a78b7a2aa41e8878e814b16f462485bd01222aa404ad0b30f1d02462de8077174a33d48788bd3199e212403881c10122361c63987f119dd02462de8077174a512c410892100520f82043c5bd00ee2e9467a8439010e1b3400086e918e6509462c40878b7a2aa40618cf5087201dc5d280e90d9a00041808087190618348e987511002395c0d589491fb9021e2de8cf508721b3400083dd166a00a43508e5919e617b42df40778b7a01cc67a88110c8e081a014c5bd00e62e9459a89e900ee43c4a258bd3199e32cc03881c1005233cc2f693b719de187420d857919ed00a62de81c117a601c4401861917ea33d440c8cf70f42115c44d841b126233bc6f480451b46003c136802880ef16f43cb40738b7a40b201cc48510321ffc9fe8677007101c62de880e80db16f41dc406b834623f2032c5bd0721018669882b51a85015e0ed81d91a620a2a01cc7b3033100de01b82971b9500de15282b11b7500ce2b98dca8053) (ReplayFast.packedGroup 6 0x136c0928101053e001c7b4866f1822052c1669224806301f4018802f000e044c024800d02460b74186813302a204040638183053e01e409b8f688307031c7918ef7026f327c13285c28267044c0188049001a048c03e802f244a04dc1a8810082470124003810702a202d6132809080fb001c02480b51bee01f4127830d01220544083407d8062012405a8df7001a38a40038e4d0226383c3378209096200bc6088e2100b603cc0488e5102a21a1c08381d705ba395492e85c70d62219c435871710b622e447288390442130403e8775259503ce1328048801721f4007800a816b02d408082cd21fa0402018c02f000e044c608804900020b640c181330122046440a88a9107600c409180f324d211f2091c307049e041c710812315d900c60008815115220ec15c8137049e00c477b4133822604cc16c41839c9a0ae47914133809200842c88132817f04040838125060e3a12017c02f0226172205ac0e7091100be040802f0092003405a402f8092364400082b904ae36ba003c0bf0092001c15f80bf009200bc099c101020e0c1c24440f3825e04dc6fb40bf809200bc05f81070a7e04040798307026604fc0958e8681e7044c05f853f005e0404003829d027e119205fc02f01c102a60958472805f001c024802f009a055c37682ad015219d46f68539082902a600091df085a11943918288805f00bc00380bf0fb601243ec87ad0152014c340825b06a2169484c91df2872134a054c2d90e6a03cc33a80a8817f001c00080fd0092163c2a480bf055a0b6205fc3510d8900be00380010cfa060c07e81e105b2082c01782d3002602fc13881fd0e820fac42a87230b4a0462138d035070616948b341fd800e078416c80010092060c07e820b005e07f4169420b8e26163c08c41e1800e00040c180fd0092218c12d83a503c209c4105858f23bd09c681a83832119082e39581fd817a1cd41a8858f213212943f9840e83c3012400382be8307012412b80070ffe001c16c867d009203cc184870b0b121292079c2d9000202a407981190e2600ba079c5910b4a1b0c0098351051902a616691de805f395415c8f2a804f13240104007800e03cc01780270152044c024876d0fd219e41f2835104e1044e12b804881e7009c05480490163095c0074051800a085a013c02f0dd24edc003c0b10202001c374853d0999001e02480070f4e03cc0eb822710321ff2003c1010162122402480a9005e02c401385b300a2060c113810704ae0e7c1e780070666102c10e876d104d009e08385990cf2218c01380650fd2119c74d81fd215a1f4405b8863004e007c2cc85ed15be4ddc264844d02d6044c10d81cf11661e1a079c10101621222054c02f0cf2012494384c5004100be017802080f33d1414f8e20805f02c433c8049228a14f443e84f30dd21fa43b68e9b250e1f4c8e783fb07ca1ae42d585c90026005401786130416383c03c8135020101e67078eff0152172410780490246054426d85ff12aa016403c8833211620fc13d80f307c607840e7420b8dd2012494385c9013a21f433282df1c02082c0918151105a136c3e8805906820e54324420b80924a1c04e85c90dd221f408382dd016a0c34710820b10ce0efc42d87d128660d0216fc09d0b921ba4024855b053e0b7c7b987d1077d0b7e14f943310b2218441e8839281239e40a88107049a0b741058f4485af1d3c0a240b589120402058c04d0a8619e485b88f301c602c405a86e90fd20f9461842b18a060082024c0810091050e0fb80d880930404024814282c70d0c080404982c6252402441638042012415881630b160382158c163028604020b1c001059a0e5c158863704be02b2024c02102c61644024416382c60122166c591004101260808049027a0b34080404986863712020c26b00820b74119404184d6055c45f86230a6a145c20c800110da01042169055005e012416b8dd91af23d2c7f08f271daa0c9492e866910ce216c110838107123edc203908480830a24020829c85af1c3c6ee8f4f007a3f4a16ac13d059b04d471c42c98756224a15fc25705b10ad609f810082b7056c15a42bb87960c5c15ac6d102010ac615887290e263e52158c2b11f1d0416002810485631c547ed41339bae04cc6d040af803602bc158414382860ad20a6c14f0d96053215acf8f027e37120a1c143027a375a158d2bd0cb50abe0fc8100855b1bb427542a9833205ec4ef80c882cf059c09689df014d0a9e16882ab0b71089613e8458831f0df4039411d80ba47f208ac365264e0b42080c005020204540c781f7044904560028115020201b208ac005022a0f7408e42a590320a8e87b8020844b0f5c112429ba59a008214bc69f2252008214ac5f300410a4643e82bd06e905960028164850f00140a74171800a05c2141c5f309f902960fa80a484ff16f43f140078b7a001a13cc5bd0b6909de2de851c84eb16f431840258b7a0092139c5bd0b4d09c62de84ce81fb16f407e40dd8b7a0372136c5bd0a4d09a62de846284cf16f44b4420d8b7a083208ac5bd022904062de8100805716f401542558b7a25c2129c5bd087509262de892c848f16f41aa42458b7a494a120c5bd059908ee2de8544847316f41f842378b7a2132119c5bd0d4508b62de8834845716f440942278b7a1d2a10fc5bd0969080e2de8202843b))) (q (q (ReplayFast.packedGroup 6 0xf5c065809504220034003832904be092c12b81b500260b3c16180cd23ee02bc97087db0fb240cc005821d0f520f9427081b927d60e12009c15b017202dc05d8251186200463e691fc801f16642f8819f088a0b62006c047001a134436984f90c550036006825d008e001c007800d000e0d5c0ce86ec801f098c16d400d84461d1ca29400982d226aa003c00f00120034003825d06c9003e008800f001a001c00480130f9a22ac12e82aa80270204003800f00221aec147862d0be617d40514011801a0024168825d000d003e003825d0f5a003c004800d0102040416886bb002206fc0388e9b0cf219dc959802126de01ea008c7ad001a002416886bb005e004c00782a7000e0204008802100da13c4810400f801a0024003826105a21aec33880711d35003600380811296001c0078014800f008401e8009000e0d9416886bb002e3a6c338800d054d005e0178009010214b40804007810204041a18007002e00240178624800f0a8c40c801d002e002491a82990cf63a6c8568033006e072404081010686001c326887d0042056c6e6858503d604d42738e2507ce12740f44037803a005c0049235053219ec74d90ad010200840ad8585016e01b408d882f075100ce00e8017001248d4003864d010221fc080401d802e0024128801d0172122c3ec83af000e00cc040810102c604d40ec8dfe803b005c040810100121b4200bc2a30102005c1a2858d0041005e00b8009000e00dc0408101027a005c0048007006e012c040810102561bf400e4017810214c200ac08101c1002e00580ce802719e429e8e9a801f0974007400d857609aa004c00d00120afc00980090162188a009c00d001201f412b8464801b0024058825700261f343b68009001a01f440c808101c248942c981070202005401f81d7044e083c1998017000e1274212843303f207a4031806d006b0f7406c40178132028431f8254802b0404095812704c6214c0034013801200341ac801304e600ec08340138012003403e835101c214cc91240098012020400680350b26005c20c821500260c140228101060e0054178820d009a015c6fe812b1b39015e002824503f21bc40b24035805e002600b800900e24a1a004c21500260c1413280170d760c1c1818015001a1b6c33c8be5004202342f993250122026431487cd0011005e12b801306a201f400b811900260c1c1828215020211f4093812b006a0084026c0990142107c12a4035903a001a00bc0b3002e03841499055009a02d4017c58b0041005e1a88013802a003403e81070026055c8d88017006a222c0284017802610ac32091b1020e1b14919804b0829004e12b80db002e00bc00386c5105602f400986bb051630c402c83dd01b6487402b4059800e503c002927f00c2079402c402f8d8a20ac05e8d7b1afe041a00bc10700fa005c0ac82590231005e083801500fa001c12b801702320544072847d03ce11dc01782ff0f5e076c3f2401784ae0ada00ac07d085a1cd436083090f5a0a2c0838257002a046415b8159000d005618481070e6a1eb4360828b001a17ec08b83eb250e027c010400d802a041c2c48015020e005c04580db00fa027400682570231027636284e50ada15bc37c85d70515022e362814902ae0aca00bc015020e005c0ab808b0a1a4b1490f408b84ae005c00a810702ae054c003807d0f4a022c35a808d0041022e0ab81490ae1005e00a8107002e01f412b9224802b0d4400a40178b0e008200ac0a90116005400b801300fa031c05580e1002a005c009809d08de1614353829109710276070809d04b61b0c1ba82d8813b038412b809c818f1a7c23780208117008405580a900fa031c085858701fe022c07184b8818f02ac054807d01c2095c2c2922481570c24183903d00410026004861281531604054400980120b02054c50d015202c203ec07d004102a618483070add02462e785d709fd023674d83751439022e26f903b10fa220c33c828280fb15d48a2407b8af615f403bc005034900ce01985730b2d009603b802500f901de03b8025817e01ec00283dd004901f6080833d00f70014109407780ba01da03cc63f0342071c016882701164b74185815a80eb1614010405b89c602347cd807280b304340bc808e809f17b40cd404983f20362020c00501e900f6038905b01c100d630d9000805f12740f180e880170cb406840078092095c0178007009200f4005830f049e08cc048400b809200bc01e842d0082002c01a846502ae013a01ac049005e00f4216804100160a74003800108d600d422e805b102a22a441d813f00f5013e024802f007a10b4005829d0202075c054400b8ce2002a020c02f000e0104048403d805e001c079809100820124017800701e602440ab803d0606041a01ec007009202d401e802f0832012201ec059005e001c0248001053a12641508f6900ea3dd403c815702021d3405482dd00020c3422e803d009d01e600082a10e263daa03ac7110001016679580f300b20004387828880b3001c7918daf005e012402c84191e49016601a8eff00b239c40a482b480b3016417b80ab025e034c03a4031859a0402017c07d005e00c408980791ce2049405fc081020101e603c803100fa00bc00380490102040408380bf024a031c132824d05ba39d464f8e8880f3044c03e802f0062) (ReplayFast.packedGroup 6 0xd4002822b00ca00fc06c80130eee011c01a801b26c20592009c005006a002c00983d701ad011e04d86fa807f00d4040803e805b02040164045806a006c020c1f702c900b601a806d020200d4002802d03f203aa016c041005a040401281f90bea040401a800b07660b74002820701b210dc1368253270a200c377804527320902022c9d5271e4402020c035007f00f4036402d820200d400d802c806b006c002829b006a008c0b74035806a00f61e8800a806b0a6c01a4033800a00ca01ac081000a006c01a801302dd00d600d800b05ba0edc3ac829b04f209b2019c0c90842029a00dc01b006600d4012854f05ba0144032870b00ba15dc50c8031200500d601980250036153c00582dd006a008404085f3020200f44018a18807b06b43c19319080218243088bc8806b008400d80350202001401980250a2e07e40ff87b6806b00cc012801b0c3a00d441685910a16200c37a85770d96498c46588c91186240429285110e6500d62c8800b0f0600cc012801b0a2e153c16e800501e220b440185770ff203ac9c281ff0902045c8f38fef05e60be47be84f71ea900ce15280330042002c002905b020208041eb81408067019400d87770042416c00582dd000a04040d3820107ae09a43ac807e803b1b2c2bb850b0c3a1e640bb880703aa1f8200dc071003600941528065003a09040fc81f70202191c143401d8016007401183d1050d008e10080be803b002c002826d033210843ac812c80371eec37a854f05ba0014408801b003a1c2c0d5805d11ba3faa00ec0bf0066002c16e80228037002c16e801b0102040400e8023876e004200ec08100660402008c201050d002e040801100da008c005801d002204040fc81450fda001401a403b840601b201bd36100d9008e0118020806707e4120402d83f20592011d0db004500a6002817f0ea200aa011c02300220b7401680d10f6600a400e905b020207e4019402d804600a400e801100160b7401681dd08be1ecc82d8033800a07fc12080250bda0404033804f143215f40b285851cbe4f1c92082bd0dc500b600882dd005a001437692cd20b6095408f81ef03123a0c0ec8e6a805b008c2f6801105ba0014966905b023e07bc2598df903b63a0a011c01100160b7400280228053004400582dd000a4434011c0d500464b3482d82170e16047c0f78e908047118422f822a8023004400ec80305450046040810100160b740088025000e008c2cc85ed0402443400e81a1272a072c31e894700be076c01082dd2876040419f800b000a162c2c2821716ba388c721825704c609941178e1b1b3a05cc1a7401d800a050400e8020804702040808201001602040808011004a00840038005004600b40a0802910321ffc14393830d92279c0b7402d800a430c0af87ed07ba0322011c00b0102008416e80050fba118400e81cb259a436c07381450fda0f74154401d8be6040431580050b161614143819502dd004604081010402020408080210022436c002828714324b340b74011802200740a280210f760204080800b000a068484e807109ea00ac0ae87950ea205d40f8812d08a60d843c8401d8022006e3dd811d02890046010874f0f760204080800b05ba001400d805d206a4e0c10b870b00223fac50c822d03561abc1434011800a085c008401b80161fb43bc801b213a302c1ee82388037006c00587ed0ef200140b781c304ce00746058128803b1464243892b286e1ecc0118c4506da0a14236401b80161de404081011432006c86d82868037001484e8071181604b2008c02500ca05c403b86cb0ef60292005c02120b6008486d8101004200140c9800b259a0582005c005001606cc0fc804100ca03b4118813b040207240a390fb087a277a005c021150a0084002800b00222f4c0b086f5004a187c0d882dd21b620b49cb85910326200c0aa85770ff2165409d801b03661c2c3cc817703a63f6a00dcbd3090e24aca1b89b3117a03ec3a285df022e0fac04988d2802300140088013028e005601085f521c5004e1008100802300944088101000a058450c80110041002e02080251022002c32381848017001400580408023436c0c9400b83ee051a004c0070016063c1fd80530d02095c12f90910bde0254108800d002200244d580150f0a43dc0d781a90fa2004a00ac75b104a001c00c826f06ee206412882810d82014419a8591020200546e6400987f6014c34082c9001642442f780950422001c0658673098e00243c283e506e60ddc3ec401187f642442f7862d07f6424400582c90bde416c008401783ee04a2008c19b16d61f2c8d4400b801a014c04a83fb2122002c00885ef1356084496a90f90376095c00985f10f9647f2009c25101be056a008c9ab0eb6084400386d705960b3c3e7837707de138496a90f922de056c016824b016e159c34e400b87f60604065894700a61a0484885ef04220034003800b0036138c12f824b04ae016c6ad8c0f00221f643ea86d7058a200c87a82e3242e234c89482770202442c61880130392102c08f8327002e00745c5838705aa371200ecdc3026a38da00bc0150e3604f409c8d98802b04f409c8d9c8027073c03c943b000a017c10b80dd067e3732008c181128e016c1eb87a70f5a004c008825080270f14041831b08e208740db810080170fec02986812122)) (q (ReplayFast.packedGroup 6 0x5c009c1c108361bb413a817a802300040018007003e206400c87ff0dfe015a004c0010f5a000c2f68011000e007c033827d05a2478c00492b9098e06340b68694801b02fc0068003000e00042f689b104da108400b82010002002c00280f7008e016a006c01328c60032007c0030bda166486e802e801b02fc062807b0006001c00f80010bda166400886ed1362017c2108017001e4ddc9599033030e12f40068009004241c436485291186240c0da85e305c60cc4020813d06521cdc02883490ec1003e00087ad000647f42f68007003e1f4400a92b9001a002401381bb0346003a00ac00323fa00043e887ad0b3200440038181030e0054112803b034240a43e08068802b000c2cc802e8003000c0038005004a006c01a86cb002a00ac21b8001261e35740ba81f1017d005600d80250d9600d400980030022001c0058005002a10dc0ae878902f60dbc6388485048d006e00280070332009401b8751049207d400185ed002200d400d80010f864c3c9e38b87125224946ae81bd10a222340ba81df0736030410c83490229006e0038005033209241368035004a00dc00180110d92006c00b8349003a008c1eb823d029a07cc0144023800a001c0cc875103260d8417a87251f11007600380f9064603ba00dc037000e000c2f68599002209f4242801b06de23c402c805d00d6086c102401ba3c6437416c4015800617b40038001263e2e1c9bb816b2385004e00180750dd9000e00380050086000c3dd80350026023c0cc85950d96005400d80c9003a05ec3dd8007000a07142f388e900c20a5c10f401b8016001c00987890022000c3dd8005033200540ae827d286e00b406c40158d960014003808f0f7600d4350810d07ae0ff4087401380061eec01a8007000a1dac0a290a323161fb43de8191124a22241eb81928007001c001826d054a0092001c025000e000c05f827f004a000c05f8005000e06640218013002a05ea009c00b000e1e240028049000e42cca238819002e0cdc019400383b6108400980bf002e1eb40a2875500aa1fb423c87d90022001c00f800b00361ed41eb804f03221a0c1218e051d5a42dc16782c71dca3a8c75b866f000608d200dc7ed00160014081804703f208ea009c421002e051400880070036004c01f803d0fa20b3c85981910cc62514752806520fa01ca009c0430016001494787ff10061fb405f80130186040c3bb806f07ae03da009c01104fa0d2400980ad0082012c92c401b8022001c011801b10321f44331806304a20d94029849b04be00c419a401b82fa001c00f800b000a42cc0c88e0700ca00e4597801a808b011c022402380220a8c40187d10fda07e4011834900a5008e005800502061d640744007804602fc003800507ba016e0fc80d6808b07e40cb403b801600140fc80e8805b07e405f402983ee065a00dc0e903ee03da003c007017d0046038803b00b600b2003c0710022001c02d804511321814012401180e20f74008801b07ba1874014401b80da0a541ee81450036002c002820101ee070c50d406d8c32168403883dd0016001410080f7029e01b401492d107b64c1c11b814d000100a606280050016080407b8065005101b6038800507ba08040a780c5001603dc30c805500ee01e4014c02903a607042fe806c80f3001400580f727fa0f6c012823703f501de02a800507ba0804038814f001603dc30c859503b2074401493fd10020f6c012816f0fe2005a014c2010052001400580f7052a18ac03a816f083624dc036c017008e009202ac06527fa00d201dc0070872009201bc00b020900d64088024802f0a5400b806c805f405492c401990321a9400c402d808a000200dd0dd0316241c8f1802700a9005e100803500fa006c017802500fe05143a785e7002e17d403c800b03f201dc0168801143606849ca8071011215d401b850b0d96031401d938d11ad01fe01a807d0036005c03c800b03f201dc0168781143501f601a802f0fba0cf2017c005006a17d44d8801b0eee019403c81f9005a01f40d0862b005e01d401b808900fe039c0988bd103da10f430591530e76233c26c88c10d92178c9be90cb0e7a1a3425e8087056101fe01a85f5136218ac03a81e9011200bc03c81f9005a0684005807700361ddc2ba8065002e059c2ac843d122218fc97b814507ba1e3411c407d806a002c03b801707a20cac11f823880f300c49ca4077800a0422036c0310c55019e1a6810080c70d5c0804061900a472202ec7830ba5016e00380fc80b34f3c1144019800e006202bc00709ad014e0038894809f001c1bb404d8e020442023c0071019011600386e88083001c0e6403f800e1b5a01ec00714b9008627680208077025c0104037800a04b201ac005025100b66ab80ea805300140a0401b800a029a00bc0050241004e00388f4801700d400d800500160a6c009400b802e019401a801b0016011c0b2400b805200f40058421006a001401f80d88053005c1ee826c802f00d400d8005054a0094408801702ca01140264017802e0a940128811001600d40028029028a2fd401d4029802e00d401b4017854a0094408800b052e0bd401482d6802701040b7400b806a002c002802d002641f407581f902020f7c00b401380ca004c00d8005007e07dc026c16f008f191c157403f855e00142c480848027) (q (ReplayFast.packedGroup 2 0x4340048017008e050a004c009000e003400587890022001406480030c3a004a004c0030bda002486e8007001a0014005878900220324015861d003e000492c800f0ce61eb43d587a926ae005c1a981c1083601340bd4009800e00340028003005609fc003800d00161e2400880050192000c015861d0012) (ReplayFast.packedGroup 1 0x388007000a00040018199006e02fc0048421008a005a004c003006e0044003826c8007000c00380010016001400687890056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31643 : (runProg 6 (evenMask 217) (s31643,get4 s31643 0) p31643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h36 h56 h60 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3263 u111 111),Z7837,(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z788 14) 16),(R Z4592 u36 36),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1505,Z5472,Z1505,Z1505⟩,⟨(R u45 Z2310 45),(R Z6908 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3553,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1072,Z4830,Z1072,Z1072⟩,⟨Z1611,Z5607,Z1611,Z1611⟩,⟨(R u113 Z2558 113),(R Z7119 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z3826,Z331,Z331⟩,⟨Z1172,Z4971,Z1172,Z1172⟩,⟨Z1886,Z5768,Z1886,Z1886⟩,⟨Z2832,Z7415,Z2832,Z2832⟩⟩,⟨⟨Z489,Z4084,Z489,Z489⟩,⟨Z1307,Z5239,Z1307,Z1307⟩,⟨(R u112 Z2077 112),(R Z6589 u94 94),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u107 Z3042 107),Z7627,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3312 u120 120) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),Z4692,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u14 Z1525 14),Z5513,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6950 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3596,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1102,Z4852,Z1102,Z1102⟩,⟨(R u16 Z1639 16),Z5636,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7199,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z351,Z3874,Z351,Z351⟩,⟨Z1191,Z4995,Z1191,Z1191⟩,⟨Z1956,Z5842,Z1956,Z1956⟩,⟨(R u56 Z2851 56),(R Z7453 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4228,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1337 92),Z5266,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2155,(R Z6739 u94 94),Z2155,Z2155⟩,⟨(R u45 Z3121 45),Z7664,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z970 84),Z4770,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1574,Z5535,Z1574,Z1574⟩,⟨(R u113 Z2507 113),Z6978,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨Z1125,Z4882,Z1125,Z1125⟩,⟨(R Z1755 u36 36),(R Z5673 u36 36),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2720 113),Z7234,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,Z3982,Z372,Z372⟩,⟨(R u56 Z1216 56),(R Z5021 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1985,Z6118,Z1985,Z1985⟩,⟨(R u113 Z2928 113),Z7485,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4430,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1387 92),Z5301,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2214 43),Z6814,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3179,Z7708,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),(R Z4804 u36 36),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1590,Z5570,Z1590,Z1590⟩,⟨(R u49 Z2524 49),Z7027,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3719,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1151,Z4935,Z1151,Z1151⟩,⟨(R u107 Z1818 107),(R Z5723 u36 36),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2780,Z7272,Z2780,Z2780⟩⟩,⟨⟨(R Z404 u80 80),(R Z4016 u36 36),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1255,Z5215,Z1255,Z1255⟩,⟨Z2029,Z6430,Z2029,Z2029⟩,⟨Z2990,Z7577,Z2990,Z2990⟩⟩,⟨⟨Z724,Z4548,Z724,Z724⟩,⟨(R (R u92 Z1462 92) u124 124),Z5443,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2240 107),Z6857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3234,(R Z7788 u94 94),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3268,Z7850,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4618 u36 36),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1510,(R Z5479 u36 36),Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z6933,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3563,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1089,Z4837,Z1089,Z1089⟩,⟨Z1615,Z5611,Z1615,Z1615⟩,⟨(R u49 Z2588 49),(R Z7140 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z335,Z3831,Z335,Z335⟩,⟨Z1178,Z4980,Z1178,Z1178⟩,⟨Z1890,Z5778,Z1890,Z1890⟩,⟨(R Z2836 u120 120),Z7420,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z501,Z4096,Z501,Z501⟩,⟨Z1315,Z5246,Z1315,Z1315⟩,⟨(R u112 Z2084 112),Z6713,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u60 Z3063 60),(R Z7634 u94 94),(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z922 84),Z4737,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u14 Z1529 14),Z5520,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z6962 u94 94),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1106,(R Z4859 u36 36),Z1106,Z1106⟩,⟨(R u92 Z1658 92),Z5652,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7209,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z356,Z3878,Z356,Z356⟩,⟨Z1195,Z5002,Z1195,Z1195⟩,⟨Z1966,Z6005,Z1966,Z1966⟩,⟨(R u56 Z2856 56),(R Z7457 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4252,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1347 92),Z5270,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2177,Z6780,Z2177,Z2177⟩,⟨(R u109 Z3137 109),Z7675,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1016 84),Z4774,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1578,(R Z5542 u36 36),Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R Z6983 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3680,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1133,Z4893,Z1133,Z1133⟩,⟨Z1772,Z5696,Z1772,Z1772⟩,⟨Z2734,Z7242,Z2734,Z2734⟩⟩,⟨⟨Z382,Z3996,Z382,Z382⟩,⟨(R u84 Z1228 84),(R Z5028 u36 36),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1993 u110 110),(R Z6198 u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2946,(R Z7513 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),Z4468,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1393 92),Z5419,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2223 43),Z6823,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3184,(R Z7773 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z4812,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1596,Z5586,Z1596,Z1596⟩,⟨(R u49 Z2529 49),Z7033,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨Z1155,Z4956,Z1155,Z1155⟩,⟨(R u107 Z1830 107),Z5737,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2784 u120 120),Z7278,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1281,Z5222,Z1281,Z1281⟩,⟨Z2041,Z6446,Z2041,Z2041⟩,⟨(R Z2994 u124 124),(R Z7598 u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z762,(R Z4554 u36 36),Z762,Z762⟩,⟨Z1471,Z5452,Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z6870,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3238,(R Z7793 u94 94),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 (R u56 Z3275 56) 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4644,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z5486,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2327 109),Z6938,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3570,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1094,Z4841,Z1094,Z1094⟩,⟨Z1619,(R Z5618 u36 36),Z1619,Z1619⟩,⟨(R u113 Z2605 113),Z7149,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z342,Z3858,Z342,Z342⟩,⟨Z1182,Z4984,Z1182,Z1182⟩,⟨(R u109 Z1925 109),(R Z5794 u36 36),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2842 56),Z7428,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4118,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1325,Z5250,Z1325,Z1325⟩,⟨(R u112 Z2093 112),(R Z6722 u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7655 u94 94),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,Z4741,Z954,Z954⟩,⟨(R u14 Z1535 14),Z5524,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z6967,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3617,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,Z4866,Z1110,Z1110⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5662,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2694 49),Z7215,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3882,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1199,Z5010,Z1199,Z1199⟩,⟨Z1970,Z6034,Z1970,Z1970⟩,⟨(R u56 Z2860 56),Z7464,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z565,Z4371,Z565,Z565⟩,⟨(R Z1358 u94 94),(R Z5277 u36 36),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2203 u110 110),Z6786,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3145 109),Z7683,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z4778,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1582,Z5549,Z1582,Z1582⟩,⟨(R u113 Z2515 113),(R Z7004 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3707,Z283,Z283⟩,⟨(R Z1142 u94 94),Z4924,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1779,Z5709,Z1779,Z1779⟩,⟨Z2754,(R Z7258 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z389,Z4006,Z389,Z389⟩,⟨(R u84 Z1233 84),Z5041,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2006,(R Z6314 u94 94),Z2006,Z2006⟩,⟨(R u60 Z2959 60),(R Z7537 u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z4492,(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u92 Z1442 92),Z5424,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2228 107),(R Z6830 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3195,(R Z7778 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1056,(R Z4817 u36 36),Z1056,Z1056⟩,⟨Z1603,Z5591,Z1603,Z1603⟩,⟨(R u113 Z2549 113),(R Z7073 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z320,Z3769,Z320,Z320⟩,⟨Z1161,Z4960,Z1161,Z1161⟩,⟨Z1870,(R Z5754 u36 36),Z1870,Z1870⟩,⟨(R u56 Z2795 56),Z7289,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4044,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R Z5226 u36 36),Z1293,Z1293⟩,⟨(R Z2047 u111 111),(R Z6497 u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2998 u124 124),(R Z7602 u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4562,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1487,Z5457,Z1487,Z1487⟩,⟨(R u107 Z2272 107),Z6886,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3244,Z7808,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3293 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4672,Z883,Z883⟩,⟨Z1521,Z5508,Z1521,Z1521⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6942,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3589,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1098,Z4848,Z1098,Z1098⟩,⟨Z1625,Z5626,Z1625,Z1625⟩,⟨(R u113 Z2616 113),Z7190,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,Z3864,Z347,Z347⟩,⟨Z1187,Z4991,Z1187,Z1187⟩,⟨Z1947,(R Z5816 u36 36),Z1947,Z1947⟩,⟨(R u56 Z2846 56),(R Z7435 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z528 43),Z4214,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1330 u28 28),Z5258,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6726,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3108 45),(R Z7659 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),Z4745,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u14 Z1539 14),Z5531,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u49 Z2499 49),(R Z6973 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z4874 u36 36),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5666,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2713 113),Z7226,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3886,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u56 Z1205 56),Z5014,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1976,(R Z6066 u94 94),Z1976,Z1976⟩,⟨Z2893,Z7479,Z2893,Z2893⟩⟩,⟨⟨(R u92 Z607 92),(R Z4388 u36 36),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1382 u28 28),(R Z5284 u36 36),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2210 43),Z6800,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3153,(R Z7701 u94 94),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1027 84),Z4800,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1586,Z5560,Z1586,Z1586⟩,⟨(R u113 Z2519 113),(R Z7008 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3713,Z292,Z292⟩,⟨(R Z1146 u94 94),(R Z4928 u36 36),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1784,Z5716,Z1784,Z1784⟩,⟨Z2770,(R Z7262 u94 94),Z2770,Z2770⟩⟩,⟨⟨Z398,Z4011,Z398,Z398⟩,⟨Z1241,Z5208,Z1241,Z1241⟩,⟨Z2021,Z6406,Z2021,Z2021⟩,⟨Z2971,Z7570,Z2971,Z2971⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4516,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u92 (R u84 Z1450 84) 92),Z5433,(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,⟨(R u107 Z2233 107),(R Z6851 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7783 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3540,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1067,Z4826,Z1067,Z1067⟩,⟨Z1607,Z5598,Z1607,Z1607⟩,⟨(R u113 Z2554 113),(R Z7098 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z326,Z3810,Z326,Z326⟩,⟨Z1165,Z4967,Z1165,Z1165⟩,⟨Z1878,Z5761,Z1878,Z1878⟩,⟨Z2827,Z7410,Z2827,Z2827⟩⟩,⟨⟨(R u14 Z472 14),Z4056,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1302,Z5235,Z1302,Z1302⟩,⟨Z2053,(R Z6582 u94 94),Z2053,Z2053⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7609,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4582,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1491,Z5465,Z1491,Z1491⟩,⟨(R u45 Z2299 45),Z6893,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3258 u111 111),Z7829,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3264,Z7841,(R u1 Z4 1)⟩,⟨(R u16 (R u14 Z789 14) 16),(R Z4596 u36 36),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1506,(R Z5473 u36 36),Z1506,Z1506⟩,⟨(R u45 Z2311 45),Z6914,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z172,Z3555,Z172,Z172⟩,⟨Z1076,Z4831,Z1076,Z1076⟩,⟨Z1612,(R Z5608 u36 36),Z1612,Z1612⟩,⟨Z2575,(R Z7137 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z332,Z3827,Z332,Z332⟩,⟨Z1175,Z4977,Z1175,Z1175⟩,⟨Z1887,Z5772,Z1887,Z1887⟩,⟨Z2833,Z7417,Z2833,Z2833⟩⟩,⟨⟨Z495,(R Z4088 u36 36),Z495,Z495⟩,⟨Z1312,Z5240,Z1312,Z1312⟩,⟨Z2079,(R Z6590 u94 94),Z2079,Z2079⟩,⟨(R u107 Z3044 107),Z7628,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z4732,Z908,Z908⟩,⟨Z1526,Z5514,Z1526,Z1526⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6956,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z189,Z3598,Z189,Z189⟩,⟨Z1103,Z4853,Z1103,Z1103⟩,⟨(R u16 Z1645 16),Z5637,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7200,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1192,Z4996,Z1192,Z1192⟩,⟨Z1962,Z5852,Z1962,Z1962⟩,⟨(R u56 Z2852 56),(R Z7454 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4232,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1341,Z5267,Z1341,Z1341⟩,⟨Z2174,Z6742,Z2174,Z2174⟩,⟨(R u45 Z3124 45),Z7665,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z971 84),Z4771,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1575,Z5536,Z1575,Z1575⟩,⟨(R u113 Z2508 113),Z6979,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3672,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1127,Z4883,Z1127,Z1127⟩,⟨Z1756,(R Z5678 u36 36),Z1756,Z1756⟩,⟨(R u113 Z2725 113),Z7235,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3983,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u56 Z1217 56),(R Z5022 u36 36),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1988,Z6174,Z1988,Z1988⟩,⟨(R u113 Z2934 113),Z7487,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4444,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1388 92),Z5302,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2216 43),Z6818,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3180,Z7709,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u84 Z1032 84) 92),Z4805,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1591,Z5571,Z1591,Z1591⟩,⟨(R u49 Z2525 49),Z7028,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3733,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1152,Z4936,Z1152,Z1152⟩,⟨(R u107 Z1819 107),(R Z5724 u36 36),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2781 u120 120),Z7275,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4019,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1258,Z5216,Z1258,Z1258⟩,⟨Z2032,Z6434,Z2032,Z2032⟩,⟨Z2991,(R Z7579 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z732 16),Z4550,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1466,Z5444,Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),Z6860,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3235,(R Z7789 u94 94),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 (R u56 Z3269 56) 60),Z7851,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4620 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1513 u94 94),(R Z5480 u36 36),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2324 109),Z6934,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3564,Z176,Z176⟩,⟨Z1090,Z4838,Z1090,Z1090⟩,⟨Z1616,Z5615,Z1616,Z1616⟩,⟨(R u113 Z2602 113),(R Z7141 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z336,Z3842,Z336,Z336⟩,⟨Z1179,Z4981,Z1179,Z1179⟩,⟨(R u45 Z1892 45),Z5788,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2837 u120 120),Z7422,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z505,Z4098,Z505,Z505⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R u112 Z2086 112),Z6716,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u60 Z3073 60),(R Z7652 u94 94),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z4738,Z934,Z934⟩,⟨(R u14 Z1531 14),Z5521,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6963,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1107,Z4860,Z1107,Z1107⟩,⟨Z1660,Z5653,Z1660,Z1660⟩,⟨Z2681,Z7212,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),Z3879,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1196,(R Z5003 u36 36),Z1196,Z1196⟩,⟨Z1967,Z6006,Z1967,Z1967⟩,⟨(R u56 Z2857 56),(R Z7458 u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4338,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1348 92),Z5271,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2178,Z6781,Z2178,Z2178⟩,⟨(R u109 Z3139 109),Z7678,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R Z4775 u36 36),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1579,Z5543,Z1579,Z1579⟩,⟨(R u113 Z2512 113),(R Z7001 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3682,Z270,Z270⟩,⟨Z1134,Z4903,Z1134,Z1134⟩,⟨Z1774,Z5697,Z1774,Z1774⟩,⟨(R u56 Z2748 56),Z7246,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z383,Z3998,Z383,Z383⟩,⟨Z1229,Z5030,Z1229,Z1229⟩,⟨(R Z1994 u110 110),Z6298,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u60 Z2949 60),(R Z7534 u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 Z663 109),Z4474,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1412,Z5420,Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z6825,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3185,(R Z7774 u94 94),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1038 84),Z4813,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1600,Z5587,Z1600,Z1600⟩,⟨(R u49 Z2530 49),Z7045,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3763,Z309,Z309⟩,⟨Z1156,(R Z4957 u36 36),Z1156,Z1156⟩,⟨Z1833,Z5741,Z1833,Z1833⟩,⟨Z2785,Z7280,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z437 65),Z4041,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1286,Z5223,Z1286,Z1286⟩,⟨(R Z2043 u111 111),(R Z6458 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2995 u124 124),(R Z7599 u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z764,(R Z4555 u36 36),Z764,Z764⟩,⟨Z1474,Z5454,Z1474,Z1474⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6871,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3239,(R Z7795 u94 94),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3277 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4648,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),Z5487,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6939,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨Z180,Z3572,Z180,Z180⟩,⟨Z1095,Z4842,Z1095,Z1095⟩,⟨Z1620,(R Z5619 u36 36),Z1620,Z1620⟩,⟨(R u113 Z2612 113),Z7161,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3859,Z343,Z343⟩,⟨Z1183,Z4985,Z1183,Z1183⟩,⟨(R u109 Z1931 109),(R Z5795 u36 36),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2843 56),Z7430,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4120,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1326,Z5252,Z1326,Z1326⟩,⟨(R Z2098 u120 120),Z6723,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 (R Z3077 u28 28) 60),(R Z7656 u94 94),(R u60 (R Z3077 u28 28) 60),(R u60 (R Z3077 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u20 20),(R Z4742 u36 36),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u14 Z1536 14),Z5525,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u49 Z2490 49),Z6968,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,Z4867,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5663 u36 36),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2700 49),(R Z7218 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3883,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1200,Z5011,Z1200,Z1200⟩,⟨Z1972,Z6042,Z1972,Z1972⟩,⟨(R u56 Z2861 56),Z7473,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u16 Z576 16),Z4372,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1360,(R Z5278 u36 36),Z1360,Z1360⟩,⟨(R Z2204 u110 110),Z6787,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3147 109),(R Z7697 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),Z4782,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1583,Z5550,Z1583,Z1583⟩,⟨(R u113 Z2516 113),(R Z7005 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3708,Z285,Z285⟩,⟨(R Z1143 u94 94),Z4925,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1780,Z5710,Z1780,Z1780⟩,⟨Z2759,(R Z7259 u94 94),Z2759,Z2759⟩⟩,⟨⟨Z391,Z4008,Z391,Z391⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨Z2017,Z6334,Z2017,Z2017⟩,⟨(R u60 Z2961 60),(R Z7538 u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4510,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R u92 (R u84 Z1444 84) 92),Z5425,(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,⟨(R u107 Z2229 107),Z6833,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3205 u110 110),(R Z7779 u94 94),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,⟨Z1063,Z4820,Z1063,Z1063⟩,⟨Z1604,Z5592,Z1604,Z1604⟩,⟨(R u113 Z2550 113),Z7078,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z321,Z3771,Z321,Z321⟩,⟨Z1162,Z4964,Z1162,Z1162⟩,⟨Z1875,(R Z5755 u36 36),Z1875,Z1875⟩,⟨(R u56 Z2796 56),Z7291,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,⟨Z1296,Z5227,Z1296,Z1296⟩,⟨(R Z2048 u111 111),(R Z6498 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2999,(R Z7603 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4564,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1488,Z5462,Z1488,Z1488⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6888,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3246,Z7809,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3294,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),Z4685,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u14 Z1522 14),Z5510,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u45 Z2337 45),Z6943,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3591,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1099,Z4849,Z1099,Z1099⟩,⟨Z1627,Z5630,Z1627,Z1627⟩,⟨(R u113 Z2617 113),Z7191,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z348,Z3866,Z348,Z348⟩,⟨Z1188,Z4992,Z1188,Z1188⟩,⟨Z1949,Z5826,Z1949,Z1949⟩,⟨(R u56 Z2847 56),Z7438,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4216,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1333 u28 28),(R Z5259 u36 36),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6727,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3115 45),Z7660,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,Z4749,Z962,Z962⟩,⟨Z1541,Z5532,Z1541,Z1541⟩,⟨(R u49 Z2500 49),Z6974,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1115,(R Z4875 u36 36),Z1115,Z1115⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5670,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2714 113),(R Z7229 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3974,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1209,Z5015,Z1209,Z1209⟩,⟨Z1979,Z6086,Z1979,Z1979⟩,⟨(R u49 Z2902 49),Z7482,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z613 u80 80),Z4390,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1383 u28 28),Z5286,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2211 43),Z6806,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3158,(R Z7702 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1028 84),Z4801,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1587,Z5564,Z1587,Z1587⟩,⟨(R u113 Z2520 113),Z7012,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3715,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1147 u94 94),Z4929,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z1801 43),(R Z5717 u36 36),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2777,(R Z7263 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R Z400 u80 80),Z4012,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1244 84),Z5212,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2025,(R Z6414 u94 94),Z2025,Z2025⟩,⟨Z2978,Z7572,Z2978,Z2978⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4518 u36 36),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u92 Z1451 92),(R Z5434 u36 36),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2234 107),(R Z6852 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3210 u94 94) u110 110),(R Z7784 u94 94),(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3545,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1068,Z4827,Z1068,Z1068⟩,⟨Z1608,(R Z5599 u36 36),Z1608,Z1608⟩,⟨(R u113 Z2555 113),Z7103,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3813,Z328,Z328⟩,⟨Z1166,Z4968,Z1166,Z1166⟩,⟨Z1879,Z5762,Z1879,Z1879⟩,⟨Z2828,Z7411,Z2828,Z2828⟩⟩,⟨⟨Z475,Z4070,Z475,Z475⟩,⟨Z1304,Z5236,Z1304,Z1304⟩,⟨(R u56 Z2059 56),(R Z6585 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u43 Z3018 43),Z7617,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4584,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1492,Z5466,Z1492,Z1492⟩,⟨(R u45 Z2300 45),Z6897,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3260 u111 111),Z7831,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3265 60),Z7843,(R u1 Z8 1)⟩,⟨(R u16 (R u14 Z791 14) 16),(R Z4600 u36 36),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1507,(R Z5474 u36 36),Z1507,Z1507⟩,⟨(R u45 Z2312 45),Z6915,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3557,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1077,Z4832,Z1077,Z1077⟩,⟨Z1613,Z5609,Z1613,Z1613⟩,⟨(R u49 Z2576 49),(R Z7138 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,⟨Z1176,Z4978,Z1176,Z1176⟩,⟨Z1888,Z5773,Z1888,Z1888⟩,⟨(R Z2834 u120 120),Z7418,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,⟨Z1313,Z5241,Z1313,Z1313⟩,⟨(R u112 Z2080 112),(R Z6594 u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u107 Z3045 107),Z7629,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z920 84),Z4734,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u14 Z1527 14),Z5515,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6959,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z194,Z3601,Z194,Z194⟩,⟨Z1104,Z4857,Z1104,Z1104⟩,⟨(R Z1647 u28 28),Z5641,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u84 Z2664 84),Z7201,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z354,Z3876,Z354,Z354⟩,⟨Z1193,Z5000,Z1193,Z1193⟩,⟨Z1964,Z5862,Z1964,Z1964⟩,⟨(R u56 Z2853 56),(R Z7455 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4246,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1342,(R Z5268 u36 36),Z1342,Z1342⟩,⟨Z2175,(R Z6755 u94 94),Z2175,Z2175⟩,⟨(R u45 Z3125 45),Z7673,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z972 84),Z4772,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1576,Z5540,Z1576,Z1576⟩,⟨(R u113 Z2509 113),Z6980,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3675,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1128,Z4888,Z1128,Z1128⟩,⟨Z1768,(R Z5679 u36 36),Z1768,Z1768⟩,⟨(R u113 Z2726 113),Z7236,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z376,Z3984,Z376,Z376⟩,⟨(R u56 Z1221 56),(R Z5023 u36 36),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1990 u110 110),Z6182,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2937 113),(R Z7492 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4462,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1389 92),Z5312,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2217 43),(R Z6820 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3181,(R Z7769 u94 94),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u84 Z1033 84) 92),Z4806,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1592,Z5575,Z1592,Z1592⟩,⟨(R u49 Z2526 49),Z7031,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3735,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1153,Z4952,Z1153,Z1153⟩,⟨(R u107 Z1827 107),Z5726,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2782 u120 120),Z7276,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,⟨Z1261,Z5220,Z1261,Z1261⟩,⟨Z2035,Z6438,Z2035,Z2035⟩,⟨Z2992,Z7584,Z2992,Z2992⟩⟩,⟨⟨Z750,Z4552,Z750,Z750⟩,⟨Z1467,(R Z5445 u36 36),Z1467,Z1467⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,⟨Z3236,(R Z7791 u94 94),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u60 Z3271 60),Z7852,(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4626,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u94 94),Z5481,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2325 109),Z6935,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3566,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1091,Z4839,Z1091,Z1091⟩,⟨Z1617,Z5616,Z1617,Z1617⟩,⟨(R u113 Z2603 113),(R Z7142 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z3847,Z340,Z340⟩,⟨Z1180,(R Z4982 u36 36),Z1180,Z1180⟩,⟨(R u109 Z1918 109),(R Z5789 u36 36),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2838 u120 120),(R Z7425 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4100,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1317,Z5248,Z1317,Z1317⟩,⟨Z2088,Z6718,Z2088,Z2088⟩,⟨(R u60 (R Z3074 u28 28) 60),(R Z7653 u94 94),(R u60 (R Z3074 u28 28) 60),(R u60 (R Z3074 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z4739,Z936,Z936⟩,⟨Z1532,Z5522,Z1532,Z1532⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z6965,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3615,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1108,Z4861,Z1108,Z1108⟩,⟨(R u92 Z1669 92),Z5657,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u49 Z2682 49),Z7213,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z3880,Z359,Z359⟩,⟨Z1197,Z5005,Z1197,Z1197⟩,⟨Z1968,Z6007,Z1968,Z1968⟩,⟨(R u56 Z2858 56),(R Z7459 u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4340,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1349 92),Z5275,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2201,Z6782,Z2201,Z2201⟩,⟨(R u109 Z3141 109),Z7679,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),Z4776,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1580,Z5544,Z1580,Z1580⟩,⟨(R u113 Z2513 113),(R Z7002 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3684,Z276,Z276⟩,⟨Z1137,Z4922,Z1137,Z1137⟩,⟨Z1775,Z5707,Z1775,Z1775⟩,⟨(R u56 Z2749 56),Z7247,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z385,Z4003,Z385,Z385⟩,⟨Z1230,Z5034,Z1230,Z1230⟩,⟨(R Z1995 u110 110),Z6302,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u60 Z2950 60),(R Z7535 u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4480 u36 36),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1440 92),(R Z5422 u36 36),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2225 43),Z6826,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3186,(R Z7775 u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z4815,Z1042,Z1042⟩,⟨Z1601,Z5588,Z1601,Z1601⟩,⟨(R u49 Z2531 49),Z7050,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,Z3765,Z310,Z310⟩,⟨Z1159,Z4958,Z1159,Z1159⟩,⟨Z1864,Z5752,Z1864,Z1864⟩,⟨(R Z2786 u120 120),Z7281,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4042,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1287,Z5224,Z1287,Z1287⟩,⟨(R Z2044 u111 111),Z6478,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2996 u124 124),(R Z7600 u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4556 u36 36),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1475,(R Z5455 u36 36),Z1475,Z1475⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6872,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3241,(R Z7796 u94 94),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3279 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1518,Z5492,Z1518,Z1518⟩,⟨(R u45 Z2334 45),Z6940,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3574,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1096,Z4843,Z1096,Z1096⟩,⟨Z1621,(R Z5623 u36 36),Z1621,Z1621⟩,⟨(R u113 Z2613 113),Z7169,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,Z3860,Z344,Z344⟩,⟨Z1184,Z4989,Z1184,Z1184⟩,⟨Z1939,(R Z5800 u36 36),Z1939,Z1939⟩,⟨(R u56 Z2844 56),Z7432,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4202,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1327,Z5256,Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6724,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 (R Z3078 u28 28) 60),(R Z7657 u94 94),(R u60 (R Z3078 u28 28) 60),(R u60 (R Z3078 u28 28) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u20 20),Z4743,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1537,Z5526,Z1537,Z1537⟩,⟨(R u49 Z2495 49),Z6970,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R Z4869 u36 36),Z1112,Z1112⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5664,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2708 113),Z7224,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3884,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1201,(R Z5012 u36 36),Z1201,Z1201⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R u56 Z2862 56),Z7475,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u92 Z594 92),Z4378,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1371,(R Z5279 u36 36),Z1371,Z1371⟩,⟨Z2205,Z6789,Z2205,Z2205⟩,⟨(R u109 Z3150 109),(R Z7699 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z87,Z87⟩,⟨(R u84 Z1025 84),Z4783,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1584,(R Z5557 u36 36),Z1584,Z1584⟩,⟨(R u113 Z2517 113),(R Z7006 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,Z3710,Z286,Z286⟩,⟨Z1144,Z4926,Z1144,Z1144⟩,⟨Z1781,Z5711,Z1781,Z1781⟩,⟨Z2768,(R Z7260 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z392,Z4009,Z392,Z392⟩,⟨(R u84 Z1238 84),Z5046,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2018,Z6350,Z2018,Z2018⟩,⟨(R u60 Z2962 60),Z7553,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z679 14),Z4512,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u92 Z1445 92),Z5429,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2230 107),Z6837,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7781 u94 94),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z1064,Z4824,Z1064,Z1064⟩,⟨Z1605,Z5596,Z1605,Z1605⟩,⟨(R u113 Z2551 113),(R Z7086 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z323,Z3773,Z323,Z323⟩,⟨Z1163,Z4965,Z1163,Z1163⟩,⟨Z1876,(R Z5759 u36 36),Z1876,Z1876⟩,⟨(R u56 Z2797 56),Z7292,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,⟨Z1299,Z5229,Z1299,Z1299⟩,⟨Z2049,(R Z6499 u94 94),Z2049,Z2049⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7604 u94 94),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z776 u111 111),Z4566,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1489,Z5463,Z1489,Z1489⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6889,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3252,Z7812,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3300 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u20 20),Z4687,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1523,Z5511,Z1523,Z1523⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6944,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z185,Z3593,Z185,Z185⟩,⟨Z1100,(R Z4850 u36 36),Z1100,Z1100⟩,⟨(R u16 Z1628 16),Z5631,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2626,(R Z7193 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨Z1189,(R Z4993 u36 36),Z1189,Z1189⟩,⟨Z1953,Z5827,Z1953,Z1953⟩,⟨(R u56 Z2849 56),Z7442,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4220 u36 36),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1335 92),Z5260,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6728,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3117 45),Z7662,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z4750,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1572,(R Z5533 u36 36),Z1572,Z1572⟩,⟨(R u49 Z2505 49),Z6976,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1121,Z4877,Z1121,Z1121⟩,⟨Z1731,Z5671,Z1731,Z1731⟩,⟨(R u113 Z2718 113),Z7230,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3975,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1210 56),Z5019,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1981,Z6089,Z1981,Z1981⟩,⟨(R u113 Z2921 113),Z7483,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4418,Z618,Z618⟩,⟨(R Z1384 u28 28),Z5290,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2212 43),(R Z6809 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3171,(R Z7703 u94 94),Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z4802,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1588,Z5565,Z1588,Z1588⟩,⟨(R u113 Z2521 113),Z7013,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3716,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1148,Z4930,Z1148,Z1148⟩,⟨(R u43 Z1802 43),(R Z5718 u36 36),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2778,(R Z7264 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z401 u80 80),(R Z4014 u36 36),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1251 u120 120),(R Z5213 u36 36),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2026,Z6422,Z2026,Z2026⟩,⟨Z2979,Z7574,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z688 14),(R Z4520 u36 36),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u92 (R u84 Z1453 84) 92),Z5435,(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨(R u107 Z2238 107),(R Z6853 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R Z7785 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3546,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1070,Z4828,Z1070,Z1070⟩,⟨Z1609,Z5602,Z1609,Z1609⟩,⟨(R u113 Z2556 113),(R Z7109 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z3817,Z329,Z329⟩,⟨Z1167,Z4969,Z1167,Z1167⟩,⟨Z1884,Z5766,Z1884,Z1884⟩,⟨Z2830,Z7412,Z2830,Z2830⟩⟩,⟨⟨(R u14 Z478 14),Z4080,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1305,Z5237,Z1305,Z1305⟩,⟨(R u56 Z2065 56),(R Z6586 u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u107 Z3037 107),Z7619,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z782 16),Z4586,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1503,Z5467,Z1503,Z1503⟩,⟨(R u45 Z2301 45),Z6898,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3261 u111 111),Z7833,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z3266 56),Z7849,(R u1 Z9 1)⟩,⟨(R (R u16 Z802 16) u48 48),(R Z4616 u36 36),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1509,(R Z5475 u36 36),Z1509,Z1509⟩,⟨(R u109 Z2322 109),Z6916,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3559,Z174,Z174⟩,⟨Z1082,Z4836,Z1082,Z1082⟩,⟨Z1614,Z5610,Z1614,Z1614⟩,⟨(R u49 Z2579 49),(R Z7139 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1177,Z4979,Z1177,Z1177⟩,⟨Z1889,Z5777,Z1889,Z1889⟩,⟨(R Z2835 u120 120),Z7419,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,⟨Z1314,Z5245,Z1314,Z1314⟩,⟨Z2082,(R Z6597 u94 94),Z2082,Z2082⟩,⟨(R Z3047 u124 124),Z7631,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z921 84),Z4736,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1528,Z5519,Z1528,Z1528⟩,⟨(R u112 Z2478 112),Z6960,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3606,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1105,Z4858,Z1105,Z1105⟩,⟨(R u92 Z1656 92),Z5642,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u84 Z2670 84),(R Z7206 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u16 Z355 16),Z3877,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1194,Z5001,Z1194,Z1194⟩,⟨Z1965,Z5978,Z1965,Z1965⟩,⟨(R u56 Z2855 56),(R Z7456 u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4248,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1343,Z5269,Z1343,Z1343⟩,⟨Z2176,Z6758,Z2176,Z2176⟩,⟨(R u109 Z3134 109),Z7674,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3397,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z988,Z4773,Z988,Z988⟩,⟨Z1577,Z5541,Z1577,Z1577⟩,⟨(R u113 Z2510 113),Z6981,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3677,Z263,Z263⟩,⟨Z1131,Z4892,Z1131,Z1131⟩,⟨Z1771,Z5681,Z1771,Z1771⟩,⟨Z2731,(R Z7239 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z380,Z3991,Z380,Z380⟩,⟨(R Z1222 u20 20),(R Z5027 u36 36),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1991 u110 110),Z6190,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2942,(R Z7503 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4466,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1390 92),Z5418,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2222 43),Z6821,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3182,(R Z7772 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1034 84),Z4811,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1594,Z5576,Z1594,Z1594⟩,⟨(R u49 Z2528 49),Z7032,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3739,Z300,Z300⟩,⟨Z1154,Z4954,Z1154,Z1154⟩,⟨(R u107 Z1828 107),Z5731,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2783 u120 120),Z7277,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4023,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,Z5221,Z1279,Z1279⟩,⟨Z2038,Z6442,Z2038,Z2038⟩,⟨(R Z2993 u124 124),(R Z7597 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z761,(R Z4553 u36 36),Z761,Z761⟩,⟨Z1468,Z5446,Z1468,Z1468⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6869,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3237,(R Z7792 u94 94),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3273 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4628,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1515 u94 94),Z5482,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6937 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3569,Z178,Z178⟩,⟨Z1093,(R Z4840 u36 36),Z1093,Z1093⟩,⟨Z1618,(R Z5617 u36 36),Z1618,Z1618⟩,⟨(R u113 Z2604 113),(R Z7143 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z341,Z3854,Z341,Z341⟩,⟨Z1181,Z4983,Z1181,Z1181⟩,⟨(R u109 Z1924 109),(R Z5790 u36 36),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2841 56),Z7426,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4116,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1324,(R Z5249 u36 36),Z1324,Z1324⟩,⟨(R u112 Z2090 112),Z6719,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u60 (R Z3075 u28 28) 60),(R Z7654 u94 94),(R u60 (R Z3075 u28 28) 60),(R u60 (R Z3075 u28 28) 60)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z953,Z4740,Z953,Z953⟩,⟨(R u14 Z1533 14),(R Z5523 u36 36),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z6966,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3616,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1109,Z4862,Z1109,Z1109⟩,⟨(R (R Z1675 u80 80) u94 94),Z5661,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2688 49),Z7214,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,⟨Z1198,Z5006,Z1198,Z1198⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨(R u56 Z2859 56),(R Z7460 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4370,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1353,Z5276,Z1353,Z1353⟩,⟨(R Z2202 u110 110),(R Z6784 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3143 109),Z7682,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1022 84),Z4777,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1581,Z5545,Z1581,Z1581⟩,⟨(R u113 Z2514 113),(R Z7003 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3686,Z277,Z277⟩,⟨Z1140,Z4923,Z1140,Z1140⟩,⟨Z1778,(R Z5708 u36 36),Z1778,Z1778⟩,⟨(R u56 Z2750 56),(R Z7257 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z386,Z4004,Z386,Z386⟩,⟨(R u84 Z1232 84),Z5035,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1996,Z6306,Z1996,Z1996⟩,⟨(R u60 Z2958 60),(R Z7536 u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4488,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R u84 Z1441 84) 92),Z5423,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨(R u107 Z2226 107),Z6827,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3189,(R Z7777 u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1044,Z4816,Z1044,Z1044⟩,⟨Z1602,(R Z5589 u36 36),Z1602,Z1602⟩,⟨(R u49 Z2532 49),Z7069,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z318,Z3767,Z318,Z318⟩,⟨Z1160,Z4959,Z1160,Z1160⟩,⟨Z1866,(R Z5753 u36 36),Z1866,Z1866⟩,⟨Z2787,Z7286,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4043,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,Z5225,Z1292,Z1292⟩,⟨(R Z2046 u111 111),Z6482,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2997,(R Z7601 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4560,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1477,Z5456,Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z6873,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3242,Z7804,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 (R u56 Z3282 56) 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1520,Z5497,Z1520,Z1520⟩,⟨(R u45 Z2335 45),Z6941,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z182,Z3575,Z182,Z182⟩,⟨Z1097,Z4847,Z1097,Z1097⟩,⟨Z1623,(R Z5624 u36 36),Z1623,Z1623⟩,⟨(R u113 Z2614 113),Z7189,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z346,Z3861,Z346,Z346⟩,⟨Z1186,Z4990,Z1186,Z1186⟩,⟨Z1943,(R Z5806 u36 36),Z1943,Z1943⟩,⟨(R u56 Z2845 56),Z7433,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u43 Z522 43),Z4212,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1328 u28 28),Z5257,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6725,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z3105,(R Z7658 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u20 20),Z4744,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u14 Z1538 14),Z5530,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2496 49),Z6971,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1113,(R Z4870 u36 36),Z1113,Z1113⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5665,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2712 113),Z7225,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z366,Z3885,Z366,Z366⟩,⟨Z1204,Z5013,Z1204,Z1204⟩,⟨Z1975,Z6054,Z1975,Z1975⟩,⟨(R u56 Z2864 56),Z7476,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u92 Z605 92),Z4384,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1381 u28 28),(R Z5283 u36 36),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2206 u110 110),Z6791,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3151 109),(R Z7700 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z88,Z3471,Z88,Z88⟩,⟨(R u92 (R u84 Z1026 84) 92),Z4799,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1585,(R Z5558 u36 36),Z1585,Z1585⟩,⟨(R u113 Z2518 113),(R Z7007 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3712,Z289,Z289⟩,⟨(R Z1145 u94 94),Z4927,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1782,Z5715,Z1782,Z1782⟩,⟨Z2769,(R Z7261 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z395,Z4010,Z395,Z395⟩,⟨(R u84 Z1239 84),Z5056,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2020,Z6402,Z2020,Z2020⟩,⟨Z2965,(R Z7569 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4514,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),Z5430,(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨(R u107 Z2232 107),(R Z6850 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7782 u94 94),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3531,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1065,Z4825,Z1065,Z1065⟩,⟨Z1606,Z5597,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z7095,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z325,Z3774,Z325,Z325⟩,⟨Z1164,Z4966,Z1164,Z1164⟩,⟨Z1877,(R Z5760 u36 36),Z1877,Z1877⟩,⟨Z2807,(R Z7402 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u14 Z471 14),Z4048,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1301,Z5233,Z1301,Z1301⟩,⟨(R u56 Z2052 56),(R Z6569 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7608,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4568,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1490,(R Z5464 u36 36),Z1490,Z1490⟩,⟨(R u107 Z2277 107),(R Z6892 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3255,Z7816,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3306 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),Z4688,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1524,(R Z5512 u36 36),Z1524,Z1524⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6945,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3595,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1101,Z4851,Z1101,Z1101⟩,⟨(R u16 Z1633 16),Z5632,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2628,Z7196,Z2628,Z2628⟩⟩,⟨⟨Z350,Z3873,Z350,Z350⟩,⟨Z1190,Z4994,Z1190,Z1190⟩,⟨Z1955,Z5841,Z1955,Z1955⟩,⟨(R u56 Z2850 56),Z7443,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4224,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1336 92),Z5262,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6736,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3119 45),Z7663,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z968 84),Z4769,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1573,Z5534,Z1573,Z1573⟩,⟨(R u113 Z2506 113),Z6977,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1124,Z4881,Z1124,Z1124⟩,⟨(R Z1754 u36 36),(R Z5672 u36 36),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2719 113),Z7232,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3976,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1211 56),Z5020,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1982,Z6102,Z1982,Z1982⟩,⟨(R u113 Z2924 113),Z7484,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4426,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1385 u28 28),Z5292,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2213 43),Z6812,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3176,(R Z7704 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 (R u84 Z1030 84) 92),Z4803,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1589,Z5566,Z1589,Z1589⟩,⟨(R u49 Z2523 49),Z7023,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z296,Z3718,Z296,Z296⟩,⟨Z1149,Z4931,Z1149,Z1149⟩,⟨(R u107 Z1815 107),(R Z5719 u36 36),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2779,Z7269,Z2779,Z2779⟩⟩,⟨⟨Z402,(R Z4015 u36 36),Z402,Z402⟩,⟨Z1254,Z5214,Z1254,Z1254⟩,⟨Z2028,Z6426,Z2028,Z2028⟩,⟨Z2989,Z7576,Z2989,Z2989⟩⟩,⟨⟨(R u14 Z696 14),Z4532,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u92 (R u84 Z1456 84) 92),Z5441,(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,⟨(R u107 Z2239 107),(R Z6854 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3232,(R Z7787 u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3547,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1071,(R Z4829 u36 36),Z1071,Z1071⟩,⟨Z1610,Z5606,Z1610,Z1610⟩,⟨(R u113 Z2557 113),Z7114,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨Z1168,(R Z4970 u36 36),Z1168,Z1168⟩,⟨Z1885,Z5767,Z1885,Z1885⟩,⟨Z2831,(R Z7414 u94 94),Z2831,Z2831⟩⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,⟨Z1306,(R Z5238 u36 36),Z1306,Z1306⟩,⟨Z2076,(R Z6587 u94 94),Z2076,Z2076⟩,⟨(R u107 Z3041 107),Z7623,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u16 Z783 16),Z4588,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1504,Z5471,Z1504,Z1504⟩,⟨(R u45 Z2309 45),Z6905,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3262 u111 111),Z7834,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31643 ok31643)
