import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 57349) (lf 57349)) (node (lf 16040468623) (lf 105563719991326) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353741) (lf 7231952417295469838350) (lf 132506252353741) (lf 132506252353741)) (lf 16175194319)) (node (node (lf 7379454317793767399558) (lf 10939990040) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31339772698647) (lf 1008922876307046484) (lf 31339772698647) (lf 31339772698647)) (lf 16711884953) (lf 139104664461525)) (node (node (lf 2080563219) (lf 918817896531591192) (lf 2080563219) (lf 2080563219)) (node (lf 17248559289) (lf 9150593983432754987092) (lf 17248559289) (lf 17248559289)) (lf 1892581) (lf 141304224751857)) (node (node (lf 15369347237) (lf 1008919575893114958) (lf 15369347237) (lf 15369347237)) (node (lf 8560262138234951729288) (lf 1004410480854859824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136905372803273) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 9298275992726942973982) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 1044936275599523896) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363565)) (node (node (lf 147339658502148) (lf 1376291) (lf 147339658502148) (lf 147339658502148)) (node (lf 9076653868811560468630) (lf 8855301946572114755638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810587) (lf 16577880247)) (node (node (lf 84628054252196339615170568) (lf 1116979578671136798) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97926681115943859833552900) (lf 122607358050316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637) (lf 3187075)) (node (node (lf 8486322021408760414342) (lf 819747501359153176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 140752455139384) (lf 44535388872717) (lf 44535388872717)) (lf 16846266603) (lf 3195187))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1006706695) (lf 1006706695)) (node (lf 132503030833321) (lf 15033761888) (lf 132503030833321) (lf 132503030833321)) (node (lf 974871) (lf 140753863868476) (lf 974871) (lf 974871)) (lf 9445818464107210014896)) (node (node (lf 13892706439) (lf 13423370312) (lf 13892706439) (lf 13892706439)) (node (lf 12953526441) (lf 136352864600136) (lf 12953526441) (lf 12953526441)) (lf 8389369941) (lf 9187586568371679461560)) (node (node (lf 1288046537603203086) (lf 123156846215264) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 13490512007) (lf 1004400582968360974) (lf 13490512007) (lf 13490512007)) (lf 7047274567) (lf 3178765)) (node (node (lf 6789194545579406164104) (lf 109961363914776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322785372643846045710) (lf 936823494652559368) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 132507057873069) (lf 3506497))) (node (node (node (lf 1188963496369373188) (lf 86871082819614) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12013838485) (lf 14228488276) (lf 12013838485) (lf 12013838485)) (lf 8120901717) (lf 68727597867093)) (node (node (lf 7748434236364146507923) (lf 918841539252813888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575607) (lf 136355548954736) (lf 12953575607) (lf 12953575607)) (lf 1585320401323098192) (lf 14020088513050675216444)) (node (node (lf 303139) (lf 16912613500) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 140752454975524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129454227529) (lf 3408153)) (node (node (lf 130304007577771) (lf 8855364980474223640600) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750395977) (lf 8560226073697495678984) (lf 53331750395977) (lf 53331750395977)) (lf 9298240007368015970476) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 12819193999) (lf 116558836432926) (lf 12819193999) (lf 12819193999)) (node (lf 8855446076609906966728) (lf 7010591501604692099110) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856946257)) (node (node (lf 1812045835) (lf 954852741401444376) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855654) (lf 1117024660526923888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 761883) (lf 9298276040563618513108)) (node (node (lf 12282175639) (lf 1134990678645768216) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 1004392885984198664) (lf 565315) (lf 565315)) (lf 1892547) (lf 141304224686273)) (node (node (lf 1324114369164140578) (lf 1080980468466057300) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5302231115) (lf 1071979318672736304) (lf 5302231115) (lf 5302231115)) (lf 9150666052579048063144) (lf 3162411))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 167133284139057) (lf 116559776645204) (lf 167133284139057) (lf 167133284139057)) (node (lf 119311307415701) (lf 8707718987882426777656) (lf 119311307415701) (lf 119311307415701)) (lf 132507192074449)) (node (node (lf 1215988393071165446) (lf 1409187) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 66524279136281) (lf 109964048269376) (lf 66524279136281) (lf 66524279136281)) (lf 1728715) (lf 66528306077753)) (node (node (lf 12416393353) (lf 105564391735360) (lf 12416393353) (lf 12416393353)) (node (lf 125908377247941) (lf 116011227922444) (lf 125908377247941) (lf 125908377247941)) (lf 6778560549) (lf 3252619)) (node (node (lf 128104447402149) (lf 1116985076766146584) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 122609505796156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040943819) (lf 3424567))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 132503030800529) (lf 1116998271979421760) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777863) (lf 1153052360450097232) (lf 1777863) (lf 1777863)) (lf 9445818463007429755056)) (node (node (lf 97316511015049) (lf 14228676692) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622825) (lf 136353133035596) (lf 16711622825) (lf 16711622825)) (lf 16980386013) (lf 1024123)) (node (node (lf 8191210140077751713934) (lf 918834389206007862) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 1071979316391034894) (lf 57729259987013) (lf 57729259987013)) (lf 6912794663) (lf 3293453)) (node (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092566125297862) (lf 7674593206973476683784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104396091621) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 107214598701110) (lf 92918464454791) (lf 92918464454791)) (node (lf 16443187365) (lf 918844286689706056) (lf 16443187365) (lf 16443187365)) (lf 6510288921) (lf 13724918087124272316500)) (node (node (lf 1243006692703223812) (lf 1080971125838446656) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (lf 193520556769360) (lf 139105067245805)) (node (node (lf 1351843) (lf 927851484065415240) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 122606687060006) (lf 128107132035271) (lf 128107132035271)) (lf 13282160193960349040712) (lf 3359007)) (node (node (lf 129754184655018) (lf 9150539907251877609496) (lf 129754184655018) (lf 129754184655018)) (node (lf 114912858317001) (lf 1153035862943596552) (lf 114912858317001) (lf 114912858317001)) (lf 7584211051) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 16040583335) (lf 138549069316126) (lf 16040583335) (lf 16040583335)) (node (lf 696403) (lf 1153035865225297962) (lf 696403) (lf 696403)) (lf 62129722695761)) (node (node (lf 11476885643) (lf 819741997224189982) (lf 11476885643) (lf 11476885643)) (node (lf 105015777091763) (lf 116560447045686) (lf 105015777091763) (lf 105015777091763)) (lf 1007691) (lf 974963)) (node (node (lf 12282224791) (lf 10604380190) (lf 12282224791) (lf 12282224791)) (node (lf 1663171) (lf 936823494854443016) (lf 1663171) (lf 1663171)) (lf 1597603) (lf 141303956119745)) (node (node (lf 12282306727) (lf 1135039057157390448) (lf 12282306727) (lf 12282306727)) (node (lf 13758980235) (lf 1004407182454145074) (lf 13758980235) (lf 13758980235)) (lf 9150666052578913616040) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3228021) (lf 10000343173) (lf 10000343173)) (node (lf 16174686381) (lf 12215189558) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 1153029269094957112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507057856721)) (node (node (lf 9731956871) (lf 12214255651) (lf 9731956871) (lf 9731956871)) (node (lf 12416639145) (lf 123158187999296) (lf 12416639145) (lf 12416639145)) (lf 1663131) (lf 13872496542763149099064)) (node (node (lf 2080595979) (lf 116559508013140) (lf 2080595979) (lf 2080595979)) (node (lf 8412634141899923931268) (lf 127558314950668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638241445) (lf 3350935)) (node (node (lf 97318121808009) (lf 900814493675225112) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280989769924) (lf 17180549180) (lf 990906280989769924) (lf 990906280989769924)) (lf 68726792478797) (lf 3195197))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 11289920813158002606098) (lf 1080980470076670036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2023647) (lf 111830139851395719213236274)) (node (node (lf 114910844559503) (lf 16643981347) (lf 114910844559503) (lf 114910844559503)) (node (lf 173731159212093) (lf 136353267253326) (lf 173731159212093) (lf 173731159212093)) (lf 1810645) (lf 16980599027)) (node (node (lf 1843359) (lf 12886081600) (lf 1843359) (lf 1843359)) (node (lf 57729259986953) (lf 1004396186398179364) (lf 57729259986953) (lf 57729259986953)) (lf 15638257831) (lf 3244303)) (node (node (lf 1342130965958639626) (lf 7600959361861928157208) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092016033906830) (lf 7674647250169005228040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057627309) (lf 3408201))) (node (node (node (lf 110510650499205) (lf 112163273441356) (lf 110510650499205) (lf 110510650499205)) (node (lf 134152768077988) (lf 1135017068803883080) (lf 134152768077988) (lf 134152768077988)) (lf 15101272277) (lf 136905641320661)) (node (node (lf 1253525) (lf 954875284275494988) (lf 1253525) (lf 1253525)) (node (lf 35738222010417) (lf 9298086860234290741312) (lf 35738222010417) (lf 35738222010417)) (lf 876645) (lf 1153060609606975708)) (node (node (lf 160531180961796) (lf 1117002668415320136) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912455598217) (lf 122606955495466) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803303) (lf 3522847)) (node (node (lf 12819243179) (lf 9298239960631389061144) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573321) (lf 93462515236876) (lf 123709085573321) (lf 123709085573321)) (lf 7584211023) (lf 3408225)))) (node (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731369638) (lf 9150503881753393463326) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728707) (lf 7674728336952530599984) (lf 1728707) (lf 1728707)) (lf 13577312605488510992464)) (node (node (lf 1207006482449645572) (lf 10603749406) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827037) (lf 7986798647)) (node (node (lf 31337759301653) (lf 927828394321231902) (lf 31337759301653) (lf 31337759301653)) (node (lf 55531042086981) (lf 122605478772748) (lf 55531042086981) (lf 55531042086981)) (lf 7852597349) (lf 1157563658807279808)) (node (node (lf 127005875314855) (lf 7379409281792660979736) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 950373882933149752) (lf 1679437) (lf 1679437)) (lf 7449960491) (lf 3260721))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 16174817457) (lf 13423149128) (lf 16174817457) (lf 16174817457)) (node (lf 974937) (lf 140751447654460) (lf 974937) (lf 974937)) (lf 132507057660081)) (node (node (lf 113810124955787) (lf 12886237248) (lf 113810124955787) (lf 113810124955787)) (node (lf 136902151184567) (lf 113263120072776) (lf 136902151184567) (lf 136902151184567)) (lf 6510321749) (lf 141303956185273)) (node (node (lf 1269909) (lf 1409168) (lf 1269909) (lf 1269909)) (node (lf 5302198343) (lf 17181696012) (lf 5302198343) (lf 5302198343)) (lf 16443547845) (lf 3211529)) (node (node (lf 128104447385737) (lf 7527091320773662916632) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472298815684) (lf 1099000917376532542) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 13429734148749317144652) (lf 3326269))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089971177395601554) (lf 12886310976) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 2023575) (lf 2007157)) (node (node (lf 14027202705) (lf 16912449603) (lf 14027202705) (lf 14027202705)) (node (lf 35738356211743) (lf 138552693194836) (lf 35738356211743) (lf 35738356211743)) (lf 1843423) (lf 68727329366077)) (node (node (lf 1581201) (lf 14228258900) (lf 1581201) (lf 1581201)) (node (lf 57729259970569) (lf 1004407181514620964) (lf 57729259970569) (lf 57729259970569)) (lf 9076870068535266164902) (lf 3227925)) (node (node (lf 129204227498123) (lf 9298059816646293913624) (lf 129204227498123) (lf 129204227498123)) (node (lf 62127843434573) (lf 936823494652952584) (lf 62127843434573) (lf 62127843434573)) (lf 139104127393965) (lf 3359055))) (node (node (node (lf 6198790635083801870468) (lf 131954482741360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1499191) (lf 1080976072298594380) (lf 1499191) (lf 1499191)) (lf 15101272265) (lf 139104933028053)) (node (node (lf 1745045) (lf 94568201715736) (lf 1745045) (lf 1745045)) (node (lf 12953575609) (lf 8855355999663247949896) (lf 12953575609) (lf 12953575609)) (lf 942183) (lf 210014909153390)) (node (node (lf 11611218085) (lf 1080976070419546188) (lf 11611218085) (lf 11611218085)) (node (lf 128107132035209) (lf 1004400585250062384) (lf 128107132035209) (lf 128107132035209)) (lf 136905372803301) (lf 3260709)) (node (node (lf 11879637135) (lf 100066161770526) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573265) (lf 17180360716) (lf 123709085573265) (lf 123709085573265)) (lf 132507192090831) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 12819194023) (lf 109961766567966) (lf 12819194023) (lf 12819194023)) (node (lf 132505178579089) (lf 140747018305550) (lf 132505178579089) (lf 132505178579089)) (lf 1080995317913796814)) (node (node (lf 7379454317793767399556) (lf 10201096216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 65424767508519) (lf 1117009267364134996) (lf 65424767508519) (lf 65424767508519)) (lf 761939) (lf 16980549861)) (node (node (lf 2080563207) (lf 927825095786348568) (lf 2080563207) (lf 2080563207)) (node (lf 17248559281) (lf 9298276029010826690656) (lf 17248559281) (lf 17248559281)) (lf 1925349) (lf 141304224751841)) (node (node (lf 8412490009117514285188) (lf 1080977169931173966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769480) (lf 950373882396278832) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905372803241) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 20401618993) (lf 1409192) (lf 20401618993) (lf 20401618993)) (node (lf 102762974726248130400632900) (lf 140749836877880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507192107217)) (node (node (lf 1171471) (lf 1376419) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 9298023804341949300790) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 16577781943)) (node (node (lf 10330573028832560988168) (lf 1134993977180651550) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747322053) (lf 122607492284428) (lf 117111747322053) (lf 117111747322053)) (lf 7315693605) (lf 3195139)) (node (node (lf 97318121824421) (lf 11275534360) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162573) (lf 122608297689148) (lf 59928820162573) (lf 59928820162573)) (lf 15906726091) (lf 3227955))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607917) (lf 16107503728) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104419557378146326) (lf 1153029269497610302) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 8892402629997261095088)) (node (node (lf 13892837519) (lf 13691543628) (lf 13892837519) (lf 13892837519)) (node (lf 12953526425) (lf 138551887888456) (lf 12953526425) (lf 12953526425)) (lf 8389369933) (lf 9445854497302006923448)) (node (node (lf 1288063580369010710) (lf 131952939237488) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 15503843527) (lf 1004403881503293454) (lf 15503843527) (lf 15503843527)) (lf 7047274535) (lf 3195149)) (node (node (lf 8560118009301034123428) (lf 112160387203096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920481182758551566) (lf 7674485120582419595272) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 139104127639757) (lf 3547567))) (node (node (node (lf 9740205143286557491204) (lf 107212988088350) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443138213) (lf 15033794656) (lf 16443138213) (lf 16443138213)) (lf 5973385241) (lf 66528306045013)) (node (node (lf 1220629) (lf 954868685058244672) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 138554572243056) (lf 12953575583) (lf 12953575583)) (lf 1585320401323098192) (lf 14020088513050138345532)) (node (node (lf 319523) (lf 1116998270368809024) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 1004396186532397094) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66527500738633) (lf 3424537)) (node (node (lf 130303739125925) (lf 9298086838244058185752) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 8707800026287440527368) (lf 62127843418185) (lf 62127843418185)) (lf 9298226494919463764140) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583339) (lf 123155906297886) (lf 16040583339) (lf 16040583339)) (node (lf 8265082710607389065360) (lf 140748628918310) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856946225)) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 680011) (lf 2023543)) (node (node (lf 10671546515) (lf 92369581113374) (lf 10671546515) (lf 10671546515)) (node (lf 581699) (lf 1004396184519131144) (lf 581699) (lf 581699)) (lf 1925315) (lf 141304224555201)) (node (node (lf 1324114368157466630) (lf 1080987065535823968) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7181295691) (lf 1099000916437008432) (lf 7181295691) (lf 7181295691)) (lf 8855486620552901755048) (lf 3195179))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (node (lf 11879686313) (lf 131952939434096) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 8781505964177399201848) (lf 134704470204565) (lf 134704470204565)) (lf 132507192074417)) (node (node (lf 1216014781350232070) (lf 1597612) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 66524816023577) (lf 112163071557696) (lf 66524816023577) (lf 66524816023577)) (lf 2056403) (lf 13872496543863466164312)) (node (node (lf 7969822186296669536392) (lf 109962438246472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747289221) (lf 122608297689100) (lf 117111747289221) (lf 117111747289221)) (lf 15906709733) (lf 3285391)) (node (node (lf 128104984289447) (lf 1134999475275661336) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344237589254090412032012) (lf 127558314950716) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943787) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 918844286421270600) (lf 1466419) (lf 1466419)) (lf 2023641) (lf 7986913395)) (node (node (lf 114908697059465) (lf 15033720928) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622809) (lf 138552156323916) (lf 16711622809) (lf 16711622809)) (lf 1843421) (lf 8389615731)) (node (node (lf 1302681) (lf 927841588460765238) (lf 1302681) (lf 1302681)) (node (lf 40136939708425) (lf 1099000914155307022) (lf 40136939708425) (lf 40136939708425)) (lf 16040927463) (lf 3326221)) (node (node (lf 163830118498314) (lf 131951596797976) (lf 163830118498314) (lf 163830118498314)) (node (lf 8191291231262545068174) (lf 7674611221371986198536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057823917) (lf 3260741))) (node (node (node (lf 110510650499207) (lf 1179683) (lf 110510650499207) (lf 110510650499207)) (node (lf 16443187349) (lf 927851485944463432) (lf 16443187349) (lf 16443187349)) (lf 8120901705) (lf 13724936101522781798484)) (node (node (lf 1243039678052057092) (lf 918844288233209928) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356260921) (lf 9298059838636526469184) (lf 35738356260921) (lf 35738356260921)) (lf 17248821457) (lf 141304224719085)) (node (node (lf 1368227) (lf 954873081829687368) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 1004407181648838694) (lf 114912455614601) (lf 114912455614601)) (lf 13282196222757368004680) (lf 3440927)) (node (node (lf 129753983303844) (lf 9298113859841822457880) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085573325) (lf 792723697592205324) (lf 123709085573325) (lf 123709085573325)) (lf 62129856929871) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 16040386703) (lf 8265006123018195828766) (lf 16040386703) (lf 16040386703)) (node (lf 942163) (lf 7010591507102250238000) (lf 942163) (lf 942163)) (lf 62129722695729)) (node (node (lf 13624500363) (lf 819741998096760862) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (lf 614427) (lf 7986896951)) (node (node (lf 12282159239) (lf 864777999537930270) (lf 12282159239) (lf 12282159239)) (node (lf 1613893) (lf 950373879711924232) (lf 1613893) (lf 1613893)) (lf 8929278100447367282850) (lf 1157563659344281824)) (node (node (lf 11342766215) (lf 1135043455203901560) (lf 11342766215) (lf 11342766215)) (node (lf 15772278987) (lf 122607895019576) (lf 15772278987) (lf 15772278987)) (lf 1925227) (lf 3178801))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 12953460905) (lf 864791195288076342) (lf 12953460905) (lf 12953460905)) (node (lf 9002984002601856041108) (lf 140750239547452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507057856689)) (node (node (lf 113809185431687) (lf 12214362166) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639129) (lf 131954281152576) (lf 12416639129) (lf 12416639129)) (lf 2056347) (lf 141303956300009)) (node (node (lf 1302683) (lf 123156577779808) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 129757338238988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443613413) (lf 3449251)) (node (node (lf 128104984289445) (lf 1116987275789402136) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062963875027697860) (lf 17181597756) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 68727060930637) (lf 3244349))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1378164161560985618) (lf 12215222326) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 1826967) (lf 16443662515)) (node (node (lf 11879456905) (lf 16643981379) (lf 11879456905) (lf 11879456905)) (node (lf 21207416893) (lf 123159530176596) (lf 21207416893) (lf 21207416893)) (lf 16980353229) (lf 16980599019)) (node (node (lf 1253521) (lf 13422952520) (lf 1253521) (lf 1253521)) (node (lf 57729796874309) (lf 1004399484933111844) (lf 57729796874309) (lf 57729796874309)) (lf 16040911015) (lf 3293455)) (node (node (lf 1342130965958639626) (lf 7822320290746845429784) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1712209) (lf 7010591485112017682440) (lf 1712209) (lf 1712209)) (lf 139104127590605) (lf 3424585))) (node (node (node (lf 110511187370117) (lf 113259361976355) (lf 110511187370117) (lf 110511187370117)) (node (lf 134152768077972) (lf 927853684967718988) (lf 134152768077972) (lf 134152768077972)) (lf 14564368585) (lf 16712114419)) (node (node (lf 14295441557) (lf 1080976073842098252) (lf 14295441557) (lf 14295441557)) (node (lf 1441187619047702584) (lf 9298113881832055013440) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 942181) (lf 1153060609606910172)) (node (node (lf 160535408844834) (lf 1135017066924834888) (lf 160535408844834) (lf 160535408844834)) (node (lf 128107668906181) (lf 1004407181917274154) (lf 128107668906181) (lf 128107668906181)) (lf 132506789404873) (lf 3178789)) (node (node (lf 11879669903) (lf 9298275989428408090648) (lf 11879669903) (lf 11879669903)) (node (lf 132505178595529) (lf 855785088431357964) (lf 132505178595529) (lf 132505178595529)) (lf 7449960527) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 1071953479747289230) (lf 9298077834343338311710) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1990867) (lf 1153029268558086192) (lf 1990867) (lf 1990867)) (lf 13577312605488510795824)) (node (node (lf 1207006482449645572) (lf 13087522846) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810643) (lf 16712130803)) (node (node (lf 31337759285257) (lf 954849992085504030) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412128261) (lf 122606552645644) (lf 46734412128261) (lf 46734412128261)) (lf 7047258181) (lf 1157561459784024256)) (node (node (lf 12282290311) (lf 7526983234382605828120) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710789) (lf 1004417078461595704) (lf 59928551710789) (lf 59928551710789)) (lf 8255266859) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 16174686353) (lf 13691584588) (lf 16174686353) (lf 16174686353)) (node (lf 729111) (lf 140753058463804) (lf 729111) (lf 729111)) (lf 141303419314385)) (node (node (lf 13892706443) (lf 12885450816) (lf 13892706443) (lf 13892706443)) (node (lf 101717107875993) (lf 116561655005256) (lf 101717107875993) (lf 101717107875993)) (lf 6510321741) (lf 9445854497302812360920)) (node (node (lf 1810581) (lf 109962706681928) (lf 1810581) (lf 1810581)) (node (lf 6912860231) (lf 1004392886386851854) (lf 6912860231) (lf 6912860231)) (lf 16443547813) (lf 3227913)) (node (node (lf 101716705222793) (lf 7822239225953552613400) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695823) (lf 140752455188542) (lf 1695823) (lf 1695823)) (lf 13429788191944845590604) (lf 3350935))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 12416606373) (lf 13423181896) (lf 12416606373) (lf 12416606373)) (lf 9076798002143725928598) (lf 68727597867123)) (node (node (lf 936845489248256136) (lf 16913031292) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362592311) (lf 131956428636256) (lf 4362592311) (lf 4362592311)) (lf 1827023) (lf 68727329235005)) (node (node (lf 1843345) (lf 15033565280) (lf 1843345) (lf 1843345)) (node (lf 57729796874249) (lf 1004410480049553444) (lf 57729796874249) (lf 57729796874249)) (lf 1908841) (lf 3277077)) (node (node (lf 15771984011) (lf 8265060162915189489688) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412361) (lf 140746615652360) (lf 53331750412361) (lf 53331750412361)) (lf 9298240007368016167116) (lf 3440975))) (node (node (node (lf 7379382255801213173892) (lf 138549405024380) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34638441930803) (lf 1117004869317623884) (lf 34638441930803) (lf 34638441930803)) (lf 16711950553) (lf 16980582645)) (node (node (lf 1237015) (lf 819738704729260056) (lf 1237015) (lf 1237015)) (node (lf 141300197744817) (lf 9150503904843137646664) (lf 141300197744817) (lf 141300197744817)) (lf 843843) (lf 210014909153342)) (node (node (lf 11342749829) (lf 1117004867438575692) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769540) (lf 1004403883784994864) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789388489) (lf 3309861)) (node (node (lf 16040468647) (lf 7084369466302363254814) (lf 16040468647) (lf 16040468647)) (node (lf 132505178595473) (lf 140751447654412) (lf 132505178595473) (lf 132505178595473)) (lf 16175194347) (lf 3539297))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 11476983951) (lf 112160789856286) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353737) (lf 140747420958740) (lf 132506252353737) (lf 132506252353737)) (lf 1974385)) (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (node (lf 34638307680295) (lf 1135023665873649748) (lf 34638307680295) (lf 34638307680295)) (lf 761931) (lf 16980549845)) (node (node (lf 3691241495) (lf 1008889889079164952) (lf 3691241495) (lf 3691241495)) (node (lf 1153027620231119024) (lf 9298276037806919712880) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1990885) (lf 141304224751809)) (node (node (lf 1368103) (lf 1117005966950203470) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 1004417077924724784) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789159081) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 167133284139057) (lf 105564660367424) (lf 167133284139057) (lf 167133284139057)) (node (lf 102762089264516544363790356) (lf 7674701319752812838968) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107185)) (node (node (lf 43432789794827) (lf 1376323) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737953558553) (lf 9298059833138968330294) (lf 35737953558553) (lf 35737953558553)) (lf 2056415) (lf 2039929)) (node (node (lf 84122774184073) (lf 100066833596470) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840344261) (lf 122607894986764) (lf 125907840344261) (lf 125907840344261)) (lf 7852564549) (lf 3219847)) (node (node (lf 101716168335525) (lf 864783497632940056) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 122608700391484) (lf 59929625468997) (lf 59929625468997)) (lf 15906726059) (lf 3309875))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 132503030833297) (lf 16644374648) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777875) (lf 1153035866970128452) (lf 1777875) (lf 1777875)) (lf 9445818464107209818288)) (node (node (lf 7600770206283894702214) (lf 13691805772) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16711688377) (lf 116561923440716) (lf 16711688377) (lf 16711688377)) (lf 15101305045) (lf 9445854496202495295672)) (node (node (lf 1288063580369010702) (lf 138550009004156) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 13893165191) (lf 122605076447246) (lf 13893165191) (lf 13893165191)) (lf 7449927751) (lf 3244301)) (node (node (lf 8560081976655523119240) (lf 113259898847256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322920481182758518798) (lf 7674512142180183867400) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 139104127639725) (lf 3178821))) (node (node (node (lf 1188989884648439812) (lf 11275624592) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16443138197) (lf 16107536496) (lf 16443138197) (lf 16443138197)) (lf 6510288969) (lf 68727329300565)) (node (node (lf 46730922074131) (lf 954870336271843392) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819292319) (lf 138555109113976) (lf 12819292319) (lf 12819292319)) (lf 193520556802136) (lf 14020088509751603462204)) (node (node (lf 352291) (lf 1135012668878323776) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 1004399485067329574) (lf 128106595147973) (lf 128106595147973)) (lf 66528037642313) (lf 3490073)) (node (node (lf 130304007577765) (lf 8265096191712208519192) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 8781587002582412951560) (lf 62128917192781) (lf 62128917192781)) (lf 9298240007367613317292) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 16040419471) (lf 131951999451166) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609906966672) (lf 1153035864956862502) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856913457)) (node (node (lf 2885804043) (lf 1080953530968047640) (lf 2885804043) (lf 2885804043)) (node (lf 93696104703966975552176150) (lf 109963377180726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1007699) (lf 991351)) (node (node (lf 12282159251) (lf 94568604368926) (lf 12282159251) (lf 12282159251)) (node (lf 1614019) (lf 1004403881100640264) (lf 1614019) (lf 1614019)) (lf 1990851) (lf 141303956250849)) (node (node (lf 10847144912192639614982) (lf 1117015862554853472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893214411) (lf 140752455073840) (lf 13893214411) (lf 13893214411)) (lf 9150634525732254580904) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 12953460909) (lf 136350985945208) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 9002866893062316474424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507191877809)) (node (node (lf 9731956875) (lf 112161730093132) (lf 9731956875) (lf 9731956875)) (node (lf 1405189058732695606) (lf 113262583201856) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1728667) (lf 13872496543863466033208)) (node (node (lf 1269787) (lf 112161461502028) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 122608700391436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443580645) (lf 3293443)) (node (node (lf 128105521160359) (lf 819749700382408728) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 130856849883196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15772246187) (lf 3211577))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 1378131176212152338) (lf 1080973873006903368) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 1777815) (lf 8255348851)) (node (node (lf 11879456911) (lf 15033983072) (lf 11879456911) (lf 11879456911)) (node (lf 9150449853405433495704) (lf 123159127523406) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14832804045) (lf 1007731)) (node (node (lf 1302673) (lf 1116992772810670134) (lf 1302673) (lf 1302673)) (node (lf 57729796874311) (lf 140752454795278) (lf 57729796874311) (lf 57729796874311)) (lf 16577798375) (lf 3162383)) (node (node (lf 163834346430498) (lf 136349643374616) (lf 163834346430498) (lf 163834346430498)) (node (lf 8781650092566125297806) (lf 7231916385199915925512) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104396091597) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 1335440) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443023509) (lf 1008916279237279816) (lf 16443023509) (lf 16443023509)) (lf 5973286937) (lf 13724936103172250566740)) (node (node (lf 1243039678253408260) (lf 927851487487967304) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738356260913) (lf 9298077853035035983936) (lf 35738356260913) (lf 35738356260913)) (lf 9445746397716005191888) (lf 9445872513900345131228)) (node (node (lf 1400995) (lf 1008916277358231624) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 140752454991910) (lf 128106595147913) (lf 128106595147913)) (lf 13282196226605860044872) (lf 3473695)) (node (node (lf 129754184655012) (lf 9150593950447406153752) (lf 129754184655012) (lf 129754184655012)) (node (lf 132505178595533) (lf 91263491948556) (lf 132505178595533) (lf 132505178595533)) (lf 7584211047) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3260781) (lf 1597579) (lf 1597579)) (node (lf 16040583311) (lf 8855301933377975222302) (lf 16040583311) (lf 16040583311)) (node (lf 679955) (lf 8560118009296671146032) (lf 679955) (lf 679955)) (lf 62129722499121)) (node (node (lf 909820593553129611) (lf 10603487262) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (lf 1007643) (lf 974951)) (node (node (lf 1253401) (lf 900806796556959774) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1004417075240370184) (lf 46734412161093) (lf 46734412161093)) (lf 1876069) (lf 1157563659344281792)) (node (node (lf 15503532199) (lf 774706007527112728) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 1004407182856798264) (lf 13893197963) (lf 13893197963)) (lf 7449976939) (lf 3211569))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 11879653521) (lf 1116992774421282870) (lf 11879653521) (lf 11879653521)) (node (lf 9003002017000365523092) (lf 936856480001851452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303419347153)) (node (node (lf 13892722831) (lf 13087719478) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 136352327729216) (lf 16711622839) (lf 16711622839)) (lf 9224371956932425629850) (lf 141303956283625)) (node (node (lf 1269907) (lf 136350717313144) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 130856849883148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676933) (lf 3547567)) (node (node (lf 101716168319113) (lf 100065759117336) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472298815690) (lf 17181696060) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 68726792429645) (lf 3277117))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 918834391085056054) (lf 12282388627) (lf 12282388627)) (lf 2023623) (lf 16577880243)) (node (node (lf 14026940553) (lf 16644595832) (lf 14026940553) (lf 14026940553)) (node (lf 173731159212093) (lf 131955623329876) (lf 173731159212093) (lf 173731159212093)) (lf 1810637) (lf 138555311407338)) (node (node (lf 1581209) (lf 13691387980) (lf 1581209) (lf 1581209)) (node (lf 44535120437257) (lf 1004403882979688484) (lf 44535120437257) (lf 44535120437257)) (lf 16577781927) (lf 3178773)) (node (node (lf 11611234443) (lf 8855337958876459368472) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 7674674271766769500168) (lf 44535523156041) (lf 44535523156041)) (lf 139104127590573) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 113259361976387) (lf 110512261177481) (lf 110512261177481)) (node (lf 134152365310100) (lf 954875282731991116) (lf 134152365310100) (lf 134152365310100)) (lf 16711885013) (lf 16980549875)) (node (node (lf 10268876933) (lf 1135019269370642508) (lf 10268876933) (lf 10268876933)) (node (lf 1441187619047702576) (lf 9150666030031676768320) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 827427) (lf 1139548161054703836)) (node (node (lf 1315106069256880132) (lf 927853683088670796) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119310502109321) (lf 1071979318270083114) (lf 119310502109321) (lf 119310502109321)) (lf 136904835915977) (lf 3195173)) (node (node (lf 16040468651) (lf 11275583518) (lf 16040468651) (lf 16040468651)) (node (lf 114912858284177) (lf 882806686598234124) (lf 114912858284177) (lf 114912858284177)) (lf 7449927759) (lf 3473761)))) (node (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 1071961176731369614) (lf 9298167906335885885470) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728659) (lf 1153035865627951152) (lf 1728659) (lf 1728659)) (lf 13577312604388730732592)) (node (node (lf 147339658502154) (lf 900827138461597726) (lf 147339658502154) (lf 147339658502154)) (node (lf 9076626847213796245654) (lf 7600923349557583544374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 16712130791)) (node (node (lf 10330573011789929414664) (lf 1008893187614048286) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 122606686879756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258149) (lf 9482761497348356702400)) (node (node (lf 15503646887) (lf 8264852997332330070040) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 1044957721445335096) (lf 42336231399437) (lf 42336231399437)) (lf 7181262891) (lf 3326257))) (node (node (node (lf 882795696851320965) (lf 3424633) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 106114751766697) (lf 13825802318) (lf 106114751766697) (lf 106114751766697)) (node (lf 974919) (lf 140753326932028) (lf 974919) (lf 974919)) (lf 141303419314353)) (node (node (lf 10671480967) (lf 13087801408) (lf 10671480967) (lf 10671480967)) (node (lf 136901614297257) (lf 123158724870216) (lf 136901614297257) (lf 136901614297257)) (lf 8389402717) (lf 9445854497302812360888)) (node (node (lf 14765211796) (lf 112161729937484) (lf 14765211796) (lf 14765211796)) (node (lf 13893181639) (lf 1004393985898496014) (lf 13893181639) (lf 13893181639)) (lf 15369543845) (lf 3293449)) (node (node (lf 128105521225897) (lf 9297978751853001097240) (lf 128105521225897) (lf 128105521225897)) (node (lf 61028331806735) (lf 140753462091886) (lf 61028331806735) (lf 61028331806735)) (lf 13429788193594314358860) (lf 3375425))) (node (node (node (lf 40133852209159) (lf 1597475) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416606357) (lf 13691617356) (lf 12416606357) (lf 12416606357)) (lf 6510288981) (lf 68727329415253)) (node (node (lf 3422724115) (lf 900825489529700416) (lf 3422724115) (lf 3422724115)) (node (lf 4362592287) (lf 136354475212896) (lf 4362592287) (lf 4362592287)) (lf 1826975) (lf 14020088513050675347548)) (node (node (lf 1843393) (lf 16107307120) (lf 1843393) (lf 1843393)) (node (lf 99135754527527676485877828) (lf 1044957720103157796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129454243913) (lf 3293461)) (node (node (lf 1053936882281627786) (lf 9298077831044803428376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 7674701293364533772296) (lf 62127843434569) (lf 62127843434569)) (lf 9298240007368016167084) (lf 3457359))) (node (node (node (lf 7379454313395251101828) (lf 878288798956634136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339772796967) (lf 1135019267827138636) (lf 31339772796967) (lf 31339772796967)) (lf 16711885001) (lf 16712114405)) (node (node (lf 2080579607) (lf 10201727000) (lf 2080579607) (lf 2080579607)) (node (lf 17248559295) (lf 8855365006862502707272) (lf 17248559295) (lf 17248559295)) (lf 942187) (lf 210014909087806)) (node (node (lf 15369314469) (lf 1135019265948090444) (lf 15369314469) (lf 15369314469)) (node (lf 7969930299079227113608) (lf 122607358148656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835899593) (lf 3326245)) (node (node (lf 12819243151) (lf 7822239229252087496734) (lf 12819243151) (lf 12819243151)) (node (lf 132505178579145) (lf 140753461166092) (lf 132505178579145) (lf 132505178579145)) (lf 132507192058063) (lf 3162467))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 16040419495) (lf 113260301500446) (lf 16040419495) (lf 16040419495)) (node (lf 132505178546321) (lf 140748494700580) (lf 132505178546321) (lf 132505178546321)) (lf 62129856946281)) (node (node (lf 1006739467) (lf 900827138058944536) (lf 1006739467) (lf 1006739467)) (node (lf 93694038668630720082395158) (lf 1080987067414872160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1007709) (lf 16443547861)) (node (node (lf 10268893319) (lf 1116976280136253464) (lf 10268893319) (lf 10268893319)) (node (lf 1597507) (lf 122604673400840) (lf 1597507) (lf 1597507)) (lf 1925351) (lf 141304224686305)) (node (node (lf 1324087979878400006) (lf 1135020365459718222) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1663051) (lf 1044957720908464176) (lf 1663051) (lf 1663051)) (lf 136904835670185) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 20402012209) (lf 112161730134092) (lf 20402012209) (lf 20402012209)) (node (lf 102762974726248130400632852) (lf 8560145035292481929272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419363561)) (node (node (lf 43432789794823) (lf 1597608) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524816023607) (lf 9298276005921082507318) (lf 66524816023607) (lf 66524816023607)) (lf 1826971) (lf 66528440393785)) (node (node (lf 10268876937) (lf 1376400) (lf 10268876937) (lf 10268876937)) (node (lf 112713432342661) (lf 14965768204) (lf 112713432342661) (lf 112713432342661)) (lf 7852564517) (lf 3227907)) (node (node (lf 92919941079177) (lf 1008898685709058072) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 116012436029500) (lf 59928551661581) (lf 59928551661581)) (lf 16846282987) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607913) (lf 16912810108) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827033) (lf 1153052359644790852) (lf 1827033) (lf 1827033)) (lf 9445818464106941382832)) (node (node (lf 9731956873) (lf 13826023502) (lf 9731956873) (lf 9731956873)) (node (lf 12416524441) (lf 123158993305676) (lf 12416524441) (lf 12416524441)) (lf 15101305037) (lf 2056315)) (node (node (lf 1288063580368977934) (lf 12214992950) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1646665) (lf 1004407180038225934) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 3260685)) (node (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405666967695) (lf 7674584199774221926408) (lf 131405666967695) (lf 131405666967695)) (lf 130307900154029) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 13087604880) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491669) (lf 16644407416) (lf 12416491669) (lf 12416491669)) (lf 8120967257) (lf 13724936103172250681444)) (node (node (lf 46730922074117) (lf 1008913531800387648) (lf 46730922074117) (lf 46730922074117)) (node (lf 105565935550622) (lf 7600959383852160712768) (lf 105565935550622) (lf 105565935550622)) (lf 193520556802128) (lf 141304224768237)) (node (node (lf 417827) (lf 918844284810657864) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 1004403883113906214) (lf 110514274869385) (lf 110514274869385)) (lf 13282196226605860044900) (lf 3522841)) (node (node (lf 96768634470564) (lf 8855392002071987912728) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192777) (lf 9002947931467330224136) (lf 62128917192777) (lf 62128917192777)) (lf 1957999) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 12819161231) (lf 136350046027806) (lf 12819161231) (lf 12819161231)) (node (lf 8855446076609772716176) (lf 140748897353770) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129856716849)) (node (node (lf 11476787339) (lf 1080971123154092056) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407757334) (lf 112162400469046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 679963) (lf 8121147447)) (node (node (lf 10671546503) (lf 819742003264143390) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 122604673794056) (lf 1630403) (lf 1630403)) (lf 1990819) (lf 141303956250817)) (node (node (lf 10847144912192639614982) (lf 1135030261064368224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 122607492366386) (lf 15772262603) (lf 15772262603)) (lf 9150666052579047833768) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 11879686289) (lf 138550009200764) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 7674728341350577111096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419347177)) (node (node (lf 113809185431691) (lf 112163273670732) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953526455) (lf 116561118134336) (lf 12953526455) (lf 12953526455)) (lf 2056395) (lf 13872496543862660726840)) (node (node (lf 2080595987) (lf 113260973129806) (lf 2080595987) (lf 2080595987)) (node (lf 7822338331541218279556) (lf 122609505796108) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241477) (lf 3318163)) (node (node (lf 101716705222821) (lf 11543969816) (lf 101716705222821) (lf 101716705222821)) (node (lf 130306155323589) (lf 134155384815676) (lf 130306155323589) (lf 130306155323589)) (lf 1941613) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 1378164161762451490) (lf 1080976072030158924) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 1827015) (lf 7852679219)) (node (node (lf 14026940559) (lf 16107724912) (lf 14026940559) (lf 14026940559)) (node (lf 21206925373) (lf 131955220676686) (lf 21206925373) (lf 21206925373)) (lf 16980353237) (lf 1007723)) (node (node (lf 1581215) (lf 1135007171320184886) (lf 1581215) (lf 1581215)) (node (lf 44535120453641) (lf 1004393987374891044) (lf 44535120453641) (lf 44535120453641)) (lf 15638257863) (lf 3211535)) (node (node (lf 1342130965958639626) (lf 138548666662936) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125265038) (lf 7674638242969750470664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104396091565) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 1597584) (lf 92918464454789) (lf 92918464454789)) (node (lf 101167016476820) (lf 1080973873275338824) (lf 101167016476820) (lf 101167016476820)) (lf 8120901657) (lf 139104933028083)) (node (node (lf 1220755) (lf 927853686511222860) (lf 1220755) (lf 1220755)) (node (lf 35738356228145) (lf 7822347334334842257472) (lf 35738356228145) (lf 35738356228145)) (lf 843877) (lf 1153060609606975724)) (node (node (lf 1466531) (lf 1080973871396290632) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 1004399485335765034) (lf 128107132035269) (lf 128107132035269)) (lf 13282196226605860028488) (lf 3490079)) (node (node (lf 11879669927) (lf 9298167903037351002136) (lf 11879669927) (lf 11879669927)) (node (lf 114912858316945) (lf 936839987327189004) (lf 114912858316945) (lf 114912858316945)) (lf 62129856897103) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 855780697633505422) (lf 7527172388865490616350) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1745107) (lf 140749300006960) (lf 1745107) (lf 1745107)) (lf 62129454063665)) (node (node (lf 147335430619140) (lf 10940039198) (lf 147335430619140) (lf 147335430619140)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12765696388744587329562) (lf 974903)) (node (node (lf 13745439023113) (lf 918821195066474526) (lf 13745439023113) (lf 13745439023113)) (node (lf 55530505183301) (lf 122605076070412) (lf 55530505183301) (lf 55530505183301)) (lf 7315726437) (lf 1157563659344150720)) (node (node (lf 100616656707719) (lf 86871619387416) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634004080183119200394) (lf 1004410481391730744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315742763) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 16174686377) (lf 12886278208) (lf 16174686377) (lf 16174686377)) (node (lf 729159) (lf 140750642249788) (lf 729159) (lf 729159)) (lf 141303419347121)) (node (node (lf 10671480971) (lf 12885426211) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719529) (lf 138551351017536) (lf 106115288719529) (lf 106115288719529)) (lf 1810525) (lf 141303956185305)) (node (node (lf 1269899) (lf 138549740568700) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 134155384815628) (lf 1630279) (lf 1630279)) (lf 15906676901) (lf 3383707)) (node (node (lf 128105521160357) (lf 7084369463003828371480) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472097464516) (lf 1062972120357503038) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 13429788193594314408036) (lf 3309885))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 1116992774689718326) (lf 16308953267) (lf 16308953267)) (lf 1630359) (lf 9224480056519836713138)) (node (node (lf 114910844559497) (lf 16912449571) (lf 114910844559497) (lf 114910844559497)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 2072797) (lf 2072701)) (node (node (lf 1843353) (lf 13825605710) (lf 1843353) (lf 1843353)) (node (lf 57730333745221) (lf 122606552842276) (lf 57730333745221) (lf 57730333745221)) (lf 15503777959) (lf 3195157)) (node (node (lf 15772000427) (lf 9150485864056349065240) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 882780298319200264) (lf 53331750412365) (lf 53331750412365)) (lf 130307497500845) (lf 3391821))) (node (node (node (lf 110512261243017) (lf 123158389719136) (lf 110512261243017) (lf 110512261243017)) (node (lf 134152767963284) (lf 1008918478260535372) (lf 134152767963284) (lf 134152767963284)) (lf 14564368537) (lf 16443662549)) (node (node (lf 1220741) (lf 711652313672171544) (lf 1220741) (lf 1220741)) (node (lf 1441187619047669808) (lf 7600977402648716738632) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 876647) (lf 1153060609204256988)) (node (node (lf 1315106069256880132) (lf 1008918476381487180) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595131529) (lf 140752455024682) (lf 128106595131529) (lf 128106595131529)) (lf 136904835915945) (lf 3227941)) (node (node (lf 12819243175) (lf 11544018974) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353743) (lf 104457765879820) (lf 132506252353743) (lf 132506252353743)) (lf 13503521126143666995278) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731336846) (lf 9298239963929923944478) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1744981) (lf 140749434224690) (lf 1744981) (lf 1744981)) (lf 132507192107241)) (node (node (lf 1207006482449645572) (lf 918841536971112478) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056413) (lf 16712130743)) (node (node (lf 10330573028832560988180) (lf 1080950781652107294) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115941660810297348) (lf 122606955347980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852630117) (lf 3162371)) (node (node (lf 127005875298439) (lf 9297870665461944008728) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 1071979319209607224) (lf 59928820162629) (lf 59928820162629)) (lf 16040960235) (lf 3162419))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 97318390276241) (lf 14228455508) (lf 97318390276241) (lf 97318390276241)) (node (lf 581655) (lf 140753461166140) (lf 581655) (lf 581655)) (lf 132506789224625)) (node (node (lf 113810124955783) (lf 13423108168) (lf 113810124955783) (lf 113810124955783)) (node (lf 136901614297241) (lf 131954818023496) (lf 136901614297241) (lf 136901614297241)) (lf 6241820749) (lf 9445854497302812229816)) (node (node (lf 1302559) (lf 113261241565262) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 1004399483456716814) (lf 15503794375) (lf 15503794375)) (lf 7449944167) (lf 3326217)) (node (node (lf 128104984289417) (lf 105563317338136) (lf 128104984289417) (lf 128104984289417)) (node (lf 12322920481182758551622) (lf 140753864745076) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 139104396091627) (lf 3440961))) (node (node (node (lf 40133852209157) (lf 86871082557470) (lf 40133852209157) (lf 40133852209157)) (node (lf 16443187379) (lf 13825835086) (lf 16443187379) (lf 16443187379)) (lf 5973385289) (lf 68727597867109)) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (lf 1843297) (lf 14020088513050675347516)) (node (node (lf 1008911880251703440) (lf 16644178040) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 99135164195684672269221896) (lf 1071979317867429924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 66527500755017) (lf 3375385)) (node (node (lf 97318390292645) (lf 7822347312344609701912) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 7674728314962298044424) (lf 62128917192783) (lf 62128917192783)) (lf 8855504637150434525356) (lf 3375445))) (node (node (node (lf 7379454317793297612932) (lf 10200834072) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34638441930791) (lf 1008919577772163150) (lf 34638441930791) (lf 34638441930791)) (lf 14564270233) (lf 16712114389)) (node (node (lf 3691192343) (lf 900803498022076440) (lf 3691192343) (lf 3691192343)) (node (lf 12953526449) (lf 8855365009061525962828) (lf 12953526449) (lf 12953526449)) (lf 106994141370981130044981282) (lf 210014640652350)) (node (node (lf 11611185285) (lf 954876380364570702) (lf 11611185285) (lf 11611185285)) (node (lf 8560226109437932765320) (lf 1004407182319927344) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835899561) (lf 3162407)) (node (node (lf 16040583345) (lf 9297978755151535980574) (lf 16040583345) (lf 16040583345)) (node (lf 114912724066449) (lf 7010591488410552565774) (lf 114912724066449) (lf 114912724066449)) (lf 16175194343) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p22957 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f41318bd080032f240b181d10a2a2f540b4800104fe2f740038be1036614c40c1801b178207c40ff8bcb17ca16640458097039e0a0664e8740800f074428a8bd504fe2f745ec81630a86001c36b86d917c62fa429b86370bba164c2d28bcb03fa2f0c0468c790f021c943c581ce800f074428a8bd50a861aa428c83b9178a001c2b58347070a19b4416872103a214545ea86a90a320ee45e28543000e15ac1a383850cda20cc39587cb0ace0a0c140827f0cb20bec1d2835717bd0e96186803b0a7a0cc21abc3b9178a0d1c1c281d10a2a2f5435485190cb22c445898309062600b41ab83490642110c3f287e70e6e1ccc3f78857086612dc2f28be3074a13845428be90e062a022f2c7fd0c0a150c28c81630a6e177c2c984ff0c9a1bea25bc1d1150510ce21a8433096e133c262847509c62c0a17dc3b9178a0e6417d8bdf061200b419042fb83a214545ea827f17ba0ee4589830d007614f419984cd086211d4238860517d20bec38d4385883e10845ef82ad861a00ec29e8332800f074428a83b9178a201c40487210e4a1dfc3ab87b117b22f0416a802517aa150c0b182a501d2001c0c540019792058c1dc8bc503a214545ea85e503662f8428c86a90a86000420f842117be0c3401d853d06660d1c2b5863d100d00065e485e503662f842a181d10a2a2f5435485190cb20ee45e28b130f8a2f7c186803b0a7a00042b3856b0c0a0d1c1998331099a10c423a8471070a0ab43d68725105e19b436b8be906061c721c2c60517922f842a18bd50d5214640b182e917d21c7436b8a7d0cd900060b1880710121c84392877f0eae0e140008c9e8f8b17940d98be10a86074428a8bd50d5214640b183b9178a00b43e286050ace201c40487210e4a1dfc3ab8385193f001c07547c587722f1401685e503662f842a181d10a2a2f5435481630c7a1f1264bc47508651f1618485190f8a201c41683210ace19b41cc85b30dae32822f2c3b9178a074428a8bd519062f7c1848525005a10842f28be10d52150c64b866d0dae327c3bf87210f8a201c1908567073218142d98ca18bc22f8a64fc5430ebb058c0c4472f8e5e1d7264bc54302c629f6416863d8e421dfc0c445e587722f140e88c8317be10842928c9717a219640b485310306003c5e0863d14ea29f464f8bcb0dae022c2f28399191d29d65e08bdf16262f8c1d983a714ea134421a4c9f83a2320c5ef83b9178a10842988c9717a205a40c18bc10c7a003c292816314fa2f2c0458c8f0732177c28385930b121a9433681cf105a3276422878894fb16940ee463d97b22f045ef86590c6618f45f183b30db20e9c53e8a7509a21bda64bc16307722f140e8851517aa0374327827d04a21e7c39087c5105a325c6418bdf0612149401684210cd20c7c35286a9068e2f845f4863d0b1d325e0e8851517aa09f40b1864f07722f1406e82510f421c943c081b317c2150c0c443b983a214545ea8169006e0ee45f185370306068c0d9826104da2f245f08bd117ce058c2a1827d0c9e06241278c918f0229ee42387a094ab07dc5ee4a2782ce001c01f825104f206821dccbc1006e074428a8bd504c209b45ec8bd117ce1b640b3864f0a3e0ee464181a303662f245f0827d0d52199c41687210efe1e7c1c2800704a10ee65f38bd10b5e074428a8bd502d22f7c1d983a70772060c0d181b317922f8413e86a914aa29ec34f829d089a1b021dcc1d102fa289a1d9c3b9093a0eca63ecc6f0279074663e8bdf0a7a07945f18bd91782077c5e5817f0116165c6488bc503a22f441318be70a3e2f9c36c8bc5004a022c2cb8b13192e16ec64dc09f1933205c3a4c7ed0e91325e186839906620cd464ac4731927134421841d1804a0c34045816501ba07443c487210e821d5404f80eb0732107c19a4c918b2e0594133826104da2f545e88be70a3e1b6432781d10f121e3439087290f5e20b43d182d10cce0a9c1274c7d9782077c5e5808b03ca2f8c2cb8165074e00a40e887890e4231f2647c029061209841318bc517ce108404f8321191b1d14645c8370f9114560d78c8317be145400d8037178a096c1348bd117ce059c06e864f084232260758c850ea9321e045809e8a2b06bc6418bdf02d2060c133825b04d2145429b8bc517a22f9c5ec8be301ba10840b3864f0db219ac4168c858e421e7c1294c8382d200ec29e81829903204c63fc8370eed16b62d6809303b931f63a0809e90031ca440084fe98f716e43c48845102117862f085030bc931e60b28047031531de429876892d325a463b83e307aa260a4b4cc7712de0f644b449a1854e0aac4d04c7792ea25e41ee896698eb010c2a1818a8d1305fc07b82768b2304dc04984b48a5b194c29686888b1f1644280858e98c3136c630437386e60d9422d4b2996522cac22d45a98b52180a1c2c54303190dfe1c2844906fd31ce186842b0a720cd22d4c5a90b4e12d2638c47f025531be09a8137003131b63f8856f909a1f822b6c56f09de15b2635c84d0fe131a61ca83d098cf110437d4c6589b60cf41c683e90795318e26c83f118c30cf41e74c5f8ed2214c3af4c5d8df6316e3b787f910b5174e2e185d30a2517162e285d50a25316623782a90d59315e16c8c5298ab117425c84e498a704140a14c5197ca2f8c3058bce989f11a42704c4d82ca0732625c16102e9) (ReplayFast.packedGroup 6 0x6dc5f0854309ea2f2c0b281cd039613f4002800903163244129483382ca1dfc3c4818b000a073a418c8470e850bee5ec8bd500022f3c17884f51796059417d48058f1a193463c47358db22f8a38fc71f001513d60008bcf09ea2f5439a82f117b11cd64028bdd0e6a058c4028bdd09ea2f540008bcf041608245e183b90efe1c843c987af044a18144188c50900b13d45ea88330e421dfc4028737179120165148205000e06a45f0880500022f3c06d8943040e18345f24a29900a0004514808f01b624e2514c8330e421dfc514880502d20772514c4f517aa001c00085a50b562f9432181a91792058c13f8547031120ce3c988329063001c0be88050b4a177436b8830906700041118bce90630b445ec482f82c609f4127480582f2001a1dcc737008e2f741dc818a8f3f1dfc422879304451c8e391800a89eb1e7c27a47c98a6e17723e2c7590f4320dc3d9479f8f3e001c0d28bc902c609a41338be7178a193c06e82528f3f001c0d28bc9036e2f842a187a10e4a1e040b1818903160a140238bdd0ecf08245e143b98a8e0ee239bc16304fe06240c38547008e2f941068bc28e6b080c5e445bb905e211c4044335896e08a2190c3090a4a108419040078e6e2f9c0038bd50b760cd401b8bc50e6e2f9c01d8bdf0842006c0038bd504b62f440b380dd19111ca6422879e8ddf048c2dec7350ecd0cd639b8be7000e2f5419a85bb8c9e13d219ac00717aa0cd427ac25b17a10cd627a8bc502ce092c06e8c8506690ee61058be486cb12bc1da43358e6e2f9c5ec83b917c61b6428f84f5178a2044416866b083e10845ef830d0a7a0cd41cc83650b76165c5e543b989ea2f140038bd50e6e2f9c0b485370306078c12d8bcb17a2059432780dd04a60ee43d188370f1913d6003826717a9015e377849f0ded001e39b8be702d22c4c58a8bc10b7a14dc00384f109e613d428c852517c22f7c64181e31796022c0e787890f1a1c8439487410f46015c5e2826117a2093c5f4827904fa18bc02a8bc880af2f040458025012d001e2de873717ce2c4c5f487c5007600dc5ef8bc50842015c5f0862f16261cdc5f387c5006e2f1401d8bdf0842001c36b85bd006e00ec0bf8a290bc2133421a4057806e00ec354817f100901562a881a10b12015402b86b70d66116a3e2cbc10b7a28ac0f18bcb02ca2f640008bcf05e20a0a395c7890e421f12003c5bd0a6e2f040008bcf17b20bc439b8be7000e1f2451581e304c22f2c5e281650116009416a87af0f661ed439087290e561e244188747039e027c27e83990cd6107c2108bdf102b0c3419a47c98b7a00045e78bd905e21cdc5f3801b007600dc5ef8bc50612108416a87b30e521f24418831f0cda0d1c35286a917c22fa4317858e800f0a8c39b8bd1000e28ac01b8272800f059c2de8001179e2f6417881e3000e2f2a2dec83300760c340008bcf17b20bc439b8be717c61b6451781810a3e16f41cc8335074a107c239881504c22f443278a2d0cd520565898c928b7b00045e78bd905e21cdc5f38be30db228bc0c0851f05aa1ecc3da87290e5620c440a85bb0b7a13f45424365861a1cdc5f38bd917c61b6428f8001179e05a45898b150b7616f42c986050c2631445f0854b0a2616242c5869b06ca195c2578603041a0f2a419c001179e2f64178873717ce2f8c36c8a2f0302147c5e08bdf061200a41d38a75178a09845e8864f10660c741a38b030e5620542de86050c2631445f0854b0b152c0e5f1873717ce00045e78bd905e21b643da82d090671cdc5f38bd917c61b6428f8001179e1f243e587290e56204c41985bd150b199c302861318a21a945f0854b0b112a0e3e58a81903e20ca53ac3a700520c2436c851f08420b541908c8b0f6528be39b8be7190628ac5ef8037178a108453a40078772001c1684a2d90621ca43d982d4945700045e78bd905e21cdc5f38169030614c429b8be117c6184c36c8a2b144a28bc3848648900b28a464b8a2c8e6f2f64402853b0002288c0f1873700022f3c1348bd505e20b3c3d88a7d8e4a1e541124a558e8620664238794900b2f2c0b28001179e2f641dc878904d21c845ea87af05e20b3a3e2c741012d1eb65f2821517851e0e39888188eaf21143bf473797c62f3c302861318a22f845f4854b0d6a1622399c18b008e2f0a38ec62117d1193639487828c7b13fc39888048bcb165c0e6456b8bb614562d085a3096912de3bf88450f25067e2898019033e144c00c86a30867044c14f43b997820d5e04581ca83a3211c3c540018002295400081d102ca0d5a0e8c1d1000214545ea8bc117b20bac0f7828317950e161c2879e86af07bc5e5400180022f62126c0dd049900060e88bc900022f741ab8bcb0a2a2f54175827f02c607d40f98be51786151c023818f0efe0e1639087af059d0d5e0e8851517aa00045ee82eb1792058c17dcbc10507022c16781cb000f32743d740019792058c1dc8bc503a214545ea800717c607c45e58001003600ec5e08bdf011614841d38c8f013e2f443a080dd04fa1c843cf824c800300045f3853b1792058c1dc8bc503a214545ea8169030606cc1318be117a2150c06e827d049a1e8439287810311001e5e4800117ce2fa429d816303a214545ea86370dd617742c9859f0b4a2f945e5854703fa2f0c0468047039e1e2c3928781031e)) (q (ReplayFast.packedGroup 6 0x1a142184cb9871a103a3b3c1430ece0bda65bc68d0d5932d635586f90c0e1b72659c56f107532c623386e1897a1b8264ac417192932be208831508451e9e42987a6995b20ec3564ca7823e329c3af4cab945a20e2654c3390fcb214c3f284429927105c6494ca790a61da44288c53194b12545124ca1907e3282202c4d9080a11e42764ca38c1a1aba650c7f309c91f7641287dc993f13542e68c9788060ed2647c685099e1bc25ecc2df17b1322637d8a2f09c932162b286ae89c311941f384e098e715442c545798ae215e4635c6d10de1317e21e836098a31a7c35f4be98d922892376c4c7080213b22bcc5790dda144a5f3c43f02391bb62df86d30dd92f663648b1397b2314a3fbc4cf08611f0e3de87c110a61fe43b487f71626050a3b8c94301fa1fec0a187c30ee12f9614587a9907e1ea25f1c11f17c31fcc3b1c83f0ec52f7e34e869b0a252f762658bc697b3316c51247778eee050a5eac7bd0f82214c3fc87690fee050c5e7c48909c9206616d881914551d963b2885096072c0c3b440838106050a5e5c417099a10c25e4c4d502792f1e20b8430978b13541f7838d07610e1e1c383b6885b105c2164bc38ff21fda5e0c0f308612c5615a86be8107317c08f40818102003404146c58a9614ac3624b1388761392588c6730cfa144a581c8530fdd2a1627287ef14fb214c3b488510f411d8623184110ec129d63648c55144a28be3f78a2d90a62142515c69705b61bea514c7ef18a9289634b82df0df5250e23484e4906b1bec40cc85110a61ef417947e18fe213923e8c84d10951f363f0884d0fa11ebe208845d084e1eb66368c548ec3109c08f87e1109a1d823d0cc6702851b8637084e50f1731ac425476f8ff21dba3c4c6ad0eff1fdc3fc88408eef0bcc3b3c7690ecb214c3de41758d921b82017c02f02e91d0e2668323085d155e155846f024515562ab855508b51c960eb85128bcb21043fc87648b6f1e2c423879504450ee6295858882ef211c3a1873082e305842f2405580022f1c0b0805517aa05c43b988450efe1c945e4817717ba16dc5e5820907722f0a2dbc17717ba1c945e481710ee621140008bc70b6e1d9c3d6472582ee2f740b88773108a1e240008bc702c2080c108820f106a2f2a0bbc1710eea211c3ca805517aa05dc5e782ef044513f611188190ee9024604884b482ef05dc0f88bcb00022f1c0fb81fd0f9a2f220c7c7a10eed05de4a18bdd02ee01545ea818f17b20bac512418f80022f1c0b0818f17961ebc5e484fd0e491ebe0c78bcb00022f1c0b081ab17c214740fd87af17c9250e1818be8831f05c43b988450efe063a399c6330a5615440d58588831f01543998bd482ef01545ea8001178e05840c781771795063e02a8bd500022f1c4a1818f1791250e0008bc702c207e45e1808d03961e2427ec84509fa2f0241acbe51786202e2cc81ce82e300045e3816102e1063e0c781fd0f9b2f0c3b3c04702c21d9c0c584ef09ee05cc38e81ce8ecf05843bf8781108a211c3b9878b02e613c40e7418f80022f1c0b08bdd04fe063c422877302e31d9c0b847b5903e1ed20e7c08d039d1cde34f847d0b0e1b020bbc1e117c62f04291802702ee1dcc422877f0e6707bc0f88bc90e6e2f72390c4d70de1063e3bf8789031d1c7664e877284bf1fb43e641cd8eae1dca0c7c1cd039613dc002818e80ab00045e3816104be2f9c293825d178a00ac0bb8773108a1e2402a871d1791015602a81fb03de2f944198bca8e3b09745e28001178e058412f8be70a4e00ac0bb8773108a1dfc02a871d0e42151c0fa8be48e4300045e3816103e61cca38ec001178e058438e41ad86820062047c30908420c7a02ac08f0e422f3c047829302de2c4c58a820704062f945ee8bd910161814628860d17c22fa429581ad00a91ebe2cc81cd0f1a20dc3bb81728e432f2c3d78773108a1e24390808d1786084c5f288338b323132405c7af05da29f43ba472180021c845e3408f811e21143b987af80022f1c39a825f17cd1d9e0008bc7004e2f0239ac1610a4e05ca047cbc902de00045e381610efe097412f8bc517ce023c38ec725179516de2a385991065023e0008bc702c22f6401581710eee20dc4098527011e16ac2d287350b6d023e0008bc702c22f3c5ec802b02e21ddc41b87b30e8a1dd4423879517821cc45e1808f03ba1d9c0f6820d17ba2f941768547044a062c306800517c214ac38e45b797c62f9462885950b6d1d9e0008bc700561d9c398c087012d1c963c4877f039a072c27b800503151c860b081ca8e3b00045e3802b04122f745e08bd905da0b5404f82250dae0e6430285da8d8b187c2c544fd8ee600045e384f5804e06de0b08170834b009c0c4c1610a3a05da003c03918e50006003817917b213d45e581b70b2e2f8c29b859917ca164c27e84f1000e06240d48be1034a2f540008bcf05e21c742ee8be90dae1bac1688be70f721aa4333873110691af635e844b0d8906de0db8bd885f71e5c142c837101506de003817d00022f3c0c481a517aa0bc40d48be109ea2f2c0b281cd0f121c843c987af044a0b44302860d0c261b5c5f28be30b3e17720c4c2fb04b62f445e4800709ea2f2c0b2800105f606dc5f0854312861e2c392878103120a145ee8c7917861e243908793179e08545f2860d044d250e5e4800705f6) (q (ReplayFast.packedGroup 6 0x317e62f811b0d6136560cd80189a3309dc0bd8d189b271eac3d4876f194b215c6524d918322070a6c7c17d038536360c981c09b171dfc62c4cb58d921a3465a4d89991a0c726c3c12d027936163f987630fde1e9c07f811f0246038c02d8273038e092c0c2828c9b0708cc1824d8194b235fe0ac89389afb0b841824d7b8b061af26bcc535066135de0828be90d2e110c42b4d7586260eda6b1cd63028135ce40087b2909b2f0c27244cd899a2f2c2178659062621326b8c4b1076935be29c83329adb0ce44224d6b897211741f083151a2d1f863f08426817b0ccc29a83b4816f052405b80bd003135a62bf851298bf1f4c3f68c5e9acf14f440a452d84de14b413b4d658fba1fd26b1c43f078135861eb88449abf17c41e283c3087e124c0a04d5d8b3e177a6adc04f0385356616b84329aaf12bc37a4ce99966109a5f3cce90db90d8e1b1836108422f9a6aac4d71aa703e409e4d5183321a8c2ac4d4f806a01ea6a6c67b0d79352e025807a9a8b1b243468d449a93215c07f84429a8f1b4c25a4cc98cb233226a2c5f10df1350e1c785129a831a8412b86569a7f124437c4ccb98ee28b4652cca5199517e62388cba8727144c1c985f9079134c62fc85129a531b243e6c68d0df104363e6842281c3043407045e59a62179462c4a2585be34a45124d3d8d1a1bea69dc3130765337e32c8cde99ab0aa466a4d39867a0f2a69bc473197534d618a8d1c9a670e441d84d3181fe0aa40914d2f8d1a3222696c3390781159e2b387e7101134ae01a832e98bf19842b28c5e8fff044c3ff4d2990b61dbc0a34d2788f61c342764d25825a33ca691c8150a6a14e437a4d218d921b7268fc6590de9347625c866118aa31b663684229a3710943f0c56f0fc1346626a8c7c944f289c1114d17884a15bc3f884e29a2b1a34689c6c90df5344604a80189a1f156c36040e184aa0382686c539066132b61c683c88ec3118c33084c1084e1d842b78441195920ee3478463082219842608c59107220ec3f2856f0696108a685c389078134262718c6d084d207e40f84349a0f1cb43f4405580aa00041384d058d5e0d443f24433832e10ca426c84d0d55340e1d786f49a03196462c48478fda211c35883130cb210d267fc71f0ea933f63308c5899f719340c64a278c7a1e72429c77f09d1213621e835c8d63159435848478fa61fb42b2835d087a1aba422c389077d20fe01c8330907b0c4c41bc3590be20e1a415c12f19c520a63a480a0903f0e9413b481b8bce0f3a407c05108b5200e11d86428fff043400c45798e0215e23fcc16b144d0a0e0b282828f5f12e43d7402f8a5200ba0e7c163039d09360b3824c86af05941ab418782c6061a128c16704a1093e0b3824e84a7059c129418b82c6062a0e5c1650395074e0b281d2863b0c2418e431f86120c7a0b9c16102e5109e20884268847104421147d58ff21f52005c83700151d6641b87588e7720dc39d47e7908e1f9a391c8470e451f1e42387c68f63211c3d84775908e1dd2221c83f08851fb641f883c8e4f213439347d7909a1f5a3f5c8530fd5125e42984968f771eec40747cf8f761f3a3a9c7ed0ea51cf63f6873c8eb7207c3ad44ff908a13fa38fc8450e3d1ff6422881a8e9b21143a64651905619423f5c8290ca113fe3fe84fe8fd3200c27f47e78ffe13fa24bc7e9092d1c9e3f5849688871f9c221400b8e4e002a67cc543031b058c0c64c598d1e3162190c02d0641202e0b2880a8e6f0af439b4c6989b631a2196c30d06590cce18683328caf106c32b40e1883a03820c1c169030506860b581a089db13642764435882e10d2217c417085d0e5e1888396865f0c341974331861a0cc21e5c4db079507760b681dc879b136c1e643c989b60f221e7c4db079d0f4626d83d097a301545e8425982de09622d6c16d0b5933de08882e5029313740a4457989ae19ec2bc86bc886311d42184cf589ae11f433d86bf0d7a1bc434e857d0da510c6268841701f210c2679c0e3027933c618a835e99df050424983c099db0e241d444318cfe10c2627c46902462f846274cc588d21bbc62a47fb871a0ed2377c6ef0ff51bde38084d70cf6331437886f70da533ae65586ac9977134420b80f919751bde2e486830ded0db61b6845a99d31f8c42746ed89b21bb2673c5310b15339609185e50d5d338e07e814299a70f6c6694ce18cf61afa3b2c76505ed337e0718bc68da71b4c368851299bb128466dc4b30de91f4e41f87d2904b13244124b1587aa29da428c85310a21bea3d1c8370f452a1634f867b162910ee542843b0872317266cc67b05961af266bc41d08b50e1e30c83bf0b5e0e1a66ac68f0d5d212e23b884a884b10442124ca1994220f2669c33906c11da63b4885310721aba3fbc4750fed334618a835c998f09c466382728e5b002c3f6872c90971a144254ccf81fa047a666c62f0de9332e16f8c52999310440718426998f00dc0c147e38ff21f8a3ecc8530fb1209638384048fef105c3fb4743882e1d0a411c8251045116622684590d7d331634e85710d751fde33c87f697831ef417b484b882e133c5e042998532212a65fc46f197d32ce65986ac99871c2411c8304991312f43648c889983125437d4cbf823e17943564299909a20ea14bc29708b20a6262fcc5f0d55317662e8142997b104433084269977) (ReplayFast.packedGroup 6 0xb9c51884a7093204f4078826713460a945ca4d1182f2229c0bf8169094e128c2288453093204f4077826704c20a6c14e8e390406066c6884afd89ba2bf271cc45108a61374173820f053938de16f8a009c6b010c5974b2d89ba0b9c1018279165a2d92719c6c10e2d38c617381f7053938be3ba8795044d023604681d29c5b010c0c64e2b894a136424c87190e3619ec37a4e1d96d2080c5d14b9385da0bbc5c94b6b8b32074a59bc605044d2cc6306853f0ad12c1e30782268e3b0014032424f8e3a088470e824f03da2c1c30282270f2e31fc0154b07964e113c22884d908a613742238b0702e61dd43ca8b3904460ba417682f10e362ca459282b505cd2c1e26c851d0a4e2cc459b8b390d6a1bac389471d889e11442298447160e2c8438e81f116511c7670e8b21160e1c740158773193a1d5c58f85991016074c0028b2f16d607f40fb8b3c96d72d1c0fc8b6a9c531dcc3ab82090406082c59f8b651712388e0238b2e9c43013c00c4b2d8eba061c2a380471712083459f4b2385be251a58cc4dd164627d2583ce23164100ae0b0802f036e05cc010802b0a3a149c5988b2d160e2c647108b369c471374115822d15fb2bf451b4e218856380270fc047031538761278b1a9c33152c26d859f0c3e180a25bc005096d2cce326818a8d7313641788b5516c21ae4317871a965f151c0c54b2b8b8e144a58ec2b11b212bf616e89f48db7011c2a1818a84b7011c705424f82f21364520824f1c32078c0bc8b330db62bf412d8afd160e249c0678b1700822cac101820b163a2cd42a3860b1c152cae26e89f508a2114c59582dd05be28dc51882af05352c8e16f8a3095fb035449346db89b628f42518499165e0ed470e424f82f21374127805b1c4a038c0938e1f13ea268c07e8469023a1d8c3f980f918aa28fa127ce21164205e422884dd088e2c9c0f48e23166e1b6c7148b2505e238941308b231c3e193c4fa8a4705a228dc3d98afd0f46291467f824e9c532cdc0bc818102fe1264223826716322f1c51f8a470842176440a8b2c8db7129c24c86db1c4f099c09e46db964e388c59b86db08a6111c59282f11c4e03c40954e279672114422984dd1c4a098470f89f5134628dc23482fd19be0a6c5184e25894e126409e4e23960e114c223826904da04ac5928b190236268a710c179094e12640f28b33164e388452386d913562cda710c4a7094a126437a89ab84da04f212dcb2716662c1c25284530932111c130826304b62c6437a8b37025626ac5924e1f89b2290270ec3d7147526ae36c811b1355366622e8d989c37012c0624e1983be2c8238ec44f08a2114c2238b21166a07fc59441d183a2088a144c71d03a50a1e1448441050d385e0148c8d863a323404c4e158042312a640c5231c2632042dc4e1181163842709c027189538462cc822703a307440e94e0d808e3832707c22714aa026a706c5431c17089c25bc4b70315382627784f70b71381e03287cf0e7d2bfe04581d295fb1c146704af995fa2be41ed8afe95ef0f941ef83e715ed2bf61eb83e115f938162cf85da824b032c2074031809a04940184e0388ea133c33c842c8bfb17f41a183c89a8f134c6a34e0186ee14bc01a83328d7714ac29986ba9bdb11946f64d6588ca13a242cc3df0be2216437c8439087a138c6b283be90b3216442d87dd17860efc21b84e29bff15fc3604331806a14bc1bb83309bfb169429b81e30bbd37ee06a83b09bf303cc2174df790461fd26fac5350a72015a018c03100fd37ce13b80df81be09626f8c2c1047a0c12684c45d1a1136f66de86ae88af3754625410f88ce1392085c48509c502e622b810b021e02e41e54def8976138a6dbc4bb07ca138a05fc0bf017302e400c4da38c920f1c3204cff820a1a3c23382df1b6e337e6d184e4990b007c6718147091e04c40978041088603ac1858cfe90a71fb43b18cde8abf119c1f38853190910562af84149bdb12f42714deb88de047a66fc46f19be31626f4c491077d337e66f811e9bcf17143794de58d921ab465586f88fd30e5400c474388e61d0a397c0ad01620062245c06f00d2006220ac3e1097a11a4627811f003e0d441ac87e5091610541d485b10fd21cbc0754de38f761df2581cb0318a537861a280b30795377e4e583e507be270c4e28bc511f9374e03a8dd29bbb1a5c64447e189721f826edc69705151e263c484e49bb315a4032873d1019375e1e3840c99671984659842299d31a3c6744dd598fe1d126e9c585080e0dfa6e8c5cf03d937262338dc8810703f40414dcf807220526e6c5f11389372e24384e4945f28bc2714dc988c211bc4f24dc7897e109a6e2c54f0a9a116a580cdc5079527a64f484691601371610a83c89b8703fc08f4dc1862a1092675c6c919d61bea6dfc6ad1b7b1dfc2714dbb88de1fb43b186af0882047a6dcc08d039536de244848718b936d611e81ec99d3118433084c119d12f9634b8be510ad07460e887949b670b640828bd505e536c61ff80da9b5f0a5c13081c09b17362c2724dad8f0616e22b8c5710d7936ae33086ac9b0711f42c0837a856f0adc6c147c98b4a1f226d4c2af1b4f0b846614da598aa368e66587ee9b430fb41e64d9f8ad20a143d94cfd99fa1dfc62a4d9d86260ec26cdc2c50609366625c84e296072c0c62a4d978aee1b4a2f2c6610bc9)))) (q (q (ReplayFast.packedGroup 6 0xba472080df094e12641788a7b175618d406a80331752060c03a813d11ce09b41998baf174a2c3628c83a106a6385a31ace4108a2136422380db1c4a18d413686c10e3529ee00d82f1014614341be82650a6e05a417480df05aa18bc5cf8e43175e2d3458780411c4a09846638b8f0352193c5b48b2f105f1e0453d882e8037028c286837d04ca14dc4d582e91c82037c26c801b16420b543178b9f0e362d344d580870146037c06d8b0d0082288c26d84d90352161c5b38409165e0e64592c7811062026a590cb7b0a6e028c22884d9088e2e7459080db0c6a1c6c72186c0964303540198b9b0306185c0d38e0d16cd006e72080df003600740148183161a2e5c03a88e7066518ee1be89ab0c762c845aa463b86fa26ac31d8b571643009c57984f48c77021c1788b53004e2d2427a426585d218ec13249ab964a2c841788b268c7738ac72080df135618ec29880db169b06e45a649ab894e12644d584a508a2136424c84470dea38ca5a6c033030509961748b4d1c56037c25384a509b2137424c82e714462c742c1813d0e2e099437a4b4d85d2037c228845309ba0b9c14e819114450df628680a305d22d345b68e4101b2034c25384a5089e114426c84530932111c0b7813d01ee03bc13286f50c6e1c6c36081f700b214ac25384a3089e111c0f88235012a0064284830d06fa162a5a6c2e909b22d3438c4b6d88a2114c26e8e30969b0ba411d8e408a1b2c642868b4c96b70b745024b4d96322cf65bf8b9505e22e8a58cc2e916323902596c73d0ef52c6606f82351445141e28385de95fb09245114af39baa1cc2540c9c714ea265a3cfc3890d922162293c527004e021c3bccb491895154e0638e4085ab38643138e2a834315440d0429597422ed2148c1d51b290a0e26e8e0b1c6e382c54542558f1a151c0238cfa849f165c0e9421981fa33920e8c2d5012e1d243db41cd8b2a16e206fc0df05d2093c11681cd03a208641418b6e8433093c06f822d039a079c0f481790ef2154c0c0817f02d20ba4228845304461e4c64e82910f3e249c05680b1052a141c285859f003208640d0825505351e7e1118793193a1e7a148c2910f3f0d5c5b9455389b6085c10e859f0aa6180c310830505a3129c24c8e2683a31de412780df045a07340f38179030205fc0b482e916fa2e8c5b882910116129c25181d1124e164c16882948ef3037c17e8bb5049e037c0e682e905060bf45bb42d1815a02520e6c0df045a0ba412781cd150205e416882090406082c3cf8b53167e2d943bc8b8885a30b445bf4a81839a037c116824f15022bcc5a98b7f1c5213d2579c2e90f3e0b461688b588f3f0ba4104820304160bf43cf4af198fe13d2540c1cd01be08b417481e315020824101820b05fa2e343cfcbbd169a2db43cf8e2295032edc5d184a7094a126409e826d0dea2ee436c8a4691cf129c24c8d52839b07540eb80df045a073454088e703d92a0606f822d05ae0734148830503ae05b422884d908a6111c58c88a705360a7c12b819d0b8a144c29985cb0a561b0438948e782da037c0bf818105220a5616b845108a62c64453829b04aa095c0cf4291855e2c620e6c1d501be08b4174817905820a440e68b5304461e543d882cf16ad0a4626d84dd040a07040638e1a839b093c06f822d05d213d43ba87950ef61d24013873104462cfa0c7c3470811037e06f81cd0456063c28682b11c15073657e818f045e39020c7c0df031e344412784dd03ce0a541738203041608241488b9f11ce07341788b57168a1de470e41cd96a62cb40e684f491cf2d545a18b670ef313d40e68e22852b037c0c784a709322dfc5d182f1052a2e52286cb9316fa0bac5bd40df946e063c0b78d11049e129c2518499045607b40f381d51c8213f409e80f701de03e406f81c303823864063807500d2380400c8dfb167a239446f88e1062a2d6a06fc16f0322064c06f850d003113f62538499052b097409e418f852a28dc14a8d11049e390411f81ed03ce16940b6818f09fa136447382c904e22c442bb8195038513f671e84fc831f093c6888e41047e07b42d7829509b2063c36b86c9097a13f471e8719059218bc13881c90cb219fc03a86dd109e2f0c2728c5508ca2ba227ecb8d16c20b4627e84f4831f093c6888e41047e07b414a84db0ef20b440c78af11c7a1bac16482708ef30a54688824f09721de471e818e8ef30b24138867b0cfe2bca168c24f1a22390411f81ed052a063c71e82c904de09c407186590cf6390c33f8af30ba234241eb8aec831f2ed45b082d1031e13d214acd11049e136472082951c7e08bc0f68e0b17222d645bf84f517761de43ba8a810f2a089c3028e430e361c645dc86a50dae149c32786669c1713745aec2dd05b627e214ace41045e3914158824f1a220a525a4cdd5012d0a560f381ed08a2114c57e829516b20a8401384f5040a1dec5a386b98e921cc214ac2950416082459e8b4f16a62d7c59d8547008e382c3068b570d722d7259ec02709ea1dcc3bd87570e92025c3988005167a2cbc5a44e459a221144229829b053a07dc10181e69c83129c24c8e4102792e865d082f11719390e26c86eb0e31390626c84dd01e2057a71fc4dd05cd38f626c87170e3609046e84bad8e92025a5cfcbad17120bc45cf4e3b8d9210ea688c179146e05e457e84dd1a22) (q (ReplayFast.packedGroup 6 0x12ec486891507c2138c3f9890b0fda1aac2ad8010843f05644878239121a1614485417582b22d8408b8175128e23f41cc84d1055e207c32c8b4508ce2d043f787f3145a1fb434682910d560b5c2ad821e80f705fc0f6401189a20abc40f86770d0e05e403d81c30022004c5a98199047b1704289407b847a05e46ad807a82eb045c64a8d3702ea119c25d84e50fde28b414882d70d1a119c32c84bb09ca1fcc3f686ab0ab60abc10fc9270472064458e8263052d038609a80e082eb045c64a86591a6e0d1c23384bb09ca1fc43f987d10fda1a343558a990d921b7428b8174822f129c5048159043e129c47b84bb08ce13943f987ed0fde1a3420889151ad61f1408b811b1a09129e253815912b1129e0ac821f08ce12ec4a382af16d22db44e789c10e12129c5af4b6d8976119c27287ef145a1a345a182d716e52da64778b6c843f2da40ac821e85231a3468a8b43139d087e5b78958843b087c148821c96e7330c4b045858b0a2dc60bc8b1c96db12ec2338b6d09c92dbe11c82af16de35f4384896096df12ec23384e5068e2db6330882f063205d63f987ed0fe21f443f78a2d0d1a1b240ba86ab0df20b3c29f8d9e96d305644a3439b8cc20e6a253c659094e36025b3c2a3060a091c5184b6582f236023e2c46709760f8427187f30ec61f4c5af831506c60d7c354843f189d0e6e3648467097613944178cb10fe20c6c2b7839b197a04bc16787c501d12d8e23384bb19bd2d865a48ab2961f14d46e7439b8fa215bc26184610cc2108c1cd8b0e96bf0f8418a8c6d09c51e26346878896b30f341e8833d081d2d5e5168d1496ab06446d74b5382f236d25a8cb51178d0e6e1cd86dc96a311cc40f4b4f874a10d25a6c16904dd2d2e1f0896e961311dc5844b4982b225725a3c55b038d2d1626b80f90d0a207a5a1c25d0df52d0625d8942967f333c59ecbe112852cee2d78d1e967313ac612481d8fce207259bcc77145a2cda41ac2dd0eee125441a412182f203fc34787ed0f52048462c828b01c61964125827490a303fc65347678d1a0b7417b87670f7a12544284b3785ba2cd669e849519c52ca663b8a2d028a125469e4b2788de0aac357421988de0862590c191045605e458f837916390a6614c86dc963f0ac40bc81c08a0f0ee429585069637131423b8d0d16110e5609b839501292c660b7816b05390d061a08058962f14bc40a498187ca0f644c04b0f882212fc393410d821a0d72586c27704de194c12c4b0b817631a2584c0f319252be605a8af787ea34e253dc659144b132c23880f9178d27a625f8dc0824303fc347846f0fda1d8c3d487eb02420a3c2ad805b030a05e40e249ab8d1a3792477c4651a6923b60828a248d63119435844518b4a114211ec2c10479239e16d8e3690b32bdc57c4843897234220b9c51d02e520ce6e489e8905f117468e47eb88de33523f4c4d5192d104e20987ea8ca3104c32842d18a720b423cac6c91455058626a8d32805f058401746e588ba12e468b45bd8ebe1d8c2de8a2d0f7e210c37f8ca305ed1b7e36482dd087518ee1e783cd068a1fa2270c4e107ce1fd4411861c8c6f0f6c19c83be885f03e421746358e0a17fe33d80568bf70c3418884d508060ec22d3c4d50b4d13761c48858898b134426e442d88e2131421645a7861a0c441db455987fe0ec22a9c1b10305149e1168d7c888311040a1450d8b06071a27ec4fd07ae0f8447644fd91de0f6c47544dd88ee37e2253c5cf00ad1266186830f1b05114e2408a848833120420c830f0d3e042422d445183c2177a11ec179047a0722227c2ab1bd5111e0bc8270815f02bc1ca83ca86fb13045f3842685a310ac19942a18aee35a214ac54b0b4e144a141c6df090e1b92135c55b1639097624384950ee106de2ff85fb0a2504a60c8829c81bf002406f8a5880571564289401b82c631d200ac45d19bd00260158009002a0ba458c801b1c4a2cf409482611c7104a62a980df1446083c0e0401b96862d141788b3e80130054004801b168e00ae06f84dd0055006e06f837d003500ae16e89f680370b4400482e901be113c22884d908a6111c1418b2916b2390401380cd16fe2eec51181b705921dd438d8795166d002625384991c4e0ba400a8009162e2c6c0158209042a1dcc58f8b35193a20ca004c129004e129c24c801b036e1dcc3bd87290e92025c09e84fd001209ac5a08b4b0c9e094a00dc027036e1dcc3ab8c9d04120854107835716c62dd400d8e35161504a659d8209042a083c5a88b5f169e0d5c3c6864d003638d4584401b89b2137409480c702bd005617480df09b2006c14a80150e2e0b245114015852a006c05182e901be129c252845109b2114c24c850d027a09ac12e82670cae1bd42938283056a0a840ce871b02d618dc2df86210b92144c10e801503b9149e227845108a6111c5948bb90a4e2d62286c4dd05ce037c1bec2b114450a5600d84a7093204f41338b611672129c24c829504d604f214ac527177d006e00d8b1905290b561ed8d6484cb14c45a6401b86fa143405182e901be26ac04382650c7605a429b801b14f618d416a862f173e390c7128b8b04c22de4663864f03522d944178e228c6b14dc72080df094e12645c3863501aa00cc5c2818300ea04f4473826d06662e2c5868b8094f7006c051850d06fa099429b89ab010e) (ReplayFast.packedGroup 6 0x16146474d7589aa35d42598bc89aeb0c3437a8cd50bb206646414b6d8bb22f2426a80e31aea1b92353c15912b22db425784b318aa1fc42b784b909aa119c35383d3027a35b626a80e31b3a1092353cc550fe61d8c3f784d5073233cc022c663082203f42338ccf023a1b9435380230fca0d2c0228e0706392db632c84d502b20ba44b086f50bb236021a4c4bd08ce104465e882f0fca00b428d8541069215a418e88098f8e20223d8c7b10f011f763ff829e81c303bc070476d855e2db215bc2e1056d0b461c684d70bb21bcc02b83b507d20b42085c76d18ee1f743f7810b07810b4625984af05a204f26b4c4d506460ec26adc4d51ab5359e26b87210cb2356e21184270626038c6a9cb9107612dbe07c8c8f09662dba69cc34308b534d62ad861896f32de43784d33846a34860c881c091d317ec4744d1d8a6a205268bccff136d246e0718659123534460108d0b8a46312a168c3b700720b42684cb41024134161f384e88107020c6678489167933ee2d784e099cb0ce46b287ef0fb23582426c84d0f8133566a085d30de92df65be89c2998f028c5c54cc3820a0b640a34341832e0d0265fca2d18ee0b7469e849502852b3e2d78a59157f05e411f81ec95732ae41f383db159d2ae655c83df157d329e26a84b118de0cac1d84771897a1dc2652c3d715592cfe25e8b3e994711846d5482d99fe26f205ec0bd076119ae27f882c8b7719ac2dd85689923119c5f387f30fda1fbc3d38c770d1e0a9c16c81050516210462b828f0d5e051c32d812f008e150c1298c91031532865488743151a325e1f38846990b038c6dd4c7582422402636c0a3028931a62948c4a989f0f546b64b3788ce0b7434680fd166e09745e7c7ef179e3172612c46717cd306e19184c485171a3c082828b0f562f0c3b78c1a90832e7441c884118ee2f0c60dcbcf18ad30662e883b497cf12f42724bdd897a119c6df4bc78d1e0a9c16c8105051e1abc17b8e0d028d2efe15382ab13792ef61eb8d0a9757119c1538db2824304840ab8baa97770b7c54542c7858e1b525dcc2f118312ede23084bf08452ebe2e78a58865b14d419642bb821201dc15d8c70975704845d4c15312b52e1608482b302551a0e34186750a25086611b8c1a82432e1410c8120974319343a24b798cb21aaa59ac3e319a12c9e071827687e311e41f884ec90630b7468a48258fa60d7210cc2190ecf056c47e45bd8aca1faa2abc47117b90b360bc82cc835b0c3c0d64219966a2e842ab815b055603f4237868d05ba1d9c5bb85bd124e088432c8deb1272038c0bc821904ea251c1258b788aaf155c0ad882512b9155e0ad85f9055603f409f83990d1a0b7434088390ebe2c9c2ab895d12a6249c383835916f630c462182b105cd1ce64188738974b0aac07e8ba4966b2cd40ad8960966b2cd45d04b21964217825d2c68f05b22e1c3df82f69747029405385b11a0d2dde155846f0d1a0b745bb4b3582b621ac59a4ba182b625425b8c22b16e12c7e1158b1e973f16cc36e4b9d8d1e0a9c3564121824227225cbc6a1036d2e563e28b8785561fb43b187a90fd63164227855705160a3c32780dd172904865cb8b8f14c60aac07e812104421d9a090cb8705562a4c3e2812114812e6e26b813c972f2e3c53182ab01fa1d9c11082ab0d1a08645204b1f83222c7a5cac2531922006a5c9c49f0b092e46258813c971f2e145584b8d8e5a1e1259ac2ab01fa11bc34682dd0d921bec340885710b620e43af876f0d5a155c08f866119091a0663b8a2d1669172634085c90de92e2e1fa8c6097130b745584b8785b22a4a5c2c15d022d2e0618a895296ff00ec6b34b7d862a271a5bdcdf506592de66c982df05152dde356883918ee28b46608ce2843306440bc8b1f163a016c2ad821896eb04d412c46d582f209da282cdf304e1140e28185050da92dce07c8b6f89a204f25b6c4d101f22d425b4c5a503b92d9e0b4816d03cd2d8e16f8a9296af05e40f34b4f8b4a176a48dc0fd197d064e0c981c480f3012c03c490d83ca178240fc4d104d2207a428cb57109234820bac5330a6a10d2008c17516c6004210fc3d71bdd004610f8175055211bc00880e30e130b7c428417580222d8408b870902ea056447d417596c2004408b870902ea0abc6d389ce82eb1c2407c81748e13119c0718b410fe61d8c66787ef145a243448d870905ae097469e470995321c245b3491b81fa119c0718b410fe61d8c08e805b199e0a8c3f78a2d0d1a2d0c16b8239060a1c245aa8a46921b119c0718b410fe215bc25d8cbd121a03e4548490d96821fc42b784670976038c65e80fd0fe61d8c08e805b199e0a8c3f78a2d0d1a2d0c16b80f9147e08e45aa490589a2207e64a8b4e8f8b1dac65244a785521a3c3f687a918b20a2c32c824b04e50e6e1a283d084d709ac355421f82b22412008c011022f05644ad40c181820062008c01116c2045c67f899702b2087a059c345016612c41e5421f88ce087c6f783e11229087e3f987ed18b219643f5855b05521a3c233821f1215045e0088b6119fe045c0ac84670736129c62c865912461c24343c4d70b831bc42c2c4b30279129e25d8ca08737119c25d8d8b0cb2198464a891a843f091c1608d8482eb0e6c4e3411782b223da008c15916c205d410f8117121e08e41cc84d1055e207c32c868d08ce))) (q (ReplayFast.packedGroup 6 0x27aa135c13f09be00440af826b08ce16ec5f38541008916ee09f84df0022057c201804509aa1fbc3f987ed0b76327c2e684af0b85193e2338b37138e347c21145c3945a119c37a86590d1a0b7437f86ab0bce156c40145bb8fde011451688310a832cdc4e74483966e276217ec7ef145a20c2022c04502a600444a842498cb219845848aae816705bc5a640af80da31c2022c23301c2004423384df027e057c12480b3008a31542748d0511c6239457483d307be2bbc5e2838d067a37840578327003101163f987630fe215bc3f78011046604fc26f815f049202cc1cc846705fa15941f38483155e26fc55b84b90a82038c02284268a831fcc3f6860509aa119c26f813d09661336352868d0e362de2241c3e70fe61fb4233834d155e26fc3308c5e85fb1fcc3b187f10ade1fbc0088233027e137c0af8249016618141cc84670d4a0bf45578aa9137e2adc25c83ff1ab6120c0718d6d008a0e341ef8aac89071fc42b784b907fe135426f813d09661c6c6b342fd8fe22abc55483ff05f90d3625e87f10ade119c65e8aae8167119c07c8743069a2f9c2748d0515d60f4c1ef88df11ba355465380b315cd0d363f987d30fda1fbc63b80f90e8613542338aa9117a22e44df856507ce325c07e84cd054628dc2258483156e1a146aa84350966340c1a64483946e0f9c2b287f510461fbc5168acf0c32179c6a28aad085702d41f783fd871a0f32124c13f09be00440af823304920ff462a8aae87fb0044119813f09be057c1248ab30fe215bc09f84df0022057c233840307fa038c55784b905fa109418983b30b9a2ada1fec40309aa2abc17e8ab71722327a17ec4b90ade119c17e424988ce09245f38ab3156e09ae64f84b11aa909264748ab3137e28dc124826a869b04b46538d59028509ae15888b90fe61fb43f780f908ce1a3434082d704d50a2e14582a708ce041416c8bd505ee2eac648868f069a139427484890c2e1da462b434d8d1e04143f787f318ee1e9c3f68147051e1abc16980470a862ccc3d9428b88ce210415382d90516193c0828bd519221a3c1fe84e518aa13a4244848318ae1dac3f684430d5e0d3428c85410b750ff63f787f318ee1e9c3f68bc6846733fc119434987660ed42158d568467251c0a982330022119c529834901c604e407c882d128a25943f887f30ade1d8c22789bd137617643e584b907a634ec212434994a6251c0a9823309aa119c5e4812d07fa29c43798a9512ca1fbc3f887f30fd231dc2b787ed09720d242e186610556356c35883ff151929c626a8467083e1d0c4db8a950fd22f9c6828aa48fd31fa43f949b78d0a174a4b2cc55166e26ea227c0fd089d251623385c305562cfa416c39908ce2a844db8a9f097231543f787f10fe615bc3b18427084a011418983df178a2a723f4c467136a0aac65047cb8bb213545b68843095e347a379c23309aa004435284df0bb22f24259871b0de51a9e18e80e90eb61f2a211c4b90845107620e841b04b108ce67f86a70466251c0a98c9f095e12c42e684d51aaa1bd409e865901c62cdc3d789ba8d4f33fc1fec011151508ce008823307fa054c41689bf0b8732444da43fd827e137c008815f01e2135423386a712ca253c15382d910820a2c32c824b161209d44a285d1179206040bf84b10b860ed41fe83328d4f00444a88c91128d08ce00884df027e04540af868d04650bf63308d5a8467135417e86a7156e119c1198c5515b108ce3f787f318ee1d8c1a48d2504651a9e17e84d501f21d0c55b813d022a2efc07e8467025a12c43f485d106921dac63b87ed0ec61fbc357812309d20d6c538434998ae2a6217ec0fd0c0a0e641a482fd155e324454842fd81f2135409e812d09621dc43f485d105ba2962119c0fd089e333c1548aa280231a9c26f815505d204fc1198605002205644aa823305fa36a40ac8bce90cf33fc4a342fd82aa08cc0ac8cff128e137c174813f0c0a004417e4433871a368217ec0fd0d1a1814233896117ce32243f982d70fda1d8c11c834912b221b44378467055e0bf4493826b83220a5c1358bcb1a32112c219434988ce2f9c3f987ed0fe215bc3f786610691211e3ec8c77092a12446b1434986921aaa119c233169109ae32c826304d51bae1c683e91ad10c0e23385651a0a0f9c3f98c85108d0ade16b8df0846705640aa823311f9030605d80c084670adc0ac895507ca342411986eb0fdd08ce0ac846709d21fcc3f68867124e08cc34686ab0ab60c0c58e486782b2219c119892690cf056432c846709d21fbc34082d70fe61d8c15782fd04ee0c0c49342fd81fa119c071811d00b62d5449342b782aa056447e846705fa2f9c3f78159056e1bae5918680856f0bf40ac86a509be1b5c38982b7124d0bf617e86a782aa056447e42fd8d4e0bf22e1c4d50b85174e26a85d919b62f22181c2e916c90bf60ac8961179e056418189590d0a0bf2181c0fd09aa056423384b918aa1fbc3f88c770d0215bc16b8423084e0c4c0718303124e0adc3758bc90b8712c41db430389aa1614157827304ae05bc26a81590e421bd45e483030bb2170c09681370282077405182170322067443385d28d4f05643538bcf81fa119c3468b2304ba1a045e74d7589123172353c65902b21a9c4b082fd89aa03e421a8bcb089a112c157827302de09dc6ba829f05fa) (q (ReplayFast.packedGroup 6 0x1b1c69e4011807a137c3528011008a03ec0e8813f02be00ac0f5829105ba09ac26b8467097613943f8856f0fae1fbc5168b370d1a34f437f8b290d9a1b3c65f887f110612442f380a3020604045c589c507ae0a4c18d8319057702942fa8d0685272edc59d83a88523119c022803d09be1a9400880fb03a200ac0f584bb09ca1fbc51682910d8e34f416e803c852307ac16e8467097613943f78a2d04d61fc42b787d709ae2cdc69e89c109220f8418a83a90b5e193a135cb37138d07ae59b89c28057135c5b780f91a6e32ec3428b450e3611242258905086a09d4186816f04ae0a4c5c986f50b9216fc310862f0055074601e804503a2054c145894683a30b74233828b03a212ec27287ef0d0226d20e8cb37137100f600880fb008a00f40788b9310962aac0f582b3021222f445c80f109ae0744638806d00e631f20f5ccff15150746557846705a900f607d80450022137c09f815f155600f42598b931aaa038c5578d6b1552074403a8a3683a3137c5558467097613943f784b31aaa2abc3f8856f1726038c212831b062635ac55484110d8e22f445c86d70d4a07ac5b0871b07ca07441fa84dd1559074661c8bfb073a125c09881d083d7101c1bf857b0ae61b4a01ec13f09be00440af80fb09ae011435282bb05220b5c03884d709be1a9415d82d701ee119c55584bb09ca2abc3f987ed0fe215bc0f5826b0e361c8432c8423062600f40bd8a3684d709ac189803b176e196413b82b1146d0b5e2338aab155e0b5635282d515510a46008846709be011455584bb09ca1a9407d82bb155e22f445c87f10ade04fc0af84d705aa2aa416b806b18fa038c1488dc685af0044352846701f6135c26f8045155612ec27282bb155e348c16a8aa9117a22e43f987ed03d604fc0af826b16c21c6c1f287210cb2210c07182d718fa033c0898341146d0b5e1bf855b099909ae203826b06fd0b5625d84df16be0a4632c82910de10aee26b8b6f0d0a0a4638d8baf0de909262bd824884d7156c1358659199a1bc2135c68d0d5507ae0f58d1716821fbc5dd86808287028c40d40fb84d6050c07d80f10a8109ae0088ab7028708cc07d846717ce004407180f9069903ee07d826b02a6273c59b814284d708cc0a1c011156e0aec07d8467002201140a187f10fa2054c13584bd0fe61fb43f78a2d05220b5c16a8aaf105e19844778313196a2aa45b08dd3146d0b5626880110d9212f40228a37046a06441588b51052e196413186dd0b5e07b452c42bb80220114555426b88ce050c3f987630fda1fc43eb87ef15562a2c082868f137e22dc45d82a918b21fac67e86590cbe196c5578c95082a2aa2124c5730a2503ee09f84df0022057c02280fb04d62d8423381430fe21f4455b824915561b2425e8b9e81f709ac07d423388ce0bf45f340fb8022011409f84df02be119c0a187f30fda1fc43e887ef145a1a9426f871708ce2adc12484bd0d921a3437c86dd0d56179c52c85af01f507ae67f8a9a82872f9c27284bb15d903ee2ad82310c8103ce2ec81ea808b0b5407980fb02a60114119801106ce1a9426f871b09aa03c40a186590b81050e1cc8467028631544c489311a0a0aec4b5414385ba1a3423387ef0fe21fcc63b8a2d0ade1fb469e86ab092a050c080832b0aca25721b3c04505aa03cc07d81530466173426a80f106ce19641bac5850de90d9e07885cd09aa119c1b38c5509d20f4c1ba83db0ff625fa1bac96b057624c21b3c2dd0d1a04541cc84670fde1fc43f98c77145a15bc3f68d3d0dfe1aac24a86cd0d9e14fc0a181010656158c4ac87af08460c2401680e90eaa21ac27f432b822a0cac3d78423005a146c353432b95760aec51f42d5808a03ec0a9826b88ce1a3416e8c8912c103ce07d8153008a03cc4258b090cb2306c233868d05ba322413589731a0a2642135c4670d1a0b7464487f30fda1aac5618565132103ce07d884b01f6054c0228233098a0c4c1868b090a72196407984770212119c34682dd191209ac16a84e509d2122424383d307b61bec43d898710b60e342fe876f028a028c21986771a610b56233868d19121fbc3f98c77145a2ca43f687d31a7a1bfc05186ad092a179c1518143086604ac21f805b06be0f6c4c3426b88ce1a3416e8c89183625ca07dc0450022137c09f815f01f609ac16a846706560d9c62a8d0513cd0d9e16e868d0fde28b437f85e7139617c421589c486570b7434684670656139462a84e90912121c4f389d307be1bec4ef885b071a2bdc3b78c6c86570b7434687ef145a2ca437f80a31382272c6328dcc85ab2cdc022426b80221a9426f80fb0e3609ac20b813f09be00440af804508ce2cdc34682dd05aa13942748489090e0f4c37d885b0ede051405183671a0a0f6c447888d13c2136c5e2838d1bc20ca419583cb18de0d0c6a34367808a119c16a84e9166e34dc4ea83df13a20b444d842d585ba1fbc5168d3d0d8e323a135c0fb027e137c008815f008a119c59b868d05ba32244f8826b0dfe216c5e184e91a0a0f7c24186eb13c509ae2f385f10856278a07dc13f09be00440af80450466119c2dd8be718aa09ac2e18c9f0b9a12a4251838d08060ecc23384e5090e122462a85fb166e1a3416e888913be317469e82d501f6216c4e9876f064a0514051823b1b620dd470083670c862e5c22d45c3966e) (ReplayFast.packedGroup 6 0x1f321afc68f01fe1f92183c89b029a21ba004c86f02b62334437814d10de0e1c46a88c70012226c18388f30ac217c41ef830d06ce223c3f788f1092a380c47a430791aa0e1c4378009119e231c44d830707ae12ec27387ef06ce22f2183c50b0a12180c46384850be2236c26f88c707ae0c341878705077e311c62480d508122ff423e83a71a6a0e02004c89b118e23541c3886f083213f427181590011087e2478c528013106446288c1117a12ec232821f0fde1fcc51687d3047617d42f98cdf116a0c1c0048884860f0b74232885d0c0a0c1c5a1869106be016c4538191057a1432271c4190b4e05642fd88eb11be12ec27184e68bf733942ac88e08b4f106444f8ce5113915860ac88e08ab33594271c2d70fdd0a062328c4f0fb20a02242c4bb0f3d0e1e1c388d487170d9c3f7438790de17ec1c3855911810e1e46388cf07be1ca40a98885061a0e1c3ec87ef1bda366446d8e0311910e1e2d385af09aa0ce42f883df05d211a442e830d060e18dc24284e30fde1fd4516882310320e1c30d86910ac20e2a394c729117920662f888188e5317ec2ac88c1157235943f785fb119e231c1b3814d113517be51687948bd70f7c6cc87f30fa61fc43eb84b908ca0ce41c483150e5233921a6c4d5061a0c441a645cb8bb218d22aec45d16bd0e2e1c585eb0bde289a1c5c3db067218dc1c3838b0aba289a2acc30d062213542ac42818fde087a127c09b0502093a2b3c45f0885126623d870d0dd91066203849886bf0ce41ed85cb06be146c2b34009801210623f0c4670fc1172e2328cd2847b172c11e493b83be154a498c59715fd10e65f384391a2518f60b185470c7923be2f886f287870f7c2f883c291d30a9415389b291cb1a3c16c810517291f3619c83dd0be237a43e6481b82b624e233ac67510350cae34f82bd0655238e34f8583057a1b0a46ec0e3089d223e16b8a28911b04146c983c491130b6c66582a517810cae23d870d065521ee1ec85b30d9209ac2f886f3109111560b5816903850e4e22a869b0725043622f831507aa0ce4086486b927a0f8449d44cd80461332429c0f10165212e42583db1629212e53683d714d117265f085c89077167c31285de80cf046c00f8066900f14fc2b4883b100d21163fe85f684a3037412841ab835631ca2a9c0330aa5210e01a8d78908300741d084cc90771d5c00d482d81f22412414c3a112cd2026404856c88ef03fc23b42d785ba0b5a413cb1b065d0f0e1e18d9890431184330868d19d5206e3688d40903334fc31b47e18cc21f82080c67f020117fe2e285fe900b1204165812a900732e41e847eb9b8a162a35ec67b00ae1c8432d8d970d791fa607c8c928f971fb465147c382de05ac14b44cd8a3613322e6c5470b3217320e7c757193a31e427b81ce837b06f42c547c180220482048c5ad0b4a02440ee47918cf60b246bd476f8b2e022c3b4c09f0e870a040e947298752181c1ae4711820e203a387c16b02da086a2a6c66114110dce2a68dc506e60ccc23a858e8d5331043548c3a8df3148c70946f38fb228b4422843d0df11bae2348c888dbf042414d46c787ca139a358c47b0e220b1426486350cf6196c33446ad8b9e1c042ff46a788ce34ba342c3f71a4d19de16481790542070a1e1c3c30fdd0b563de82d50f8628b421c8cc08cdb11ec3818a8481870b9406146698de21af435f854d0da5047e07f82a9023d197e15288188cb719f429586bc8c9f20140e7408f8a4a023a297c52f066502362cb808c8c5f0e7c1aa831c811f10840478a830cd91886210808f150619a2304c377029117f60f182648b7f182c0e640c58c12073203cc0790096052c062427d804616fc032425184fa09422f2c7870f2217360c5800503a517261528dc2829314bc2c640c38222030c099814881d3037407445c397b60d6461b45c1874e32022dfcb2d005d13e62338dbc84a31d5c3948e2d09f209421f6c4d5071a0fb460c45bb8082161600e80648af7146c00d831d0f8e1e021e1c7d9145a0f0a2b1c2dd0d921bf462d8ce28a8319845bb453988de0aac35644378b7220a440b43c58d2e0a3a1dfc821104e1f645e184e709d2121421b83be87870f141e1843d1a7d13fe3f9868d01fe0b6c5c344dd803a145c1d384cd86b20c72262c6611961051616e81448967042434f82bf163105165168c770289128e2f88ab2892b12f4273442388ba108a241c45f13d111de154885286c711b41b1444b81fe20ea21fc4bd0dbd105623085e485730ae46be436785ba17c416b42fd85ba17c417e434d8ba20eda0a3c2dd14f905160a28147092a319a085c7ef02161f64677434197c613a2195c5830d850bf662a87ef05af31dc51686fd0dfe125422042d585ba1ef43e08bd5145a2f0c6e58c66832b06540e342938aea1b0a148cbe1023909ae36486e283d7040c553413f8ebe1d8c63b87f3027d07465e1876f027f250c2448ce2820711a407e82df0d2e337c12e8d74820311d45e540fb88d22cfa02fc05f01ce0472036c0fd028d01162348be6807b1c3c6cd402b81ee04f2008c03d01f6135c02281d10022054c0788109056602cc0158c7100da01cc4378c7c8057212c4aa8467097613943f8856f0fae1fbc4ac802b07c2254a015c2dd145a34f4363849117020a4a008c03d008a119c0f584bb09ca1fbc51682dd0022))))) (q (q (q (ReplayFast.packedGroup 6 0x30ca261c4c309db19b44b244c38cda0e5a10ac093042a09ac18b84b50986056c4af868d065a03f415588348987056c4b18121155512d60ad89108843301c27a8bf8872f0b9c4fd88e718650d763e08954865b31d44834317862e095612a8a0a84d70574049826b062f2334465846f148109ae0ac821084ab2b743e08ac6842b055c0aa8093042a120412a8b8918662a14173425582a6247210ac153042324744c680eb8f8225da049c09302ae2ea2049c09302b603aa08bcc3d065a30da075c0eb0126045c0fbc95102eb0b744884117822e05d448f8c3d09962ecc5da8979024208444c8417598660b9c13c8117187a05d460b821503ee245c491886110be245447b890b03e21b241f1846d032221244278c0b145a1f5437d86fd087a1a4434a860d0bd21d741ae8781062e1f9a10acc3d0bc2132c5d98bb5124e25540908211132611ec34f86bb0bb6169447842118d9207c44248c77145a110437d895f025a1a2c23d86bb0ad507de265847907e213b45908937125e21ec49641f1898609aa08bc1f1022e07fa0f8c175182e30cc4ae82e704f2182c61f82150422082c6018c0b181e011c046878d0c9a061a0bac1f1187a178411581751866244416e892883e307c40fb81ff83fe28320f8c1751866045e08b89170b66248a08bc1170b6607c20ffc2dd156507de0ba8c3283e30b7455b417585ce07c40ff81fd03ee09e46078c3f1806302c12a880a822f0b7455540eb82ba024e08b815f01d605d42f0822f17f210845878c370052024a104c2091865024e2f0822f17f22ecc5da8139027615ac28a85030a5614dc25a8c3b03ce301c0498397034a14ce05a877b0d72300a210cbf90bc23014012859303ce16942ed85330a6a310461b842115a5164e6fe8537181e3814045872b187d05d62688bf901f230140ba80250bb6164c2d28c0f01161d0c04b40eb987a2b7c3c386a3187a2b7c3c3815f045e07b407c89050cfe03ac4ed899d024227b2075cc05120a098c60f80dd02be2fe4012841f04d203ac611875b02361d1c5ed8731018e300a351c6a302bd1e1e54385b314ed1a8e1178bf9187a07b45bf8c37074e2b1a0cec6a303390be617c8786904b0b7c58943818702159441244a389462ab23c3c301186507160bc824103890a9e34782a70d5d18f631e878687ab0e341ea8d4690f7130c43d449585be2232016c02d092918ee1e4863a903f19f440f45718e0215c20e6c51703992276174866e89c7021c27145fb81a217ea35ecb671159062601081888caf0e9c44e45f58d36195a280c0230be90aee05382ba80f3032403c43738a020dca1c9c69d072511be16486bc86bf11bc1af41ad835a0e0a46dc2310ba2236a1eac4db0d4634e21c4c38907a92136187831110990f561ea8d2c92cb0b9c5ae8c328ecb0b6c3b247918e021e424a2c69f056a1b0246fc3cb0011186e2d9861a87ef0fdc4c244c7898e237a397c0090e5d23ce479827084df0b74507417f81ea05fc13748f587c2334236fc69f0dbd0ed60bf827685e70a94179432591d20ecc1da83251a85111e0bc844711e7332413748f184562d5a475cd0f0c39070e0f98c0e833306640e148e98bae2caa1f5c4c707d61fea470cab915b62ae455e8ab907ba2b3230dc3e50c35237e2008c1891b7190c275864085371a8414d48d5893a12bc378470b8e16149a467c49f095e0ec2464c22d0e0a0ae23bfc77f1739231e298853b0d8121361e880088b8f171c0eb81e88cbf0b240e042f385b611a4179865f090e21323b2ca2b054a1d92462c3e11ac90cd602185431bb10bee19a86da812b1274250809484530bec11443c9861e0c441e4800891832d8c50541b7836e191a387c2c51a9912fe25f870e9097212c53f8a7307c229aa0dbc601001206da2b8c67b0ae102be08380ae887328b45e18438823f1d8c25380e3023d22d66108c1505da309a40ac81511d2295a05bc11105ca02da453c6830da61c82216c42d107e155a44fc481059633820e6c607039922762908029063919be33789a5134226a2337c66f14660aa4524466f854a268451a409b86b6026c39c85848caf19bc32b48858a6206cc2c545898a6206cc2c448339066372422e846313d91e2e3c586dc90bb084c6054829846a0722220c4411a25207e1648dfe903329541134815855623a44d6471f8c1616541d385b889f7011c0b187570e3e13ec70f476997421b6a3aec5470eb91cae3958b6a870b16643b4427b8f9e1d2c050424d84f60e1412647db82fe05ec51147cd806a34723e4c51d0a8615a23e1c52b0c62162a2bdc3590af51e7e256849b02791d4e02080648e53388c3c2875301551c3e22f8cae8c6f05143f740bd89aa02f2317c3551051188625e8467145e34a22fdc62d1bad0b5616e82d4811f00b4047457b804615ea230c4c108c1047e237811e821b12fc08645f58a4218ba2aec4bb0ab916de0f187c8857717cc15d44cf89a6335210ec70f0439129e07f84a6833f1f0c0cf4349899e0d22230c4611965017e231805e810711a404145a781f226da2b0c469199d14b616e8bba8a1b03e440f419d833a0a7a285c4d509a2205227ec5990b6e3132271c4e309cf375437c44e3804e0e8c04d44958a4a188220cc3d713050efe62584ef1c3d0e1e0bc852c80130024466830782b621ba004c307002200221c0c7db10ae) (q (ReplayFast.packedGroup 6 0x25c3a28c7f1c2902061d08e1680b307e4601405197f201640288c37074a34ac01a8331180e2c6c61d8027034a1dec3a4873101a2300c61c80cb1a95014602c8051182e2fe404081250376181411d8c390c62188c61d8c3f1032091a17cc0cb00f90ae61318c1e848f14fc01980290e62300c02580cb00fa069c6058097096e089a11dc02905f203443a287411916327411d8c3b0a360d4c18e423b8c3e17f461f8237981e022c5b541bb824a18145fc8051182e38bc0b9cc070a5200a4625412581022fe402c809309be04946fe8c0f02e630e406a840e82e7022c01480d1046e1d0461d8c9d019a2dac61f412597f200a404984df180e00bc3bd87490e62300c06881251871034617c80a081032fe402c8051010230e4068817301aa30f42908c170052024c26f840b0376300c398874b0f061c7c3008c3e837700cc0258da3037201f20b9c08118722fe4028805903da035461e83a7127903460408c3917f230f41d3852100a2305c01480590126137c20780cb0142300c3a287410e9631fc64e8783011a1c7c6078c3f01a2033461d86131c1a081c60540cd8a960332068cc4b180d02065fc8c3d074e14840288c170052016404984df17662ed430a8117014230fc3a2874119161d3432b83db06a630ec2a580d1010206ec01981b902a601fc01f804b02e6300a0ddc1ed0c02212a040c3d30d7a21ac438897503da00cc0dc85310102163403e848107261c42068ca7903da03360dc8ce680b32fe45ed801d00b2033461c80d1186e0e940678c0315e606ea068c0cd18722f6c0288c1717f208ec61e82470c0a18c43118c3b01a230fa123cbf900a2305c5ed80cd047630f461c8059003a024c26f84090776091c6fe8c0f0116025c3a08c9d0e9a2dac61f83c718060104055424797f22f6c00e8c070a5214cc625424597f20074603852908ae028211dcc39003a024c26f8521074e02843a287410e96322c3a68783099a1c7c61d8c3f0c5210241dd83c7180601040b9c0870155033602c8bf917b60074028809307a6036c0a680cd02e630dc1d281bb0ef61d2439e80a1012e0f840028584837713d460341738c0a0d541d08a1700222bec0b98c3b101221020b9c5831495033605a885880b3014460b8bf917b6024c26f8059019a30e420786310c46181461d8c3f01a230dc1d28c07024f38bc0d240d19c22303c00e83590a362cc419a880d18161cf42dd82051805033660b8bf90c5e30dc1d28c07019218141138af10f2d03261a283e5169501665fc8bdb00a2305c0498c3d06ae181402c8c39019230dc1d28c071c5e3442064c09317b60d5c00e8313074e14844b380a10b861d2c61d87830c521c7c61f405997f230f41d1886b12ce07b41aa817280a303340288843186e03345fc80d100a218e461c82f90c6630ec0bb802906a6146c646405181a218140668bf90126137c61e80c91872035c316840b187e16540288c07047630dc01a88271a1a02046a58d4f0482091c0dd805914b2308c6bd881480a306c4019808100fa014402583d1093a12c4093813c847717045fc40c9987a0be412280c91806021c11d8c3b046e30dc1d284e3180d08de1a98236848b0be461e82451876259c1a98c37006a209c0408241127908061008c02848b0be411dc62b066230fc61b80290a42045e0508c99018903460668bf90126137c08b8c3905f2034208bc0d7081d03460698344819b2fe406680d1187a08ec08b42378742085628d8e16822f2f6c31c8c390c6630ec1ad8237125503463028bdb0126137c0688c390c7e18b461f81170776102c1228afc822f165461d853f17b6045c61b83a5180e34444228772822f14fc28b835909ba097c406856881a30e8c068823b12cd03461d18605003a0d6c1aa8c3b186e18ac1d28c3f180e16542918436819b024c26f80cd1872036420740cd97f20d740bb80d118762f6c04983d310b20d6c10a83e50742045c4b78c3709a214d441f813d0962293406683cd047e357210ac01d01321d1463f8c8b108230dc1d2821482ef022c04382b881a32f6c00e809309be14ac22881ab181e302c0458043072e30e4207840901a20eec60180ab02ee1d3a1cbc093072e0f941f0896f149a08fc537439797b614ac0d58c0b08a2303c045801d012602643a08345039e0334601435d97b62fe40498c3d06ae0d7406c8c3886bb30f41d1801d01421d1463f8c8b0a0230dc1d286f9180d0d5e26f840f18720e8c1a2c97907ce259a17cc3a3074230f44218c36845308a43a042b98386300a135c3a3074e30e411cc371186d065e1068c0281db046c0764173874a30da02cc279007e044c0cb8345181601640df81b11876301c67c87810eea05ca114cc9d06ad045e1d183a1022d08560c48c068127024c0a88093029a256a0dbce0d181504a61f189768127024c10a812902b606dc114832b124d08a609484b502b60d744af41b792ca140c1cb4129847209541148a410d3e08ec2c182bd11c635ec0c884551b2211340e3853b0252035432981b68473057c10884810452238c499422992ca140c509421581260854135823902b20ae460b815d05d22d8c17c89330b0635ec61d865904522b1c5498abd19961f7c25f831788622b4a114c6a50c0a0d1c114856c84d70574505421582ba0952049c09304d60c5c10a84ed098619b4281c2e71776) (ReplayFast.packedGroup 6 0x167c10981a90d8a3194301406b8076001c0108c1717b601845fc801d073230e405087450c9a1d0464e80670e9a078c1068c0301b60104043881b128201641ed80aa80cf2fe45ed8c3f1c6a302c11b8c3f1872078c1028c0301b60ff41de893e80c3001c1cc83af186e2fe401180a10e8a1d043a4864d19161cec64e879b099a30ec0338c0b008638d461f8061181e2bfc27b818a80cf18c45fc83af186e05a41cc855103521f0c1dc834707d20c7400484f10a4a2bfc6208c0f0b4a2c4201dc02117b6305c0038399187a2fe400e80a10e8a1d043a587490f46193439d8c9d0f061e6c4988c0f00760ecc29e806717f20074003839901421d2c3c187410e8a193439d87490f3632744988c0f007630e430a8e0900ed019e61c8c3d187e19140628e35039a13cc28f8c0b187631042a881a904d209b4131858b1846301460f83470ff2019a01dc399007630fc030c74d003a08346018041010e081c605818709f6018411180a901fe04bc15282d90eed00ee2df8e35039a148428f8c0b187630dc6208551035200ec1b781490cfe35ba010cbdb182e001c1cc8c07004201ac5fc8245186e02841d787450e821d2461c8c7f0c9a32743cd8e1509de13c45838c3f047601de10682071806387c605406b97b6301c0108007073230f4685877b0e9202845fc40658dae06cc44285890306320c1a386a50cf600dc61b8c41011e3012031c6290199014e39d806280a310644bc403f81c20062003cbf900a20d1c03b8c3700a614d400387cd06e20cc461c8c3b007e024c607808b034a305c30b82270f2e1e4c1428c9d03a613c427b8568807f301c03b8c37000e0cc461d8bf900a20dc461c803f182e185c093403f8a3a2fe401381770ef1001e5fc805100a601dc61b8535010200ec5bf8093181e022c5ed80cb182e142c0b4801d061a0d1c0358c3906de30ec04b87450e7606ec0328519007e31040038c7c812716940f18d370bc501ae5ed8bf90196305c03b8c3701022dfc00e8051068e024c035879b032e02841f28226819701dc61b808116fe00ec5fc8bdb003a014c29a81e5030620b40d181af01d902065fc8bdb003a01441a380cb084101ae00e808080b3007439887390ea5014e03b8c37061a01441a38bf9187a014c1b88035066209ac61c8c3b0c22145c02c81690a7a2dfc28580d10c9225e4035827a81a314f449d8c0f01f2022c2cb8c050b72009464d4059987630f461c861117f2301c0688c0b00b207b43248a7880b3138c02c40d18f92378c37c4053987a01dc61b830d00a20d1c5fc8bdb003a03440b4803b0a7a2dfc2858247182e097c60181c318720dbc61d86130a2e0cd402941c397b62fe40288077186e30f406881c316fd03b607c80ed1816308c1318c050eaa094460f424780ee30dc5fc805101a214f401d850b16fe05a45ed830d068e024c26f824718720dbc61d851704be300c2fd8c3f0c0e201c029cc0b00a609ee07c8c7c84bf01dc61b8b7f17f200740cb8730848f01dc61b8bf900a203445bf8bdb038700741d180a1032f1d143ac80ed883e143407c8c2301da3012068cbdb003a0d1c6038d1101971dec040c7490e7a1c7404b407780a202041a380d1032e2fe460b8125187a091c1bc8c3b0a36024c26f8077181e022c12f8c030196070c61f8b6b0f1a0a14598425f80521cc43a08c9d1b7101de1bc836b0a6e00cc0b485a51bfa078c2f183f30c46060c3c8800900ee06d44538c231aa220546c0424797f230e4074c3a1005203a405084f10a361d0461d8c9d0bfa08ee57f8c0e824b0d1c092419781a202040cb8c3d03c314dc0d2c1e50aa5065e0408051068e2fe4135819718720de461d865704be205c290809309be385c0e68087187e17ec60141978cae097c40b85211c2e0314045808701af30fc0cb8c0e81a302045fc802900a20d1c04984df180e14a40688c3d01ae305c0748c3906f230ec0d2877b0efa1d243dd87311662300c61f80cb0387188c6eb40e980520e846c480a081af2fe4028808101a230f40bb8c070a520d1c04984df1c2e0e8461c80d70c720dac20680e9181e070c61f8599051200ba0e1c5fb03f6300c60581cf0ee600ba074c1e103ea2c2c5b440d180520d1c13580e881032fe402883470102305c5ed802901a230ec28d81bb0e8a1cc404b8c03000a022c0328c0f0e7e08343dd8b31187d06ee142873b166201943a98c3f0273010c42e8c0281a32fe4028834717b6034409c83d3024a30f429b81690052024c5d98bb1176a156c3188dfd0b26303c26b808b012e1d143a08c8b193a2bfc5b584f10b36167461f831d063e152c25d845d1b321fbc3f887f5092e15bc411812d0c3204f407184270cb21bc436985a907ea21e209cc347024a30f429b816900520c4c61c837f074202843a287411916327418e84f10a4a310457f8c0f0b4a37f40f185e30ae622bc341412580520e9c074c27b0cad03465fc8029180e00bc13e877b000a2eb2040cbdb17f200a4028809309be2ecc5da80d1024a079429b883b010218e448685df09ae16842d180d90a2a1bc4206813904d2098c5ac8c0503f2308c60f8c0b023609443aa80e8810307940bb8313068e30e41bf80810c6606cc292890d0a0e19ec620412597f200a40288347187a0e9c32b87cf0e961cc404f8c030116070a068cbdb17f200a4603852902ee))) (q (ReplayFast.packedGroup 6 0x2ab2032c52d00c9019e208856680cb239c4fd40638b6607c2030c9dd0242267a02cc391098d014e34b8d490f2901466558538809b29ec504404b865a23da021c051131500fe0598b10807713546a94037861e0c4446f4033827a04cc0af4031809a203a017c47508fa0ab2013c49f06c900862508d70803710c45bf400f8ffe0a72006c1070e222012001c09d00060282003c19b007d0016002800d0042189400781e50a6e167c2ee801b187607845ed800707322fe40bb801d03f6302c0218027075e026c61c4027800e0e64002800d0042003c0f281e117b6189429b859f0bba006c61d81fb0076302a00dc54b00c9003e6038021001a00140038399001e2f6c01b8c0f17f2009c02c874518fe312c017851d186e30ec0df83770d89003e603800d000a008431280070732003c6058043006e303c5fc805900661d143a08c3b0c9a1cec0e7852b0a9616146018347003606f46114021800a003461e8021006230ea01dc57b186d00c60fd8c0b0a8607d460785970c9e0802010cc3d001a0014003862b0a962fe401088850062001400681f5181e022c0038399003a093a01bc00503ea0032018cbdb00c60ddc1d9401b808607f4619827f030d003e00681fb000900360028007073230fc00d803103c22f6c0068c0b17f205dc00e8b251c6900360068c3b000a006c01881e103ca001c1cc81a319062fe461b85c302ee0852006c005003600c40f08bdb0a6e079461f8007073206cc5fc8183190605dc00e8037186e30140078c0f001a302c021803b0f0238d201dc16506121f1c391832101ba0ae4620400d8062006c00281e50a6e06cc0c18037180a00340f08bdb17f200740bb8633000e0e640fc87330356068460182b5068e010461180990236014c3a2400f8062006c00281e50a6e06cc0c1800f16d100ce0038399031200ec3bd4031980e30fc0028007073200cc018403b8e9201645fc4033800a006c6038c3f000e0e640f98c0303de302c0238bf902ee009c04f87450e821d340198c37075e30e41de80aa806731fc634403197f2303c0bb85990e86016200dcc3f187a16540028007073200c461d853f0c0e07344088c9d0ffa012c00d8bdb036200cc01d8c0f10162dac2fb8c03010a0eec03c403b836200ea00dcc3f000e0e640e688170e9220443ab80610036302a030c005000e0e640f78c0f17f2022c00e809e8097012c61f4059804e321a025c007073207344098c7f180e1be45fc4031987a30fc0028007073200842988bf900622f6c49d8c0f0116012c5b54031800a2fe40038399003a00c40d9803b83be288a010cc3d000e0e646038bf9004e0084018c76f181d00866038007000a30f45fc8027073207cc601808709ce027a002cc17000a30e40308c3b0c2e016401d80310042001c1cc8bf900ce303c04582290139019e29b803303c608340c18c03034e06da030c0590076001461c8031004206e43628bf9068e0ddc0748c3680b3301c003839900b2303c5fc802701421d143a08c7f193a312c2788afe80b300ec003839917f2009c050874518fe19341068c03040e0efc605403b987e001c1cc8059000a30fc01d80610c8e00c429b8021006605a461c8c170c1e0f240038bb3176a078c2db818309a611bc0da8a8918461aa4374809080c300c40108007073217f402ccc0f0b322fe457f808b0097019c3c7403b980e001461c8c17187e183c003839917f2009c40c80a0800b00c40038bf9075e30dc0148399000a303c0458229013d00160108005007630fc0318c3b006214dc019800717f20ebc61b802903c608340c18c03034e1cc43b48c0a807700c40028021000e2fe41d78c370052305c1cc803b181e16942fe81e3187618340ee80851c1d00ee0458384800b00c40038bf9075e30dc002874518fe05ca002c005187e00c40038bf9075e30dc01483990e62027c601808b00b10016018800717f20ebc61b8029073205cc3b9877b0eae1d24398809f180600140458c0f040a2cbc6054031982e001c1cc8c3d006230ec3098517007630e45fc806b187e012c030406b8a2e073408b88170006019e3a4809c80b30834607404b80b230f201dcc3d006230ec28b8c170c2600ec01080070732012c61f806700c3302c2a18061181e08347068c0280cf069c511820703d1012e61e8007004200ec0188bf900ce305c61d86130732073440888170f061d5c64e87490f3a012c60586db0b9a1d741128c03181e0b6c104404b8066001c1cc81a70096300c043809c80cf00840928238806300ec0b48021000e14c413281b903d200c42a580630b560ecc1868e010c12144c338810108ea2f7c13386be806300ec01081b90a6200cc0038bb3176a30fc0338645076638041bb858b0b1e0dcc018810080cf30f460b860b004200ec0dc85310066001c1bc80671816151c025825b1805012e02582f880cf0de4027855100fa100c2c5406386f2018a030c5971b5a179202cc213040e300c607859718f6023201dcc3d17f2301c0138c170a46001c1cc8c4b0ee61dec3be8c9d0e921e0c0b887310b7e035a010c03b00422f6c60b80070732018461c8bf9003a02843a287410c9a1cec64e806700d630ec1ad858500b204e2035c007004200ec60b8bdb00c22fe400e839901421d143268741193a019c0358c0f15fe13dc03b8c0b0086062a03bc61f0a96) (q (ReplayFast.packedGroup 6 0x2f60c189f7029e02f453080110862299a05ec0bd02a624e205ec14f08ba12e405e8171135a337c4ca814d11f105c60a78d7f14b204640b8410182fa040208cc45d097213943f987630fde28b43d382db0d2e046437f4171817a294a094c3e119e102f60a784df1afe060c0af845d097213943f78a2d14b227dc4d782dd168610f451180e1029e004453382b508ba12e427287ef1afe29640a280a3111e179c45488ab0fe61f4c20f82350322086c2d6819502f602f4532836714be10ac0b883cd14ba296c06a8b47018902f611a81290af2160c0e3807501aa122c05e864303b6178a0cac2350322086c2d6814f09be34cc6c8805b00ea03542ad858314b60f3447083608307053449c4171911e05142f38cc682b3117425c81b6829f206c5314129859215fc6c740498d92118c20882a5092a014c3848bd911da01242a480e501ce04c45c68e1e824f1a043af844e824b196436c88ea823311a46ee80ff054a0bcc1e2812305a61ec471a410f90622ddc42b86590ec623742ab410d944a19645bb410b86720f6c23280fd02163592075c6c90dc103260718172813312f436480990db902a605a872e811b12f471d400382b2000a031c0c912da04a44c540158aee0652001c0030352018c382822d11920c1417185cb01d610c4046887710d2218c00a8958811b000c031867b0e0a232407587210da218d40d484d7011a078c2ea88d501ea02a435685cb045a0c1417480e919ea0a542a7840f160225a460e8c4909fa3042075c6350baa06a433d80f501521ab438284c90d620234284800902f20fc42c54015835e005204ec4ab094a37143694063800606a4031870b029e0272074c6d31bcd02764af809b8362256a046cc6b0a09018e031818280f7121c0874063835600444a681550022040c483400382ba256c0018960807b10c44ac40038232026c25e81a905d210c4070895908ba03ac4a187f10fea15bc3e88823024a08b4170803d00061b24437895d12aa16cc24280630dba255c16786590f6a1a243cc80c1013a179c111861a800712f4218895908ba250c3f8856f024a1f44070869f07321b2403d85af0dc61b7416787b30f6e1ed463f87490f32000c49381790e6a023203dc86f00f6043405180c101d1043603d81e9013a075410387dc81d7055447e409b92be026c4c7809b029e0044491409b829e049c0758155024e00442338be70fe21f4425e86a50232053c1748a0502e21b24302809b0eda196436e85af16a627d204dc46717ce1fbc5168d290d4e1a343648899112a1fcc3f687f10fa215bc5e184bd0d4a28240cd8661021a1f8426286dd0d56026c16785b10a7e19446b94127823206a409382430ba20d345b381ed03d20b842e381d501c201ec0c08007033e1ffc350829e824f1a9408c81a9024d04660ae8119128d068607380e50015046608c895a826b04d458641198232060e0a789108233040c08c8155139d046608c84311646256422e8ddc819b12fc0668d6a8233053c08c8add02aa04640c184bd139a11a40b2411f83722f2208cc14f03622a4c0d881190352047c0d08a1d1182345442b80f9094d068608f81b10375047e0d881551391046608c898d029e0464549811902aa06a40d081a3143a0b7c08f41a3823205540d082a9034506ee0d488c1023d068e48e82df104225620d0c9ef133a279416f8661098221442d78b53134d04660a7811902aa25340c1895914ea248208cc14f02aa20cc17481bb002206844ff89fd112622443468c890d9212f45f381a308221f844178661098a1fbc3f88119013628b43f287d1082634a436e82cf0a8a14842ca8d728343068449141bb82aa00444cb41b98ba200820c1c183144106de2d9878b1b6d047e08f87c4836b34f408f885683671a7423e829281db03b43f541a982b2053c0d441af897612e456241a9858a0b04485815d03520844157886712bd06a60d785d906020bfc0d440eb81d624720d7c14f02b206ba0cdca0b132e283c0cd8a08835f0b144b082af058606ba0d8c011122106be0d581af08d22f9c3f78a2d12be1a344888b23168506be4e6899719fe26d20d5c15d12b506a602b826903d9069e2318426834b2cf42b041a3984a00443f987cb13f9068667e895883371a3423486c9097a1314330819b08c20b3c4d58bdd0b2a0e7c2908dad0f71066e34686c90cc20a646514197820a0b7c5f28be88313243c0908948830707ac4f9417788d203f4377894282e711a407e8291128505c626f8713141e27dc35382b713e9059627287ef141e332c54b414983da07a40c087248273114c33d889f0d36141434e845901ea09cc402825904ca005c2ff41278e26149a092c16f02d223ca086c3190cc6108a080c67d04ed03d60b7816904e103b6359836c81d325741e1895681bb0f9c2b284f881af09d4166827281a3095c14d40cd8cb22c9a065c3d911dd031622f8b348167007439840a98e0a1c3a050c2bf0dbd027e36885f4813b213410e409b85d60932039c47f00e5024e16e80928133212421c884e81270bd43de82d518ee28b424484870f41024621889cc811f19cc6a0408d84462faa045c41109821c9a039c2b3021203d4039812a810b156c32c810c81031a7c08482bf053901965ae8064801f2c64710800e80c301844f9407983aa0e5203bc55b128901ae55584a30de6) (ReplayFast.packedGroup 6 0x2092033c05100a6132c202815b02a2007426f8067122a259c090879112e1019e028815b00ce2dbc4ac406782b60074033831512a9019e028815b009a014c02580670822132c202801d083e2dec042810502a2137c61b810d055606241588c30821b25341588c3105e20862082c0fd08da014415287c500b21fb43b1833902460d2c1a8834f054e0fdc622408580a2132c202801d083e2dec033804d00a6012c0ad815105d2137c48b8921062a0aac61882b103120b6c1738c4280cf1e4402940598d2e110c3e2404b899610140ad815102ae007426f8909009623fc47b819508f6074c108890311f6256419c8697020a019c3e2405380a6056c026801d09be24dc4968865024224d423d81cc80a7056c0a8890a809b0164265804d00a2056c202895308f606540a88157021a23dc48c846d0672014c042890e80a7014c208803c821b0164265804d00a2056c202895308f606540ab810d12060ce404288fb17b2123c2188d7708be2562086c05909960134028815b080a254c23d8195021a238c49780858d3e10c415a89590d7e0214361410d821a21cc43a894b009200f2086c46d067203bc4a3405989960134028815b080a254c23d819502a2055c00e8917120225d4236833900b22524077cbd9091e014a02cc8e312590136026815b12bd013636b815b02a2055c00e84df0096081c48b8175009901460a8815b02ae0164383870d02ea257c26f8121132e013615584df024228440288821009901860f782290291014634680511a2901660ab8151003a016456287070e1a018450c8a1b13360aac5ad882080c3007402c8ac50e0e018456585411385018600e870d02b625ea02cc70d003a056c4bd815702a21c1c386801d09be016450d810d00c101660a8801d140a055c0ad81510e1a007426f810f009500760ab801d02f2094200ec401003a11e42388251055a00e611383b2803b045c0c28401023e089c1d9825101f2099c1308059047605440ad815d093218141148183003a380470d824904160a5c3378065184e304c5ff816f05f5007620082270766094408f80f9055a03bc133826d02d200e4121838f095e01640a886ed02ba12641cc801c822f100411383b304a2047c07c82ad02d2016412780ef04ce09b4130803904860e3c25781510dda057424c83990452060c129801d835a189c0f18d410cde0b9c0328bf317a630ac59c8c29185a007428f811684a71264700804f0492082c14b866f00ca3022128c227045207b2127c0f701de0062126cab51562004450041b98d3e06e2023c0470e51066615e819880ff0d1c03f4245819e057a0e9c70111c503ae23380ea830318746fb84e882f7111420d81d282df227445a8c0917fe383460941558f5a108a09cc8570f520802076cb050022287a05ecb6f08621c6a006c155041a04e438d800d02de05ea006c1390e36120426b80df02f603c433d82cb017a09dc122818101da1074126800d0385093634d869d03e3073c0de86f481db19ec078848109ae04245c2894501da12b409e413982ae04e456d8ae1029600440f8413981e23364165813883f713fc62a40bd83f602f203cc079017907e60fc80bc823f047c05e40d781ae02f202cc059017907160e280bc82ff05fc05e424991b602f2123c8f1017907ce0f980bc848b0ed405e4243898e02f2120c6d5017908fe1c380bc83df07bc05e423d957e02f20f2c1e5017908ee1f680bc8473169c05e42378ba602f211acb1f017908c65b880bc845f374405e422d8d1202f20dec1bd0179075e0eb80bc83ab075405e41d983b202f20bcc179017908ae12080bc845308c405e42278ba202f20f6c1ed017908962eb80bc8447175405e4181830202f20f3c1e70179087611f80bc842b111c05e42138bb202f2074c0e90179084633c8e031bea10b2106c15b12b908264ae815b15b505260a480bc840f15040878958840b196c33d81cf0e41080616d8dda81e703cc05e41fd800628520f8c153123d074e0e981f10d8107ee078867b058d027626b86f48013002404e40e9801203a20fcc0090649052600481488183002406040bf801202fa007c009001d00fe004803e800f002400341f580120f520f9c00911d107c60048bde816f002405b41ef801208f20f5c009091507a6004846e83cb002433b41e3801209220efc009099d077600487fe83a7002415040b9801202e20e7c0090da5073600486f6838f002458841c3801231f20dfc00918dd06f600485c4837700242894019801200620dcc4810d81010e021898103720f7c4bb41b9930225d20dbc5cf017906ae5b380bc83532c0c3f7813118ee007e00f8cc28347002402b865b099211ec334419b88d203f416c82a5027e048a054c7ed0b7900de11580bc802f0b4405e4013845e02f2004c00310de00240098311002e1444187814d02a62be405483d1006e179c1e988bd060e066c445887d0ab2221a0cdc307119a066c44d419f8d5a02f20cdc46905ba074412e885b0dfa179c1e4884d07a6028c31b84e8832b132c342418b8186057a001c0030179060e0f480bc82f70b2c078867b04e505c615e8d2082c7119c3bf8c24829f19f44638276824b04940ac40ab82c6059c143401f8082039400f841101fe068439687510f0a01043d380ab029e1f94147833b0315053e3d287850d261a64129818b050d)))) (q (q (ReplayFast.packedGroup 6 0x5d40ab88fd04b2013c4af800f10da01e4493404f91ca251a007c04f128e003c0ba815d12c20b6c3ca86970272215442b86eb049615bc3f68097123a09944ac82470982118c0cc890a812f003c0ba89610f2a215c3f6813904960124133400f91fa055c0074063820e02bc207806317062e9c1788b98811707b45a781e6803f0a9416c8463160631540e8810d033604c43f787ab18ee02ac00f404f82ba24440ae81f70116025c0ce896102de08340ba80cb08f6132c26c81a712b2130423182b5128a08b407a804f09d6059c3ef81f303f203442c3892683f3032c4aa892704a6120a0f9c2b501ea08b44a281f3062614bc212857501c607e412b827283e7233c1d981610762023c0f981dd095237120d3c4310115059e0708c7705ae0d9c03685e7014618ec4ab40cb8116025c0ae81f7033a10c44ac846312c2130432c817502de08342658911019625540b385af07d6255c1b385f10fbe158c69281a682cf1b24260837d0dba038c4248bc918ee28b4096844081970574488808b012e07dc4b086c908622564260865902ea06740b7820d0b661b74424884f18ee032c16b87e300da255c2f384bf0146318c068409782ba057c08a800f82ea2584007895a8117022c47e815712b6257c04581750022059a045c15d022a057c0ba820712c1022618d839d012e0224045418b8d9619740ac415d82ea05744b0818b0d921e5409c876510ae092c3f6826304cf2564132c11504f210c407c895f1a02035a131c2a501fe0b6c3ca88570f520f140c2876304421a5c37584631042048c4af805b02a224cc0bc865e8317251c4b0815102ea01844af895b10da02dc0ca84d112b101860a8814b031610c44ac82b50d3e04cc67b80a312b6255c03083c312b900ce26880f90065098619e80d084bf135c05b425b89ae09a41338374848f05444ac815711fa257c12382ab03ee2082103c20704b30544488420782ae23f4103895e825704ac62b425381c606e2039c0f100e604f2128cb8f0dca086a095c4770ed5000e001812a83ef000c0fb418b8006062a126c003049902160018084848b000c1224033800600ca06bc00301ad0196001806480d7000c03541ff800607fa124c0030945057e001815e848f000c489424380062ab210dc003155d08660018ab4842b000c51b4211800622ea107c003116d082e0018aaa840b000c4df41f5800622e20f5c0030e2d078e001871883ab000c38d41d3800628020e6c00305cd07260018af4837b000c55b40df8006037a0dcc179056209da0bfc37f01a101ce0788853015e06fc0398b7502fd06b60bc81c8807f200c1e74015859205e4123801504ee075c01f41378d3e0ad4030c11116320182068c1ad01a2088409b81bd117e254c218815b14722aec55e81790232063454680e103d608d20d6c1cd138106760ad815711f903460d681b880c30b940ce80d100c106e60dc81cd82a6254a0dcca03000606f445f89c111122a340e6815f1472004c11a817901c206340f541a3824a06ea09bc1bd026e05440a681b912e104de09b81a302b6055c47f41a3837a06e40d189d6826f04dc0e6c15b12a504de0de8115026e2af20e3c5b50cca02620dec003155101e633d82c900f106e60dc8153157a06f40088914837b052c0dcc953157a00440dc814d133106e655e8b37029a280a0d6c14d12a504a62c182c902f204a20d1c15312e10666164821482731e5415280ff0271049e16e8126832f01142f787ee832b1984075c6a708ce12f407582eb0f1102de0708133005602da0c6c1d503cd06260de809c8307000c54540a5859e211c3d980a5014e06820b6c183152503ce0b4816d01e50526164814883072a5c00889f882df000c0b7417b80061c520bac00312a105be025895082cf23f4007814b124504de5018ac1166e2702095cab1194a2aaa083c107006204aa094c22b0391049615a81c704ae09c2060c4690681028615f81b8812713541db408181820e6c00c404f88f63142021cb7312b100f6060863a801f05740b3800f007a08cc4af8043128d00f648782db1bba1a9c22e803d1241010e53a803c801f05bc078843112b231543f8856f057e003c03987db1222254c21f80cd025a2f244aa400f82de03c40ba843112b231543f78109100a016c24082bf0d3e053c07082e901be12cc0078257009e010c5e484ad006206fa021c6c918aa1fbc51686fd0bce1fd441187f30fa61174644843d0902020448889550086086c0ea8019015e04a44a9404392aa1b2426f82210452024c4ae8043024902063ec80a30182051448c8bbd122d013e02781bf003204f424d85550376076404a80a3028a2442007c0f10212201407082bf0d3e0284040800f0406083c09b8095027905be0ba86a712bd059e0ae84df05d2057a0aec14b11f9052633d80f503d1047e0ed81ba822f000c1788a3680870f4c0218c6100c5043e1eb8cec821b11a42e48044820b16cc2ca85b5103a17da080c4bb0d8d03be31e818c817b119447a40bb81ea05ea042c5f9017901e638181a280cf15dc0cc405985920402029c0bb00f1014633d870100ae15c407a8204809b136c0fa400782d6001a024c46301de0a940cb830b02ce0122025c053009a0144265840502b6054400e84df0096019c4be892312e6048407e846d132606541958987129e0ce402c848f091a) (q (ReplayFast.packedGroup 6 0x38c5c98077037a16cc0c58109005a0564052828280ef10c410d84b912861fd44118243001a0f7c33d809d049216bc081861900ee060a035c399009210c410d84b912861fbc3ec8243001a0f7c10782110d4a09443d78319090a092403586cd0d9e3584333833b0cd501ee05a84310436004c03c814b023a031410580491ad6038c00a821480cb00dc0d64057806605fa00fc1d313f2004603e80110092015c16c801f086201944e788d911ae2b6415284690336020c0d48c5480cb015c00f84310092067c0608da5138d015e024810f002209e44cb8a11018208a40cf81b7045e283c032825b09fe01ec0da401f80920a2c08189cc8023043c024807d01e2004411989cd11a6015c268801e802303c4024810f00fa1b5c4cb80d70152283c152846900220302078c07d0862012408781971501035e36b8a0f0a9a02a2008cc25002219643f787f300b61e9c3f682a70ab6283c347899701fe09e407c80d704960a340c281c513e902a650781631421019e0bc806703ce07b42d2810d03dd0126091810f1482012412a8add14162e3c01b8b77024e19640718179037207b454982270041021604280f080932e3c0548a9300920084091c07d139101260548a93021e282c5c7819f15be01f44e48049062d046606a81608153232c039409f806e022e0bc8170804f038c00a402180860034060814d05b20a94465809f15a6118c054802101c6333c3b187bf05ee088452081790592063412780691b19008600680c1029a02a4010809f15a6118c013812d1792004c520805982f201640454027854a03fc62b876b0ec6290401381228153008456f809f15a6232c08782a515ba09546748ba5082a1354071822100b6112c08c813c813f134421880f915ba04f40968c5702561dac05480968043043c1528043013e008456e8a4102a62b4c23a8cba82a71f143b182a501fe118c384812301c6009e02d801480431a943478255042600840138bc91236027204fc04305b2043c04f8add04aa002409a85bd159a20e419c8c77043e0d7a04fc0d9019e010c46582d9021e0a9407f8279039a364c10083c504960614520809f042e075c0f2414d821e03040218a0a8183065c0604119801201e401d803f01b606fa060c0c10206043c08c8a088183003408782a501fe1344081813f029a281402783d30012030418180e30fee283a0a6c46901fe36dc1f287f30182038c3fb8a0f0d1e157c04b8476803f283c00f8ad6829704d405a8078827f043c508400d821e0032065cd5b0cb207ca004c0cb00110316062800880e301c400440338066002203ac075001104e62018008826b0fbc004412587f6002208ec3f90011033e067800881b3036400440d381a6002206ac0d5001101be0378008816b02d4004406980d20022056c0ad0011031e0638008821f05340044015806e0052086c50f0249013e109804e80c3117403041098976043a083c347066503ce1a3832e81a30e0c06840f186f60342076c3e901a103a619180d081b70c9c06840cb87fe0342062c3f501a101c603880d0816f1604068407580ea0342058c57501a102be2be80d081570da4068409788e60342042c33f01a1018e23e80d0809b03cc026405785b2043469287708023011423480ff054a1bba006c20d141a00440068adb00ae018a008cadb00ae0042031c23315c100460fe80110391003602b800d01da2b6a02bca0d15b601f44e5805702062a5202bc43115aa2b6c03e89cb08d20ad400681ff15c6015c0e8884f027e097407e80630cb209dc071811d00b608d45214063801212e436e85af047a290a02bc17914850036506800d139603f426b805703fe002410484df08d204fc12e81d502062a540428ad5097210ec096813d01c6047402d80631485015e1048a0d0156135c378800d139607fc36880570426088c008868701c6020c15180f5010a03a457081b303d2025a055c209141a004433d8ae080c70ad40bc8829043a018c0e0401380260022050c58701a1026e0688dd30011025e5278a511ad6034203ec153001101e606d800880e7064401b817900e60794033812480e7075c0f340638aa205ac0f381ed0b4a14ac0d140618972346a028c24f0385013e2688021069204f2021c15b001100fe05880088067101c068400f979205e409a4009801e00cc4af867b00120b2407a843112b21e44027817512b6257422e84b918aa1fbc3f987d30086244466f888f028a0d9c4a385e70146255c34f8737007e03442248337068637fc4a281cf0ab6077c0628954808700cc4af843112b2013c4ad8175001e19ec0a588fd023201e44a3403382ea00cc02888fd166e24440998043006605d402888fd166e2444436800f09ae04640304051829606c2019c04f12b50026028800912b2052c0278032801300244af8175001e01440a588fd009e135c436895b03f6018605b894680a300244af804f01350026027800900a210c44ac8947122236944ad4051809e256c0048175029623f4218895902322492004c0970d3e013c0ba800f09ae037c15a867500a203d403080ab0212120405080f1029e00245c28277046e01cc11686f500fa078403140ab809e057a03cc2b501ea01e204bc67b001d01e612f800e809f09640ab88fd09be05d4007804f00f2257c090812716ee25540718659046d01e6336800e809f) (ReplayFast.packedGroup 6 0x16c66280d301aa10c451d801f062a2ee461a4013845600440048a8f1186019a008c10f0022004c0e9401180860042009c0070086040c0244009808600840048043009100260048007021e007459b813f09ae225c26f801113f227d40098179046a0634037806900a10076572801d097612e4564823915ad0076507800704de097426f8011152e10ec0968b9b01c605cc02d8235148900260878007003a008c02480450fde1b5c0f58009001a009450782d70bce009c1148139044e1912013c023003a012400380450fe2002400686d703d60094564826f0dd61a44507843f025a1fbc63b882b028a0b5c2b7822916e62b5c0e38027054629140bc802903da033407b8d1d013500a6004800d003a008c36b81eb009200940038a0f008a1fbc16b814518ee09bc41586eb0d2210fc0968b7315ae009c52282a3097a11a40b2823f0461009e11480a311a2234c25e800701f605dc073805b057601e40928ad0804b001c02480450fe61fb43f887d70fde28b423482ab046606543468d290d5e32dc0128a090bce156c32c822909a2191c21a86410272049418985af140a04245034023803a0024025800c803b002400682190042137c0a8801d03a604841054021821e0932004c009021e010c1264009800e0084155868d021e010c02484bd0466065400480dd1412196404b87e880431b5c302817b0c0a001c08780430042283c024816d097a250c21f87ef02620b5c1b381450bce2b44051802307ce29140238191046a03546064025800e0aac071876101f2282200fc03501e5001e03e8006801303ac5074007804e001c4e687670092081400f89c3046600944cb81331791001e3b380490862271c102802b18aa1fc42b787ef145a265c22e8009001a067c4e784bd003e270c26a8011136a220c43f82dd087e223c0a28d13025a04bc2f380a30d221a5421989c50be60ef40538139027a356c07180f70cca018415d80ef062600a45f78161000d00ae3b38009001a081400881371369007e00f8027939e002400681b7134605e411581ec804b1d9c02480e301f21f844e3401f804e1d9c02484bb110621fc1028233139a0b7421f8493025e10c44e3845d18aa223c0e38c890fde1fc434881450fae15bc00f83bd05760c6c21280250755007e1028767009208cc4e682dd0012003421889c708ba322434a8691111e00444da82b501c22204441887f138a180408280990cb208b4092803c8013010c004401780e600dc0bc82c904ee09c40c68505049e107432a80311b19002600489c3040a012400b89c5021e265c1c58100802f081400889b5002e030c4cb40178092005c4e782050466273421889c70012270c441887f003d008e13080c5079d007e0c581010fe21f5c3f785b307ca12ec16e843f05ae1b240e384930bd217b440083a9075a1d140444017840a00244e1804907ca007c1308023138e36643f78017132e03140a2814305ad007e00f8023802e265c07c800913861fdc3e089cc803f081400b8997009200244e188c50fe21f5c3f783e50976271c5be8d6b02aa038c32c8b9b025a33742d783a90922051a00bc2050022030c4da4009840a135400f838d002e010c024801107ce26d401589cf042600240498997062604cc0888023027a271c214841706520132015c205008600444da801700920f9c00f838d09aa220407080c3132e0b742ac808d0bce04b4029802b0101005e00f8605008603b41c684d5040a012400889b5002e018c34f83b101da098465685e7071a0f2c26d8881040a03a406d89c7111e265c05c8cd7017d005e02480ed04c232b42f38205139a075400b89cf032a18844e380e91bbd007e26a89c5003e00cc0ce802d138e025c2174033938a17c410283dd008601242ac8026803f271400f89c7033a00b62f882050092223c013c10f132d008e26a8043001201244cb86e5026633ca00fc313138a03a4048833907ba11ac1c040098086012400482130086012426b8205009e1fec4e382fd1389002610283d3026a00244e285f10ab100562188a3e801731543f78c7700b60bc4177822109be004400a8ce300da20ac051813100f20f4c0054015821e007c04589f48017046c02086e500461cb400587850f1e1d140c381cb0e622fc45fb820317d9000e03e8205021e074c07e84310436118c208820f04220054114819f037a1304021804912861fbc3f887f30fb21f5c2b787d30ec6000c03c8139024a00cc105824306720a0465484bf00be35ac18a8389017a14fc325866501ca2e8c084400383ea0054218821b033e06f4260807d040a043c0e980430092250c3f787d918ee03f40518245016a009c0a0824309aa124c08580030782018c05b833701a10056218821b001a01ec12180430092005403e8205021e074c25c89430fde1f6463b83df002601e40518d5e804f028c056803f0282093c6c34015886201ec021807d040a043c0e98243001a0054031818f09aa08540138049043612e44a187ef06721fd441187d907be05cc41e8250802b10c410d807b0486010c03e8205021e074c02484b912861fd441187ef0fb200341ef80fd08c61044016820b09aa002419c8ca9042a1a2c40f801501c603dc0b98251020e20da016c4310436010c03e8205021e074c02484b912861fc43e887d70fde090c00683df041e084435285eb00d6))) (q (ReplayFast.packedGroup 5 0x242188043009206bc0878007002628140648058800b0024050807505920192000c011001228c400a8043009231543f8856f0002006c51d8019003e108c2ae8313003a008c002401d856a1a7c4a286c300ae19ec0f14005803628ec004804300920854003810f13ea005400f855d18aa1fd4411855b016e003400e867b0d6a291c00285b302b21874176825c803b228c004801114621a7c0218049002a007c3d780e31726023c15a8001029e006c51d855d016206ec3cf80df045a007406780ab0041007e00d8a3b0002001c0048015114600445188043042a012462a87f30ec612e4231810f13ea22944508659128a156c011801f01c604ec2b081731ad6002c05780b7016200340c085b3148e19d40f8401f8012228c0088a310d3e010c024801b1476000432c8945004610c415a822d162e156c003801518aa1fcc3b187d301be2294450814f17261e7c047801d019e007c05880ab0376008622d811303ba070c0ed8094803f35ac18a801f06c50076004801114620ad4139824b0086012400d8a3b000225140118431003208b458b8015000e00746b5831500410076004801114622e4c0478001128a228c05881890039008e1f083e5016e0032010c02317a10076004801114620ad4000869f0d7e251402180b703c5006600d8a3b0002001c004801511460044518869f0086012462a87f10ade12e415a80e101be043c4fa811500b60354063817301c6053c5c9879f011e00c400e8659128a08b403f81c3003202c408f8094803b108c2ae831300e2070c00c809503b206ec0588084803700040038009002a00445188043009231543f8856f0972118c00d84d50862037c065401b801200540218215009231543f7810f003a27d2000c009002a010c10a804918aa1fbc08789f50002006c00ec135027228f41b3800c8037000406c80cf003a00240318007002a00445188043009231543f8856f056a043c4fa80fd114a228451d8d6b062a033400d801f198a2f3408b8bd6803f017408d8bf5180202cc04381a10e890006010801d0012018c0038015002228c4021804918aa1fc42b782b5003e28ec6b58315019a006c0008023823630ba00fc021003a00240318007002a00445188043042a012462a87f30ec61fc42b784b908c60ad408789f5114a22846ad801f0cb2038c02a856100c20d64005831300720ecc67d800c80430024031804300920f841f383db1476003411d8a3c803b00240318007002a00445188043009231543f8856f0972118c15a810f13ea016c06a817301c6007c51d83e10039007e6ad803b0cb200bc13b401d8012010c0248007021e27d407e8015042a) (q (ReplayFast.packedGroup 3 0x524120803702f203d40f381ed0b4a088c37380bb0b22005c12786b700d2064a001c00908620004002801309aa000c0378069001600dc0d581ed00a20894003400b80d201bc26a816902fa0144003c1070231000e00080130012000c00082c90862010c0248005021e0044003803700ca027c0bc81290ab622c44598a9113f2003c0f6800d0972038c2d781a502e6002c270401380120b2421880430092001c002846d002206bc27287f10ade004c04f817915220334547401381a606ac02d80430092001c002846d001210c40d784e50fe215bc164810f002205e400980cd14122a440b9806701c60162009c0d300b6) (ReplayFast.packedGroup 0 0x800901be0b2400184d70cf6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22957 : (runProg 6 (evenMask 217) (s22957,get4 s22957 0) p22957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h63 h64 h70 h78 h80 h87 h90 h93 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1184 87),(R (R Z5258 u29 29) u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2089,Z7130,Z2089,Z2089⟩,(R u87 Z2823 87)⟩,⟨⟨Z192,(R (R Z4078 u29 29) u93 93),Z192,Z192⟩,⟨Z1368,(R Z5494 u22 22),Z1368,Z1368⟩,(R u107 Z2278 107),Z2989⟩,⟨⟨(R u43 Z525 43),(R Z4743 u8 8),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u80 Z1670 80),Z5854,(R u80 Z1670 80),(R u80 Z1670 80)⟩,(R u113 Z2506 113),Z3301⟩,⟨⟨(R u90 Z927 90),(R Z4884 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1887,Z6468,Z1887,Z1887⟩,Z2671,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,Z5310,Z1201,Z1201⟩,⟨Z2175,(R Z7736 u94 94),Z2175,Z2175⟩,Z2868⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z4269 u20 20) u29 29) u93 93),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1412,Z5668,Z1412,Z1412⟩,(R u109 Z2317 109),(R u107 Z3041 107)⟩,⟨⟨Z589,(R Z4781 u8 8),Z589,Z589⟩,⟨Z1756,(R Z6056 u70 70),Z1756,Z1756⟩,(R u49 Z2528 49),Z3318⟩,⟨⟨Z986,(R Z4940 u20 20),Z986,Z986⟩,⟨Z1956,(R Z6568 u64 64),Z1956,Z1956⟩,(R u113 Z2712 113),Z3555⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1240,(R (R (R Z5368 u20 20) u29 29) u93 93),Z1240,Z1240⟩,⟨(R u43 Z2224 43),(R (R Z7796 u64 64) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2888⟩,⟨⟨(R u87 Z345 87),(R (R Z4520 u29 29) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1450 90),(R (R Z5722 u29 29) u93 93),(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u45 Z2335 45),Z3102⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4808 u8 8) u22 22),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u107 Z1819 107),Z6128,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2578 49),Z3372⟩,⟨⟨Z1036,(R (R Z5003 u29 29) u93 93),Z1036,Z1036⟩,⟨(R Z2018 u47 47),(R Z6725 u70 70),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2764,Z3618⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z3983 u8 8),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u90 Z1341 90),(R (R (R Z5458 u22 22) u29 29) u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u43 Z2245 43),Z2958⟩,⟨⟨Z455,Z4560,Z455,Z455⟩,⟨(R u87 Z1603 87),(R (R Z5747 u29 29) u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R (R Z2456 u47 47) u64 64),(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4857 u8 8) u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R Z6348 u64 64),Z1862,Z1862⟩,Z2640,Z3433⟩,⟨⟨Z1125,Z5038,Z1125,Z1125⟩,⟨Z2060,Z6869,Z2060,Z2060⟩,Z2784,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1188 87),(R (R Z5262 u29 29) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2096,Z7523,Z2096,Z2096⟩,Z2843⟩,⟨⟨(R u1 Z199 1),Z4098,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1382,(R Z5503 u22 22),Z1382,Z1382⟩,(R u45 Z2301 45),Z2993⟩,⟨⟨(R u107 Z548 107),(R Z4749 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5972,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2513 113),Z3305⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4890 u8 8),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u45 Z1892 45),Z6484,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2676,Z3517⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R Z5321 u20 20) u22 22),(R (R (R Z1226 u8 8) u20 20) u23 23),(R (R (R Z1226 u8 8) u20 20) u23 23)⟩,⟨Z2196,Z7744,Z2196,Z2196⟩,Z2872⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R (R Z4326 u22 22) u29 29) u93 93),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1423,(R (R Z5708 u29 29) u93 93),Z1423,Z1423⟩,(R u109 Z2322 109),Z3067⟩,⟨⟨(R u80 Z608 80),(R (R Z4789 u8 8) u20 20),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1774,(R Z6070 u70 70),Z1774,Z1774⟩,(R u49 Z2532 49),Z3322⟩,⟨⟨Z1019,(R Z4949 u20 20),Z1019,Z1019⟩,⟨Z1964,(R Z6580 u94 94),Z1964,Z1964⟩,(R u113 Z2719 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1246,(R Z5379 u20 20),Z1246,Z1246⟩,⟨(R u107 Z2228 107),(R Z7841 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2892⟩,⟨⟨Z385,(R (R Z4532 u29 29) u93 93),Z385,Z385⟩,⟨(R u90 Z1454 90),(R (R Z5729 u29 29) u93 93),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u109 Z2358 109),(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z776,(R Z4841 u8 8),Z776,Z776⟩,⟨Z1840,Z6160,Z1840,Z1840⟩,(R u49 Z2591 49),Z3378⟩,⟨⟨Z1041,(R (R Z5007 u29 29) u93 93),Z1041,Z1041⟩,⟨Z2043,Z6800,Z2043,Z2043⟩,Z2771,Z3635⟩⟩,⟨⟨⟨Z173,(R Z4004 u8 8),Z173,Z173⟩,⟨(R u90 Z1348 90),(R Z5473 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u43 Z2249 43),(R Z2970 u26 26)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4576,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1625,Z5755,Z1625,Z1625⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,(R Z6368 u94 94),Z1869,Z1869⟩,(R Z2651 u20 20),Z3460⟩,⟨⟨(R (R Z1145 u70 70) u94 94),Z5044,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2076,(R Z6873 u64 64),Z2076,Z2076⟩,(R u63 Z2789 63),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1192 87),(R (R Z5266 u29 29) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7622 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2852⟩,⟨⟨(R u65 Z237 65),Z4205,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1387,(R (R Z5657 u29 29) u93 93),Z1387,Z1387⟩,(R u45 Z2309 45),(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4773 u8 8) u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6005,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2520 113),Z3309⟩,⟨⟨(R u87 Z967 87),(R Z4899 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u109 Z1925 109),Z6504,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2680,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1231 87),(R (R (R Z5352 u20 20) u29 29) u93 93),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2204,(R Z7753 u64 64),Z2204,Z2204⟩,Z2878⟩,⟨⟨(R u87 Z332 87),(R (R Z4469 u29 29) u93 93),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1441 90),(R (R Z5712 u29 29) u93 93),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u109 Z2326 109),(R Z3078 u64 64)⟩,⟨⟨(R u45 Z633 45),(R (R Z4793 u8 8) u20 20),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1780,(R Z6084 u70 70),Z1780,Z1780⟩,(R u113 Z2552 113),Z3328⟩,⟨⟨Z1027,(R Z4957 u22 22),Z1027,Z1027⟩,⟨(R Z1991 u70 70),(R (R Z6597 u64 64) u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2742,Z3599⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1278 u26 26),(R Z5404 u20 20),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2236 107),Z2916⟩,⟨⟨Z389,(R (R Z4541 u29 29) u93 93),Z389,Z389⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R Z5735 u29 29) u93 93),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,(R u109 (R u78 Z2362 78) 109),(R u109 Z3137 109)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z4849 u8 8) u29 29) u93 93),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1847,Z6300,Z1847,Z1847⟩,(R u113 Z2605 113),Z3385⟩,⟨⟨(R (R Z1067 u22 22) u29 29),Z5022,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2048,Z6833,Z2048,Z2048⟩,Z2776,Z3653⟩⟩,⟨⟨⟨Z180,(R Z4020 u8 8),Z180,Z180⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5479 u22 22),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u107 Z2269 107),Z2975⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4628,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1636,Z5772,Z1636,Z1636⟩,(R u49 Z2491 49),(R Z3207 u94 94)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4873 u8 8),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1876,(R Z6416 u94 94),Z1876,Z1876⟩,Z2659,Z3467⟩,⟨⟨(R u87 Z1176 87),Z5052,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2080,(R (R Z6962 u70 70) u94 94),Z2080,Z2080⟩,(R u63 Z2795 63),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1196 87),Z5289,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7667,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4211 u29 29) u93 93),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1408,(R (R Z5661 u29 29) u93 93),Z1408,Z1408⟩,(R u109 Z2313 109),(R u43 Z3019 43)⟩,⟨⟨Z568,(R Z4777 u8 8),Z568,Z568⟩,⟨Z1748,(R Z6036 u70 70),Z1748,Z1748⟩,(R u49 Z2524 49),(R Z3314 u127 127)⟩,⟨⟨Z971,Z4928,Z971,Z971⟩,⟨Z1943,Z6546,Z1943,Z1943⟩,(R u49 Z2694 49),Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1236 87),(R (R (R Z5364 u20 20) u29 29) u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2213 43),(R (R Z7786 u64 64) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2882⟩,⟨⟨Z341,(R (R Z4514 u29 29) u93 93),Z341,Z341⟩,⟨Z1446,(R (R Z5718 u29 29) u93 93),Z1446,Z1446⟩,(R u45 Z2330 45),Z3096⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R (R Z4802 u8 8) u22 22) u29 29) u93 93),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u43 Z1789 43),(R (R Z6100 u64 64) u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2556 113),Z3352⟩,⟨⟨Z1031,Z4994,Z1031,Z1031⟩,⟨(R Z1995 u70 70),Z6624,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R Z2757 u22 22),Z3604⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R Z1306 u93 93),(R (R (R Z5454 u22 22) u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u107 Z2240 107),Z2946⟩,⟨⟨(R u80 Z399 80),(R (R Z4547 u29 29) u93 93),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1578,(R (R Z5741 u29 29) u93 93),Z1578,Z1578⟩,(R u109 (R u107 Z2409 107) 109),Z3176⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R (R Z4853 u8 8) u29 29) u93 93),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1853,Z6320,Z1853,Z1853⟩,Z2626,Z3415⟩,⟨⟨Z1078,Z5027,Z1078,Z1078⟩,⟨Z2052,(R Z6850 u94 94),Z2052,Z2052⟩,Z2780,Z3680⟩⟩,⟨⟨⟨Z188,(R Z4036 u8 8),Z188,Z188⟩,⟨Z1360,(R Z5484 u22 22),Z1360,Z1360⟩,(R u107 Z2273 107),Z2984⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4736 u8 8) u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u80 Z1657 80),Z5792,(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u49 Z2496 49),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R u90 Z920 90),(R Z4879 u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1882,Z6452,Z1882,Z1882⟩,Z2665,Z3493⟩,⟨⟨(R u87 Z1180 87),(R (R Z5247 u29 29) u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2084,(R (R (R Z7008 u64 64) u70 70) u94 94),Z2084,Z2084⟩,Z2816,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1185 87),(R (R Z5259 u29 29) u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2091,(R (R Z7144 u64 64) u94 94),Z2091,Z2091⟩,(R Z2834 u127 127)⟩,⟨⟨Z193,(R (R Z4079 u29 29) u93 93),Z193,Z193⟩,⟨Z1369,(R Z5496 u22 22),Z1369,Z1369⟩,(R u45 Z2298 45),(R u90 Z2990 90)⟩,⟨⟨(R u43 Z530 43),(R Z4744 u8 8),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u80 Z1671 80),Z5866,(R u80 Z1671 80),(R u80 Z1671 80)⟩,(R u113 Z2507 113),Z3302⟩,⟨⟨Z932,(R Z4885 u8 8),Z932,Z932⟩,⟨Z1888,Z6470,Z1888,Z1888⟩,Z2672,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z5316 u20 20) u22 22) u29 29) u93 93),(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1222 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2176,(R (R Z7740 u64 64) u94 94),Z2176,Z2176⟩,Z2869⟩,⟨⟨Z300,(R (R (R Z4270 u20 20) u29 29) u93 93),Z300,Z300⟩,⟨Z1413,Z5670,Z1413,Z1413⟩,(R u109 Z2319 109),(R u107 Z3045 107)⟩,⟨⟨(R Z590 u16 16),(R Z4782 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1768,(R Z6060 u70 70),Z1768,Z1768⟩,(R u49 Z2529 49),Z3319⟩,⟨⟨Z1016,(R (R (R Z4941 u20 20) u29 29) u93 93),Z1016,Z1016⟩,⟨Z1959,(R Z6572 u94 94),Z1959,Z1959⟩,(R u113 Z2713 113),Z3557⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1242,(R (R (R Z5369 u20 20) u29 29) u93 93),Z1242,Z1242⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7802 u64 64),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z2889⟩,⟨⟨(R u87 Z346 87),(R (R Z4522 u29 29) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1451 90),(R (R Z5723 u29 29) u93 93),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u45 Z2337 45),Z3103⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4809 u8 8) u22 22),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u107 Z1827 107),Z6132,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2579 49),Z3373⟩,⟨⟨Z1037,(R (R Z5004 u29 29) u93 93),Z1037,Z1037⟩,⟨(R Z2020 u47 47),Z6742,(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2768,Z3620⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3984 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1342 90),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u43 Z2246 43),Z2960⟩,⟨⟨Z459,Z4566,Z459,Z459⟩,⟨(R u87 Z1606 87),(R (R Z5748 u29 29) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R (R Z2457 u16 16) u47 47),(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4865 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,Z6352,Z1863,Z1863⟩,Z2642,Z3434⟩,⟨⟨Z1128,Z5040,Z1128,Z1128⟩,⟨Z2061,Z6870,Z2061,Z2061⟩,Z2785,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1189 87),(R (R Z5263 u29 29) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2097,(R (R Z7538 u64 64) u94 94),Z2097,Z2097⟩,Z2844⟩,⟨⟨(R u1 Z200 1),Z4104,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1383,(R (R Z5653 u29 29) u93 93),Z1383,Z1383⟩,(R u45 Z2306 45),Z2999⟩,⟨⟨(R u107 Z551 107),(R (R Z4768 u8 8) u20 20),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5980,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2516 113),Z3306⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4894 u8 8),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u45 Z1904 45),Z6488,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2677,Z3519⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1228 87),(R (R Z5323 u20 20) u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2201,Z7745,Z2201,Z2201⟩,Z2873⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R (R Z4328 u22 22) u29 29) u93 93),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1432,(R (R Z5709 u29 29) u93 93),Z1432,Z1432⟩,(R u109 Z2323 109),(R Z3073 u64 64)⟩,⟨⟨Z615,(R (R Z4790 u8 8) u20 20),Z615,Z615⟩,⟨Z1775,(R Z6072 u70 70),Z1775,Z1775⟩,(R u113 Z2549 113),Z3324⟩,⟨⟨Z1022,(R Z4950 u20 20),Z1022,Z1022⟩,⟨Z1965,(R Z6584 u94 94),Z1965,Z1965⟩,(R u113 Z2720 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R Z5382 u20 20),Z1254,Z1254⟩,(R u107 Z2229 107),(R u49 Z2895 49)⟩,⟨⟨Z386,(R (R Z4534 u29 29) u93 93),Z386,Z386⟩,⟨(R u90 Z1455 90),(R (R Z5730 u29 29) u93 93),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u109 (R u78 Z2359 78) 109),(R u45 Z3111 45)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4842 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1841,Z6164,Z1841,Z1841⟩,(R u113 Z2602 113),Z3380⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R Z5008 u29 29) u93 93),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,Z2773,Z3637⟩⟩,⟨⟨⟨Z174,(R (R (R Z4005 u8 8) u29 29) u93 93),Z174,Z174⟩,⟨(R u90 Z1349 90),(R Z5474 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u43 Z2250 43),(R Z2971 u26 26)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4592,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1626,Z5759,Z1626,Z1626⟩,(R u80 Z2481 80),Z3195⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4870 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,Z6372,Z1870,Z1870⟩,(R Z2652 u20 20),Z3463⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z5045,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2077,(R Z6934 u70 70),Z2077,Z2077⟩,Z2790,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1193 87),Z5272,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7644,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2853⟩,⟨⟨(R u65 Z239 65),Z4207,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1388,(R (R Z5658 u29 29) u93 93),Z1388,Z1388⟩,(R u45 Z2310 45),(R u43 Z3015 43)⟩,⟨⟨(R u107 Z558 107),(R Z4774 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1731,Z6006,Z1731,Z1731⟩,(R u113 Z2521 113),(R Z3311 u127 127)⟩,⟨⟨(R u87 Z968 87),(R Z4901 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1930 109),(R Z6536 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2681,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1232 87),(R Z5353 u20 20),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2205,(R (R Z7775 u64 64) u94 94),Z2205,Z2205⟩,Z2879⟩,⟨⟨Z333,(R (R Z4471 u29 29) u93 93),Z333,Z333⟩,⟨(R u90 Z1442 90),(R (R Z5713 u29 29) u93 93),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 Z2327 109),Z3083⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4794 u8 8) u20 20),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1781,(R Z6088 u70 70),Z1781,Z1781⟩,(R u113 Z2553 113),Z3333⟩,⟨⟨Z1028,(R Z4963 u22 22),Z1028,Z1028⟩,⟨(R Z1992 u70 70),(R (R Z6598 u64 64) u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2748,Z3601⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5443 u22 22) u29 29) u93 93),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u107 Z2237 107),(R u113 Z2928 113)⟩,⟨⟨(R u80 Z396 80),(R (R Z4543 u29 29) u93 93),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z5738 u29 29) u93 93),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,(R u109 Z2363 109),(R u109 Z3139 109)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R (R Z4850 u8 8) u29 29) u93 93),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1849,Z6304,Z1849,Z1849⟩,(R u113 Z2614 113),Z3388⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5023,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2049,Z6840,Z2049,Z2049⟩,Z2777,Z3654⟩⟩,⟨⟨⟨Z182,(R Z4021 u8 8),Z182,Z182⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5481 u22 22),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u107 Z2270 107),(R u90 Z2976 90)⟩,⟨⟨(R u78 Z498 78),Z4636,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5777,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2492 49),(R Z3208 u94 94)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4874 u8 8),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1877,Z6420,Z1877,Z1877⟩,Z2660,Z3488⟩,⟨⟨(R u87 Z1177 87),Z5054,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2081,(R Z6993 u70 70),Z2081,Z2081⟩,(R u63 Z2801 63),Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R u87 Z1197 87),Z5290,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7672 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4212 u29 29) u93 93),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1409,Z5664,Z1409,Z1409⟩,(R u109 Z2314 109),(R u107 Z3028 107)⟩,⟨⟨Z579,(R Z4778 u8 8),Z579,Z579⟩,⟨Z1749,(R Z6044 u70 70),Z1749,Z1749⟩,(R u49 Z2525 49),(R Z3315 u127 127)⟩,⟨⟨(R u87 Z979 87),Z4929,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1949,Z6548,Z1949,Z1949⟩,(R u49 Z2699 49),Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1237 87),(R (R (R Z5365 u20 20) u29 29) u93 93),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2214 43),(R (R Z7790 u64 64) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2883⟩,⟨⟨(R u87 Z342 87),(R (R Z4515 u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1447,(R (R Z5719 u29 29) u93 93),Z1447,Z1447⟩,(R u45 Z2331 45),Z3099⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4804 u8 8) u22 22),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u43 Z1801 43),Z6112,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2557 113),Z3353⟩,⟨⟨Z1032,Z4996,Z1032,Z1032⟩,⟨Z1996,(R Z6628 u64 64),Z1996,Z1996⟩,(R Z2759 u22 22),Z3613⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u90 Z1335 90),(R (R (R Z5455 u22 22) u29 29) u93 93),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u107 Z2241 107),Z2947⟩,⟨⟨(R Z402 u70 70),(R (R Z4548 u29 29) u93 93),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u63 Z1579 63),(R (R Z5743 u29 29) u93 93),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u109 (R u107 Z2419 107) 109),Z3177⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R (R Z4854 u8 8) u29 29) u93 93),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1856,Z6324,Z1856,Z1856⟩,Z2628,Z3417⟩,⟨⟨(R u87 Z1084 87),Z5031,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2054,(R (R Z6855 u64 64) u94 94),Z2054,Z2054⟩,Z2781,Z3683⟩⟩,⟨⟨⟨Z189,(R Z4042 u8 8),Z189,Z189⟩,⟨Z1361,(R Z5485 u22 22),Z1361,Z1361⟩,(R u107 Z2274 107),(R u90 Z2985 90)⟩,⟨⟨Z512,(R Z4739 u8 8),Z512,Z512⟩,⟨Z1660,Z5793,Z1660,Z1660⟩,(R u49 Z2497 49),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R u90 Z923 90),(R Z4880 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,Z6456,Z1884,Z1884⟩,Z2666,Z3495⟩,⟨⟨(R u87 Z1181 87),Z5248,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2085,(R (R Z7026 u64 64) u70 70),Z2085,Z2085⟩,(R u87 Z2817 87),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1186 87),(R (R Z5260 u29 29) u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2092,(R (R Z7264 u64 64) u94 94),Z2092,Z2092⟩,Z2840⟩,⟨⟨Z194,(R (R Z4080 u29 29) u93 93),Z194,Z194⟩,⟨Z1371,(R Z5497 u22 22),Z1371,Z1371⟩,(R u45 Z2299 45),(R u90 Z2991 90)⟩,⟨⟨(R u43 Z531 43),(R Z4746 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1673 u94 94),Z5869,(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2508 113),Z3303⟩,⟨⟨Z936,(R Z4886 u8 8),Z936,Z936⟩,⟨Z1889,Z6472,Z1889,Z1889⟩,Z2673,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z5317 u20 20) u22 22),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2177,Z7742,Z2177,Z2177⟩,Z2870⟩,⟨⟨Z315,(R (R (R Z4271 u20 20) u29 29) u93 93),Z315,Z315⟩,⟨Z1419,Z5678,Z1419,Z1419⟩,(R u109 Z2320 109),Z3052⟩,⟨⟨Z593,(R (R Z4787 u8 8) u20 20),Z593,Z593⟩,⟨Z1769,(R Z6064 u70 70),Z1769,Z1769⟩,(R u49 Z2530 49),Z3320⟩,⟨⟨Z1017,(R Z4942 u20 20),Z1017,Z1017⟩,⟨Z1960,(R Z6576 u94 94),Z1960,Z1960⟩,(R u113 Z2714 113),Z3560⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1243,(R (R (R Z5370 u20 20) u29 29) u93 93),Z1243,Z1243⟩,⟨(R u107 Z2226 107),(R Z7822 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2890⟩,⟨⟨Z348,(R (R Z4524 u29 29) u93 93),Z348,Z348⟩,⟨(R u90 Z1452 90),(R (R Z5726 u29 29) u93 93),(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u109 Z2356 109),Z3104⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4811 u8 8) u22 22),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u107 Z1828 107),(R Z6136 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2587 49),Z3375⟩,⟨⟨Z1038,(R (R Z5005 u29 29) u93 93),Z1038,Z1038⟩,⟨(R Z2021 u47 47),Z6758,(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2769,Z3632⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z3986 u8 8) u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u90 Z1343 90),(R (R (R Z5460 u22 22) u29 29) u93 93),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u43 Z2247 43),Z2963⟩,⟨⟨Z463,Z4568,Z463,Z463⟩,⟨(R u87 Z1615 87),(R (R Z5750 u29 29) u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3184 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4866 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,Z6356,Z1866,Z1866⟩,Z2645,Z3437⟩,⟨⟨Z1134,Z5042,Z1134,Z1134⟩,⟨Z2063,Z6871,Z2063,Z2063⟩,Z2786,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1190 87),(R (R Z5264 u29 29) u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2099,(R Z7556 u64 64),Z2099,Z2099⟩,Z2847⟩,⟨⟨(R u1 Z206 1),Z4106,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1384,(R (R Z5654 u29 29) u93 93),Z1384,Z1384⟩,(R u45 Z2307 45),(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u107 Z554 107),(R (R Z4769 u8 8) u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5992,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2518 113),Z3307⟩,⟨⟨(R Z960 u20 20),(R Z4895 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1918 109),(R Z6492 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2678,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1229 87),(R (R Z5324 u20 20) u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2202,Z7746,Z2202,Z2202⟩,Z2876⟩,⟨⟨(R u87 Z329 87),(R Z4338 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z5710 u29 29) u93 93),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,(R u109 Z2324 109),(R Z3075 u64 64)⟩,⟨⟨Z618,(R (R Z4791 u8 8) u20 20),Z618,Z618⟩,⟨Z1778,(R Z6076 u70 70),Z1778,Z1778⟩,(R u113 Z2550 113),Z3325⟩,⟨⟨Z1024,(R Z4954 u22 22),Z1024,Z1024⟩,⟨Z1967,(R Z6592 u94 94),Z1967,Z1967⟩,(R u113 Z2726 113),Z3582⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5386 u20 20),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u107 Z2230 107),(R u49 Z2898 49)⟩,⟨⟨(R u80 Z387 80),(R (R Z4536 u29 29) u93 93),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1464,(R (R Z5733 u29 29) u93 93),Z1464,Z1464⟩,(R u109 Z2360 109),(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4846 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1843,(R Z6168 u64 64),Z1843,Z1843⟩,(R u113 Z2603 113),Z3382⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5009 u29 29) u93 93),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2046,Z6822,Z2046,Z2046⟩,Z2774,Z3639⟩⟩,⟨⟨⟨Z176,(R (R (R Z4006 u8 8) u29 29) u93 93),Z176,Z176⟩,⟨(R u90 Z1353 90),(R Z5476 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u43 Z2251 43),(R Z2972 u26 26)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4596,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1627,Z5766,Z1627,Z1627⟩,Z2482,Z3205⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4871 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R Z6400 u64 64),Z1873,Z1873⟩,(R Z2653 u20 20),Z3464⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z5048,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2078,(R (R Z6950 u70 70) u94 94),Z2078,Z2078⟩,(R u63 Z2792 63),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3814,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1194 87),Z5273,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7647,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2856⟩,⟨⟨(R Z244 u70 70),(R (R Z4209 u29 29) u93 93),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1391,(R (R Z5659 u29 29) u93 93),Z1391,Z1391⟩,(R u45 Z2311 45),(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨Z565,(R Z4775 u8 8),Z565,Z565⟩,⟨Z1742,Z6008,Z1742,Z1742⟩,Z2522,(R Z3312 u127 127)⟩,⟨⟨(R u87 Z969 87),(R Z4922 u22 22),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1931 109),Z6540,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2682 49),Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1233 87),(R Z5360 u20 20),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2206,(R Z7776 u94 94),Z2206,Z2206⟩,Z2880⟩,⟨⟨(R u87 Z336 87),(R (R Z4472 u29 29) u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1443 90),(R (R Z5714 u29 29) u93 93),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u109 Z2328 109),Z3089⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4796 u8 8) u20 20),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1782,(R Z6092 u70 70),Z1782,Z1782⟩,(R u113 Z2554 113),Z3339⟩,⟨⟨Z1029,(R (R Z4991 u29 29) u93 93),Z1029,Z1029⟩,⟨(R Z1993 u70 70),(R (R Z6600 u64 64) u94 94),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2751,Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1283 90),(R Z5446 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u107 Z2238 107),(R u113 Z2934 113)⟩,⟨⟨(R u80 Z397 80),(R (R Z4544 u29 29) u93 93),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z5739 u29 29) u93 93),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u109 (R u78 Z2364 78) 109),(R (R Z3153 u93 93) u127 127)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R Z4851 u8 8) u29 29) u93 93),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1850,Z6312,Z1850,Z1850⟩,(R u113 Z2616 113),Z3412⟩,⟨⟨(R u87 Z1071 87),Z5025,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2050,Z6842,Z2050,Z2050⟩,Z2778,Z3658⟩⟩,⟨⟨⟨Z186,(R Z4023 u8 8),Z186,Z186⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5482 u22 22),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u107 Z2271 107),(R u90 Z2979 90)⟩,⟨⟨(R u90 Z499 90),Z4644,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5783,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2494 49),(R Z3209 u94 94)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4876 u8 8),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1878,Z6440,Z1878,Z1878⟩,Z2662,Z3489⟩,⟨⟨(R u87 Z1178 87),(R (R (R Z5197 u20 20) u29 29) u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2082,(R Z6994 u70 70),Z2082,Z2082⟩,(R u63 Z2804 63),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1198 87),Z5305,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7677 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2866 u64 64)⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4220,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1410,Z5665,Z1410,Z1410⟩,(R u109 Z2315 109),(R u107 Z3033 107)⟩,⟨⟨(R Z587 u16 16),(R Z4779 u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,(R Z6048 u70 70),Z1754,Z1754⟩,(R u49 Z2526 49),Z3316⟩,⟨⟨(R u87 Z980 87),Z4932,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1950,Z6552,Z1950,Z1950⟩,(R u49 Z2700 49),Z3551⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3860,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1238,(R (R (R Z5366 u20 20) u29 29) u93 93),Z1238,Z1238⟩,⟨(R u43 Z2222 43),(R (R Z7793 u64 64) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2884⟩,⟨⟨(R u87 Z343 87),(R (R Z4516 u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1448,(R (R Z5720 u29 29) u93 93),Z1448,Z1448⟩,(R u45 Z2332 45),Z3100⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R Z4805 u8 8) u22 22),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u107 Z1815 107),Z6116,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2558 113),Z3357⟩,⟨⟨Z1033,Z5000,Z1033,Z1033⟩,⟨Z2006,(R Z6708 u64 64),Z2006,Z2006⟩,(R Z2760 u22 22),Z3614⟩⟩,⟨⟨⟨Z150,(R (R Z3930 u29 29) u93 93),Z150,Z150⟩,⟨(R u90 Z1336 90),(R (R (R Z5456 u22 22) u29 29) u93 93),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u43 Z2243 43),Z2952⟩,⟨⟨(R u1 Z414 1),Z4554,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 Z1582 63),(R (R Z5744 u29 29) u93 93),(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u109 (R u107 Z2421 107) 109),(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z4855 u8 8) u29 29) u93 93),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1858,Z6332,Z1858,Z1858⟩,Z2634,Z3418⟩,⟨⟨(R Z1093 u93 93),Z5034,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2055,Z6857,Z2055,Z2055⟩,Z2782,Z3684⟩⟩,⟨⟨⟨Z190,Z4056,Z190,Z190⟩,⟨Z1362,(R Z5486 u22 22),Z1362,Z1362⟩,(R u107 Z2276 107),(R u90 Z2987 90)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4740 u8 8) u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u80 Z1661 80),Z5798,(R u80 Z1661 80),(R u80 Z1661 80)⟩,(R u49 Z2499 49),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R u90 Z924 90),(R Z4881 u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,(R Z6460 u94 94),Z1885,Z1885⟩,Z2668,Z3496⟩,⟨⟨(R u87 Z1182 87),Z5252,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2087,(R (R Z7035 u64 64) u70 70),Z2087,Z2087⟩,Z2819,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1187 87),(R (R Z5261 u29 29) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2094,(R (R Z7460 u64 64) u94 94),Z2094,Z2094⟩,Z2841⟩,⟨⟨(R u1 Z195 1),Z4088,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,(R Z5499 u22 22),Z1381,Z1381⟩,(R u45 Z2300 45),(R u90 Z2992 90)⟩,⟨⟨(R u107 Z547 107),(R Z4748 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1678,(R Z5956 u70 70),Z1678,Z1678⟩,(R u113 Z2511 113),Z3304⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z4887 u8 8),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1890,Z6476,Z1890,Z1890⟩,Z2674,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),(R (R Z5319 u20 20) u22 22),(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23),(R (R (R (R Z1224 u8 8) u20 20) u22 22) u23 23)⟩,⟨Z2178,Z7743,Z2178,Z2178⟩,Z2871⟩,⟨⟨Z318,(R (R (R Z4272 u20 20) u29 29) u93 93),Z318,Z318⟩,⟨Z1420,Z5705,Z1420,Z1420⟩,(R u109 Z2321 109),Z3056⟩,⟨⟨(R u80 Z602 80),(R (R (R (R Z4788 u8 8) u20 20) u29 29) u93 93),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1770,(R (R Z6068 u70 70) u94 94),Z1770,Z1770⟩,(R u49 Z2531 49),Z3321⟩,⟨⟨Z1018,(R Z4947 u20 20),Z1018,Z1018⟩,⟨Z1962,(R Z6578 u94 94),Z1962,Z1962⟩,(R u113 Z2718 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1245,(R (R (R Z5371 u20 20) u29 29) u93 93),Z1245,Z1245⟩,⟨(R u107 Z2227 107),(R Z7831 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2891⟩,⟨⟨(R u80 Z384 80),(R (R Z4528 u29 29) u93 93),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u90 Z1453 90),(R (R Z5727 u29 29) u93 93),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u109 Z2357 109),Z3105⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z4838 u8 8) u29 29) u93 93),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1837,Z6140,Z1837,Z1837⟩,(R u49 Z2588 49),Z3376⟩,⟨⟨Z1040,(R (R Z5006 u29 29) u93 93),Z1040,Z1040⟩,⟨Z2032,Z6787,Z2032,Z2032⟩,Z2770,Z3633⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z3988 u8 8) u20 20),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1347 90),(R (R (R Z5461 u22 22) u29 29) u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u43 Z2248 43),(R Z2968 u26 26)⟩,⟨⟨Z474,Z4572,Z474,Z474⟩,⟨(R (R Z1621 u93 93) u127 127),Z5754,(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3186⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4868 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,Z6364,Z1867,Z1867⟩,(R Z2650 u20 20),Z3439⟩,⟨⟨(R (R Z1142 u70 70) u94 94),Z5043,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2066,Z6872,Z2066,Z2066⟩,Z2787,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1191 87),(R (R Z5265 u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2101,(R (R Z7604 u64 64) u94 94),Z2101,Z2101⟩,Z2850⟩,⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1385,(R (R Z5655 u29 29) u93 93),Z1385,Z1385⟩,(R u45 Z2308 45),(R u43 Z3009 43)⟩,⟨⟨(R u107 Z556 107),(R Z4772 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5996 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2519 113),Z3308⟩,⟨⟨(R Z962 u23 23),(R Z4896 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1924 109),(R Z6500 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2679,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1230 87),(R (R Z5325 u20 20) u22 22),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2203,Z7748,Z2203,Z2203⟩,Z2877⟩,⟨⟨Z330,(R Z4340 u22 22),Z330,Z330⟩,⟨(R u90 Z1440 90),(R (R Z5711 u29 29) u93 93),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u109 Z2325 109),(R Z3077 u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R Z4792 u8 8) u20 20),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1779,(R Z6080 u70 70),Z1779,Z1779⟩,(R u113 Z2551 113),Z3326⟩,⟨⟨Z1026,(R (R (R Z4955 u22 22) u29 29) u93 93),Z1026,Z1026⟩,⟨Z1981,(R Z6596 u94 94),Z1981,Z1981⟩,Z2734,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5393 u20 20),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u107 Z2235 107),(R u49 Z2902 49)⟩,⟨⟨(R u80 Z388 80),(R (R Z4540 u29 29) u93 93),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R Z5734 u29 29) u93 93),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,(R u109 Z2361 109),(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4847 u8 8),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1844,Z6296,Z1844,Z1844⟩,(R u113 Z2604 113),Z3384⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5010 u29 29) u93 93),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2047,Z6823,Z2047,Z2047⟩,Z2775,Z3641⟩⟩,⟨⟨⟨Z179,(R (R (R Z4008 u8 8) u29 29) u93 93),Z179,Z179⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5477 u22 22),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u43 Z2252 43),Z2973⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4624,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1630,Z5768,Z1630,Z1630⟩,(R u49 Z2490 49),(R Z3206 u94 94)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4872 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,Z6404,Z1875,Z1875⟩,(R Z2654 u20 20),Z3465⟩,⟨⟨(R u87 Z1175 87),Z5049,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2079,(R Z6953 u70 70),Z2079,Z2079⟩,Z2793,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1195 87),Z5277,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7659 u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2859⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (R Z4210 u29 29) u93 93),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1407,(R (R Z5660 u29 29) u93 93),Z1407,Z1407⟩,(R (R u45 Z2312 45) u47 47),(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨Z567,(R Z4776 u8 8),Z567,Z567⟩,⟨Z1743,(R Z6032 u70 70),Z1743,Z1743⟩,(R u49 Z2523 49),(R Z3313 u127 127)⟩,⟨⟨Z970,(R (R Z4926 u29 29) u93 93),Z970,Z970⟩,⟨Z1939,Z6544,Z1939,Z1939⟩,(R u49 Z2688 49),Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1234 87),(R (R (R Z5363 u20 20) u29 29) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2212 43),(R (R Z7781 u64 64) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2881⟩,⟨⟨(R u87 Z340 87),(R (R Z4513 u29 29) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1444,(R (R Z5715 u29 29) u93 93),Z1444,Z1444⟩,Z2329,Z3095⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4797 u8 8) u20 20),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1784,(R Z6096 u70 70),Z1784,Z1784⟩,(R u113 Z2555 113),Z3341⟩,⟨⟨Z1030,Z4992,Z1030,Z1030⟩,⟨(R Z1994 u70 70),Z6616,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R Z2756 u22 22),Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1284 90),(R Z5451 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u107 Z2239 107),Z2942⟩,⟨⟨Z398,(R (R Z4545 u29 29) u93 93),Z398,Z398⟩,⟨Z1572,(R (R Z5740 u29 29) u93 93),Z1572,Z1572⟩,(R u109 (R u78 Z2365 78) 109),Z3158⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R (R Z4852 u8 8) u29 29) u93 93),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1851,(R Z6316 u94 94),Z1851,Z1851⟩,(R u113 Z2617 113),Z3413⟩,⟨⟨(R u87 Z1072 87),Z5026,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2051,(R Z6849 u94 94),Z2051,Z2051⟩,Z2779,Z3672⟩⟩,⟨⟨⟨Z187,(R Z4032 u8 8),Z187,Z187⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5483 u22 22),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u107 Z2272 107),(R u90 Z2982 90)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4734 u8 8),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5789,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2495 49),(R Z3210 u94 94)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4878 u8 8),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1879,(R Z6448 u64 64),Z1879,Z1879⟩,Z2663,Z3491⟩,⟨⟨(R u87 Z1179 87),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2083,(R (R Z7001 u70 70) u94 94),Z2083,Z2083⟩,(R Z2810 u23 23),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1199 87),Z5308,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2155,(R (R Z7704 u64 64) u94 94),Z2155,Z2155⟩,Z2867⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4224,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1411,Z5666,Z1411,Z1411⟩,(R u109 Z2316 109),(R u107 Z3035 107)⟩,⟨⟨(R Z588 u16 16),(R Z4780 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1755,(R Z6052 u70 70),Z1755,Z1755⟩,(R u49 Z2527 49),Z3317⟩,⟨⟨Z982,Z4935,Z982,Z982⟩,⟨Z1955,Z6560,Z1955,Z1955⟩,(R u113 Z2708 113),Z3553⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1239,(R (R (R Z5367 u20 20) u29 29) u93 93),Z1239,Z1239⟩,⟨(R u43 Z2223 43),(R (R Z7795 u64 64) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2885⟩,⟨⟨Z344,(R (R Z4518 u29 29) u93 93),Z344,Z344⟩,⟨Z1449,(R (R Z5721 u29 29) u93 93),Z1449,Z1449⟩,(R u45 Z2334 45),Z3101⟩,⟨⟨Z724,(R (R Z4806 u8 8) u22 22),Z724,Z724⟩,⟨(R u107 Z1818 107),Z6124,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2576 49),Z3359⟩,⟨⟨Z1034,(R (R Z5002 u29 29) u93 93),Z1034,Z1034⟩,⟨(R Z2017 u47 47),(R Z6712 u64 64),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2762,Z3616⟩⟩,⟨⟨⟨Z156,(R Z3981 u8 8),Z156,Z156⟩,⟨(R u90 Z1337 90),(R (R (R Z5457 u22 22) u29 29) u93 93),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u43 Z2244 43),Z2957⟩,⟨⟨(R u65 Z440 65),Z4556,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 Z1591 63),(R (R Z5745 u29 29) u93 93),(R u63 Z1591 63),(R u63 Z1591 63)⟩,Z2435,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z828 80),(R (R (R Z4856 u8 8) u29 29) u93 93),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1859,Z6340,Z1859,Z1859⟩,Z2636,Z3432⟩,⟨⟨Z1122,Z5036,Z1122,Z1122⟩,⟨Z2057,Z6863,Z2057,Z2057⟩,Z2783,Z3707⟩⟩,⟨⟨⟨Z191,(R (R Z4077 u29 29) u93 93),Z191,Z191⟩,⟨Z1365,(R Z5489 u22 22),Z1365,Z1365⟩,(R u107 Z2277 107),(R u90 Z2988 90)⟩,⟨⟨(R u43 Z522 43),(R Z4742 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u80 Z1668 80),Z5819,(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u49 Z2505 49),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨(R u90 Z926 90),(R Z4883 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1886,Z6464,Z1886,Z1886⟩,Z2669,Z3498⟩,⟨⟨(R u87 Z1183 87),Z5256,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2088,Z7129,Z2088,Z2088⟩,(R u87 Z2820 87),Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22957 ok22957)
