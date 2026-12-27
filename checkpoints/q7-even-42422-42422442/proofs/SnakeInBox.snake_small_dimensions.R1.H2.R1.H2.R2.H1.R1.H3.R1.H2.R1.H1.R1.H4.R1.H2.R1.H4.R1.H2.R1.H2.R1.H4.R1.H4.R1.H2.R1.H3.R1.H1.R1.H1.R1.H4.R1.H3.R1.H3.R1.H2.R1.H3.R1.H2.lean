import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s19907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398735384) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 954863182198341686) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 8707800041680603316260) (lf 13893181639) (lf 13893181639)) (lf 16040911047)) (node (node (lf 79791760605869319544422404) (lf 954876383787122766) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131661) (lf 1004399484933111844) (lf 26941055131661) (lf 26941055131661)) (lf 8707854107422429315212) (lf 139104664461525)) (node (node (lf 927820697673220230) (lf 1134990677303099416) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133603213631667) (lf 666607515399782408) (lf 133603213631667) (lf 133603213631667)) (lf 974937) (lf 3490065)) (node (node (lf 810731505810817156) (lf 1135006070465789982) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16845856939) (lf 1071971070053580814) (lf 16845856939) (lf 16845856939)) (lf 8389369933) (lf 3408207))) (node (node (node (lf 1335435) (lf 123158389325852) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 954876376337989696) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485861384) (lf 9002803834970951778346) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726059)) (node (node (lf 7379454317793767399558) (lf 1134986279256309776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879686309) (lf 122606687027238) (lf 11879686309) (lf 11879686309)) (lf 5436465229) (lf 135256306680024)) (node (node (lf 10035389090457605750792) (lf 900812289282998300) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987297813) (lf 6272559594774731063308) (lf 64324987297813) (lf 64324987297813)) (lf 1630359) (lf 3473695)) (node (node (lf 31337759301641) (lf 954875276826345502) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356211743) (lf 792714902036152340) (lf 35738356211743) (lf 35738356211743)) (lf 193520556769360) (lf 3318163))) (node (node (node (lf 9463472261) (lf 92369916002344) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 1004407179635572744) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 855780690384846896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135037413930598572)) (node (node (lf 7453250302387237781643) (lf 8265096187314162008080) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 122607358115888) (lf 4228177935) (lf 4228177935)) (lf 114912858316945) (lf 16980599021)) (node (node (lf 114910844559501) (lf 102258876825628) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638307680295) (lf 6494019602851450667020) (lf 34638307680295) (lf 34638307680295)) (lf 15101272217) (lf 3457325)) (node (node (lf 2080612379) (lf 7527082324569524437036) (lf 2080612379) (lf 2080612379)) (node (lf 12819316918) (lf 6567788577942053109796) (lf 12819316918) (lf 12819316918)) (lf 1990891) (lf 3375473))) (node (node (node (lf 11208302727) (lf 102258876825635) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881915957412) (lf 1004396184921784334) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 59928551661581) (lf 1099009162908434482) (lf 59928551661581) (lf 59928551661581)) (lf 202317119488048)) (node (node (lf 112711552868493) (lf 774702703086764056) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390276241) (lf 122609505796152) (lf 97318390276241) (lf 97318390276241)) (lf 1990867) (lf 3285391)) (node (node (lf 46732801122323) (lf 1008922871206674460) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638497305) (lf 882782497342423052) (lf 31339638497305) (lf 31339638497305)) (lf 1810587) (lf 3547567)) (node (node (lf 1288063580369010710) (lf 1008900880973955116) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 97926681079912863791333380) (lf 9002803831672416895012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906709733) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 10938990620) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 927843783054721082) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 765703199876530214) (lf 13893165191) (lf 13893165191)) (lf 7047028777)) (node (node (lf 110510650499207) (lf 1135030264486920288) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964941) (lf 122606552809508) (lf 59926403964941) (lf 59926403964941)) (lf 1504246261309063182) (lf 2023543)) (node (node (lf 1187857) (lf 100059182252060) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 747672308692598792) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 974871) (lf 3408153)) (node (node (lf 954862087250813060) (lf 102258876825630) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16980074677) (lf 738671706507608084) (lf 16980074677) (lf 16980074677)) (lf 15101305037) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 4295254046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1135023662652096576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 882798990016839722) (lf 128106595147913) (lf 128106595147913)) (lf 15772246187)) (node (node (lf 1812045835) (lf 9297933711458680799248) (lf 1812045835) (lf 1812045835)) (node (lf 11611185293) (lf 116009885696042) (lf 11611185293) (lf 11611185293)) (lf 53331750412305) (lf 1007675)) (node (node (lf 97316511015053) (lf 918828887084204060) (lf 97316511015053) (lf 97316511015053)) (node (lf 99517816152213) (lf 8559955859918876213260) (lf 99517816152213) (lf 99517816152213)) (lf 6510288981) (lf 3195173)) (node (node (lf 10330573011789929414664) (lf 6641602578033813061672) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592287) (lf 7231925398996240449556) (lf 4362592287) (lf 4362592287)) (lf 843877) (lf 3473761))) (node (node (node (lf 10000375941) (lf 1008900885470511148) (lf 10000375941) (lf 10000375941)) (node (lf 57728186064937) (lf 950349690724188172) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 9002866888664269963312) (lf 15772262603) (lf 15772262603)) (lf 16040935654)) (node (node (lf 42333143965709) (lf 1008889885857382424) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362477609) (lf 1044957720908464176) (lf 4362477609) (lf 4362477609)) (lf 123709085556937) (lf 16980549869)) (node (node (lf 14027202705) (lf 112155286831132) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 7674611223571009454092) (lf 135802505322663) (lf 135802505322663)) (lf 761931) (lf 3178809)) (node (node (lf 3959676955) (lf 7822239236948668891180) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 9002758795676143108132) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 8929278100447367282850) (lf 3277173))) (node (node (node (lf 13355835527) (lf 109964249595968) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 1062972117136277518) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1098982770468175928) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157)) (node (node (lf 918828891447050372) (lf 8264916047727113371672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318323159184) (lf 134154579509304) (lf 97318323159184) (lf 97318323159184)) (lf 64327135043605) (lf 3547567)) (node (node (lf 46731190509573) (lf 92363272028190) (lf 46731190509573) (lf 46731190509573)) (node (lf 11511056563710617616408) (lf 1098955282677432332) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1728667) (lf 3260741)) (node (node (lf 1245328) (lf 9298086849239174463532) (lf 1245328) (lf 1245328)) (node (lf 112713432342661) (lf 7674647265562168016932) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 100066497314844) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 918844280247222336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 9002812839971183280166) (lf 40136939708425) (lf 40136939708425)) (lf 15638241481)) (node (node (lf 92919001391241) (lf 819734300642738192) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 1044957720103157796) (lf 59926403915789) (lf 59926403915789)) (lf 131405666967695) (lf 2023667)) (node (node (lf 26939175854089) (lf 112155286552604) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579221) (lf 8560081958509419560968) (lf 31339638579221) (lf 31339638579221)) (lf 1777863) (lf 3375389)) (node (node (lf 3691241495) (lf 112155286831134) (lf 3691241495) (lf 3691241495)) (node (lf 16912957620) (lf 6567788569145960087572) (lf 16912957620) (lf 16912957620)) (lf 16980353229) (lf 3473751))) (node (node (node (lf 2483101701) (lf 109964249595934) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 8265069196502723313736) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 8707718980185845383210) (lf 128106595131529) (lf 128106595131529)) (lf 8389501005)) (node (node (lf 10403029131) (lf 9297996761853464100880) (lf 10403029131) (lf 10403029131)) (node (lf 3288686631) (lf 1044951123436044330) (lf 3288686631) (lf 3288686631)) (lf 53331750395921) (lf 16846250171)) (node (node (lf 11879456911) (lf 98960341893148) (lf 11879456911) (lf 11879456911)) (node (lf 16443154597) (lf 6493992581253686394892) (lf 16443154597) (lf 16443154597)) (lf 6510288921) (lf 3326245)) (node (node (lf 10268893333) (lf 900812289283194920) (lf 10268893333) (lf 10268893333)) (node (lf 516155) (lf 936830091722686484) (lf 516155) (lf 516155)) (lf 106994141370981130044981282) (lf 3309923))) (node (node (node (lf 13221666949) (lf 927848737702264884) (lf 13221666949) (lf 13221666949)) (node (lf 97318121824393) (lf 1004399483322499084) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772246155) (lf 882803388063350834) (lf 15772246155) (lf 15772246155)) (lf 131407344877774)) (node (node (lf 81000833945388945089052676) (lf 6641584554839210524696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 401425) (lf 116010422566962) (lf 401425) (lf 401425)) (lf 1008921229322191048) (lf 25636585534)) (node (node (lf 10403094675) (lf 138546787123228) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 792710503989641228) (lf 35737953558581) (lf 35737953558581)) (lf 1007691) (lf 3391803)) (node (node (lf 1279038238836817932) (lf 7379535393577343860780) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 7010528450110397169700) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047258181) (lf 3219847))) (node (node (node (lf 40133852209159) (lf 116559171977280) (lf 40133852209159) (lf 40133852209159)) (node (lf 90068884532266470469812234) (lf 950352989795991572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912724033677) (lf 130855843004472) (lf 114912724033677) (lf 114912724033677)) (lf 16980549875)) (node (node (lf 43432789811215) (lf 7822230218754297856024) (lf 43432789811215) (lf 43432789811215)) (node (lf 63225610018867) (lf 130856850538558) (lf 63225610018867) (lf 63225610018867)) (lf 102762974726246480931749908) (lf 3293449)) (node (node (lf 83418980840616371656237060) (lf 94562295316510) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104751532957909018) (lf 9003056020057410568204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9224371956932425629850) (lf 3408201)) (node (node (lf 303139) (lf 819754092523339828) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 9002812838871671652388) (lf 117111747289221) (lf 117111747289221)) (lf 15369543845) (lf 107212047630352)))) (node (node (node (node (lf 1204359) (lf 113262784528412) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 927853678659469376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 9002866883166711824422) (lf 57729259970569) (lf 57729259970569)) (lf 7315742763)) (node (node (lf 6198790635083801870468) (lf 918813493921284112) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234469) (lf 1098994318561935396) (lf 11611234469) (lf 11611234469)) (lf 8781650092566125297806) (lf 16577781943)) (node (node (lf 44533509398541) (lf 774711497837576220) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412501) (lf 1062924286098341896) (lf 64324987412501) (lf 64324987412501)) (lf 1827015) (lf 3490077)) (node (node (lf 12282159251) (lf 138546787123230) (lf 12282159251) (lf 12282159251)) (node (lf 4362592315) (lf 765693304271880212) (lf 4362592315) (lf 4362592315)) (lf 1585320401323098192) (lf 3391835))) (node (node (node (lf 4630618117) (lf 123158389325854) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 1004392885984198664) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 801737494453698608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 110016824868412175078228012)) (node (node (lf 11476787339) (lf 954842291477413904) (lf 11476787339) (lf 11476787339)) (node (lf 3288653839) (lf 1098994318964588586) (lf 3288653839) (lf 3288653839)) (lf 5436416017) (lf 1711436586065756252)) (node (node (lf 97316510998665) (lf 1135006070465789980) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 7674584201973245181964) (lf 1499191) (lf 1499191)) (lf 1777877) (lf 3162411)) (node (node (lf 14563877013) (lf 6715425585324827770924) (lf 14563877013) (lf 14563877013)) (node (lf 4228309023) (lf 8707800032884510294036) (lf 4228309023) (lf 4228309023)) (lf 1876163) (lf 3244397))) (node (node (node (lf 2617319431) (lf 927848737836482614) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 1062972117002059788) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336231399437) (lf 9002893911361545863218) (lf 42336231399437) (lf 42336231399437)) (lf 7047094321)) (node (node (lf 95117487743115) (lf 7822176175558769311768) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 1099000916571226162) (lf 3288702993) (lf 3288702993)) (lf 1728595) (lf 2064608)) (node (node (lf 7748434236364146507923) (lf 954875276826345500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 8560090967907697573900) (lf 35737953558553) (lf 35737953558553)) (lf 1827037) (lf 3408193)) (node (node (lf 10478164980977407000588) (lf 900814488306450476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 6567833613938326896676) (lf 1630403) (lf 1630403)) (lf 7315693605) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 138549404860480) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 1004393987374891044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 1071971073274806334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980549813)) (node (node (lf 113809185431691) (lf 918817891968090136) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619602099) (lf 1062972121565462608) (lf 102816619602099) (lf 102816619602099)) (lf 9003002018649834406036) (lf 3293453)) (node (node (lf 99516071190661) (lf 1008900880973791262) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819325083) (lf 792711603501269006) (lf 12819325083) (lf 12819325083)) (lf 6510321693) (lf 3391821)) (node (node (lf 1351843) (lf 837769590544482358) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 130852890017828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 1135014318145765392))))) (node (node (node (node (node (lf 155653) (lf 83567380529176) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 1008906378532094006) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 9002947946860493013028) (lf 15503794375) (lf 15503794375)) (lf 16040911015)) (node (node (lf 79791760605869320014209030) (lf 1008919579315667022) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416811) (lf 950357388916310052) (lf 59926672416811) (lf 59926672416811)) (lf 8707854109071898083468) (lf 139104664330421)) (node (node (lf 113259362508938) (lf 92361661333532) (lf 113259362508938) (lf 113259362508938)) (node (lf 6863008549520194945170) (lf 9002677715489687502856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 729111) (lf 3522833)) (node (node (lf 954846693886673028) (lf 837769590141796382) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610995) (lf 6272631656766815633428) (lf 138001528610995) (lf 138001528610995)) (lf 6241755165) (lf 3457359))) (node (node (node (lf 1597579) (lf 138551552344092) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 1008919572671742016) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147973) (lf 801734195918815274) (lf 128106595147973) (lf 128106595147973)) (lf 16846282987)) (node (node (lf 7379454317793767399556) (lf 756683906530738192) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 950356289807319082) (lf 97318390243469) (lf 97318390243469)) (lf 53331750412361) (lf 2056315)) (node (node (lf 10035389090457605734408) (lf 954855485616750620) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148170917) (lf 6493920523659648335884) (lf 12148170917) (lf 12148170917)) (lf 2023575) (lf 3490079)) (node (node (lf 31337759285257) (lf 1135019264605519902) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 8707655917696434176020) (lf 4362592311) (lf 4362592311)) (lf 1843421) (lf 3375457))) (node (node (node (lf 10000343173) (lf 810742501865848876) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1004417075240370184) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 936845484885475376) (lf 1663051) (lf 1663051)) (lf 1135037413930401964)) (node (node (lf 1155085) (lf 9298113855443775946768) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1004407182319927344) (lf 1450033) (lf 1450033)) (lf 123709085573321) (lf 2072821)) (node (node (lf 11879456905) (lf 954865381221548060) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 6567806579146423091212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1777865) (lf 3162419)) (node (node (lf 1946378259) (lf 7822230229749414133804) (lf 1946378259) (lf 1946378259)) (node (lf 1564858) (lf 747687701855387684) (lf 1564858) (lf 1564858)) (lf 1925315) (lf 3457393))) (node (node (node (lf 13355786375) (lf 102265520652346) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 950356287928270862) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 936853181466918968) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852679219)) (node (node (lf 774698310208405636) (lf 7379472332187444281368) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879678120) (lf 127558314950712) (lf 11879678120) (lf 11879678120)) (lf 1728659) (lf 3293443)) (node (node (lf 29139004497941) (lf 1135023662652096540) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 936825693676175372) (lf 35737953443865) (lf 35737953443865)) (lf 1827019) (lf 3178821)) (node (node (lf 1288063580369010702) (lf 1135001672419377196) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 97926681115941660810297348) (lf 801730897383931940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443580645) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086474268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 954865381221597242) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503777927) (lf 7674638259462424887334) (lf 15503777927) (lf 15503777927)) (lf 13282128667113555558440)) (node (node (lf 110511187370119) (lf 684626312492679184) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 1004407181514620964) (lf 26941055082509) (lf 26941055082509)) (lf 1504246261309030414) (lf 974963)) (node (node (lf 9346855575561) (lf 102258473943068) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 765686707202113544) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 12618104419557378146326) (lf 3424537)) (node (node (lf 1237015) (lf 1008908577555300382) (lf 1237015) (lf 1237015)) (node (lf 16980074669) (lf 7674584206371291693076) (lf 16980074669) (lf 16980074669)) (lf 16980386013) (lf 3424597))) (node (node (node (lf 1089541) (lf 10939269150) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 1135030259721961536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 1044928579018096682) (lf 128107132035269) (lf 128107132035269)) (lf 9224444023324234301610)) (node (node (lf 2885787659) (lf 810727102059282448) (lf 2885787659) (lf 2885787659)) (node (lf 15906218149) (lf 950363986388828202) (lf 15906218149) (lf 15906218149)) (lf 5436465169) (lf 16980599027)) (node (node (lf 114908697059469) (lf 1008900880973791260) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 8707529812508821061644) (lf 134702322573477) (lf 134702322573477)) (lf 5973385289) (lf 3227941)) (node (node (lf 10330573028832560988180) (lf 774711499179786280) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341815) (lf 8707664924895688933396) (lf 4228341815) (lf 4228341815)) (lf 942181) (lf 3490145))) (node (node (node (lf 11074117765) (lf 1135001675037114412) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 1004392886252634124) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 8707800048277673082928) (lf 13758980235) (lf 13758980235)) (lf 131407344877774)) (node (node (lf 42334217707533) (lf 774702701744472088) (lf 42334217707533) (lf 42334217707533)) (node (lf 401449) (lf 1062972119417978928) (lf 401449) (lf 401449)) (lf 114912724066449) (lf 16980484317)) (node (node (lf 7674638247921714299016) (lf 113254932676636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1107989974220161174) (lf 8707628891700623392780) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1007709) (lf 3211577)) (node (node (lf 12550627475) (lf 8264961094718503436332) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047669808) (lf 6494019616045590200356) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1876069) (lf 3252619))) (node (node (node (lf 11208417415) (lf 112163272884288) (lf 11208417415) (lf 11208417415)) (node (lf 3959791659) (lf 130856850145294) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323595) (lf 1062957271447273528) (lf 130306155323595) (lf 130306155323595)) (lf 68727329300533)) (node (node (lf 918828891648401540) (lf 9297933715856727310360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 134155384815672) (lf 1466419) (lf 1466419)) (lf 102762974726248130400632900) (lf 3178761)) (node (node (lf 46732801187861) (lf 1008898681950502942) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511025036863824265240) (lf 8707718963693170966540) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 2056395) (lf 3293509)) (node (node (lf 1835160) (lf 8265096202707324796972) (lf 1835160) (lf 1835160)) (node (lf 125908377215173) (lf 8560090981101837107236) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 107214597963804) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 927851479636181056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 936839987327336486) (lf 57729796874309) (lf 57729796874309)) (lf 15638241449)) (node (node (lf 110511187435657) (lf 837748699420655632) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532859376786292748) (lf 1062965521542905892) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 113813078204559) (lf 2023655)) (node (node (lf 44531361898505) (lf 116553869934620) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864371) (lf 9002812823478508863496) (lf 64325255864371) (lf 64325255864371)) (lf 1728711) (lf 3391773)) (node (node (lf 10268893331) (lf 113254932676638) (lf 10268893331) (lf 10268893331)) (node (lf 16912957612) (lf 747678905762365460) (lf 16912957612) (lf 16912957612)) (lf 1843423) (lf 3490135))) (node (node (node (lf 4630585349) (lf 112163272884254) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 8265069198701746569292) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 8707800044979138199594) (lf 128107668971721) (lf 128107668971721)) (lf 8389500973)) (node (node (lf 11476770955) (lf 900799095143661584) (lf 11476770955) (lf 11476770955)) (node (lf 4228259883) (lf 1062965521945559082) (lf 4228259883) (lf 4228259883)) (lf 5436448785) (lf 2072701)) (node (node (lf 14026940559) (lf 900818886352863260) (lf 14026940559) (lf 14026940559)) (node (lf 16443154581) (lf 6567779557548658819084) (lf 16443154581) (lf 16443154581)) (lf 5973286937) (lf 3162407)) (node (node (lf 84122774184073) (lf 954855485616947240) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 1062930883168108564) (lf 4228341791) (lf 4228341791)) (lf 1892581) (lf 3211625))) (node (node (node (lf 13221798021) (lf 100066497396790) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 116007872430092) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634004080183119200394) (lf 1062947375842525234) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315726417)) (node (node (lf 81000834017446539126980612) (lf 6715371531134182948888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 122607492333618) (lf 3288703017) (lf 3288703017)) (lf 1008921229322190992) (lf 25636552766)) (node (node (lf 12013707411) (lf 918844280247222300) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 8707655913298387664908) (lf 31339772813353) (lf 31339772813353)) (lf 614427) (lf 3506491)) (node (node (lf 10478164980977407000588) (lf 7527109346167288709164) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222979120) (lf 7674611236765148987428) (lf 175926222979120) (lf 175926222979120)) (lf 7047258149) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 116561319460928) (lf 40133852209157) (lf 40133852209157)) (node (lf 837764100167843978) (lf 950356288330924052) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 1098992666072973368) (lf 130306155323533) (lf 130306155323533)) (lf 16443662549)) (node (node (lf 5301739535) (lf 819738699360550936) (lf 5301739535) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 1099000917376532542) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 134704470204565) (lf 3326217)) (node (node (lf 99516071190675) (lf 900814488306286622) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751532957843482) (lf 9003074034455920082956) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 6510321749) (lf 3457353)) (node (node (lf 319523) (lf 954862082686713908) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 855774093315080228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535) (lf 878301992559493136)))) (node (node (node (node (lf 1335431) (lf 116559171977244) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 954875276826345536) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 6567833617236861780010) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235)) (node (node (lf 7379382255801213173892) (lf 1008885487810871312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234445) (lf 1099000915631702052) (lf 11611234445) (lf 11611234445)) (lf 8781650092016033906830) (lf 2023657)) (node (node (lf 44533509398537) (lf 810740295393411100) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 1098953083654176776) (lf 31339638464533) (lf 31339638464533)) (lf 2023647) (lf 3522845)) (node (node (lf 12282159239) (lf 927851479636181022) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244511) (lf 8707628896098669903892) (lf 35738356244511) (lf 35738356244511)) (lf 1585320401323098192) (lf 3473755))) (node (node (node (lf 2483200005) (lf 138549404860446) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 950352988990685192) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 7010564485504485965872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 130307900154029)) (node (node (lf 13624270987) (lf 1134986279256588304) (lf 13624270987) (lf 13624270987)) (node (lf 4228210727) (lf 1099000916034355242) (lf 4228210727) (lf 4228210727)) (lf 6510223377) (lf 1711436586065690716)) (node (node (lf 114908697043081) (lf 837769590141796380) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 8707601870102859120652) (lf 31339772796967) (lf 31339772796967)) (lf 14564368537) (lf 3244331)) (node (node (lf 119307280490633) (lf 6862999537914772619308) (lf 119307280490633) (lf 119307280490633)) (node (lf 516127) (lf 1071971070456234004) (lf 516127) (lf 516127)) (lf 1925351) (lf 3309933))) (node (node (node (lf 2617368583) (lf 954870335600754742) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 1098994316951322636) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 9002947954557074407474) (lf 59928820162629) (lf 59928820162629)) (lf 202317388120144)) (node (node (lf 112709673787531) (lf 6641602569237720039448) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477609) (lf 104459175182392) (lf 4362477609) (lf 4362477609)) (lf 696403) (lf 3162371)) (node (node (lf 1220629) (lf 1008918473160097820) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 8707664920497642422284) (lf 31339772715033) (lf 31339772715033)) (lf 1810643) (lf 3440961)) (node (node (lf 1279072873654419468) (lf 918828887084367916) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1663171) (lf 792723698129174564) (lf 1663171) (lf 1663171)) (lf 7852564549) (lf 3473789))) (node (node (node (lf 79790579942186610048679940) (lf 138551552344128) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 950352990869733412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8117504253868195217548) (lf 9003074061943710777406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443547861)) (node (node (lf 113809185431687) (lf 927825091357048856) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945179827) (lf 1099008065611399276) (lf 133602945179827) (lf 133602945179827)) (lf 9002984002601856041108) (lf 3326221)) (node (node (lf 117108257235077) (lf 1135001672419213342) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824107) (lf 9002812826777043746830) (lf 12550824107) (lf 12550824107)) (lf 6241820749) (lf 3457357)) (node (node (lf 1368227) (lf 900819985864589366) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1098968476816965668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577798375) (lf 89620398440472))))) (node (node (node (node (node (lf 90119) (lf 107212584779800) (lf 90119) (lf 90119)) (node (lf 88253503491431971867082756) (lf 1135007169977516086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 9003074047650059616292) (lf 13490512007) (lf 13490512007)) (lf 15503777959)) (node (node (lf 79791760605869320014209028) (lf 1135020368882270286) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 1004400584444756004) (lf 24741897609229) (lf 24741897609229)) (lf 1504246261309063238) (lf 134705544077493)) (node (node (lf 113259362508934) (lf 94560953024540) (lf 113259362508934) (lf 113259362508934)) (node (lf 8929061901273753084066) (lf 6567779555349635563528) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 974919) (lf 3277077)) (node (node (lf 954862087250813074) (lf 100059853537310) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224227823600260169882) (lf 6493992585651732906004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8389369885) (lf 3490127))) (node (node (node (lf 1335443) (lf 100066497314846) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 1135020364117164096) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 8707664936990316838954) (lf 110514274869385) (lf 110514274869385)) (lf 16040943819)) (node (node (lf 1138699) (lf 7379454313390888255504) (lf 1138699) (lf 1138699)) (node (lf 11879686285) (lf 1004399485335765034) (lf 11879686285) (lf 11879686285)) (lf 5436465225) (lf 1024123)) (node (node (lf 79724190736521) (lf 94562295316508) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170901) (lf 6567707499954620760076) (lf 12148170901) (lf 12148170901)) (lf 9076798002143725928598) (lf 3522847)) (node (node (lf 48932092846101) (lf 1008922871206674462) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 9002803822876323872788) (lf 4362592287) (lf 4362592287)) (lf 1843417) (lf 3408225))) (node (node (node (lf 11074084997) (lf 94568939257900) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 1004380791624548364) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 1062946276330897456) (lf 5302231115) (lf 5302231115)) (lf 1135037413527748780)) (node (node (lf 42332338626571) (lf 83564897206296) (lf 42332338626571) (lf 42332338626571)) (node (lf 4362477613) (lf 950367285326413872) (lf 4362477613) (lf 4362477613)) (lf 114912858284177) (lf 2072813)) (node (node (lf 14026940553) (lf 1008908577555300380) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407757334) (lf 765688906225369100) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564270233) (lf 3359031)) (node (node (lf 1946378251) (lf 8264952087519248678956) (lf 1946378251) (lf 1946378251)) (node (lf 1564854) (lf 7010510435711887654948) (lf 1564854) (lf 1564854)) (lf 1925283) (lf 3482023))) (node (node (node (lf 10134610055) (lf 102259078201402) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881915957384) (lf 1004399483456716814) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344237589254090412032012) (lf 1044939574134423608) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515)) (node (node (lf 918813498284261508) (lf 7527046284777389129752) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879678096) (lf 129756532932664) (lf 11879678096) (lf 11879678096)) (lf 1744981) (lf 3350935)) (node (node (lf 46731190542357) (lf 1135030259721961500) (lf 46731190542357) (lf 46731190542357)) (node (lf 94298575369917379513745432) (lf 1044912086343680012) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1728715) (lf 3195205)) (node (node (lf 1288063580368977934) (lf 9298059827641410191404) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 97926681115943859833552900) (lf 7010564478907416199204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241477) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 92369915805724) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 1008908577555349562) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486430125394151096454) (lf 801731996895559718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257865)) (node (node (lf 110510650499205) (lf 79166850695184) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 950373881590972452) (lf 59926672416805) (lf 59926672416805)) (lf 1504245711217672206) (lf 974951)) (node (node (lf 26939175854093) (lf 4295213084) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 792708304966385672) (lf 1482805) (lf 1482805)) (lf 1777875) (lf 3490073)) (node (node (lf 2080579607) (lf 1135009369000722462) (lf 2080579607) (lf 2080579607)) (node (lf 16980025517) (lf 8707601874500905631764) (lf 16980025517) (lf 16980025517)) (lf 14832804045) (lf 3473749))) (node (node (node (lf 872488965) (lf 4496818206) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 7600977402648716738632) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 1062942977796014122) (lf 114912455598217) (lf 114912455598217)) (lf 1941613)) (node (node (lf 5033271307) (lf 819734301314039824) (lf 5033271307) (lf 5033271307)) (node (lf 15906218125) (lf 950367284923760682) (lf 15906218125) (lf 15906218125)) (lf 5436448841) (lf 16980598971)) (node (node (lf 9731956873) (lf 1135001672419213340) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573461) (lf 9002677717688710758412) (lf 134702322573461) (lf 134702322573461)) (lf 5973385241) (lf 3260709)) (node (node (lf 10330573028832560988168) (lf 7822230227550390878248) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638576148511) (lf 9002812830075578630164) (lf 34638576148511) (lf 34638576148511)) (lf 827459) (lf 3514795))) (node (node (node (lf 13221601413) (lf 1135014320024813612) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 950352989259120652) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 9003074054247129382960) (lf 15772278987) (lf 15772278987)) (lf 16040935630)) (node (node (lf 42334217805837) (lf 83567178924056) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477585) (lf 1098994319367241776) (lf 4362477585) (lf 4362477585)) (lf 123709085556881) (lf 25636585590)) (node (node (lf 3422724115) (lf 116553870213148) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 9002776796880513089548) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 761883) (lf 3277113)) (node (node (lf 12550627467) (lf 9297978762848117375020) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 6567806592340562624548) (lf 175926223028280) (lf 175926223028280)) (lf 7315726437) (lf 3449251))) (node (node (node (lf 13356032135) (lf 113260637044800) (lf 13356032135) (lf 13356032135)) (node (lf 3020251147) (lf 950349691261059092) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 1098986069003108408) (lf 112713566560397) (lf 112713566560397)) (lf 68727329169461)) (node (node (lf 1171471) (lf 810731500105793560) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 1004417078864248894) (lf 32439284441139) (lf 32439284441139)) (lf 102762089264516544363790356) (lf 3211529)) (node (node (lf 83418980840614172431630340) (lf 810742494416699422) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511056563710483300376) (lf 7674728317161321299980) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 1663131) (lf 3342661)) (node (node (lf 1835152) (lf 9298113870836938735660) (lf 1835152) (lf 1835152)) (node (lf 117111478853765) (lf 8707664933691781955620) (lf 117111478853765) (lf 117111478853765)) (lf 16443547845) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 10939269148) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 954873077803057216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 1062940778772758566) (lf 44535120437257) (lf 44535120437257)) (lf 15638012073)) (node (node (lf 110512261177481) (lf 79169132396560) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686315) (lf 1062972118612672548) (lf 11879686315) (lf 11879686315)) (lf 8781650092566125297862) (lf 2023607)) (node (node (lf 26939175837705) (lf 123151745007644) (lf 26939175837705) (lf 26939175837705)) (node (lf 29140480991253) (lf 855758700152291336) (lf 29140480991253) (lf 29140480991253)) (lf 2023635) (lf 3440925)) (node (node (lf 10268893319) (lf 116553870213150) (lf 10268893319) (lf 10268893319)) (node (lf 16912908460) (lf 6494019607249497178132) (lf 16912908460) (lf 16912908460)) (lf 1827023) (lf 3539287))) (node (node (node (lf 1409392645) (lf 113262784528414) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061863) (lf 8265096220299510841420) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 8707908131370195288106) (lf 128107132035209) (lf 128107132035209)) (lf 7315497005)) (node (node (lf 13624254603) (lf 918813493921579024) (lf 13624254603) (lf 13624254603)) (node (lf 3288686607) (lf 1062972119015325738) (lf 3288686607) (lf 3288686607)) (lf 6510223433) (lf 14020088513050675347548)) (node (node (lf 114910844559503) (lf 918833285130780700) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322458773) (lf 738667308461096972) (lf 134702322458773) (lf 134702322458773)) (lf 15101272277) (lf 3211559)) (node (node (lf 10268893321) (lf 1008898681950699560) (lf 10268893321) (lf 10268893321)) (node (lf 4228309023) (lf 1098959680723943444) (lf 4228309023) (lf 4228309023)) (lf 1925349) (lf 3309929))) (node (node (node (lf 7231862348606289805445) (lf 107214598045750) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 122604942196748) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1098976173398360114) (lf 1679437) (lf 1679437)) (lf 7315726385)) (node (node (lf 81000834017453136196747268) (lf 756688304577249304) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737416605713) (lf 1062965522482430002) (lf 35737416605713) (lf 35737416605713)) (lf 1008921229322158224) (lf 210014909153342)) (node (node (lf 12013723795) (lf 927851479636181020) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813337) (lf 9002803818478277361676) (lf 31339772813337) (lf 31339772813337)) (lf 1007643) (lf 3350935)) (node (node (lf 1279072873654468628) (lf 7822257251347178405932) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 565315) (lf 8707628904894762926116) (lf 565315) (lf 565315)) (lf 7852630117) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 123156241842240) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 1004399483859370004) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886822541) (lf 1062977062656868408) (lf 130305886822541) (lf 130305886822541)) (lf 16443662517)) (node (node (lf 43432789794823) (lf 837753097870065688) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031319406406334308386) (lf 1099000917779185732) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 9003002018649834406084) (lf 3178765)) (node (node (lf 117108257235091) (lf 918828887084204062) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325107) (lf 6567779558648170446862) (lf 12819325107) (lf 12819325107)) (lf 6510321741) (lf 3490121)) (node (node (lf 352291) (lf 1008905279020466228) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 936838887815708708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7986798631) (lf 89619861864464)))) (node (node (node (node (lf 1597575) (lf 116561319460892) (lf 1597575) (lf 1597575)) (node (lf 3691323431) (lf 1008918473160097856) (lf 3691323431) (lf 3691323431)) (node (lf 99135164195684672269221896) (lf 792726996664057898) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846266603)) (node (node (lf 7379454313395251101828) (lf 1134986279256293392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 950352991003951142) (lf 15906218155) (lf 15906218155)) (lf 1712209) (lf 2007273)) (node (node (lf 10035244958226898321416) (lf 819747494782369820) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864357) (lf 8707908112678497615880) (lf 64325255864357) (lf 64325255864357)) (lf 1826967) (lf 3359007)) (node (node (lf 1253401) (lf 1008916274136809502) (lf 1253401) (lf 1253401)) (node (lf 4362592315) (lf 9002776801278559600660) (lf 4362592315) (lf 4362592315)) (lf 193520556802136) (lf 3490139))) (node (node (node (lf 4630683653) (lf 138551552344094) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 1004399483054063624) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 8707664940288851722288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127393965)) (node (node (lf 11476885643) (lf 9298059812248247402512) (lf 11476885643) (lf 11476885643)) (node (lf 2886000655) (lf 1004400585250062384) (lf 2886000655) (lf 2886000655)) (lf 114912858317001) (lf 1711436585663037532)) (node (node (lf 11879456909) (lf 100059853537308) (lf 11879456909) (lf 11879456909)) (node (lf 65424767508531) (lf 9002749775282748817420) (lf 65424767508531) (lf 65424767508531)) (lf 15101272265) (lf 3309867)) (node (node (lf 972861642219094152) (lf 810742495222071340) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819316918) (lf 9002947938064399990804) (lf 12819316918) (lf 12819316918)) (lf 1990887) (lf 3342701))) (node (node (node (lf 9597689991) (lf 1008913531129298998) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289417) (lf 1004392886386851854) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 9003056040948131495986) (lf 44535388872717) (lf 44535388872717)) (lf 202317388120112)) (node (node (lf 95117487743109) (lf 6715389545532692463640) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670225) (lf 122608297689144) (lf 3288670225) (lf 3288670225)) (lf 1745107) (lf 3195139)) (node (node (lf 15944596496403) (lf 1135019264605519900) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953542185) (lf 9002812825677532119052) (lf 35737953542185) (lf 35737953542185)) (lf 1810635) (lf 3506497)) (node (node (lf 34636696870927) (lf 927836086473326636) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 7674638258362913259556) (lf 1613893) (lf 1613893)) (lf 7852564517) (lf 3506557))) (node (node (node (lf 79791760533807327459983364) (lf 1135017070347386952) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 1004396186398179364) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8707800059272789360708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547829)) (node (node (lf 79174434898054) (lf 954846689523925016) (lf 79174434898054) (lf 79174434898054)) (node (lf 133603213615283) (lf 1099008066416705644) (lf 133603213615283) (lf 133603213615283)) (lf 729171) (lf 3375377)) (node (node (lf 117110136316053) (lf 98960341893150) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824091) (lf 1062927584633225230) (lf 12550824091) (lf 12550824091)) (lf 8389369941) (lf 3490125)) (node (node (lf 1400995) (lf 918834384642506806) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 8707718976887310499876) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 107212584501272))))) (node (node (node (node (node (lf 155655) (lf 927848735823216664) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 918836583665762362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 1099009161968910372) (lf 15503843527) (lf 15503843527)) (lf 1908841)) (node (node (lf 92918464454791) (lf 1008922877850550356) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 116009483042852) (lf 59926403964965) (lf 59926403964965)) (lf 12322785372643846045710) (lf 9298262528114529304756)) (node (node (lf 113259295359110) (lf 98959536406556) (lf 113259295359110) (lf 113259295359110)) (node (lf 8929043885775664726162) (lf 738665109437841416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 581655) (lf 3375385)) (node (node (lf 954862087049461892) (lf 1135007169977434142) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550840493) (lf 6567779561946705330196) (lf 12550840493) (lf 12550840493)) (lf 15101305045) (lf 3375445))) (node (node (node (lf 1597587) (lf 107214597963806) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 1008922871206674496) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 9002812842170206535722) (lf 128107132035271) (lf 128107132035271)) (lf 16040943787)) (node (node (lf 1006739467) (lf 774698305040252944) (lf 1006739467) (lf 1006739467)) (node (lf 15906250925) (lf 950357389318963242) (lf 15906250925) (lf 15906250925)) (lf 6510223439) (lf 8389615675)) (node (node (lf 9731956877) (lf 900814488306286620) (lf 9731956877) (lf 9731956877)) (node (lf 16443154611) (lf 666609714423037964) (lf 16443154611) (lf 16443154611)) (lf 1777753) (lf 3178789)) (node (node (lf 10330428896601853558792) (lf 1135023662652096542) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532543) (lf 801722101290909716) (lf 532543) (lf 532543)) (lf 1843409) (lf 3440993))) (node (node (node (lf 13221568645) (lf 107213926957100) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061833) (lf 950340894631034892) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893214411) (lf 1098975073886732336) (lf 13893214411) (lf 13893214411)) (lf 131407344877774)) (node (node (lf 24740957921293) (lf 83567178907672) (lf 24740957921293) (lf 24740957921293)) (node (lf 401453) (lf 1004410480854859824) (lf 401453) (lf 401453)) (lf 123709085573265) (lf 2072797)) (node (node (lf 114910844559497) (lf 109955995140124) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015642742935) (lf 7010528436916257636364) (lf 105015642742935) (lf 105015642742935)) (lf 1777817) (lf 3522871)) (node (node (lf 3959660571) (lf 819749694476828716) (lf 3959660571) (lf 3959660571)) (node (lf 35738356228145) (lf 7674593222366639472676) (lf 35738356228145) (lf 35738356228145)) (lf 1990819) (lf 3506545))) (node (node (node (lf 11208351879) (lf 109962102112320) (lf 11208351879) (lf 11208351879)) (node (lf 1044931881915941000) (lf 1004407180038225934) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100344827939109294114947084) (lf 1062953972912341048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056519836713138)) (node (node (lf 918828891648401546) (lf 7822194189957278826520) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879645328) (lf 129757338239032) (lf 11879645328) (lf 11879645328)) (lf 64327672045637) (lf 3514795)) (node (node (lf 46732801155093) (lf 774711497837576222) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710617616424) (lf 1062926485121597452) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 2056403) (lf 3227973)) (node (node (lf 15100747921) (lf 9298077842039919706156) (lf 15100747921) (lf 15100747921)) (node (lf 117111747322053) (lf 7231925407792333471780) (lf 117111747322053) (lf 117111747322053)) (lf 15638241445) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 98966985670684) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 1135009369000771642) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 7010564480006927826982) (lf 1646665) (lf 1646665)) (lf 15638257833)) (node (node (lf 92919001325701) (lf 774698303697944592) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926672416781) (lf 1004417077119418404) (lf 59926672416781) (lf 59926672416781)) (lf 131405666967751) (lf 974903)) (node (node (lf 44531361898509) (lf 109955994861596) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 7674638242969750470664) (lf 31339638579237) (lf 31339638579237)) (lf 1827033) (lf 3522841)) (node (node (lf 3691192343) (lf 109955995140126) (lf 3691192343) (lf 3691192343)) (node (lf 12483723436) (lf 9002749779680795328532) (lf 12483723436) (lf 12483723436)) (lf 16980353237) (lf 3490133))) (node (node (node (lf 1409359877) (lf 13086752798) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 8265060189303468556360) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 1098971775351849002) (lf 128107668906181) (lf 128107668906181)) (lf 8389501035)) (node (node (lf 9597722763) (lf 837748699823554576) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 950373881993625642) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510223437) (lf 16846315707)) (node (node (lf 97316511015049) (lf 837768490630152220) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148056213) (lf 6272631652368769122316) (lf 12148056213) (lf 12148056213)) (lf 6510288969) (lf 3309861)) (node (node (lf 10330573028832560971784) (lf 819747495453573160) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228341815) (lf 882786895388934164) (lf 4228341815) (lf 4228341815)) (lf 942183) (lf 3539297))) (node (node (node (lf 11074183301) (lf 98966985769012) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402149) (lf 1004396184787566604) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 855781789896474674) (lf 13893197963) (lf 13893197963)) (lf 16040902862)) (node (node (lf 80999653353768227677749252) (lf 1134990677302820888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 532529) (lf 1099000916437008432) (lf 532529) (lf 532529)) (lf 123709085524113) (lf 210014909153342)) (node (node (lf 10134659219) (lf 123151745286172) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 6567833600744187363340) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 680011) (lf 3359035)) (node (node (lf 102264984453258) (lf 837764092986343468) (lf 102264984453258) (lf 102264984453258)) (node (lf 175926223028272) (lf 765702100364902436) (lf 175926223028272) (lf 175926223028272)) (lf 7852597349) (lf 3187075))) (node (node (node (lf 1122313) (lf 113262784528448) (lf 1122313) (lf 1122313)) (node (lf 7181017131) (lf 1004392886789505044) (lf 7181017131) (lf 7181017131)) (node (lf 130305886871693) (lf 1062963868517138488) (lf 130305886871693) (lf 130305886871693)) (lf 13724904574675183108148)) (node (node (lf 2080514063) (lf 7379508360984463310872) (lf 2080514063) (lf 2080514063)) (node (lf 30240126951443) (lf 1062972120357503038) (lf 30240126951443) (lf 30240126951443)) (lf 102762974726248130400632852) (lf 3227913)) (node (node (lf 83418980840616371454885892) (lf 837764092583575582) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 8707800028486463782924) (lf 1531963) (lf 1531963)) (lf 2056347) (lf 3375433)) (node (node (lf 15033630864) (lf 9298167914032467279916) (lf 15033630864) (lf 15033630864)) (node (lf 125908377247941) (lf 1071954578855313444) (lf 125908377247941) (lf 125908377247941)) (lf 16443547813) (lf 89619861569552)))) (node (node (node (node (lf 1138823) (lf 13086752796) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1008916274136809536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 1098969576328593446) (lf 48933166948361) (lf 48933166948361)) (lf 1049465172316979368)) (node (node (lf 110512261243017) (lf 900799095143366672) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292621) (lf 130856850325540) (lf 97318390292621) (lf 97318390292621)) (lf 8191291231262545068174) (lf 16577880247)) (node (node (lf 44531361882121) (lf 138546786844700) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 936823494652919816) (lf 64324987412517) (lf 64324987412517)) (lf 1728663) (lf 3473693)) (node (node (lf 12282175639) (lf 123151745286174) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 6567806583544469602324) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3359067))) (node (node (node (lf 2483134469) (lf 116561319460894) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 9298113888429124780108) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 9003074050948594499626) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68726792233005)) (node (node (lf 10403045515) (lf 927820693310537744) (lf 10403045515) (lf 10403045515)) (node (lf 4228259879) (lf 130856045068330) (lf 4228259879) (lf 4228259879)) (lf 53331750363153) (lf 1711436586065756268)) (node (node (lf 9731940489) (lf 954862082686615580) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 7010501415318493364236) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14564368585) (lf 3309863)) (node (node (lf 10268876937) (lf 1134999473396121640) (lf 10268876937) (lf 10268876937)) (node (lf 516151) (lf 9002893894868871446548) (lf 516151) (lf 516151)) (lf 1990885) (lf 3342697))) (node (node (node (lf 1006706695) (lf 918841538581725238) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 1004407179904008204) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710789) (lf 8707718984583891894322) (lf 59928551710789) (lf 59928551710789)) (lf 7315529777)) (node (node (lf 81000834017453136398098436) (lf 7527028270378879615000) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362477613) (lf 1098994319501459506) (lf 4362477613) (lf 4362477613)) (lf 1008921229187940496) (lf 2072801)) (node (node (lf 12013756563) (lf 1135017065582231580) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 801717703244398604) (lf 35737953558569) (lf 35737953558569)) (lf 12765696388744587329562) (lf 3375425)) (node (node (lf 1279072873654468620) (lf 8264979109117012951084) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1614019) (lf 9002776810074652622884) (lf 1614019) (lf 1614019)) (lf 7315693637) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 123158389325888) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 1062965520469164052) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 1099008059235991608) (lf 130306960629901) (lf 130306960629901)) (lf 16980549845)) (node (node (lf 5301854223) (lf 900803493190172696) (lf 5301854223) (lf 5301854223)) (node (lf 92487031301390908245950482) (lf 1044957723055947856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8117540287063797563540) (lf 3244301)) (node (node (lf 117110136283283) (lf 954857684640038942) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325099) (lf 765690005736996878) (lf 12819325099) (lf 12819325099)) (lf 8389402717) (lf 3375437)) (node (node (lf 417827) (lf 1135006070465888308) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 1062939679261130788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6912794663) (lf 107212047908880)))) (node (node (node (node (lf 1204363) (lf 123156241842204) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1135019264605519936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 8707655929791062081578) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091)) (node (node (lf 7379454317793297612932) (lf 79169132412944) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 1004399485067329574) (lf 130303739125901) (lf 130303739125901)) (lf 53331750412365) (lf 1908953)) (node (node (lf 10035389090457605750796) (lf 92363272028188) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 1071984263790657544) (lf 64325255864341) (lf 64325255864341)) (lf 2023623) (lf 3408159)) (node (node (lf 31337759301653) (lf 1135017065582231582) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592311) (lf 6567833605142233874452) (lf 4362592311) (lf 4362592311)) (lf 193520556802128) (lf 3539291))) (node (node (node (lf 4630814725) (lf 819747502097350696) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 122604673761288) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 9002812845468741419056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135037413930598604)) (node (node (lf 13624500363) (lf 9298077826646756917264) (lf 13624500363) (lf 13624500363)) (node (lf 4228210703) (lf 116010288349232) (lf 4228210703) (lf 4228210703)) (lf 123709085573325) (lf 2072827)) (node (node (lf 14026940557) (lf 918834384642424860) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 747674507715854348) (lf 34638441930791) (lf 34638441930791)) (lf 1843417) (lf 3326251)) (node (node (lf 1269787) (lf 7379508371979579588652) (lf 1269787) (lf 1269787)) (node (lf 12819316918) (lf 9003074038853966594068) (lf 12819316918) (lf 12819316918)) (lf 1892547) (lf 3285391))) (node (node (node (lf 10134560903) (lf 1135014320695902262) (lf 10134560903) (lf 10134560903)) (node (lf 792726454291169416) (lf 950352989393338382) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928820162573) (lf 9003074055346641010738) (lf 59928820162573) (lf 59928820162573)) (lf 202317387923504)) (node (node (lf 112709673787525) (lf 6862963498122637312024) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362477585) (lf 114354779979832) (lf 4362477585) (lf 4362477585)) (lf 1728707) (lf 3227907)) (node (node (lf 46731190509587) (lf 1008919572671741980) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542169) (lf 855760899175546892) (lf 35737953542169) (lf 35737953542169)) (lf 2056413) (lf 3522881)) (node (node (lf 1288046537603203086) (lf 954857684640202796) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 46734412161093) (lf 8707655926492527198244) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 3539325))) (node (node (node (lf 79791760605864921497911300) (lf 1135019269370642508) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 950356289404665892) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 8707908152260916215888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443416757)) (node (node (lf 927820697673220230) (lf 1008889885857677336) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816619585683) (lf 630578718380752904) (lf 102816619585683) (lf 102816619585683)) (lf 729159) (lf 3457297)) (node (node (lf 117110136283269) (lf 1008905279020367902) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550758555) (lf 1071961174448783374) (lf 12550758555) (lf 12550758555)) (lf 6241820701) (lf 3359055)) (node (node (lf 1466531) (lf 927841584031465526) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 9002866882067200196644) (lf 5302198343) (lf 5302198343)) (lf 15638257831) (lf 83567178965016))))))
set_option maxRecDepth 524288 in
private def p19907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25d669682c98f561eb43ae82c892e70d741d385790a8e0b6c1e8875d0f5a1eac2cf8c8d0b3212bc4bb897312ea137433b858f1ac926ae33b89aa9b8b14b46cc4d9389ba163c6c942c985920f4a1a2c21d0689370e16483d09b8305940ea4dbf89ba364a6b0c2cd01de35841e74dbd8faa1d626ddc3b31b4d36e60ad81a89b6f05fc0bb80289b6b1aa41d886ce9b67071c6c34db18a42147c1a54daf888e15c26d6c71d0fc207846d5c5550d9d36a638c87ad0fb9369e64d81e09b1f1aa46c74d0d83c234341e84da58922005a685cd0b079d368e3eb87509b43136c1ef84ea9b3f155469944f98a7613e26cec7610ebd366e3f487838f8a1e0a6ccc1650355360e1dc8d829b2f0ed46454d3f9a7e16726cac2ed192d364e0be84f89b230eec3684d8f876607246a245998a5e12d42cc4d8d8bfe185a6c5c0b5005136263528d329b0f058c0ea4d758d1e35d26c2c5e7042535b61dc8d6c9a03070435283b303aa34046a24d838d4a35b66b68c8a9357163c27c47238e461eb43f586d292cf15e46964919935624644b38d81838236026a6c7570eba1f8c3d6871d0f5635340f04d8187520b3c1e787570fc61c743f08d7f83c214243694d7d8a7e33d626e8cf49af30e746bc4d7b9a5a06343d781e10e4b1d843924d798f4635de3f187e10da135d61db86ce9ae715e42988d2d03561e9c6b8c7cd0e1535be34986910b9135b664c8d329a870e9c6a14d6b8eae1d743f187ad0e3a1eac0f0854d0b39343e68781e09a17342c3f04d438af2350a6a4cd490e39192e248864a8abb13742ae4d418e4635041e74d6989ba163427c4d6789ba13e26b2c3e709e9358e2bb87570f461f4c1e7859f0cae1aea6b0c75d1a2a078a6afc5e10c81357631886bc9ab7137427a4d598f5a1eaa6abc1530605350e2988d430b3935560e381d49aa70754682cd110e1132760e0818d1a0a0782051cc9d03550286050800d0145354616f83ce9a9f03bc0f24d4d8a06167233ac6750cfa172268dc4db1a35352e35386b886870d541a14d498fc61e8a6a3c59d0f461f8c6a2c71d0fc234723a3c7610e8d350e1e687ab1a831eb43ae4d3f8f4634f63f187e09a77065c69cc2f9069534de34783a30d9d34d63d18c8c9a671a3c1dc86ce9a630eec0f04d2f8a021b32696c5310b3934ae36787e10fc61d5c1e64d29880210fa3eac7d70fa9349e3ec8d2309dd34963d28c8c8ee31e3c3d687dd0d71108621087890fae1dc2691c7cd0f1534863ea8d1f8fae1f9268ecca303c1346e277878b0f9a1c540ea4d1989ba19ec31185c89a2f19a435c4d158f5a1c8a689c39703c134463eb8712991f0e846478d0f879a343638e8d0b8fc61d5a684c6a50d71341e19b86a1008a179c10a4d0583aa340e38e8d018fc61c42103c03f040d33fe2c683e709ed33762278c9e8c0b07ec3028cdc99b71a4c66d4cfd8b8217140ab830899f70124074470d8f5a1c3267cc1fd01660a6c13c4cf78252038a668c2ad19a1335631080b3053e09e2075c5ff19a9039e073800f01d526e62a18524935326f44dc835713510db61b6839f06d5124e2ff82531989019605d849301fa0194292474b8e521f443a54cf58b0e13e2679c5430c2a1a8205cc0b904ed33c61ea846107c9334602480e919a20e52677c571016a11b4074476b8d8a0e5223bc7a10ed511be23784770ae133b60a98ceb80920602674c6190c71339e207860a880b10140144ce587aa13a41f14ce3814e04340674ce18a6e149266fc05109e6061a66ec06d0451336e3028524995701446554cd98c36190266bc1cd039600a266ac06704551b6e36d800a99a7189c2fc864885eb07cc19d82f48dbb1b740054cd18d961b0405a43fb87ae11d41fd4ccf87aa176c27483e4999b07e4027832f04311d0e29b84f88e1f1f3c3a146e98dd21c3a665c56b08fd33261eb83fa998f01b429247c98bf2185a3b4c7bf0f911b8633187690dc21f243374cc580ce089a3dec6c30d0d1b9637287bc8e671f3c3994cc383f2014c2f88216998317541ea803908c20f9433686388c3f18fc30ec61d0c3e15c265fc1f90432003c008837b0612170413c466583f217bc332821900220c1a65ec2a1197707e42f78331042532e60a682f28c8b07e41918644996f0f5c02985f107ed1ce61eb80530be20fe22aec53909f5120e3e7873888fb120c2ae847c8f7718e406a87bb0df31e8437c4cb58dee1d9e3e58766996719941844cb183f2014c2f882148e571f2c3954caf8c5202fc13c4cad8dea1d8c06a816b07c919161ba8303060a00442db82188c87190c2da8644820b1bf4081c7e30e39005e081801702091dce3e28772958f164c26e85350a4910be2c984bf088e125a211c42f08461492562cac7158a1492288c6230c8d110635886af0b9110ee2208511087532ae1eb84f30bda0fea311c6250c4615c2654c5450379329e3eb8788994b1c4c3eb87a48f0b07e40fd82628dcf1b9c3c24ca38a121b3a650c5950802111c25e8496993f10042c984c3092d193e22384788c9b193c2dd864c993b1c743f1870699371b3c64cc7230f5a1faa64bc1c706e13256314857099270dfc05e827899230b7c25980c9023d323e0e083a11915323629485730b39322e0c881e0991314c42cc40b5816202d42b84c878b8a16d40278218990b054c1834c8383e2081a640c04901c9) (ReplayFast.packedGroup 6 0x5662718158842707e4109421583f20852108c1f9042108a60fd8228845707ec115427383fa09ca113c1fb044d08960fd822489ef137427b44fb89ba13ea229c3db08a50fd61eb83f487ef0f5c1fb44978b2a125a206c3d9081909ee0fe827a84eb07f413a427983fa09e213bc1fd04ed12662ca8498892b165424a449b8b2a126a184c1ff06110c2e0ff830a860f07fc183430383fe0c0a182c1ff06091e2e0ff8c848e8b07f466a449383f6124a389c1fd195d1a06023809e89eb1004262843e89db111c23f43eb89ba1a041f543458b2a100429242dd8b0e14e426e869d0d3613d456385e5108501de16489e30b0a24644ef84db00ee150c47282dd11c214b40b286a50ec226f42d38345138e25c40e0818d1a02273c17c8c9d03aa0e5c38987151b621f5c3e687090f1606a4276806f07ba10e2214c4290a490d16296835b031e1a3c6cc87070fc61d141a249bb8886030c23f48499b06271a16ec2c900ee23942c9854313be278c2c2891903ce25c445382e903820b743528d83138e1a540cb89d702b605ac65489bd10921f8c3e989bb1a2e1a824ddc5430d3a10c421489bb1589275e16483950592278c2c28971038221243f189d58e2207523b0c66d0ec11d3e164874f1231274e3f28d2e93970ed44e34789838207523a1c5851aa901de4ef89d90a56136c16489e30b0a2464472807711c2059403c87430fae1c4c3c4879909da0f741ef89db0b12169c35289cb038225c24e5c55703a6110c061847a8e871c240d4818d12e101de4ef88e513b214ac16489e3123218240f38971114e070416e84b900ee1d0c3f189cb137a1a0e3368682939725c4424c6a51b06363c6a289c7139e0e5c42449c58382360a474c7dd0efb1eb43be476189b616143b048e585921b6246fc6a50b0a1ae2424c6951a751eae0cb81bc8ec31ae40b58d268e9f229c17482dd114e278c4ed864301ce18c40648b528e3b1f8c38e8d968d07161468d45278382365a22bc4db0d4a1b3c6a287e50fc61f5c3c387d30f3213ac35a855707ba115c316844308f2276a1e5c18d03c10f260fc8d8486c70e641e742c99232149c4df82c907960f241b186d711d10f264df82c91232149c34183cb0d520e7436b83c88e1735c40d643c991d20b6c1e48d2b0eb6142428087cd0e162392341c7ab07971d846a188de86af056c6b342c98a8e0b244df852712321eac1e5835706ba1b5c0e389191092272c4e282db0d520e7434a81970cf21a0c4f5857f079e1d5c3ac87e30fae1d3c38983711aaa0bac0ad8d0703790f2e48c89bf0592149c3d5839d0d520b6c1e58d770ead1eae36b89d68593151c4df852712320b241ae87610f5527463ab83ce8ec30b6c354839d1af20f3c280875f8ebe1b3c3b087ec937713a456685248f5724644dd82db0d06275464687ab0f5a1d741e783a912dd0b264df852712320b246da857905b60f4c3ae87ad0f5632342cf89d5095e19dc2c78c1913a50b264df8527123236d42bc89d1059216626dac39d0d5235e42808d2a8e371d8438d4d798af21aa46bc859c8fc31f8c3f08d1e9b5b1e8c6cac7e30fc235fe3548d7e937f26fc6c9c6d713c126fe29389bf139d35fe1d886d09a3f1aa41d7868f0d9d26fe6a389708ea31a3c4df8db51a3e1d426a3c5790d52071c1d98a439a8e272628189c38a02369a4dfc6a9075e36524d5c53b0d0526a606f802891cf136c27645278dae149a421c5fd0c2d1e3e68887588edf0ffc20f47438ede1bf420f812102460ff41ff80ed0192277421789da8a4f1e3c48c87431086149c4748363031a239c38e87e30eae0ea46e148e783820ea40f048e59b3206ac4f588e382b61e9e29c89aa8a4f210c3c78743123215e43d38d7f0a4e140c28085290a6214bc6e688e711c6163c60c88e5075236b425787e312f31e8c2cf48438f1e1d0c48c884312f20e244e249798a8e37241ae81c1075225e468787590a121f5c69587131b95210e2a387430f1e24646bf85290a5e1e9c6e689a907121a540cb8843138626fc35084dd0b1e26ac60c817b09ea2704108842b0862108c2578a8f1486090c57049a99afe14a448c878f0e861e9c6e685790a8e07041d48d4d1352364c4e48dcf86ae370a4d4c9191352370a6e6c6790cee270a6bfc78f1afe1d0a68dc16b1a3535fe2bc859d0f461f8c3f0871d03820ea46bf47a78af207041d48d4d12f11d0e3c7891913c215e46e688e1031a14c469687a70f9a1c2c3a18361071226f26e6c78f13c2151c6e687e30e3a1f841dd8dce9ba305ac0ea4dcf8f1e07046bf4dcd8af21e8c2ce859f191a14bc4ef89d90cee163c60c84af13b51b8e00587a10dc5344e2bc81c11af51a0e3418d9292f30d741e64975831a06aa27cc4dd0b1e13e24b9c6890a12344c1a5496d82b60752465c4db02b613ba3c7c6d711951dfe3d6878e8e071d8438141af8fc61dfa0d3c1af0a06069a1a2c3b70689232e48c838912e225e44b6857906ba25cc4ba88ca92e725e41c4896d123225cc4b84d4386c6350a6e5c5550a9607526e4c15b02d626ac4f54dc7835635c43ad4d658eae1d743f187ad0fc21eac2ce850119ff0e9c36949ab89ba26aa60cc4dd1ac9303e26e8cfe978b1ebc6ce83d28f871f143e14977981e306418b8bc487d70fac27a4743835606b40ad816302ca01e44de89df13b213742c786830e85)) (q (ReplayFast.packedGroup 6 0x23424e8845108e278c34080c3024e036c06f842f0a4210240148585038223840cc81d30e221a946c1879f020634f436689c7139e0bfc4b9468193c6111c4b889250b1211fc23d85eb0c82186c24c8cb91a2a1fac050420d811a12944ec8971124a0704470818d01ee077c38f8ca7195a018c04a808d093a23843408199041a1b5c4ef83dd13c614b42be88e6998b0eec6894cb981da25c4659c18d0382077a360c6c10ae132be3d1810303bd32b64f0808d00c612d425389d913ba32ae04a85431913185427a419982ca277c2c6819898fb0f7c47384630ef61e323e3c48b1b361b42373c6e70f8d312e35286ce9773372c35c4b1f8c62197a58ec5ed07ed1b8e2238494875b1aa41d68da68b631b8c2d84b118bca0fda587c5851a9526fe05980e88fc7014c2f882188f631114242408d961e023232dcd110f3902363f1808d124a018c47089bf041e27842c3819912e21b5c0c689e30d4a1ec44ec85330cb606a23d8c539012a18543d847e38fc62c3e10785a713c11f8e3f1820f13c11f8e3f189db124a02344df853900c623842c3819912e21b5c0e089e30c8618c46c18bb9138e1a5458786150d3a184c4ea8d5a961f276c318806f0a7231fc3d886a113b232ac20c8c7c93ab01441fb47e3924a1f8c4dfc5850af2364c4f147e391c20234492858d0332083c4f089710dae07044f186a5098a2752005c00b01a51f161db86d28d030f9c10641998a72056c0b181991acd0236046892511c2277c0b2852d041e27844b886d7031a278c0d486a50cb71314383408d924a23844ef81650afe14b4037865b13b61a040a4808d0b36278426784c713b227741ef83ff088a239c3c381af090902364ed88e113be05942bf852d00c61e9465388e709de02341ef866913b21e662a18615087a147c3504681924a23840b2857f0a5a018c34088e70f0e040c4b881c1031a34c2340c3dd07be08344ec465b8cb613340f5465b80de249447089df02ca15fc29684db00c6083c4f0858912e21b5c0e089e30d4a1a041ee820d13b2104420c874f08f611e4061862d03a61c5c3e1865a8e9f110c223879913ba1e0c24246818afe239c3c384c59a7a3642107c59703d5083630a843a81431a946c8408d93be018c47083dd11ce059c4de808d04ce18542f283f2811b083c1068cc88017002c37b40758d2a1a82031c08d114e249403b853900c612743a784b9095627644ee83e7158a100434e843680c702340f785a7124a01dc2c3891911c2023445380750a721d3c26280a10f8a0f9c60784370086018c04c408d811a24944df82dd8b4e1b620ccc67f1379023648c88e1011a276403c892500ee0664096813705ba129425684b513ba276c4f0842f0b1a111c031868108f50b76492808d123223844ec8079033201dc29c89bf0fc61a7416e8af7813e010c02384fa85bb017c16e86d88fc7246404689d90c1224944df89e300ee1f8c2c689db0c8618c463f47e3923202344ec8609124a238403c819915ee01dc26e8539137e278c4b881c11b06271c34a87d1013e1f5e021804709ed1f460cd860d80c614920ccc91913b2182403b8539137e278c26284a5095a12d44ee89db13c225c40e0860d0fa2163429c8845108e360c4e3869d05ba356c290819b03320fc421780f900511f462c68b110cae2c7c58e861b0c8217a43e7c3ef1ab518362c68447027a04c423f847b09320fbc66c44c58c1a2462046c925137e278c2c280770a722384046849d098a132c26789dd13b62784222863119121e9468887790faa118c1ee86bb0d7a372c334815b09f51efe31686ba88a318b435a408d924a01dc26e8539137e278c48c8845108e114409681370286022404687b713b6190c31881eb0b0e25c40e08d83138e1a543e287bf0942277466e83450f97066401447bf98961efc63f47c58a721a742188d5a8f7f092463747b78b1a0f9c562847d08f617a4224864088a311440f5460d85c60b2c5874451924a26fc4f1858500ee137429c8845108e164c2c389710382360c4e386950f621844306869d1ace356c0ad83ed08461e7c0cd8199139e0604014844105f20734333857108a217223d8c43f087613d41fe83dd07ce27744ed8445094218c42318485035e1dda3d6c6731a311e861ea8cac8f3f161468046e186261b823cec5851b0d081e2ef82068f37175c67841f783ee32e217bc1f705ed0bce0fb82f284e307d413843e187aa0f821f1c3d507c50f961ea83e489df136c27744eb89b613aa278c4db09e108260f88208840b07c410247978f5a1e5a36fc7ad0dbd1c063d687008e331eb438c47758f5a1dd2005c7cb00151bbe3e586ee8dbb1f4436e47658fa21d92394c7d10e511dee3e2877a8e831f143a046ff8f8a1bfa3c8c7d70f211de63eb87788f2b1f8c3ca47558eaa1eda3b6c7550ed91bc63d086f08e9b1efc3a647058f7e1c1236dc7cf0db516c63d885b08aaf1e7c2ab47998f36155a3cbc79d0aad1e563cb85568f231e642ab450b8f22142a3c9c7950a151b7e3c9850a80171b7c0054c938d5207246dd4c858be6087e0f9821e9833007c1844ac58a6e163460c43eb8b1e0faa4f5c1ff1aad275e01e8cce81d707ec07540b983fa02e2472c1fb1989210e0ff8cb28ccb0cac332421983f2086210bc1f9042d0fce1eb83f287f30f5c1fc466789c2199a3e6c1fd1925) (ReplayFast.packedGroup 6 0x151c0be8d691bba13ea6f3c52f0946166a05bc151016e00a26f2c52f0b411ea62538de30d9a1404282859b0f5212126f1c7e90fd61e0c6ac848509fe166a6f0c6130d41377e33182f49bbb1a540cb86a1037a011c2f2843107ed376e09b814508f53766021809e9baf003400c81828f5f02dc07e4099836e0262381c7030f5d3756025821097270c645c94dd3816a33526e6cca503ad37265eb8c0505062f826e1cb3d180a0a3c5f049bd937a36ca6ddc25704211c762bc81c10f121c743884c5598aa36ec143828516b536ee5f68289166531566128bcd05222d0a5d3cba718aa30f413f8bec98ab0a0c1438bd8975b007c0c34ba7984a306c1468bcc970f2e9c5d68bf1063e2e1a5d6c31d06362eb25d3cc55174e0c845f14db59b6a2ccc13f8b4e9b6b0a141408bd89b3f2d0c60d828b1799366602481868f33160c06681d883b7180c3cc41d183a215340ed4549891215242cd40e5809a02bc0724d93809e014c27b4925924a16722a8c5510909363e6ad8d6700a20602607c537181d35ce024804d09ed35762db83048ad715ac23c4c8b8206149a423c847191503ee20480fb092d353e22b83e09a971bc43da4d498922134a693c3ff0909133e29e84cf087d34960e083ca9a3318c435d4c898c621a9c35d445388a615c23b8c77109dd1bde39586f698fb18dc35d4b6d809e298e2f7821893070edc1dd83b11305028e0c680a3079510ce2a5859c884f10cc21385248bfb17f42fd8524884312b421047478e8e1fb24f1c1c70b0a075a4f0c4bb0b3d25ce0b1897293bf354c0d441899a2234920c2c189002206124eec1651ae527662938d150fd60ee434786d2939f14ac63e462f8c5e16c23b0c6a50ec1271e69e86cc937b32944b3497386aa06aa4b8c0b304ed249664d87a2914f0eec6a748498ae6166a423cd491919211616880ef02411f6631480bf04ed1f2e0e483b30d52290a3dbc04b043119f60508c990cf91d3e69e80a08d9f03c469384888d07154c23341df81e2077a33ec1c91a31121e10a800d044d115e3b6873088a307040f0441d881a14921d6c19107590ff669187d91ab906663e986b482e718b41ee8480811f121c0ef406383321b5c031407787be2db2031c063033225c449281c113c6360c4e381970d4a01dc2c3858503ce229c2a085a713ba1a5456383fd02e6345c3ee87750e32075c0ea80c302b61edc27b81bd13b20f7403784b9011e10720b9c1990b0e018c2a08d6702fa0e5203bc1730cd2278c0318199124a277c2c28971038215043528d83138e065c03b81bd02b6023c34184ef137a1e1c19683bb020634f44b986ce811f018c0cc897103ce229c2818501191101de031819912e224940e089e313be01dc0b981e7114e025c04789d90a5612e434189bd0cfa0fe42d385a300c6066449289710382278c4ef83bb0d4a05cc33484db0b0a079c4ee84570a1214140f0874f0e3e11e43ea845082e706642d18063109206c40ad89e30332249403b89df12e207040f388a70a82164c42288471a961854307861313b214ac34189bd02e605e41fc8d830f3e271c4e7869505f211041a685a704a608844ee87cb005202bc16880ef14c602d2424c9e300c6249403b89df12e207044f08d2f012e27642958683137a352c12d833707260be44244d4b80c60664492897103821504350869510912786031892512e207040cb884893b71e24652859c8a3f10f427986a088cb35642ce43eb815e038a0cccd8f13c224942bc819913b216643d28d1102b6352a0ccc063033214ec36c858f0cee356c1ee8d8f124a0b244f0857902f6056c4d583eb0c2a0f9c04b82190d42099c4ed851f095e10fc0a4859f114e11943d24d8f83321e9c36c4bb99a221f545dc4d878aa2119a6c2c6910ccd35e602683f49aaf17b41fc4d5587f217ac23f479980ce08aa0ccc9df033227644f08529096a15cc2cd87a50f32056c4928d111a971e244b84d458602199a3ccc063124a01dc3cc809103d9350e2d985b50c9134ee3478c4a8f33249403189df13c214a44b881c10332276425a85730b361e8c08187991a5d34c630985c89a5f151c0de45f18be233223d4c7830f51121e28384869397127c3d8419993c2277c492819900ed1e660c58197139607820ccc063012e15cc29486150b3a1e94653819902b613bc473866907ba1e62693c55303bd346e69e81af0d4a1b34282848a83330664654446581921192210c3df0af610844734d1987660f2a683c04d07ed102e2058ac68dbf063c34786df0fd61b32680c4851b361b320ccc5430a42148c21e81990d4133c62d381ee99bb185430983f6875b07241d6409b80ba026a66cc019030106b635281ac8ef31a9436644658b0634443bc81d30aa6119266ac04901c5333e22485c89973193463842fb8d2e0bec3334cad8aa21b3264dc1031a7a367c6cb4c8981de0eec64d81e480c7018c0f449dd914e276c259892513c6229c4ed80e70c8603243188b6e8dd3007c0c041ad9a6606b437487ec885f0ee42178d3286af19a41ab41ad831e0d540d641998cd20662470c44b08f51f2e23d847d0892190430986818bd21a820ccc3dd09d502562248570811b02bc07440638332276c656808d00c612b425089d913ba14f404a8c888337066c3e5442f8fd6083668a81e4833332b436b88e1041a27746568971124a))) (q (q (ReplayFast.packedGroup 6 0x14926ffc1c115e937e60a983849bef0ee47074de38fae06f229ec5eb07e511a64748468898714f420084c3087110161ec840482431bf40904b818b4e2e02082c105023d377e26380fa9bbb0f743348aa48ee3059c3b84dc987660ea4506449b8b7e0f642e183db093536f605785f180ba03f2029c0530be136ee1fa83f3196e011c2f2826699eb02bc07e4b1d82a60c2213dc53519ea2c7451f42219a7a1f1205fc0bf04f5021e043822104bd2c462158b109587111424f8de30da5113e2ca840115850dce227819a84d709ac1b94d878aaa078a649c18d192535ee6de83ce9ac3003400780fc9a6f169c631450f85b6143a698c6bb0a96361a670c699080e2b1a644c5a718852f1613c85b5043103761ec84df0a49036606c80dd00512e3e6e48b8f051a09fc61b4b8f989a0a1c610415983260562413c1ff03f60d3240ec51509c20c241a643718fca368c1b8481b89b615ec3c84811903620740144085902620440144083810600040424825904a209c014483b907620f40144b6d8af2249258fc581191125ce0c78972884314ac210442f832210ba57ac3a51ac12bc61d18dfc945f129c517409980860262577c3131bbd1f1634787c48f1315e43c444f38bda13ca565c6a51a6d2b060228dba840f07c4103479b80721e6a51fc535147d0cd619a8b6c8aa315443684a6582d62b02521c6a50752290a3a9c3710ea6368c68a87e514c92b0e26e8ce0958315cc29489da8ee319b43b84ab58faa1ad2552c5350b0e356a534c3db0b860f642df84c714d129e61eb83db0b12133423c4a55899629520d9c1b30a4929a6324849494cf2e1c5da830f171d126e324849a84af095c10a4a65839229861d98d1c94bb14240f04a5994ae30b41468c1c94af09fc1438c4494ab0f5c1ec80930a8a10e2528cb5116ce0a0c5a24a4f8ae637344244a4b8a7213da522c54709be0f6434a81970a49113e07c844f092d29062598b1e947f161c27b44f389e60fe251ec60f1a611af616c865e8d6f1adc2a586bc8cbf18cc32f4a398a9615546bd46038222381a1fdc04d0bd60fea243c5ff049a179c2434017947e005a2e5c62b0b91143e1628918802f005c18683a714f20674287832f066605f41e18add1516381430185cb021204dc0938a4114ce00c470e45cb8b96177c2ee85d915ea2bf402683fa8c073854301496f8bce012c10a460395162b0c1218df71481143e2c9851d0a1e384a1e3cbc519190b261648a4f050e2962164c28505222ad20edca4b14fa0a2454a40178592005c0ed8a39078e29941478a3d14d10f1e51c81db002e164c28e850f12de291451e8a51078e2b2c1488a81065e180c53c4a5195820a3c5734a3d8b2628f2522c59315860a3c5778a3d8d8a1b624b7cdf9154a164c28e850f12dd28e60ed8017059237e42c9851d0a1e291452a8a51078e295c552896f865e07ac301cdff03d9076e164859503b6388452241db8b2a388400b82c90b26076c70c81ec83b737e4530860314b9005e2ca80171c4225bc16481da802f25bc164801703b728f453340178b2a076c096801683b728f42c9851d0a1e37746fc8a391232146c28e832f064a097c1a581db15e125be6fc8a3f07520e744b74e218262005a530c291050a29a47108a60844b17fc1124aa59c462a94540828f05022a547108a7c954b0a441458285159638845524e2394a2292c146827f14b2293c710c62106ee09d2120c2410516246270ece210411180e2c9851d0a1e0cbc3014e1b86621a82164ca3d05912a862f3825b008a0852548c2551541180e0f58df703790b2616483a714ad0b261d38e1b0c062b0c0868e051bf20c342c986c503d62bbc0ce828f059228e45208e1d152200c4710c0571c3f387c39742c995de164c0f585630ab205140488aed08fe0b2422f89289c37386c7024e1f8de201ea70dc1430b26386470d86d91c3b146c2c9851d0a1e0e240f581bd065e0c94545834b1305386e0a18109061a146c2c9851d0a1e00dc36c838903d606740de83250696260c56e8a410486015c03d8a910de21cba70cc1430b2614742878ddd0a36147419783250c060d2c1c486c513062bbc1488a8a9c2f09741744a3f8712180a51ec60307120f0a51ccac315ba091c52047a9888a1a943d4423f847e28e45408243147928e6123823d147108fe5608a89047e28fa70acadd047a2a2a709c1ed1c2304dc0de4e0f876627e2550c5ff00c208a254fc3b1074e0eec4c44a798b2607aa124c24914f22a84560823104862a7a53cc249045a2a045448235048e29e47068a38954308b4117823d047e2a847068a3e953f08b41248a9f147a38360308e0b8bfe089a535c0f714d538260858e0780ae01ea1d6c68f075938162c981ec9c071a945214e018ae61f2a6ffc12d037937f61dc83af131137ee1e1834a9bf30e34301c5930db1094612880610c06089a6fbc593028607b26fac059043d37ce0e0857903a537760de81ea996b19fc6ee48498a522122571c5950c992b2630188e4952300dc102424984922b8c5608241151109261248ac9048a2a02124c23d04922a42068c03907c232d40684c838062320a325c61b0c06192a6f8c037190537be3b686f2945b12bc5164a2f894212945174a2d894e12d4516463f8c3618fa6f6c05f036637626f5c5390b1e19dc6ad4de98862179402383f89bbb) (ReplayFast.packedGroup 6 0x38e60e085791c7137366d487429b2315e40e380c71b9a167a244c7250fda1c843c180f10911361e5618c991b2127463f2871f1b0d115e2ef83e308ae081a080c067020121161d48a6113a11bf64bc86fd10893a7635486d09947328c4244c7d8b0a31f2473c16511cd344e1d48d128a87150c21c48e991d21aea74dc5391ab535a633f8d689c5b056c0e841d38afe05940e94e159b6e359a521c1c1148532b66d488de8e9703cc5c4436b8e960daa561c0ef1c5915b633f8cac84d71f946d1826a899717f430b411f823e167a1f4c0910379037e1d38ac28113037c2b685610996303c70a805502a2141c06d80891b6d037e2b6856109960fa406f847a81cb11c40724e9989221932194c32913d539b62e88e6c9d2f0eec6c88c9908a1134e2698ac509a93a560ad8d7c9c0f0c3c62f48a389c20c22287c50f00c60b4c16c88a281a310640684bcb85122f2a2ddc5b30b750ef62ee8e06832b065c1de419383260652687c3a903821a9469585091a1d1e4e38d87928bf717ec2fe84230a720fe24dcc6170d2a26e2749cd031ba13a4612c83c8991f0d446474dd18afe37426c5c02f0b9e106427483e31b16182a560c2a1158137c62ec82911be11a0e2c280c91b4e1f7438c877d0d06075a72fc1af1a7a397c3d84e8f832e0d2a64bc5851ca123066908b1e8ea71aa40e483b30ea50dc635483af05da0dc468f426b838e09aa45cc8c111711a9e3538c969d1b0d441e64d659aca0f3a232c465079d1236282848c866f2c3c0ad82eb0cd20cda6d5c0950b91230616783a7118134e634a8d3886c735fc3f68d9d06c53536036822686c70b3c1b14ca397121e8a461c7571946353469e85011b5515262a48a610f4523061e787570eba34f46ac86d30da214042a586a50b3a230c36b88c09d170ea452e89d09d13161c3eb827a8b97137c27085650ace172a743c5e507f13a1622d841507c109c630c82709d0717fc302c605045201ac2924e818cc60bda73fc5dd064200ec1044e7d8ba6082273bc33b1ced10161188208811715142028029011610e2047c1af020607040474055812615142c683e7181e132c02a843902ea101406d88e092df0aa44b74ce9850e33a273dc019003e04020e7c151039d32be0e08caf0b3d39e60fc81fb04bd37ce2bc8df30e0734443d2859e823f1c0c08f4d179a2e35f273bc7330e1e37d42d782f69bdf174420c80831bde0f8273ac0451ce7179c10b46cb89c613740c346c18d961b02718c057005a042c03f4dbf9b6e35f26cdc00f020132b629d8dbe8ebf1a941d481c10e2e0f3c284875e971306bc69e84888e6f15f473346dd8e221f4c3a18b0f02b638c236acb8906322fea20eccdb08391a1e2ba84b10b3d141e0a881808917137427086868913122c2448505195907960f281e30a0e14242a98555091a366c36a40c587aa1cd439b87650dba1bc41f080c500fd39c6008800f06f60a6413c85c106111e862eb84610f4139be01685cd08c239b620c83e09cd70e8c6858aca8c430d7c1e640b98c4202e2734c5790b39399e0b28c9c9a8b214c4e4c1970d2a209a2a4c1c90d5227242d044ff8e4215243c184ff09151f3e33d85390f9d05660e581588d2f1a5c6a240bf8c5202fa3d0c0390f41290e2bb8a429c4b389423d4e65889218aa731c677158939863d18979877625e272fc5050d9929860e48d3d02061aa45304d6b877635aa72dc3a914b925e608189791cb5361e1dd8d9112f303bc6c344b78976326c4bc4437896e3792201c403086d3976253859e9ad71e8c52ec1031a7a1b44369855514b9328e1d487570eba35ac69e8d59086710cc6514e5b9a7a040c1dd8ca3114d396651e82669caf013c10c4e5586ea0d3a6d3c6a50d751b9e1dd86e69473138c2708306942703dc72a46e78d4a1b4410687eb0a063564373420d8da21fac07b820c924b12d450943b98a6206341dc868f124a28e42a68da69ad314e46b44e55874a0792729c3c3069d0bfe0cb8dfa82b30bfc0ac4499888e1262728c6330d75393e03781bc9b5f16546d744f787e213da6c5c7650f651b3e07786cf0a0e122a047c44501e2023a2a4c72102061e0c3d1854893b715e44ed4661944612943304a13894e284a0cac517032a362a726c4070a492b0e2ba8ac29c97056c3c44e4982ca27ca723c013004a0602722c3bb0145198616386609c8712d42578a109c8300c42ec82089c7f1d641e64e3d82a638ee027818689e701442794e399a9a0f3a71bc4b50b4138d61928dfa88cb11943ae4e33809e084202ac54502f601524b6c96d1acd1d663ac8d111b9538c63348d7c9c5f056c3a14e2d8776078a715cd8313f938a62f585e91ab519861ff80f70cc1389e02481829c4b17ac3204e238b0a18dc6b98da90d7516ee2dd86408f9b18843e64e1d8c5a2944144828f183938661f8847a8ee315f43b84e1589960f9c23d4e1380ba00a23c7c3cf0f1e075a703c0310411377646188bd07be22fa6aacd5508f535e62388d789a1b0e840c88d0c9ae7160c06681d6820b04140f14d4183921d4a698c447098211fa491c2db12451dee06381d68d6b019c07e43ed88c6377435a405587da1f5c6b98d9300a91c5e6a081e08a6f18c42c280c90966075c38b871b0ef61f7c698408987ce14dc202808908710fbe1f78aa48dcf15dc2ce46618cc21b9c2454e05891e)) (q (ReplayFast.packedGroup 6 0x3fc2c480dd02fa21ac25080dd002e03fc2c38873102e07040be858b10f61a942c4886b088a206c3f287810f6103fe06e801702fa170c01185bf003a191c08380ff0fee03c42558b80820f14fc25481e7020d12a61eb83db07b2127425084a510d612a44344107908e201440b84e5002a009c0b28183111103761d48017020e03740c5817d192a13fc36b87f90d4a083227fc17d0752005c08380dd0316284c29f83d707b60f6439087250f061fb436986d10a0a1a942a8849d0942129436b887f10fa1624254cddb0871041e00b817d020e1b5c42f88130b0a12a2262c4ab182d12a61d486a50da21f943ea8da7192a310c31687f314f2215a0f1c1c103c5041e0be80f70046007408383a10b8616fc32883c516fd127e35281e5831a3a5a00bc01703ca21da244c4ab0911079600b8821107205f42e180230b7e00740f581e510ba2914083865114d5079600b88390752149c347872281bf032c5b74017802e037c0be84a703c9123e0498ca881bf05f4419882f093e123c06f882283cb03dc1dd84ff03c9123e2ba87a881bf21243d181af1396141406f40178952005c1eb84c50ff237ac45c87f102fa03dc24744c58aee005c3f886a5106a13143d144a98b2e05f425488110ab2167a304c15b1c9d15663a587a2802f165c00b881102fa129c6b5859e89470eec52e43598c121dba00bc3590b2e05f41eb83db105e07ac2518a45027e03842ac80170ed611e2251c59710220f5c00a83db004e20bc0f5854714aa29140cb88310ab2005c2518de51bb612043d281bd0c5a1f540c38da71bd620f21acc35902fa1b9c2cb881107ae1ff442f8deb10aa342c42d47fd99361e8c72e46e786b21b9c0be435982fa00540138023003a2094417859710220e8c1ac8a5510620ffc2518de70f4606bc69e855086b3202c3fe8807031e0d644ee8836900f0f5c00a80270a7216346ad88070b1a292a496c3d707b613342c4847a8d131a2436648eb8af23702441c15b0cd2220a444c5a71775221e0708640910b348435d48839b9a2c3a440c6a9073a304a219c39d086521be6908da690b319fc5624851973e2e5c1588b908dab23ac5c38313062e1b521e5c3b303920f2c39287ed1d3920ee1d98e9c90470f5c00a80270046007441b8deb1075204640888210b0a15fc41148118aee2042423c81910e520462bc8573102120d672e817c90470f5c4448deb110d20461eb8015004e008c00e88111bd6208a40cc3d7002a009c51f8aa5100f19fc0c047719aa625d20bec84702fa221206ec69501b905f60be886f1032343c41a47378a5a1dc20bec84702fa201c43783d706be214439b88810cfe2a9239bc17d100e21bc41a83a90e6e2062423c17d100e21bc44188191a2620d20bec819108e216441a817d110621bc29387250fda2b2c442c6d71109211e0be88830b2629120bec835125a2164437881907ae070464783a110a2211c440867f02f924b640c886f07ae291400b883510a2290c53288851bd622020bec53b02f923ae5c38a6706220c545fd40dd8b2614fc06e425b84b639d23f0c7e10e21238659a8b45050e2d9a454c58f1ab5213609f80e690970334527475b8c3a357a3a3c04f065e084238bc5cf083200f2343c29906460dec5e244fb8976364225ec187001a366a258cb51166a09fc5a242179aba085a247c4a7194510de1678c12886714c41e687570eb61d7469e8d711ab210cc0d5408f875e1a3c0478d1e820b12cc08243459a7a33fa045c6d701150d0e247864c82eb1aa4609408b82ea022c475897b198a24b2176c00f0431023e3a3808e82eb1c5c4f7408f831e0bb41a1408b92f6022c38b89ef1a0622a47308c8c8117340c454871713de25ec04589e709621a1c3d1817513d2023c49641758e2e27bc68188a912f6022c4f386870f4627b421b89e50a76137464d89cd032e0d12045c97b13da10dc4f2892d0e2e27bc2bc8c0f02ea05ec0ad858d07ce340c454884d109613ec2cf8df30f46030c08181af011612f436789e889f7340c4548717097627ba045c8e1011510de68188a90e2e27bc21b8d3512f505f60be84fa9a6b340c73088a89a17396c69a4d0380c6340c4964b1180a22c4237ec4b90df9340e38b89ef0af2342c68187a29a171c5c4f7884b191a16742cf89ed0a5e279402a84af13cd340e4bd83a5125a040c69e84510a1233fa57ac17d1ad11c5e03182cf00c62bd445481e711d624b44bd83a50382063438b4af5925a25ec0e08af500c532562558c94998f19fc6be4c958752305a621c4a10c621a946d38e5f0fa5305e24480f103c91a0e31884b30d051ec63d885050ef1304e68586d0868b1a541a24a639b26298a605c57f1b811076663841c820b0704077810483c307043c48d0303c12f7664a8384978f09547064bc3982e2f0c18b8c0c89df15f42774b0d961a310c609822f17e92c365868bdd046a2f1a586c231047a302a584cd0503512c1e5868b09045e2c1a640c0af19013aa66828dc49cdb00cc736410585a2032408244ef8a5613ba733c57f1ccd028e0e080a29d4f0c4c7404ea588e22c42677c04d19dd3a8e0a0847101cd339629d8d5a807b00f46724e77829a39da6c6c0590be608ec10f4cf784a63632370c0af19ed095e27486e10f350116022825699fb0df467e4d4b8c16352c0404ea184fa039a74fc33114c5) (q (ReplayFast.packedGroup 6 0x145c1a68aa70676035c0fb42f789c2138c1ba832706110bce26e89d709d2117445c8145155d098e26e84e30086098a0ccc00303062ab401f872f0de21c9c38780010462086c26e85150a2e28ec02c82f5033201ec538819d030a0ccc1928ab9069a2a9c57780d786de0efa056caaf09ba033c06b80a7015a11843288a5f058304cc45c427b8aca13742ad82f283071cbc378827b149a0bdc26e82c1030628ec21683f90b6616d43248ab6830700dc000823109ba138c02c82f5033201ec538819d03050bd608582f485ef0004118804700a228ec5388059034606643d482f5822a297c0328aa2858309ec526803704622abc160804700a228ec5388059022e0662160caaf149a1cc43aa872f0de2159426e855b05822ac42f9860b081e0bce6aa83f4858313746f48e871476103c02c84b084f71cc43aa872f0de208c426e804d05822abc13d8ab11bd23a1c51d840f006201640408551033a08cc53842c1809a1374752847115620fd42f98ce684f713741fd86531565000e13d80028003000413dc5dd0ba62ae434e8ab08003000439a87290a2a145c10d834f056e000e202802b006200ec51d827b14e1000628a851704360d3c15b8aab067e08c426e80030e1e1c9c0008c85043e2ac42d48405007e00c45568de91475000611884dd000201642028e7d1476177c5588de915590ade186830f14722a9a001caab00060adc1798aa280072aac19f82310b5216bc1608aa705ee0bd400184050e5a0e643a68366858317cc55885a915562adc28a851704360d3c11884e109c607fc1858307064a0c9c1c4838714e22ae43a58e7f15661cbc23b84eb056e0b045518a5f05ca04240978199147513ae26e805b00b2297c51d8de907fa2ab4526846113ad0bce555833f0a2a145c10d834f04621384271821f1bea00040038a3b02860bcc553830b060e0e1c17242f395560cfc28a851704360d3c11884dd1d4e0bdc1798ab90b560e6420289f114021cb4199874d14e20d940b2893c87fb010426f84e3015e384a13dc4dd09c6098e0db8182846713742718e26833308cc018831b0346387c20241319cee1baa090ce1d14a20a0461640fd9c3a311204bc09705160a3c1408bd4812f025c59d827f1695025e141828d165d01de145828f1525019609883c506720194034c27d05c9019603b80651c42111c1e2813103d2065c0f68ce109ba0f0c2d18541003a16543f889c90da611040344065878a04c40f482e7032e38840f68ce109ba0f0c3fb85a7012e168c2a0801d1ac2165413d81b70f0a1fc403286a100d219ec22040bb863a381a03bc1310fee07a40f6854100ee1fc43504077826207b436b81311c421fdc0f481ed0b4e025c1e28541072e02ec6b08d570cd20b0c07682e505ce098c0578077024222e44b189130b021a9407e41218af6048444e891712ae27446538806824315ec35283fd100e243c44b80fd92f218c40cc40778b06115403b87fd01fa201c45c8105132903f63c3878d02061f0c0f1889f1482266203bc0fd00ee35ec46f40778242078c450899f019212cc03b41218b06115438f8721194e1bfc64888bd1bba14ac27540fd91721a0c08289a6817704c46b08e210fee07a40f685a7012e0f142d18541058603f417282e704c602bc05d8d55072e04844c88a1f116a0a8e0e086a51b0d048609089a31bfe22fa090c6a5182503f609880fd045a0b9a07ece21026235840f685a30b4e1fdc0f480970be2355c334854101fa0a8c316864f1222256444c893f12ba2524295857d097204844e8806f194e232c3d542a382620a8c17345f18dc224a42238d54854704c40f681e90a821fdc151826307890a8e0988e210fee07a40f685a7012e168c6b080af017635544888959113225744e886a50afa2ad2131c7f91ac217c435a87ab04c6082c0c340fd9ac2254c4908927088e3554057872505461ad41314097812e0b9a034c5250ae201a43d740658b2a159403240238bd2122a00ec01d004603f2403c52b1b411ff65088947131e041445940978a8a025c69447f789260f0c1ba87f68ff3006400f80fc8fef04c40f483c5032e1fc41a647f388c214123f8c695078912c608b807e859b12c41668bdb05022f3a166c28b050a3072090c2cd12f203bc09047cf88320f8a080c0af0256124408047cd8752230a3d8c0331bdd15262bc8cae87370e6c2a44505807e14123d4c02d1c11115e01f84568f0314b447345358a6a3a223b7c5d71d091bde2ec8ce88d2f138c34b43e58bbe0f92343c6f70d0d1d2e30d8d5e81cb04ac0724725824a36f201ec5db00791bde1918e708937126c00a46e794d2005214ec29d0f991b4e2c687ce8d9f12ac36746978a2e2072328c57b139d191e2978e368b730ea46fb459f865e013c0c043e5807e0f9207ac2df1a1a0f442a680f48b1706440f045598d5e1a5a2a8c1a3010114162ef8d4f040d13fe27f86f71be113fe01b845f021e034a27bccfd0c4508de11b8235160d12a62c684f6841b316c5de831118e505f658d8b0306222c4a083cb27165a0c4c59240ff8bb2320a07ac75d1ab22782005c0a701ea002a06ec6a51c45005e1dd820c802b037400b817d101603fc00a86d71079005641787f105be164c00a8027004600743528c130746209452281e881ff170c2dc86d7107a1614621883314f2221c49640dd802e) (ReplayFast.packedGroup 6 0x177c104872f08ee0f842078413013a09545584009826e000454e804100c208f426e803100122ac412a8de91232027455682ad086a1414559845b155d002600480d48063000454e8061008204dc207809d04aa2ac40608aad08262abc004c0090281001e0028aa3047a008c10084dd147602040038ab104ce00c4041c40f0832106c5568d79155d00c60188023047a081439786f100022a7401e8ab71592297a040c03109ba09f41468ab307f600245568aaf0bbe1054104872f08ee1bc41f0803d08aa297c09380e6800f28ec018823d0046000454e81fb09be138c102872f08ee1bc4003803d14be019c0578029009229c404081a30225020626f84e303f6019c0578029009229c42ff8009156617640728101155a172c1f185e309d22ae201ec057022201fa003ca3b0062008c11e82050e5e1bc40008a9d09ba103c0038a71046601240ce8e87155a10545578ab70202180c52f4007947600c4011823d040a1cbc37885170a1a056c0d181bd0236001c5564009855a11cc4264007882a2abc09f8cf0800b2a8c11e805b0046000454e84dd149a00dc14582050e4e1cbc38786f90de200f40408a3b022a020c2078007155a179474383f300a2115453880d30346001403d4007806e008c102872f0de21be439687690e0a1c9c387805b0bbe00240d1807b000a001c06983df02d9002620a84d914e202b4199832515722a9c331866f0822105c27383df01a6001400480a900f63a040ea81a1067a1e4a041c1151c62020c03f8a5f0346001c5388333064a2ae45538e81067203aa040c5ff15462934145820109ba09546f48919155a0abc2f08617081e10d4282845d155d00f6526803700462a8c11e828b040a1cbc37884770df22ac404080a504c629c40868aad007a04b44eb85051572104c36182dd155d04b622a845d155e05140b8403d955a00dc14582050e5e11dc2078505007a2adc22a846115722acc36485e90c7d0436060842d01ab196455740c1808e13741fc85eb028102965588aa3149a0a2c01b820109ba28ec1338115048201ec04182af000a103c20c80d3155a115429e408195622a8c02d85150a1a020451d81a314e2026e19986a0810306745268001153a07ec2b4856509be1374271806101020294556804700520304096809b117210b408c8aae814b293401b8023047a0a2c102872f08ee000454e84dd08ae1e6c2098ab3155e051445c810d14be192c55b408184c629c40ce8037004608f414582050e5e1be40b28ce314be04b46b08037004608f414582050e5e1be46718a5f00022a7403081fb09be138c014809b014a033c06a8119156e2abc216864b155a1184559405b80b629c40c18139154608f40118001153a020451d816f09ba09544d681651235060e0408a3b00b629c401d802300022a7426e8139154608f40b78de915222ab419c85df06d608220b8c5a709ad05be09c8aa31562035c00181418caa2aca09cc0811476000454e812584a22ada040c05b14e2008c0008a9d03f6138426f84dd0a2e14340378243034606f446888f101022ae473f84e90e5e2ab437880d70bfe094c2f28aa3023617240928a4d022a0a2c04188db081e18ec6dd412595460804559828d055e236a08dc4dd009a3a1c752840f02272abc08d808281af145428686a08103008c286805b0a2e01bc0de8a710346090c468803b00022a7410080031566390439784770de2035c526812514be015c040807b022604445578aa3054a094c7518ab108322ab2092cab300de07ec2b3856509be138c289850d00ce02bc014804d155a1dbc55781010c5604942498ab1087a1064477412589c2137c72c40d78046090c0018ab31c821cbc378805b14e2068c06187a914be035c2f686c30915016e01184dd09c600fc5268037030e06140218051033a28ec55682430bbe082439786f10f52297c02d80d7955a177c0118a4d006e090c104872f08ee000454e82010aca156c55984810522118473789c11562124c157405b804613740c2819d09c6061c0218a3b0486014455685df007e293401b82090e5e1bc437c876b0f52297c26e827d054e2a8c08a807b0106001420a80d3155e0f7c1604023861a0c6c18e830f14e22ae4553869d1562091401f8a4d09c6337c0b78aad004628ea01fc0490d95008e0018ab30d3a2ac420c82910fe5000e36480228003086c0008003061a0c3c15b869706ea2a9a001c00104621374001872f0de200fc2ef85d90bba174c5568ab315722ac41fd8de9149a28ec01b805905ea01fc03d840f034613cc538403f800200fc19d8aa709c20ce42718375061500fe06b8a4d0006060c556803f0e5e1bc439387330462086c100805b024a28ec02c8ab702e2297c15c8aa3054a0b940848141027105c651d8aad0332067c0b88aa2833f0b0c12f8da514762ab4289850d155e10e420a811b11490666084812b027301fc20a8aae824b049455182b90e4a297a092c2a50272385a02dc21b0a2a145c55885f3190a37d402d8a3b14be0ff40928827107e09840b8c2a505c9035e0018183155a00fc397872d0e0a1c9c3878733000208c406b819882df13742718043065a061a06bc06f08ee138426c84e304c629c406b837505ee0c2c55c833913ae13a417980c908ba05c40b7819f034a001c10f8c850bee17d42858773083e00f206bc21b0a2a))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c4ca83578af20b3c1d38d64823f03bc25d82d1018e047a1a4c7a51cd10d1e1dd8a5d0f4639a428185010e4611421a2c0db1351088672882210fa50cfe34783a31d1a0d143ab433d94360cf44d0416d859e3a2a049c09302d90cf619e8a35074a0b3c71c8958867b1b5c51b82cf0ebe256219dc6a5065f0e9c21b432d868e0d2420e432b8d4a2214699432387fe0eec07b87c6861734042a786de85fb1a942c08631088a397c3bb87d307d90bde299807906b10bd62c48dae80cb3924476405b80ca016c46342f385122c62176cb9318190b7616e835f06a2234a16ec9af06aa2352142cba1188e0c6461c4113822630b4470828517ed03a60748d9885a70b4c15b828d01750b4e18783131b850b361908c3e858329b4541831915310ae65428a6f06322a6a15bcb3317b20a3c5f642799b6a367a12ac2cd02020c3c189825484a72dcc18c8b5a802b0f641ed84950029074e0e0818d1d52074a122c3b104f103a600f801101d107c61228b848377094c0f841b383761b2c0d942ab803200340c342798776262a0f8c1f117b50126024804b0da9080e10182d317b509d629d8274827708e40e74097812e04ea13ac58f0fc6298c4544273851e306a133c267173230bc18c8c2284cf099c5ce8311184d099e18f8313172d098e189826198422d341478c3684bf097c14082891745097e59182831655085613a82730b6a0bb2090c215197d03f609080fc84b3315c633831318f5095e1d98e66827704ec12b82911795095e59882871681094e52c825284ab2cf41408bd684a72f3c1418bf6848b07341418b8c81c7007c00880e2848329843884239801e2eb211ac0b319f508ce1898a82843f0a3c55f42158b6a16dc60c82788413179c6664205988231241898c3a83f7314c18b8c7683ef0a1c5d141f194ae30720e6cb9b172a0a345c141a59932229a0d0c7dd0e3207420cfc6a91b0d066617e86668307163474d416f9182347a0b6c54509e9054673d84bc829b12cc31880a4828314e403a413b812e2f7c60f828516a504e613b87d904ea07342b84131852213fa096c151039e0e240c341259bfa383c4c2411b823604945e88289166d04961488287168d046e5b58bfd050a30c2089c8e105120a445e74111816a33ea080c101022230fc1878be082230c741898bd8821b2d3c1898b548203311c5ed8317187103ae28a86231add03962c28bb881af2a944ea8d7c81ab175c01c83e0818319c433340af8b2211fa056c58d09d902a66198b6f050a3002052c5530aaa23a4233409b838e14da041cd8f030902060068cd880cb05ac0b188fc80c3003c374405b82ce2532029c5e50bc6356a022c579137900ee008809c805f1614351855f1a221f540ea83570d7100267128642800b138c45140039bc21722000c4dd000229ec00180051542096c6f482a905560cc41978323155a29345598ab9155229c455385db04ad00160008a7b01ae138426e85ef06621ef2001caa91476000453d85170a1a016c53881bd034600bc55880450006293402582a90076001474f88ef063e2ae2001c045005e2ac40008a7b00122a8c00187e305560502001c009154628ec08a8045005e2ac40008a7b00b629c40d1850d0a2e06f41238513155a10f43d8841908c223bc559831f00062ae2022c02f000229ec28685151c3500be51d800114f6016c53881a30a1a145c0de80091546091c0fc856509c2137c26e855b0bce00bc5268045049e17fc46c85c900c20cc455c84e9155a014c39c8cb1085618ec23f4061949a000453d85650ab60f2466182ab155a1204559846111ad016e26e84e3009e0cbc0c34045953a016401680091546045412381a300f61bac022805b154e0c4473b405b89c2138c28a851706123954183404580122a8c123800114f60c341918e77154d00be0008a7b0bce28ec0048aa3048e145428b850d00960aa44b78219199a093c186832314e206f454e834d154e00bc0d18e7700b20cec375874911ba01ec16a8364808308d419d89ae80771374289850d087a10fc2388052806313742718e3a8013000453d82a1000229ec0188cbb001228ec0008a7b00620cd4538802f045a093412c8a9d15522ac402c85f300762ab420c85510dd61ccc10f833906761994553403b80b2000453d833514e200bc26e87390fc6103c186832b0aa204c45534031800229ec28a850d157200c401d82590d4100ee0008a7b009e145428682150bce1a82018caa9001228ec538802f000229ec26e85170a1a068c0de8031045a093412c8a9d156201642f985cf1b162ab439c840f1a9500c60048a3b0346000453d84dd19622ab427488d90472092c54e84871561008e55086a08013000453d82a1000229ec28a850d008a2a842f786a0800f051c09d82ae80030004554400589ba020a000c00500020a9409e82e48003001402d8023149a00dc0038a3b048600045588e7d0e5a1cbc3a686f1001229c40d187a914be01941b68aaa80131454286809a8003001c51d8243149a00dc002805b0046000454e84dd0bfe094c2498a5f00ae029c00487a9033a068c5388dd7044d00260f886eb0dda1ca410483bd0b5a2ae436d832706662a9c0a68a70800f000454e8125000b2a8c11e802300022a7426e8005000e01841318041026e29c401d800904fa0a340738ab308aa11cc1fd8aaf155a) (ReplayFast.packedGroup 6 0x1b4c266858709ba14fc2c981cb088e15bc220847b029a101c1f883728647022c48086a5094a0c8a082c105143d01c64bc87108053112c03883fb00510de65308a0a861725e43e942a786f20df41a541c394c21b720d5c1ab0386022c15382fd83ce22ea153c1c3011607046c181e71159088e3368cad1ba1077e2c482a7054a0fb20e2c48903be1b3c28487830fd21de20e1c08b0546276450241ab811624044e288f283531b5c4fa402f811600bc36b899680e30fbc667402f805e01c436c4089894a0c2a038c08b00c606742c9853f12fa26640b185850d4a1cdc4ca84dd0b0e123444f8071132218c417e86bb13261f4c3ee8d3d0e321c343be879d037e154c20f8089131e1004655896906c2069c03784cf09861a6c34e84231766053c6c7408981160bf44c984c70c6216144be81630a6612b423183dd154a1a7463f8419035201ce284877880e3022c4be848d113e1a9439b8995105620bc2c9819d00e2263c20d808908ca2622038c08b0d4a1cdc4ca848d113e1b4c26680e10b0e13742c2882b105e14fc2c98533076e26140388993088e0fb423d862d07e21aec3ee87191b661e744c481bf029a14841b940718a661a942c28163011620b441484a507fe10f4284868b0d1a088c0d581a906c201bc039807112d20b840a580ed1a361c443e9879d11be1aec0e181c50cd618ba246c19d090b04240f4430b8a661a3c185445b9b2a1b72111c7070e1206bc6888223090910f63528d010d9a154c32d87e485fb128417e430b87fe0c2a1dbc6a50d1e25cc4e38706805f00bc36b808b132d0bfe045806281cb1d444c2402f805e1b641c8808b05fe25f4045899901ca079c44f40e58d4a1614045882b105e03244c88301132a1d8407289d286031a543528585032e15042c984dd013a0e5c36887e51a221f5468486690ab210fc22d86a0813b1a540cb8ac709ba15042c9834b069e0c0466d806d01390bfe04588cc805f1b642c9808b130a23344cc897d0d1e15042c283b70d4a312c3f287e91a221f5407287830d7634244ca862d0cd2161c17f843f018600bc318899103ce2b141f6889f131e10f44c94337866e1f9208ec0c7023a0742245c6a5192d0a4e06686350525119e09383ea88af17443e74131814e04c221cc1351a9108d614d823481ab118406a41998d5e0662060c691018110de2bf878082f714ec0bd40c5805a0312212c5b30bf5107673c8e58832714740c9440b807e33421fdc69908150e0e19283271af90d6634283ee86af34f436e417f82fe12a21a2c48d0d990bd617a840919ad072e266858709ba111c17a8ddf03960d1470c8cd685ff161468887d51c5a345a111c5530f39056625787031ae5027629f859308ad022e1ab808b06b2360404e41578ab235f455280510d2a14fc2c986a10c1e122c66e409d8d2a10e40cb8ac70b2629144e48cb50b0e137429f84370cf60fec0ad8a3f037a079c3eb87d1084a14d404e81590b4e0f0c17f834f1086088c20e81570ff21eb424c41598a7e1a542c98197037a1f4452289c902b2335c014814d089610742b8834d07060d3a22bc45702f6335a21cc33b08ce10dc33b88cf087226021acc3571b020d62245ccd708ad0d661ac833b0dae261a21ec4b91a4d100e044840281170d5c36b808b1b020cec4d343a198d22fcc18b8c4e86af1b64045843d06ad0bae3548d4105d60bfa1abc3571b02269207ac3a101e9121e26e87d115ed11a631b80cd1c4631f42a9846887af14bc4ed417b82f612a20c1c4dd0b1a130422381831b5e03ec1eb8cd686931e240f08d110a060d22232c81908c9119e33f8437886e35f2232cc0f1c8e100e29f84c907ce2b14339869d0806115a22ec5390cfe385222dc5fd08af1374369858d08a311046d540958d2635bc2208094805f13742a98443005e15c2075c0eb0a221804292414d9b5e1ac42208d6f1c990326064814d0a6d111633f8e94887f15840df896c887b10dc3d3443982c60d7c1d38e3f079910de0ad83fa886b0d7c1e6cd2b079a14242808dc6883f1374714861e8837303c4418ac4882f1874320441387ba104a08ec6090239104e2218478880b0e1c1e143f381221eaa1f4c54707d207b20bac3a71aa1022e04586d70afe05d416783a707e610141fac16d12fd05d60ba85290afe0fd2122c6951d1d05d60458389048a0b3c0ba83fd82da262a1b1c695032e0d9a197c4110699022e04583fd06760d8c4588dff13190b560e08e931585022e19d808b1b0210144c0408b87fa1b6419d84130afe0e9c1c3832f0aaa0b5404544139b022282208c52519b63532202c16b07f5068606381a1192d03960b580e487fb1b640f38d810676233c0b283fb859e0e9c1978759079d0d663e283590fd90fd616783a708c9039633680e4866f34446d1833687e714a423243ed897e13b219bc7d5066d0f8e1c582e287a70d7c1e942f7894a0bda001c6750ab2000a19bc6a7066e1d0a1efc62d13750f6e2528a2087b3113431542418482278a1e4c6a90b060e921dec6bb07631d3c3e943a5814218c444240dd83820372082c3bb0209079635481e484431614352822087471a9474b436d8b0a325c6d4877a86d707246c3426b80c61aa41d8826b1afd0d9e2a386a1037a2f1c1a742d5818e0b543c7436585ae22021a3c347122605b44a643599b3a0b3c1cf83ce868f)) (q (ReplayFast.packedGroup 6 0x18a172c6a50b0a071c68f87e51a221f543c889e307be369a077c53f0b0a03bc44587ab113e056c0e08179820a0752077c6950a7e1624359859303d227245228af5032e1eac0bc8333064a0d2c03a834d0bfe03bc743840500c60e4c172833705b20a9c2ac85e1157e1142077c5ff0d2a33cc4728ca1080a0b9428780ef16f10ab64e288ac82e7071c2c281650e860bac156817286d7026c22b836b03ce231c4868379070e018c31983b1128e14cc17e8da70a9a15f44a68d6902b639121d8c38700c618cc42c894d06e715f41b943798cfa25021b5c4570d4a22540d488c715ea24340bdc94d0afa0dac1c3817b00c50dce1d88da686d70dac4a042eb889e370204dc09b08ae14fc1bc83a305d623e40f381c10d6612341c38a0706e610943cf42eb86f20e8c0e086a5076e1f4c69e82eb0926388c0314493870e0ebc0f388f4875f1a941d986d085d70edc3e98585091a0e1c06482ea874704a44a44379831a04a41d1894883ef07dc5038e6703860cf2149c1c1031a1a9435d87d30fba1c6438681d51b8a056c663837882530ec41db409b8136115c09481e7119904a622b890d0b0a2644064889e81371acc22b809b121a26441d786a5076e1f4c3ed8d3d0e8207644c4838700c6190c0668b67058e1b44622829302520afc5be41d993220edc3ee87190d4a07644ca8e2f198d026e22b890d091a0e1c4c4809b113d123635980630c86039c31980ad16cd12266bf894086970c941a542df85be022c7358e8b12110b7e04582d705be223a231c08b08c60b7c4498891075a2232231c08b1cd62424422893a88af0cec23140098b26111c1f680090c36115c30e446589561af21dbc631076d118e36b808b02da245a22cc4ab1711115e28986e281bf12cc31a80de85ab05942c281c103aa1c5438d8d230fbe1efc16a444f8e2a1c6c69182d48883056c3b8443d83821a9471183728863065c49e442582b61eaa038c07100c5107e48b817582ea2272179c2f315fd106e4cc8c93141d0bce1798b0a82eb25e43ab8174882700cc22b427b84f6207a204c155060503ce51680f284f7022c43a42258116288a036c0110605011e21880470c2e09ec6f6842480cf049c033406b80d60892033c06719e901ae2ff8e0b00da01aa13bc27d04ed017e02f860c87ff01641ff43f98abe332a035c06b1371034600683f8814f029c08580d0880f066c1a643ff805a01fa14bc627052e25c21fdc42b196d0fe62d9822681a3173423080d087e317ac68343ab8776263a1cfca03043a26d2174c27d05d10e661cc8941075624f21ccc399073e24ea168c2d1059e2252079ca2f146212b451940ef81e603bc07b88b681e7227c0798992877b2254078894a876f16046d343af932218c44cc43a587660ea450741f787520ecc503404d8e2611e423f804d07f216d467c41f18116160c2c28a1e81bb022c514833d01ba26520e6c1f1039a09fc0fb43739c56287a19bc56b08fa11e42b28dd282df022c0b789fd130a2c7c53087d282df071c6b6816e85ab136c21b84130aad092604589c5131107660b284db038e161458f87d30fba1e5438c877f03b2116421b417389b6161438887150e361e5469187df088610dc0b986ba82df022c0b789908137022c04d89908447347c1d78336835306740f4419f84422612017c08b005e06a41b940558d4a1cda017c055005e088c0b1808b0356265a0c1c249082105ee35286330779027629d87e314c6339202ac2d5005e022c4fa8055143a265c04e808b144e05ac0e0817a813b022c50e809d1456022c50e81c10f4e056c0bdc1050f31027604586a518fa1f7438c8997038235ca02ac2d50116265c0e089f500aa067c513405585aa022c47f854703da265c1b98875005e09f40bd80550f4e19dc50b815b013a280c34a86a10c0e0e3c43a86770d5a060c330437385aa1b62191cb3b062e2d6a038c0c700e2075a180c6a5192e0bf625187d285eb054c6cc42eb94c222ba16ac223005d0a8e3198635143d088e36b827d072903ee0648990815b022c06380cd1169014e2c684dd0b2a130422380fb015a335c20b402f805e014c151808b044627d2151c08b0446127c36b89f68447058c0d540a3831a070464e80a30a96270a0d5c18d07763a5c2a58c9c81af35dc3e9405380a600bc045806311fe035c0458a2713ea07040cfcdd1020b128c38840d78db21e9c0ad808b013a280c34a838b141a3724175409d838235b464d87111b95014e36b802f0116014c476809d03ce22aa04ec08b054627da029c08b00c606ac191805305fa022c04e82d5145102760e0808b03ce22ec082809d033e283a04ec17b0d2a065c56384dd1392164c522809d072e13146c38a250d460bd2029c0530382079c15182231171014e045830103ce014c1b985850116070c0648a0680a7079c35285850116014c1d288b480a71a540cb8ac70b0e13742c289c90b26291429f81c1076e0fc42278ce10812014c334867b0ce6237c22085c90fba113438c857103aa335c0ad8de280a7161c29f80d700a61a821f8c5850116032450c43b783820712180c30107210dce0e188ae8603164c52289c906010c8e0458901064623f433683b111bd0c8e04589010646070c47a432381162404242888b0d4a161419183a511f10c8e0458801100a164c07081cb11f60c8c20188f68397) (ReplayFast.packedGroup 6 0x22bc045889281bb118c4a089c513f1032644f808b1119026e4c7808b121d01e60e2846313fd014e35284650f8234f422c8d7501e22612001c45700a601e400186d712a2026c052c9490252243204dc9510d4a205440b81e7121a231c0c68379013624c41ca835500aa038449e894d002f072c00b894a813714fc486838700c618cc04d8da70d6e15343348d83127a01d430384a3058e1f0432e409b85fa2432029c6d700f2168c2d285a70192115c2cb802f01f20e1c03180530136266450f81c1020a35ca04dc457054607c42cb802f01ba2644352809b019a11a405283dd095a12844c784c31325037622b82a30b2e00bc0e0809b83e2369c3ee871903aa02560ad8165198e0372029c597005e014c4cc809b02ca06aa029c597005e0e1c03186e70b26161424f882b09161a943e987dd1a7a1c643ba877f02d2265426e8cc70cfe05dc1f7817f02b610fc4c7809503a21a840cc80c308a2014c307899305ee25a20b4c59302ca10dc0ea81d107ba06fc061847b08fa1594344816881f3165c01785a30b4e032422b80f903e20534077c0eb01de115c3528d1903ed03ae0e087d30fba040c38c8d2503aa056c0b28cc701d503e607c899903ca283a07cc393093e262422d82ac81df283c07c825701de32720a6c597005e26640ec8988819301e42cb802f0dae115c0f388cd120200a4005c8f50016298447c87d3076d028e0518a2914020d6c111820b1365028e35481c70afe05cc0b280a3140901e622b80c900f2028636b895080f3115c064890d112a01e4463818d034a028203cc457019214fc03c86b3072224c44868895102a205c2c985a302f6253426e81a9127a1a540cb82a705a20eec4bc84c50f82252c520814d129106a626e86a50a7e205440b85931b06326c21781bf0a9a1f4c1de83b71a2e25240d8814d8da605320bdc57d0cda34243e987dd020606bc64d877f0d9e24f44a58197037a056c27884ef07ba130c4a340c981b601e60d484570192243444a88c700f20e8c3528af502f506860e18257117103260d480c882f307044c440c983d2115c06480790dae22ea064c1e90b4a115c2c280c9113e07046c188ad0f56056c0bc40c983d2168c2d285a70006115c2c280c903420e1c2b6830d02be1a543d581971c69057e0af8989132a26444c284db05c9057e0e08d8306d227e450087490f3e1d4c530870f02be1f4c75388de8343018c35281a102b61eac19241a7913e22ec45688b9033736242be886e82d31d6c340841681f30e944cc40eb932a0ecc505400381f2115c07588c7000624c42d386d7072a0e444a886a50e6e25340f48169121905de2c9840282d31a941d18815102e03840b4894b0396077c49e814b01da10ba0b4c18d002d03ae22b800301f224c42c985410dae0e541c889510b4e168c0f3890d112a05744a684dd01d625242c0863109660cac637893d1c52187c34a8197054d03ae26e890d03ce15042c986d301d6077c0b4894707ce130a0b4c1e7112a12e41688c8881d722543528815102e252c1de84ab038a31c421781bf086203aa0aec57d0cda0c2c68440f98006036e2cb802e81471f840ea400388ae000c36b89510146079c4cc8901013606340e0857f02ca354c6e240a38006115c36b88bb00f22664480895101b60e1c50783a504ae028c077c4451451036e480895100c6031c0e9809b94520226663815b035501e636b845712a214fc4cc81c10b4615b4514857f00e20e1c5078a61075a1c44502842503a901c64a881c100e101ce645871080070dac04d845701de079c00188cd0052002e0f381090b0a162422a86b3072623d40708a6103861f4c47e8da7001618b41f688fa80530e1c18080628017200c3ff86b3072623d413e879f0766298441d816902be1c443f589e31a2a002c0f14003899a1b9c2c28589000601cc03c81c1138a00a44fd8a010a6611046b4407980e61a944c2898f0112264c11080f880e713342c4885905d60e1c031848b0fa61f7469e870d00e627145008029831a0b540b28dc51a0a372a001c4cd0dce16142c486b30d4a0ccc03c8029070e018c319848b0fa61f743ed81030e321f0c00181c105aa32cc0ea81d701da056c061814b198e0b0c0d3865e8007263c4c984a5000500a603c86e706661a9429f84cd021216142c484550d660e4c13e80e101b60b54149862d08fe0fe4221844b02ba069c6b4867f038605fc0bb82fb10c6066c01441a787b628520aec1c10d4a161458b8adf16c61e543cb8791005a1c443f5871f03aa0ebc659815d10c221940058a0881b7263c4c984a5197101e63738333099a1acc22380f9070e0be4031863309161f4c3ee810300f232cc69280ed072e36c424b4079888e377c415898f000601e44ca867f1b7e036c0e540798efe1c340b28437082a069a001c82b0d2a133429f8b1718de01e42dd89690006186c63840f9888e377c26685850b121acc1c980e103be34c40a5862d01f20a4c415845d05590cce42c82eb070e018c24587d30fba34f438684a300e726540398dc485d71a9426685890d660e4c15682d50796282a156c6a5131205cc4ca40ef86d6026c0d484570b4e03bc17582ad113d0bae175838700c60c96352848b06da1f4c0e08d3d1aea2612175c3c1049226144fc85b90482318c08b8b14849316245788adb05ca0922110c3870442))) (q (q (ReplayFast.packedGroup 6 0x20540ab882b0042214c33b80730035009610781568043055c2cb89c903d5006e72584f88027047c0458157004a004c010801b101202841d48091010a272431087fa812300541d480a10116171c2e281f906a203d41dc8dcf07a21fbc3fd811d0586024420e4157800609ea0a6c38b00c500761fa89f4802b005400e413397b22f8418c8b8482530a7c4df406385fe018c0b6890480e3065c0384125844a257a091ca1d0116256a08fc84f0116203a08ec8410116203208cc9690116240a082c29b12e103ee0a4817081e30b240ed40ef8b1a3392013c011004e054c20340e781ce132a036c06d042d03b610e890880ab16dc183401d803a126a01dc69500a9005624d8133002900660de8019007500562df85c30c920052075c4dd0cee37ac21186a081cf1a6c214405580aa0d3a070c00909ed037e004840a81bb002401740538586014a06dc9ab04e9035e0048394819b00241c740c980120e42063c47507e1030635580c0807f002401f40a380122b0204dc2c305a5010e02181b2812b1ac45ee4053843608da004c08900a6000c004894f071a24ac1c483651289014e001808900120e240458a0d071a09aa004c079011226ac0048389012a022c1678053079d02561d3800880f3000c0f540538eae1d7469e8d59191a35fc4a140098112002403c89ab00a6253203cc009011201e44a483890aea231c29884af0b361e8c69e848880f302241c48009128201e44a68859128e36b4323407981120024029c389009b026c4a040098af202241c68063071200240268989023e03c2026c08900120e3403184fb1a8e0322004c57901120e340318389009a26240e0800902b2281a004c089071226240e0857900a626ac5058c8d0f4a34440ea815b03ae030c3d18103071a018c004852713f1014e0448389131215e404a88f4809b02241c68063038e014c4d5804d1a8e264407c84af10950136044805313560d1c0c48053038e15e40ea815b00f100262a380890b2226ac1c68389032e1a543d5848f0d8a050c0a28009009a025a03cc08913560d1c64687a30cf2151c29484db0b22071c2bc86a901461e5403c84430f5601d46f48dda80a7022402980a59a8e2332029c967194a071c2bc81d511c6014a050c3a90141028e69f8d1e81431d5c3e681031a7a15342a58d1c813f35ac646409b9b5a323204ac1c11a5a1e946888c0b0f12056c6b483468113000c36c4079930a351c49e4071891e07b202dc21d1309015626e85390821014e1a381c711d500a60ad87a700b5008e34a81970699005e0e4894080173104633865518c90026198802280071b5c001800901160292001c00300121b5c4cc4003801224342cb802f0012014c001800b002e0e1c01486e70d66018c2c280550d4a122c3e987dd1a7a1c643bf80711322033404a81d080e320ac34a853f0b2616242668169132a137433f81770fa2055c2434055833e018a00bc0290d660e4c0058009002e1acc004814d0d661a541c985850012000c0378589099a262415681c70706331c42c815b013614cc6fd818b13bd005e359814d0d4a000c0378589099a26240928985002e0d5c69d40178d66028c0b98a01031e347c17287e709fa1c2a005c00900a62332004c16d0dae014c001800b001201e41ca80db1262231c02a894d00520e8c35288c7102e205403780e102ee251c2998017035a24f200bc817102a231c0c680168053014c0f440098016014c0018387005202841d180630c6607a43528589099a04dc03881bf0a9a154c0048da712961f4c52e81af1a7a07741a240718a7e162440b88150b26360c49e869506e6253426e81770fae19fc3e88157013d00a600580530382000c0378029120206340448a290a5a01c2044c089120101c660581651611002e029800b118e0de4050400b80a6121402980710722002c063890111f20f2447a40c783e203ba005c3930722014c001806f01c2002c4808a0f031a106c12b8a610a0228a43838db9198d002e29f84cd0b121b9c02980030b26161400586a5138a03ac16a88df0d7619a4316847f08fa1594224844b018e0d640e18cc710c627e46db8d6f0fa1031e5008de900e901c607888bb0342222a029c6d703ce014c0458071014b0cec48b407180a6022c0ba833b00a7079c36b80530b2e01e4038802f014901c6029807100f3165c017895080e3014c001806f01b624c444a890d036e01c460786fd128d01c60ae894c80a7079c038808b00a61b5c20f407183ce014c05080790afe031c1c48387117601c44cc40798dae01e451440c7818e1b5c5078999075a2812063c197000606dc06e405380f2079c02940798b0e15b2029c00300f20e1c0da80531a72031c19d8063121a25343198372818f0e5c352808b00c6035c2454053800606d42d386b300de014c0738643018e0cec4a4806301be2252063c6b30116161403182a3087a03ec0d340538d660b7c0318633034e014c063890d127a066c4a640c785b21a942a0848b018e0db43ee81c10e321c044c98123023a111c25c80ed193e263a03cc30d000606d40db807901bb0f0c34a8245064e0d9a03cc6a501ba118c082807902dd041648683ad127901e622a8463024a03741e085a30b4e1acc1c9819d038e057c69b8249130a22b403c824103be046462040f9932a022c48940dd81ba2624045890a81e3) (ReplayFast.packedGroup 6 0xc36a8653004a001c22a846108722f9c5ba801b0e761bbc07d840f085a2c141258e308037014421c8b7504e20af415f836f17822f941288d4306860fdc664801b03fd001e0018037031602dc042804717d62fb43298025000e02ac30c8bf10baa1b54186809900b9001e061819d005a00e45828be7000e09442168bc109aa124415e8b7480bb02ac06740478316030c05b819d010a00dc5f680030daa0c3405d804717de027c055805d17ce00e4067c0d3021203fc5ba810b019d03fe24884d302a101762f2842b0f92066c12e84d5160a12440168b750216034a023c03703162fb405d80b7010a02ac061819d0daa009402e809f01a600b401c8b0517ce09742f28046813f00dc0c58bed017602dc04280ab0c322fc42ea80998dea1bec24186e504e2027c31c405d8212045c0878b0516ea097402e809881771b5422a84610175033e0f78b048177117c5f38b11004902de0d38101006e062c5f6865517de334c5f54037863a0c3c094818b017602dc01b8c27034e040432a8c6119a6084201bc165031602ec187831d00061b54134819d006e2c4c07f812f019d03fe5bd81ef028e316c098823118c2094460840cf861e0c74173825d042231843298e9918b500de055818b01760c3c18e8003048603fc393873109061b94138836f006e042c08b8b7b18b6032435981270ded00de055818b0176090c07f8727090609c439786f10df200dc187831d0006033c069845508be316c630843916f61ea402280dc813f0dbc04f412788aa10e463040b782520c3c18e86d5035606b40808085016e086415a812716f5086664082b516f502de094818b017606b404281ab020208f402486d50bb20c3c18e8171061a004c22a821901921acc2c886f70f721cac15a820719062dec62c8b1300ba11b405b86bf0ae104a6187831d02e20884024822302020a3413f8c5f184e04a414e8745070211ba111c31d061e08840c580bb050e309c14b8c6081d3163c0744221861e0c740b282910316317a109c213063a0c3c56c421395360c4c542416582ca084a10dcaeb062e2a2210cc003042f053436c42158a7633944ea8d6684272ccc1898b3c83df06dc0f74211861e0c7462e4133826608445cf83171749084618a82cc82f705ec107808b12d21c744d7420f920605b448f420b800a05ca104c5951c0907e60fc8b8b18060c7c5fa41f983f22ef418e8bb083f30c6c1908c728383159c51c838482f7000c092c96b02da26d2091c00302f605b40018125024612944ce4125896a129c4cd412380060492082c003024502860ea85b5020901d66158c7505122d9201dc1970d2a0d3c2a3807500760d8c1558e0a813f1acc064401d8012000c00e8009014207e40e0809f13e5070600480a1041207e40e085790416380c1a488e313ed082e1dd81f884130284004893083ff14e428f40a18012022c0fc80a1125e0324045839b0f9612bc25a8573126a24cc73189368143002404581f901420ea41e782d7029a24e43528e5b1ac507e6004897d0116241a09cc3fd1419025604a813883ef12d4253895483e30984626828916a9023e49e88c71262023c4a040b584fa02d2090c27d024107a613e8dd483cf09f471941e584fa395a04ec27d0139036e13e80da83c709f466a408d84fa0232074c27d01d1044613e811083c309f410441df84fa085209cc27d0271038e13e80e280c709f42334007800e018a0eec27d0e8d02e613e80b883b709f467741d984fa1f8a0ebc27d1d21075613e87b683a709f43ec40d981b2018a0e8c27d07d5072e13e8334839309f467d41c584fa19120e1c27d0cc906fe13e8c86836b09f410c41b38542018a0d7c2a900c506b614d806283570a9403141a98532018a0d3c29500c5069613e8212834309f4108419f84fa0b8a0cec2af00c5035e13e80d6819b09f4066419b85c2018a0afc63d00c502d666a803f0472163405a408582be2f345eb8313179d01ce0428072810302046ec41918c4e064200ac01508a1064e00a819281b3005406c4199802a28f205bc015016d064600a85c8831f2444256890e831b2e3c0dd8313174d06060c0818500a222a20c5c6c50111062616e835306ba0d84479417f9322022c488417b924a285c2528a2282eb000c0458175136905de0bb891f06a624f20bbc35d06a224720bac08b068e29944b4417382e22a1c574831715a105c60b88233153105c6187831d15ad05be2a386a082d30eec48a416582ca2da418b8b5682cb0c3c18e8b5c82bf057c617830f184d057e18e8317184505761d383aa82b303f40ab8283051204320abc2731685047e08f80fc823b04740ab8c53063231da090c0090241055e08e831f0622317a08fc11f062631345b98281186d047e61e8b5b0502309208ecbbf17560c4c5d94103863e2e3a07bc31d06422eca07acc0505122cf2049ca7d152a0a0c5404091951a2a3c2b8407794fe01dc524408585160a446268317187901ce0398323062e0a345a7407396e60a345aa402597d2300c1898bf48043095413c401b8d2a0efa009c157041e0084009801b10f2213c0ab88151a8a15dc0fc81ff105606440e083b5096e365c0f087f50206056c3d186d50b321a7404988668043004c6a2815710da129c4158191102a03dc2a4401b802600844298157003621c440a852916da20aa00dc0250026)) (q (ReplayFast.packedGroup 6 0x4740d48267015606cc004825b008e05f46238c6d022a034c22a845f07f60832023c1b30012007418c8c3918a2330c12782b105d9003e00c801d0012075c06b80cd03c206d40ea80470d8a003c0068687023a010c147807f05090036023801d01fa003403e404d82060732021c069020d0106109805e8033010400c85e50bc617842f385b70b66000c303869f0d36184c308805302b60134045806300de010c09289b107ae25a2037c00303d6179c2f085e30bca010430986110c0e1a7c02980090006008c36c8e0b1bd60aaa031c00901922c746f581850556089c011404d8b6e00740048003041e018c0648b1d1bd6040404f82db009a253a031c20f003a010c16581008087010c1ba837b032e0d3c033803f00c5014e029801d000601e40cb81bd03da051409b81f908fa063c0b68e43129d014e2ae801d0006022c03c8197037a07b40378145026e07e423e80b31c8604140b58421142d010e0048b1d06f633b40334041803a178c2f380090b6e028c3c58019020217942f085b30d3e1a6c30986110082010c05a81fb00a6020405c8175123d020614682070e5e11dc2728deb07ca18c416789b680bf086c569405382e604041178bc3152208fc7414043803a0404020817302b600245448bf70c0a2f0c04a80531bda017c0408043081a195c5fc82091619025600e8095016e02e6045820e816f000c092891f135e0d042c58118808305cc04c8213000e05dc302830f011601045e440b598da0c5c62840a9855608aa053c3c113060e82051c5b70bce178c004801d0daa0c1418380a3003217841bd806702aa1a7c3098e11003a1b541bd8089029a06240dd40a38032179c2f0801d0bc61b541bd80670006038c10b4019814601e42f285e30bce16dc2d980090d3e184c30880a7016a065c1228b1d061202a400c40b5819222a400e8009060a1b54155822900b7007436a815b153e016c4bb40a9828606f2051c00301460f0a053c00301471b6430983e280b705ec00180a3073e029c1a4805a814f087449e40a3811605b40764099863a0c4c04a407f80fe0c7c1888c3e80ff2e941898b9e80fb07c418f825f172901d607e811f021a0a0c131815680d301a45ae831116d101a618f831916ad0036023801d001a01a412f828304a60dd41598b6a80d3011c006801d04c22c8418f80fc801b0074140828f001900ce0548069052200ca006c30d186e01d45cd81e50b6e078461a800d062630943c5815303c200942cf4075863e30b2034cb3916de0a1c5a440218d5a00740048ae715ca2fdc36186c718ee03dc18b8c5306f6054c1be811303b600846cc80ef19d501461bb837b00a10196045802900c9015e017894e80672f4c1448b388023044c03a80fd0022028c1794011801a026407e811300661064008806905120354604876d049a1bcc004801d03ba06945cc85b311ca2ddc0858057014e058c03e4069967e093400481a501a20682008c00d013200cc1ea85cd022607cc2f98059016a363419c8069168a186415d826d16be00740e2801116ad01a6006809900b208ec20c803301fa03543b686f300fe0424034409981fa044c05b8289013230a205bc0fd022602645b040b58e6a1d9431a8e6c801b03f40898c2d16ce07d4055801d014602641798c6b083200b41ea85d1001a31dc65e81cb045a09345d98c1500b202d439a80c50eca058420940b580b217cc0fa8d8d067209bc0e18c5300230bbc17885b0801b026463585d1003a002433480b503ba06940d08bb3023a16cc006871700221d8c19c87331b1a089c60a40b5883208b41268c150be6182c20c87b30f6a1d943788e6d01960ffa059c33d095a2852056c00303d9026e21a801c813300240ec81b2807b00f404d8099148e0c7c52d409f9246253204dc03d14ee0c7c57d40998c5a0a3c01e8a73063e2b3204bca7715f60c6456a409597c62a140034055800603740b44011834206940088054804f25843d38964803f007c013403783fa00da046c1210351019e04b819c80c708b40c1405d873a1aa41af8167079901260af847c808f1b0c06b403d94a6087c57240378bf20642012c69502dd00860748110803702d4750400780f2001c0db86d4800f008401b801b004a2c1400386d5061a035c06686ad007a16440c580b518aa074c23f403d80063a840b28117015a226c25788988043062c010813d000e035c62a86c7000e033406b86ad02e20172010c03700360094582800717e21b540b88101008e0084024803d174e08d406b80cd0b221ab402ec37700a30dfc04a403d81be091c22a847517ce176c019841507c21db4379803d00c62dd2010c021056e02e40a54047800e1b54186804703c63a8411c806101662b1407780c7174d011e003803703160ada00dc037160a006c5ba830d0daa001c02381650216014402e818b17da02b431a889880bb01440038069061a05c436a8007008e00dc01082b7053a11ac360808880a30c3436a8007008e00dc0a482b7000e1b1406b4047827e078c750823900c211c4077401b800e006c024812b03a1006e0238101000e006c05c809a808f001c09a80688037006c09a804700920742023c18b18a9006e0108ba7009211cc0464007800e059401b81ad010a06ac08082b117820ad40338b74800f00dc5f78037008e2fac05b80850156062c061819d17da) (q (ReplayFast.packedGroup 6 0x334027800f002e079c00286c50022006400086bf0006078c0e48015027e04dc6d78479070a10ec2b181eb04ca036c0dc832d0151003636280110032003402586c70d7e0024009800303da07ac09b81931a5d003600680cc8003000400f820100660024018850d003a000c0f480230506025c51c81ed07e607aa011c009006200745398acd063e2afa00fc001003a019c5c7803f039a0c84549828314fd006600886c50d8600740048019019a0dec00f803f006201cc03b401f80321afc36386c3001200ac066837b003a01040284019801200640ef80190402004436286c3003e00cc00c801d0d861b140088023003e1afc3638005023a00740168037159e014201bc01d006e0c6455e8050806f29d4028402d851e19545ac8b2906322dc200fc0090142006600886c50d7e1b1c361801d019a0dec0998019051a0b0415c80508023000c0f6813d03d61b1435f86c70d860014004801f09ba027427c80cd001205bc012851b0d2201443c58010803f000c0f68143027a07ac06686c50d7e1b1c3618005001205bc2a38025078a148c28a851b0d2206f4028878b005a004600f8010806b0564008807506260a3c0f84033803a002403b8031007900ae0df802a805b0024027800f025a37e40c3402b801e09da011c37b0119006e1be80cc8033006400d8c5f062a2efa00dc321062e2eaa00ccc05171a0c645f640178012141c672812c802b002417a8ce519d9003e03080db0471001e00381c702f1001e00b890c800b1a7c34e800f000a001c00c80890d8a006c1ba837b029a185400e800300f206c4010801503d9008602681ba802b04f40a480150235006e0aa8009006a10240cb81808033000c36c8007000a185434d869d001e006400486c50d8e1afc00d814d0042054c4f58023039e02c405e819d19ee394a011c0370012004c056819b010e00e406c8571017e019a00dc615019a0df41bd801d0042006c2b1859501e202b4091813f01222b840168af88043000c1f48078803703341ba837d06f6000c02b8067023607b40a4801580aa057425a8032800f001430a860f0d361a7400780190012004c00e86d502e6010401080890d8a1b1c35f80c10332001c066801506fe007c0dd81130046006a00ac0090026000c2b880150c52113407984d1022200ca003c089003a05340208dfb0782001a010c69d003a003c36a8003036207aa002c69f0d3a003c00e8009004203243638005005614740a78083032e06541818007814e260c04c8007061e2ffa015c00f0d3a008401b869b0d3e006400e802b00820f0c035832f00b500ae007869d004200dc00280c90d7e1b1c0c58019001200ac01cc01d07862a7c5458add063a2bca015cb1d0b7a185c2e0869b0d3e039c0758423084e08e409d82f5005500de00e800904150016007869d004200d4004801d0daa001406487a7019a1a7c00c800300f206f40f68de9026e039c0a2848f0092165407981f8806b007436a80090812065c03c40218d3e1a7400780190006062c36c86c70d7e0084571803506ea0df41bd87c9001200dc27181c1007200ec0414039800601c403c4037806a17e40708648806b05346c28037003e00e2010c0030db2053435f86c703161a74007801d0042010c01a80990252301a01ac14d00860dec1be8059003a015c01a804c80af002401f805680b3067c033405785ea076c6f54043803a084c1bd8043152a0c7457e4043952e00b618e828715750086007869d0316000c36c814d00420534016837b007306ec0898035827a0ba2016c14d003a000c36a815b07c6040410182c5051e195c092891f1be60462011c13d0225007e00e80850082000c04c8129171e03d409e81ec801f0024001825b001e007c0118e73009e01e434f81bd032e085c036402b88fa150c28c840108a5008e0078003049e008c34d86d903d605340cb8e528047002400f800f04b6000c36c814d0652102469781ea803f0224004802b009e39cc1278019001e1b0c36386bf0d3e1a6c01680090026008c00f859e805b0024009804f1ce636140cc8615029a06cc0c581a9003a0f044c18259040a195c016805718f100b60c5804f029a0f044c18079003a09640d982050cae002436581af00061894016873902761204311859509a22bb2016c0090d96062c10a80af03620824326402b801e06cc00e803501921acc361802d01161e9c01582cf00fd00ae00e81af0086062c08e81a904ce02ac30c80390056016430a8738807300e402f402b803a062c08e81a904ce18640d78043015600246618e730056016402fc5d708c21eea02ccc6d175e0c6462840578012004c0018615033239941ec84d0805b003c01a80c90d8600b400480030f4e015c029c047121a38044a64047803a071c6a38995191a32946e84035801e0dbc34e802d836606bc0c581a90012096c00e8043023a099c055861904e21cec39e873f09061d9c37786f90dca00d40238b01176a2e8401681151982034c5d7845508be0fec5d84047803a062c08e81a904ce18640d78043015606cc004825b00fe011c1898cc11752330c1278850808f05f4016811501a6115422f8461041a0fec5db4035803a06a413381af008602ac0c5811d0366002412d87a1006a011c03f831f06222c4c62c8247022a068c661807b049e01646084047803a06bc02180350316) (ReplayFast.packedGroup 4 0x186d90002002c0d582c30d8a1b1c361801d0006001c045816d122a0014462835f0a620f1c1e980f90eba35642ce85a10aea12740bf8ac509da07da002c0070d8600140128016800f00040a686c3000a00740038011004a002400f89408017003c000814d0d660074005801302da006448588c5001a0d7c21940138016004600780128017003c000814d0d86001400e800b1282001c1b880251279002e000814d0d8a1b0c00280250015003e045800980020534004800f005e004400d400f81161b0c002802500020534361801d002a056c0b584f9001d007e1b8893c8037029447a4011803a0114008401981160074001813911921aa41ce805d0136056c013400b81160e640b6801d078224241a8800a802f05b4045801d067e242200ac009005e00744c1834901ca2622009c001029a2504001894f0d860014004808f0282014a008ccc51311003e001894d1416011c513400d8002056c0a6801d00121e9c014806502da03e4485805d1189000600c80110d8a1afc36386c3000200345c78067003a00840c681bb0036005418e809303b5003600c80110d8a1b0c002801d001200340078013001207646f581848027036c71e8035023d003e004800d03ca16cc36186c703b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19907 : (runProg 6 (evenMask 217) (s19907,get4 s19907 0) p19907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h63 h64 h78 h79 h80 h87 h92 h94 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u96 := (R u128 (R u94 (R u80 Z1667 80) 94) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4082 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R Z5666 u96 96),Z883,Z883⟩,⟨(R u107 Z1815 107),Z7475,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2613 113)⟩,⟨⟨Z165,Z4652,Z165,Z165⟩,⟨Z1098,Z6304,Z1098,Z1098⟩,Z1994,Z2989⟩,⟨⟨(R Z349 u87 87),(R Z5019 u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1293,(R Z6754 u92 92),Z1293,Z1293⟩,(R u43 Z2213 43),Z3397⟩,⟨⟨(R Z506 u78 78),(R Z5245 u79 79),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1501 94),(R Z7160 u55 55),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u45 Z2337 45),Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z5768 u96 96),Z970,Z970⟩,⟨Z1863,Z7576,Z1863,Z1863⟩,(R u113 Z2714 113)⟩,⟨⟨Z192,(R Z4782 u79 79),Z192,Z192⟩,⟨(R u94 Z1132 94),(R Z6364 u92 92),(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u56 Z2052 56),(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R Z378 u16 16),(R Z5079 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1327,Z6904,Z1327,Z1327⟩,(R u107 Z2239 107),Z3464⟩,⟨⟨Z573,(R Z5286 u79 79),Z573,Z573⟩,⟨Z1578,(R Z7228 u92 92),Z1578,Z1578⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4274 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,Z6000,Z1002,Z1002⟩,⟨Z1889,(R Z7644 u92 92),Z1889,Z1889⟩,(R Z2782 u120 120)⟩,⟨⟨Z244,Z4889,Z244,Z244⟩,⟨(R u23 Z1165 23),(R Z6456 u92 92),(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2079,(R u94 Z3193 94)⟩,⟨⟨Z395,(R (R Z5138 u78 78) u96 96),Z395,Z395⟩,⟨Z1371,Z6959,Z1371,Z1371⟩,(R u107 Z2275 107),Z3531⟩,⟨⟨(R u45 Z622 45),Z5435,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1621 u79 79) u96 96) u127 127),Z7400,(R (R (R Z1621 u79 79) u96 96) u127 127),(R (R (R Z1621 u79 79) u96 96) u127 127)⟩,(R u113 Z2515 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4513 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u92 92),Z6120,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1962,(R Z7730 u55 55),Z1962,Z1962⟩,(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩,⟨⟨Z289,(R Z4956 u96 96),Z289,Z289⟩,⟨Z1239,(R Z6548 u92 92),Z1239,Z1239⟩,(R u109 (R u107 Z2140 107) 109),Z3324⟩,⟨⟨Z469,(R Z5178 u78 78),Z469,Z469⟩,⟨Z1427,(R Z6994 u92 92),Z1427,Z1427⟩,(R u109 Z2317 109),Z3620⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5468 u96 96),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1754,Z7432,Z1754,Z1754⟩,(R u113 Z2549 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4122 u78 78) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,(R Z5710 u96 96),Z907,Z907⟩,⟨(R u107 Z1828 107),(R Z7491 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2647 56)⟩,⟨⟨Z174,Z4704,Z174,Z174⟩,⟨Z1105,(R Z6312 u92 92),Z1105,Z1105⟩,(R (R Z2020 u47 47) u55 55),Z2999⟩,⟨⟨Z353,(R (R Z5061 u78 78) u79 79),Z353,Z353⟩,⟨Z1305,(R Z6796 u92 92),Z1305,Z1305⟩,(R u43 Z2224 43),Z3433⟩,⟨⟨(R Z511 u78 78),(R (R Z5258 u79 79) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1552 94),(R Z7192 u92 92),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u109 Z2357 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4213 u79 79) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z5777 u96 96),Z986,Z986⟩,⟨Z1873,(R Z7590 u92 92),Z1873,Z1873⟩,(R u113 Z2726 113)⟩,⟨⟨(R u1 Z199 1),Z4811,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u94 Z1138 94),(R Z6410 u92 92),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2058,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z382,(R Z5094 u78 78),Z382,Z382⟩,⟨Z1341,Z6912,Z1341,Z1341⟩,(R u43 Z2243 43),Z3489⟩,⟨⟨(R Z587 u16 16),Z5314,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 Z1582 63),Z7241,(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u49 Z2490 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1007,Z6042,Z1007,Z1007⟩,⟨(R u109 Z1924 109),Z7665,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨Z262,(R Z4916 u78 78),Z262,Z262⟩,⟨(R u23 Z1206 23),Z6476,(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2086,(R u94 Z3202 94)⟩,⟨⟨(R u80 Z399 80),(R (R Z5149 u78 78) u96 96),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1404,Z6965,Z1404,Z1404⟩,(R u45 Z2299 45),Z3581⟩,⟨⟨(R u45 Z634 45),Z5448,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1646 u16 16) u30 30),Z7409,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2521 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4556 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z6156,Z1042,Z1042⟩,⟨Z1968,(R Z7746 u92 92),Z1968,Z1968⟩,Z2946⟩,⟨⟨(R Z298 u78 78),Z4961,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z6562 u92 92),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,Z2175,Z3339⟩,⟨⟨Z477,(R (R Z5198 u79 79) u96 96),Z477,Z477⟩,⟨(R Z1436 u60 60),(R Z6999 u92 92),(R Z1436 u60 60),(R Z1436 u60 60)⟩,(R u109 Z2324 109),Z3637⟩,⟨⟨(R (R u80 (R (R Z824 u78 78) u79 79) 80) u96 96),Z5492,(R (R u80 (R (R Z824 u78 78) u79 79) 80) u96 96),(R (R u80 (R (R Z824 u78 78) u79 79) 80) u96 96)⟩,⟨Z1770,Z7438,Z1770,Z1770⟩,(R u113 Z2553 113),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R Z5753 u96 96),Z930,Z930⟩,⟨Z1841,Z7520,Z1841,Z1841⟩,(R u124 Z2668 124)⟩,⟨⟨Z184,(R Z4756 u78 78),Z184,Z184⟩,⟨Z1114,Z6332,Z1114,Z1114⟩,Z2032,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z359,(R (R Z5065 u78 78) u79 79),Z359,Z359⟩,⟨Z1310,Z6824,Z1310,Z1310⟩,(R u107 Z2228 107),Z3451⟩,⟨⟨(R u43 Z531 43),(R (R Z5269 u79 79) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),Z7204,(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,(R u109 Z2363 109),Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4220 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,Z5797,Z991,Z991⟩,⟨Z1879,Z7608,Z1879,Z1879⟩,(R u56 Z2748 56)⟩,⟨⟨(R u65 Z225 65),Z4857,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1149 23),Z6430,(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2064,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z387 80),(R (R Z5117 u78 78) u96 96),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u94 Z1351 94),Z6934,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u43 Z2249 43),Z3496⟩,⟨⟨(R u80 Z592 80),(R Z5373 u96 96),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z7251 u92 92),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,(R u49 Z2505 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4444,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1021,Z6056,Z1021,Z1021⟩,⟨(R u109 Z1936 109),(R Z7690 u92 92),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z269,Z4939,Z269,Z269⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z6494 u92 92),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,(R Z2096 u120 120),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5155 u78 78) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R Z6972 u92 92),Z1414,Z1414⟩,(R u45 Z2309 45),Z3591⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5455,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z7415,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2525 49),Z3868⟩⟩,⟨⟨⟨Z150,(R Z4566 u96 96),Z150,Z150⟩,⟨Z1067,Z6182,Z1067,Z1067⟩,⟨Z1982,(R (R Z7756 u55 55) u92 92),Z1982,Z1982⟩,(R u124 Z2973 124)⟩,⟨⟨Z309,Z4985,Z309,Z309⟩,⟨Z1258,(R Z6620 u55 55),Z1258,Z1258⟩,Z2180,Z3357⟩,⟨⟨Z485,(R (R Z5212 u79 79) u96 96),Z485,Z485⟩,⟨(R Z1489 u30 30),Z7029,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2328 109),Z3653⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5588 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,Z7442,Z1775,Z1775⟩,(R u113 Z2558 113),(R Z3984 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z5761 u96 96),Z934,Z934⟩,⟨Z1853,Z7544,Z1853,Z1853⟩,(R u49 Z2688 49)⟩,⟨⟨Z188,(R Z4760 u78 78),Z188,Z188⟩,⟨(R u94 Z1126 94),Z6342,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2046,(R u107 Z3045 107)⟩,⟨⟨Z369,(R Z5073 u78 78),Z369,Z369⟩,⟨Z1317,(R Z6844 u92 92),Z1317,Z1317⟩,(R u107 Z2235 107),Z3456⟩,⟨⟨(R u107 Z554 107),(R (R Z5275 u79 79) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u23 Z1574 23),(R Z7217 u92 92),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R (R Z2456 u47 47) u64 64),Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4236 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,Z5972,Z997,Z997⟩,⟨Z1885,(R Z7633 u92 92),Z1885,Z1885⟩,Z2759⟩,⟨⟨(R u65 Z232 65),(R Z4862 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1154 23),Z6442,(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u56 Z2068 56),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z391,(R Z5125 u78 78),Z391,Z391⟩,⟨Z1360,Z6940,Z1360,Z1360⟩,(R u124 (R u107 Z2271 107) 124),Z3517⟩,⟨⟨(R u80 Z604 80),Z5431,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u63 Z1591 63),Z7279,(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u113 Z2509 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,Z6088,Z1028,Z1028⟩,⟨Z1950,Z7716,Z1950,Z1950⟩,(R u56 Z2859 56)⟩,⟨⟨Z276,Z4946,Z276,Z276⟩,⟨(R u56 Z1217 56),Z6528,(R u56 Z1217 56),(R u56 Z1217 56)⟩,Z2102,(R u128 (R (R (R Z3314 u96 96) u120 120) u127 127) 128)⟩,⟨⟨Z455,(R Z5166 u78 78),Z455,Z455⟩,⟨Z1419,Z6987,Z1419,Z1419⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨(R Z696 u30 30),(R Z5464 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7423,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2529 49),Z3876⟩⟩,⟨⟨⟨Z161,(R Z4582 u96 96),Z161,Z161⟩,⟨Z1093,Z6296,Z1093,Z1093⟩,⟨Z1990,(R Z7805 u55 55),Z1990,Z1990⟩,(R u124 Z2985 124)⟩,⟨⟨Z330,(R Z5013 u96 96),Z330,Z330⟩,⟨Z1281,Z6660,Z1281,Z1281⟩,Z2204,Z3378⟩,⟨⟨Z499,(R Z5217 u79 79),Z499,Z499⟩,⟨(R u94 Z1495 94),(R Z7108 u92 92),(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u45 Z2333 45),Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5653 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,(R (R Z7450 u55 55) u92 92),Z1781,Z1781⟩,(R u113 Z2602 113),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4083 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,(R Z5667 u96 96),Z894,Z894⟩,⟨(R u107 Z1818 107),Z7477,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2614 113)⟩,⟨⟨Z166,Z4656,Z166,Z166⟩,⟨Z1099,Z6306,Z1099,Z1099⟩,Z1995,Z2991⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z5057 u78 78) u79 79),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1301,Z6762,Z1301,Z1301⟩,(R u43 Z2214 43),Z3399⟩,⟨⟨(R Z507 u78 78),(R Z5247 u79 79),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1505,Z7189,Z1505,Z1505⟩,(R u45 Z2338 45),Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4184 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R Z5769 u96 96),Z971,Z971⟩,⟨Z1866,(R Z7578 u92 92),Z1866,Z1866⟩,(R u113 Z2718 113)⟩,⟨⟨Z193,(R Z4789 u96 96),Z193,Z193⟩,⟨Z1133,Z6402,Z1133,Z1133⟩,Z2054,Z3105⟩,⟨⟨(R Z379 u16 16),(R Z5082 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1338 94),Z6905,(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u107 Z2240 107),Z3465⟩,⟨⟨Z579,(R Z5290 u79 79),Z579,Z579⟩,⟨(R u63 Z1579 63),Z7234,(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u128 (R u80 Z2477 80) 128),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4318,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,Z6008,Z1003,Z1003⟩,⟨Z1890,(R Z7646 u92 92),Z1890,Z1890⟩,(R Z2784 u120 120)⟩,⟨⟨Z247,Z4892,Z247,Z247⟩,⟨Z1201,Z6464,Z1201,Z1201⟩,Z2080,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R u80 Z396 80),(R Z5142 u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1383,Z6960,Z1383,Z1383⟩,(R u124 (R u107 Z2276 107) 124),Z3553⟩,⟨⟨(R u45 Z625 45),Z5437,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),(R Z7401 u92 92),(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u96 96) u127 127)⟩,(R u113 Z2516 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4514 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1039 u92 92),Z6122,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1964,(R Z7742 u92 92),Z1964,Z1964⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z294 u78 78),Z4957,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R Z6552 u92 92),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,(R u109 (R u107 Z2141 107) 109),Z3325⟩,⟨⟨Z471,(R Z5181 u78 78),Z471,Z471⟩,⟨Z1430,(R Z6995 u92 92),Z1430,Z1430⟩,(R u109 Z2319 109),Z3632⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5471 u96 96),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1755,(R Z7434 u92 92),Z1755,Z1755⟩,(R u113 Z2550 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4124 u78 78) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,(R Z5711 u96 96),Z920,Z920⟩,⟨(R u107 Z1830 107),Z7506,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2652 u60 60)⟩,⟨⟨Z176,(R Z4741 u96 96),Z176,Z176⟩,⟨Z1107,Z6320,Z1107,Z1107⟩,(R (R Z2021 u47 47) u55 55),(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨Z354,(R (R Z5062 u78 78) u79 79),Z354,Z354⟩,⟨Z1306,(R Z6808 u92 92),Z1306,Z1306⟩,(R (R u43 Z2225 43) u47 47),Z3434⟩,⟨⟨Z512,(R Z5263 u79 79),Z512,Z512⟩,⟨(R u94 Z1554 94),Z7196,(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u109 Z2358 109),Z3710⟩⟩,⟨⟨⟨Z35,(R (R Z4214 u79 79) u96 96),Z35,Z35⟩,⟨(R Z988 u87 87),(R Z5781 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,(R Z7592 u92 92),Z1875,Z1875⟩,Z2731⟩,⟨⟨(R u1 Z200 1),(R Z4828 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1139 94),Z6418,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u56 Z2059 56),(R u109 Z3137 109)⟩,⟨⟨Z383,(R Z5097 u78 78),Z383,Z383⟩,⟨Z1342,Z6913,Z1342,Z1342⟩,(R u43 Z2244 43),Z3491⟩,⟨⟨(R Z588 u16 16),(R Z5317 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u23 Z1583 23),Z7244,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2492 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z6044,Z1009,Z1009⟩,⟨(R u109 Z1925 109),Z7674,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z263,(R Z4922 u79 79),Z263,Z263⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6480,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,Z2088,(R u94 Z3204 94)⟩,⟨⟨Z402,(R (R Z5150 u78 78) u96 96),Z402,Z402⟩,⟨(R Z1409 u92 92),Z6967,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2300 45),Z3582⟩,⟨⟨(R u109 Z663 109),Z5449,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7411,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,Z2522,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4560 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1044 23),(R Z6160 u55 55),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1972,(R Z7750 u92 92),Z1972,Z1972⟩,Z2964⟩,⟨⟨(R Z299 u78 78),Z4964,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,(R Z6564 u92 92),Z1254,Z1254⟩,Z2176,Z3351⟩,⟨⟨Z478,(R Z5203 u79 79),Z478,Z478⟩,⟨(R Z1437 u60 60),Z7012,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨(R (R u80 (R (R Z826 u78 78) u79 79) 80) u96 96),Z5494,(R (R u80 (R (R Z826 u78 78) u79 79) 80) u96 96),(R (R u80 (R (R Z826 u78 78) u79 79) 80) u96 96)⟩,⟨Z1771,Z7439,Z1771,Z1771⟩,(R u113 Z2554 113),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4144 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,(R Z5754 u96 96),Z931,Z931⟩,⟨Z1849,(R Z7525 u92 92),Z1849,Z1849⟩,(R u124 Z2669 124)⟩,⟨⟨Z185,(R Z4757 u78 78),Z185,Z185⟩,⟨(R Z1119 u30 30),Z6334,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z2035,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z360,(R (R Z5067 u78 78) u79 79),Z360,Z360⟩,⟨Z1311,Z6837,Z1311,Z1311⟩,(R u107 Z2232 107),Z3452⟩,⟨⟨(R u107 Z542 107),(R (R Z5270 u79 79) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z7205 u92 92),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,(R u109 (R u107 Z2409 107) 109),Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4224 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z5818,Z992,Z992⟩,⟨Z1880,Z7619,Z1880,Z1880⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z226 65),(R Z4859 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1150 23),Z6434,(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u56 Z2065 56),Z3158⟩,⟨⟨(R u80 Z388 80),(R Z5118 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u94 Z1352 94),Z6935,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u43 Z2251 43),Z3498⟩,⟨⟨Z593,(R Z5376 u96 96),Z593,Z593⟩,⟨(R u63 Z1588 63),(R Z7253 u92 92),(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u113 Z2506 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4474 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,(R Z6062 u92 92),Z1022,Z1022⟩,⟨Z1939,(R Z7693 u92 92),Z1939,Z1939⟩,(R u56 Z2852 56)⟩,⟨⟨Z270,Z4940,Z270,Z270⟩,⟨(R u56 Z1214 56),(R Z6496 u92 92),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R Z2099 u120 120),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z5157 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1415,Z6978,Z1415,Z1415⟩,(R u45 Z2310 45),Z3595⟩,⟨⟨(R Z693 u16 16),Z5456,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7417,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2526 49),Z3873⟩⟩,⟨⟨⟨Z156,(R Z4568 u96 96),Z156,Z156⟩,⟨(R Z1089 u87 87),Z6186,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1985,(R Z7757 u92 92),Z1985,Z1985⟩,(R u124 Z2975 124)⟩,⟨⟨(R u23 Z310 23),(R Z4992 u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1275,Z6624,Z1275,Z1275⟩,Z2201,Z3359⟩,⟨⟨Z488,(R Z5213 u79 79),Z488,Z488⟩,⟨(R Z1490 u30 30),Z7032,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 Z2330 45),Z3656⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5611 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z7445 u92 92),Z1778,Z1778⟩,(R u49 Z2579 49),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4166 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R Z5762 u96 96),Z936,Z936⟩,⟨Z1856,Z7567,Z1856,Z1856⟩,(R u113 Z2708 113)⟩,⟨⟨Z189,(R Z4763 u78 78),Z189,Z189⟩,⟨(R u94 Z1129 94),Z6344,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z2048,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z372,(R Z5075 u78 78),Z372,Z372⟩,⟨Z1321,(R Z6846 u92 92),Z1321,Z1321⟩,(R u107 Z2236 107),Z3458⟩,⟨⟨(R u107 Z558 107),(R Z5278 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1575,Z7223,Z1575,Z1575⟩,(R (R Z2457 u16 16) u47 47),Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4246 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z5978,Z999,Z999⟩,⟨Z1886,Z7635,Z1886,Z1886⟩,Z2770⟩,⟨⟨(R u65 Z233 65),(R Z4866 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1159 23),Z6444,(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u56 Z2069 56),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z392,(R Z5127 u78 78),Z392,Z392⟩,⟨Z1362,Z6942,Z1362,Z1362⟩,(R u107 Z2272 107),Z3521⟩,⟨⟨Z606,Z5432,Z606,Z606⟩,⟨(R u63 (R u23 Z1592 23) 63),(R Z7280 u55 55),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,(R u113 Z2511 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4492,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z6094,Z1031,Z1031⟩,⟨Z1955,Z7721,Z1955,Z1955⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨Z277,Z4953,Z277,Z277⟩,⟨(R u56 Z1219 56),(R Z6537 u92 92),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u45 (R u43 Z2103 43) 45),Z3317⟩,⟨⟨Z459,(R Z5167 u78 78),Z459,Z459⟩,⟨Z1421,Z6988,Z1421,Z1421⟩,(R u109 Z2314 109),Z3616⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5465 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7424 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2530 49),Z3877⟩⟩,⟨⟨⟨Z162,(R Z4584 u96 96),Z162,Z162⟩,⟨(R Z1094 u87 87),Z6298,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1991,Z7813,Z1991,Z1991⟩,(R u124 Z2986 124)⟩,⟨⟨Z333,(R Z5014 u96 96),Z333,Z333⟩,⟨Z1284,Z6694,Z1284,Z1284⟩,Z2205,Z3380⟩,⟨⟨Z500,(R Z5220 u79 79),Z500,Z500⟩,⟨(R u94 Z1497 94),Z7126,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u45 Z2334 45),Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5663 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z7451 u92 92),Z1782,Z1782⟩,(R u113 Z2603 113),(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4084 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z904,(R Z5670 u96 96),Z904,Z904⟩,⟨(R u107 Z1819 107),Z7484,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113)⟩,⟨⟨Z167,Z4668,Z167,Z167⟩,⟨Z1101,Z6308,Z1101,Z1101⟩,(R (R Z2017 u47 47) u55 55),Z2992⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z5058 u78 78) u79 79),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1302,Z6782,Z1302,Z1302⟩,(R u43 Z2222 43),Z3417⟩,⟨⟨(R Z508 u78 78),(R (R Z5248 u79 79) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1518,Z7190,Z1518,Z1518⟩,(R u45 Z2339 45),Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4206 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z984 u87 87),(R Z5772 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,Z7584,Z1867,Z1867⟩,(R u113 Z2719 113)⟩,⟨⟨Z194,Z4790,Z194,Z194⟩,⟨(R u94 Z1135 94),Z6404,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u56 Z2055 56),(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z380,(R (R Z5092 u78 78) u96 96),Z380,Z380⟩,⟨(R u94 Z1339 94),Z6906,(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u107 Z2241 107),Z3467⟩,⟨⟨Z581,(R Z5298 u79 79),Z581,Z581⟩,⟨(R u23 Z1580 23),Z7236,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u128 (R u80 Z2480 80) 128),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4330 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,Z6032,Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R Z7648 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2786 u120 120)⟩,⟨⟨Z251,(R (R Z4904 u78 78) u79 79),Z251,Z251⟩,⟨(R u23 Z1203 23),Z6466,(R u23 Z1203 23),(R u23 Z1203 23)⟩,Z2082,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R u80 Z397 80),(R Z5143 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1385,(R Z6961 u92 92),Z1385,Z1385⟩,(R u107 Z2277 107),Z3572⟩,⟨⟨(R u45 Z627 45),Z5438,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),Z7403,(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1623 u79 79) u87 87) u96 96) u127 127)⟩,(R u113 Z2517 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4515 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u92 92),Z6124,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1965,(R Z7743 u92 92),Z1965,Z1965⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z295 u78 78),Z4958,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z6554 u92 92),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,Z2155,Z3328⟩,⟨⟨Z472,(R Z5185 u78 78),Z472,Z472⟩,⟨Z1434,(R Z6996 u92 92),Z1434,Z1434⟩,(R u109 Z2322 109),Z3633⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5479,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1756,Z7436,Z1756,Z1756⟩,(R u113 Z2551 113),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4126 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,(R Z5712 u96 96),Z923,Z923⟩,⟨Z1833,(R Z7512 u92 92),Z1833,Z1833⟩,(R u124 Z2662 124)⟩,⟨⟨Z180,(R (R Z4751 u78 78) u79 79),Z180,Z180⟩,⟨Z1108,Z6326,Z1108,Z1108⟩,(R (R Z2022 u47 47) u55 55),(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨Z356,(R (R (R Z5063 u78 78) u79 79) u96 96),Z356,Z356⟩,⟨Z1307,(R Z6819 u92 92),Z1307,Z1307⟩,(R u107 Z2226 107),Z3437⟩,⟨⟨(R u43 Z519 43),(R Z5266 u79 79),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1563 94),Z7198,(R u94 Z1563 94),(R u94 Z1563 94)⟩,(R u109 Z2360 109),Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4215 u79 79) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5789,Z989,Z989⟩,⟨Z1876,(R Z7593 u92 92),Z1876,Z1876⟩,Z2734⟩,⟨⟨(R u1 Z201 1),(R Z4839 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1141 94),Z6422,(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u56 Z2061 56),(R u109 Z3141 109)⟩,⟨⟨(R u80 Z384 80),(R Z5100 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1343,Z6915,Z1343,Z1343⟩,(R u43 Z2246 43),Z3493⟩,⟨⟨(R Z590 u16 16),Z5346,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1584,Z7246,Z1584,Z1584⟩,(R u49 Z2493 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z6050,Z1016,Z1016⟩,⟨(R u109 Z1930 109),Z7683,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨Z267,(R (R Z4927 u79 79) u96 96),Z267,Z267⟩,⟨(R u23 Z1209 23),Z6486,(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2090,(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z5151 u78 78) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1410 u92 92),Z6969,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2301 45),Z3585⟩,⟨⟨(R u109 Z664 109),Z5452,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7412,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2523 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4562 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1045 23),Z6174,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1976,(R Z7752 u92 92),Z1976,Z1976⟩,Z2965⟩,⟨⟨Z300,(R Z4981 u96 96),Z300,Z300⟩,⟨Z1255,Z6608,Z1255,Z1255⟩,Z2177,Z3352⟩,⟨⟨Z483,(R Z5209 u79 79),Z483,Z483⟩,⟨(R Z1439 u60 60),Z7016,(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u109 Z2326 109),Z3641⟩,⟨⟨(R (R u80 (R (R Z827 u78 78) u79 79) 80) u96 96),Z5497,(R (R u80 (R (R Z827 u78 78) u79 79) 80) u96 96),(R (R u80 (R (R Z827 u78 78) u79 79) 80) u96 96)⟩,⟨Z1772,Z7440,Z1772,Z1772⟩,(R u113 Z2556 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4150 u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z5755 u96 96),Z932,Z932⟩,⟨Z1850,(R Z7527 u92 92),Z1850,Z1850⟩,(R u124 Z2674 124)⟩,⟨⟨Z186,(R (R Z4758 u78 78) u96 96),Z186,Z186⟩,⟨(R u94 Z1123 94),Z6336,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z2043,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z365,(R (R Z5068 u78 78) u79 79),Z365,Z365⟩,⟨Z1315,(R Z6840 u92 92),Z1315,Z1315⟩,(R u107 Z2233 107),Z3454⟩,⟨⟨(R u107 Z547 107),(R (R Z5271 u79 79) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),Z7215,(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,(R u109 (R u107 Z2419 107) 109),Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4228 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z994,Z5823,Z994,Z994⟩,⟨Z1882,Z7623,Z1882,Z1882⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z227 65),(R Z4860 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1151 23),Z6436,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u56 Z2066 56),(R Z3179 u64 64)⟩,⟨⟨Z389,(R Z5119 u78 78),Z389,Z389⟩,⟨Z1353,(R Z6936 u92 92),Z1353,Z1353⟩,(R u107 Z2269 107),Z3500⟩,⟨⟨(R u80 Z596 80),(R Z5377 u96 96),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u23 Z1589 23),(R Z7255 u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2507 113),Z3799⟩⟩,⟨⟨⟨Z87,(R Z4476 u96 96),Z87,Z87⟩,⟨Z1025,(R Z6064 u92 92),Z1025,Z1025⟩,⟨Z1943,(R Z7695 u92 92),Z1943,Z1943⟩,(R u56 Z2853 56)⟩,⟨⟨Z272,(R Z4942 u96 96),Z272,Z272⟩,⟨Z1215,Z6518,Z1215,Z1215⟩,(R Z2100 u120 120),(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩,⟨⟨(R u65 Z446 65),(R Z5158 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1416,Z6980,Z1416,Z1416⟩,(R u45 Z2311 45),Z3613⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5458,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7419,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2527 49),Z3874⟩⟩,⟨⟨⟨Z158,(R Z4570 u96 96),Z158,Z158⟩,⟨(R Z1090 u87 87),Z6188,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1988,(R Z7759 u92 92),Z1988,Z1988⟩,(R u124 Z2976 124)⟩,⟨⟨Z318,(R Z5002 u96 96),Z318,Z318⟩,⟨Z1276,Z6648,Z1276,Z1276⟩,Z2202,Z3372⟩,⟨⟨Z489,(R Z5214 u79 79),Z489,Z489⟩,⟨(R u94 Z1493 94),Z7071,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u45 Z2331 45),Z3658⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5612 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R Z7447 u92 92),Z1779,Z1779⟩,(R u49 Z2590 49),(R Z4010 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4168 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z941 23),(R Z5763 u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1859,(R Z7568 u92 92),Z1859,Z1859⟩,(R u113 Z2712 113)⟩,⟨⟨Z190,(R Z4766 u78 78),Z190,Z190⟩,⟨(R u94 Z1130 94),Z6350,(R u94 Z1130 94),(R u94 Z1130 94)⟩,Z2049,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z374 u16 16),(R Z5076 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1322,Z6874,Z1322,Z1322⟩,(R u107 Z2237 107),Z3460⟩,⟨⟨Z565,(R Z5280 u79 79),Z565,Z565⟩,⟨(R u63 Z1576 63),Z7225,(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4248 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,Z5984,Z1000,Z1000⟩,⟨Z1887,Z7639,Z1887,Z1887⟩,Z2780⟩,⟨⟨(R u65 Z237 65),Z4874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1160 23),Z6452,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2076,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u80 Z393 80),(R (R Z5128 u78 78) u96 96),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1364,Z6944,Z1364,Z1364⟩,(R u107 Z2273 107),Z3524⟩,⟨⟨(R Z615 u92 92),(R Z5433 u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z7281,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,(R u113 Z2512 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4496,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1034,Z6112,Z1034,Z1034⟩,⟨Z1956,Z7725,Z1956,Z1956⟩,(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩,⟨⟨Z285,Z4954,Z285,Z285⟩,⟨(R u56 Z1220 56),(R Z6540 u92 92),(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u109 (R u107 Z2129 107) 109),Z3319⟩,⟨⟨Z460,(R Z5170 u78 78),Z460,Z460⟩,⟨Z1424,Z6990,Z1424,Z1424⟩,(R u109 Z2315 109),Z3618⟩,⟨⟨Z738,(R Z5466 u96 96),Z738,Z738⟩,⟨Z1731,Z7428,Z1731,Z1731⟩,(R u49 Z2531 49),Z3878⟩⟩,⟨⟨⟨Z163,Z4616,Z163,Z163⟩,⟨Z1095,Z6300,Z1095,Z1095⟩,⟨Z1992,Z7819,Z1992,Z1992⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z5015 u96 96),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1287,Z6696,Z1287,Z1287⟩,(R u43 Z2210 43),Z3392⟩,⟨⟨Z501,(R (R Z5237 u79 79) u96 96),Z501,Z501⟩,⟨(R u94 Z1498 94),(R Z7133 u92 92),(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u45 Z2335 45),Z3677⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5664 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z7464,Z1784,Z1784⟩,(R u113 Z2604 113),(R Z4056 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4096,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,(R Z5709 u96 96),Z906,Z906⟩,⟨(R u107 Z1827 107),(R Z7486 u55 55),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628⟩,⟨⟨Z173,Z4676,Z173,Z173⟩,⟨Z1102,(R Z6310 u92 92),Z1102,Z1102⟩,(R Z2018 u47 47),Z2997⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5060 u78 78) u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1304,(R Z6783 u92 92),Z1304,Z1304⟩,(R u43 Z2223 43),Z3432⟩,⟨⟨(R Z510 u78 78),(R Z5256 u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 Z1550 94),Z7191,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u109 Z2356 109),Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4208 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z985 u87 87),(R Z5774 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,Z7586,Z1869,Z1869⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z195 1),(R Z4803 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1136 94),Z6406,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u56 Z2057 56),(R u45 Z3115 45)⟩,⟨⟨(R u80 Z381 80),(R Z5093 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u94 Z1340 94),(R Z6907 u92 92),(R u94 Z1340 94),(R u94 Z1340 94)⟩,Z2242,Z3488⟩,⟨⟨(R Z586 u16 16),(R Z5301 u79 79),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u63 (R u23 Z1581 23) 63),(R Z7238 u92 92),(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,(R u128 (R u80 Z2481 80) 128),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4332 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1006,Z6034,Z1006,Z1006⟩,⟨(R u109 Z1918 109),(R Z7650 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z261,(R (R Z4911 u78 78) u96 96),Z261,Z261⟩,⟨(R u56 (R u23 Z1205 23) 56),Z6468,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,Z2084,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨Z398,(R (R Z5148 u78 78) u96 96),Z398,Z398⟩,⟨Z1403,Z6963,Z1403,Z1403⟩,(R u124 (R u107 Z2278 107) 124),Z3579⟩,⟨⟨(R u45 Z628 45),(R Z5444 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1630,Z7405,Z1630,Z1630⟩,(R u113 Z2519 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4554 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u92 92),Z6140,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1967,(R Z7744 u92 92),Z1967,Z1967⟩,Z2942⟩,⟨⟨(R Z297 u78 78),Z4960,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z6556 u92 92),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,Z2172,Z3337⟩,⟨⟨Z475,(R Z5193 u79 79),Z475,Z475⟩,⟨(R Z1435 u60 60),(R Z6997 u92 92),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u109 Z2323 109),Z3635⟩,⟨⟨(R u80 Z821 80),Z5486,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1768,Z7437,Z1768,Z1768⟩,(R u113 Z2552 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4138 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R Z5715 u96 96),Z924,Z924⟩,⟨Z1837,Z7514,Z1837,Z1837⟩,(R u124 Z2663 124)⟩,⟨⟨Z181,(R Z4753 u78 78),Z181,Z181⟩,⟨Z1111,Z6328,Z1111,Z1111⟩,Z2028,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨Z357,(R (R Z5064 u78 78) u79 79),Z357,Z357⟩,⟨Z1309,Z6823,Z1309,Z1309⟩,(R u107 Z2227 107),Z3439⟩,⟨⟨(R u43 Z522 43),(R (R Z5268 u79 79) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),Z7200,(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,(R u109 Z2361 109),Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4216 u79 79) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,Z5791,Z990,Z990⟩,⟨Z1877,(R Z7595 u92 92),Z1877,Z1877⟩,(R u56 Z2736 56)⟩,⟨⟨(R u65 Z221 65),(R Z4849 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,Z6426,Z1144,Z1144⟩,(R u56 Z2063 56),(R u109 Z3150 109)⟩,⟨⟨Z385,(R Z5116 u78 78),Z385,Z385⟩,⟨(R u94 Z1350 94),Z6933,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u43 Z2247 43),Z3495⟩,⟨⟨(R Z591 u16 16),(R Z5353 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u63 Z1585 63),(R Z7250 u92 92),(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u49 Z2496 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4430 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1019,Z6052,Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R Z7689 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨Z268,(R Z4935 u79 79),Z268,Z268⟩,⟨(R u56 (R u23 Z1210 23) 56),Z6488,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,Z2093,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5152 u78 78) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u92 92),Z6971,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2306 45),Z3589⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R Z5454 u96 96),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7413 u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2524 49),Z3866⟩⟩,⟨⟨⟨Z141,(R Z4564 u96 96),Z141,Z141⟩,⟨(R u23 Z1046 23),Z6176,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1979,(R Z7755 u92 92),Z1979,Z1979⟩,(R Z2970 u60 60)⟩,⟨⟨(R u23 Z308 23),Z4982,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1257,Z6616,Z1257,Z1257⟩,Z2178,Z3353⟩,⟨⟨Z484,(R Z5211 u79 79),Z484,Z484⟩,⟨Z1466,Z7023,Z1466,Z1466⟩,(R u109 Z2327 109),Z3652⟩,⟨⟨(R (R u80 (R Z829 u78 78) 80) u96 96),Z5501,(R (R u80 (R Z829 u78 78) 80) u96 96),(R (R u80 (R Z829 u78 78) 80) u96 96)⟩,⟨Z1774,(R Z7441 u55 55),Z1774,Z1774⟩,(R u113 Z2557 113),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4152 u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z5756 u96 96),Z933,Z933⟩,⟨Z1852,(R Z7529 u92 92),Z1852,Z1852⟩,(R Z2677 u120 120)⟩,⟨⟨Z187,(R Z4759 u78 78),Z187,Z187⟩,⟨Z1124,(R Z6340 u55 55),Z1124,Z1124⟩,Z2044,(R u107 Z3041 107)⟩,⟨⟨Z366,(R (R Z5071 u78 78) u79 79),Z366,Z366⟩,⟨Z1316,(R Z6842 u92 92),Z1316,Z1316⟩,(R u107 Z2234 107),Z3455⟩,⟨⟨(R u107 Z548 107),(R (R Z5272 u79 79) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1572,Z7216,Z1572,Z1572⟩,Z2435,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4232 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,Z5826,Z995,Z995⟩,⟨Z1884,Z7628,Z1884,Z1884⟩,Z2754⟩,⟨⟨(R u65 Z231 65),(R Z4861 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1153 23),(R Z6438 u55 55),(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2067,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u80 Z390 80),(R Z5121 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1357 u92 92),Z6938,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u107 Z2270 107),Z3505⟩,⟨⟨(R u80 Z602 80),(R Z5380 u96 96),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z7276,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,(R u113 Z2508 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4484,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z6072,Z1027,Z1027⟩,⟨Z1949,Z7708,Z1949,Z1949⟩,(R u56 Z2856 56)⟩,⟨⟨Z273,Z4944,Z273,Z273⟩,⟨(R u56 Z1216 56),Z6526,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R Z2101 u120 120),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u65 Z449 65),(R Z5163 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1418,(R Z6982 u92 92),Z1418,Z1418⟩,(R (R u45 Z2312 45) u47 47),Z3614⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5459,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7421,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2528 49),Z3875⟩⟩,⟨⟨⟨Z160,(R Z4572 u96 96),Z160,Z160⟩,⟨(R Z1091 u87 87),Z6218,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1989,(R Z7764 u92 92),Z1989,Z1989⟩,(R u124 Z2984 124)⟩,⟨⟨(R u23 Z320 23),(R Z5012 u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1278,Z6656,Z1278,Z1278⟩,Z2203,Z3375⟩,⟨⟨Z495,(R Z5216 u79 79),Z495,Z495⟩,⟨(R u94 Z1494 94),(R Z7097 u92 92),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u45 Z2332 45),Z3671⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5615 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z7449 u92 92),Z1780,Z1780⟩,(R u49 Z2591 49),(R Z4012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4170 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R Z5766 u96 96),Z960,Z960⟩,⟨Z1862,Z7574,Z1862,Z1862⟩,(R u113 Z2713 113)⟩,⟨⟨Z191,(R (R Z4774 u79 79) u96 96),Z191,Z191⟩,⟨Z1131,Z6356,Z1131,Z1131⟩,Z2051,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z377 u16 16),(R (R Z5078 u78 78) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,(R Z6875 u55 55),Z1323,Z1323⟩,(R u107 Z2238 107),Z3462⟩,⟨⟨Z568,(R Z5283 u79 79),Z568,Z568⟩,⟨(R u23 Z1577 23),Z7227,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4266,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R Z5992 u92 92),Z1001,Z1001⟩,⟨Z1888,Z7641,Z1888,Z1888⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z239 65),Z4881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1162 23),(R Z6454 u92 92),(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2077,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R u80 Z394 80),(R Z5130 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1365,(R Z6949 u92 92),Z1365,Z1365⟩,(R u124 (R u107 Z2274 107) 124),Z3525⟩,⟨⟨Z618,Z5434,Z618,Z618⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),Z7288,(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,(R u113 Z2513 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u92 92),Z6118,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1959,Z7728,Z1959,Z1959⟩,(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩,⟨⟨Z286,Z4955,Z286,Z286⟩,⟨(R u56 Z1221 56),(R Z6545 u92 92),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u109 (R u107 Z2139 107) 109),Z3321⟩,⟨⟨Z466,(R Z5173 u78 78),Z466,Z466⟩,⟨Z1425,(R Z6993 u92 92),Z1425,Z1425⟩,(R u109 Z2316 109),Z3619⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5467 u96 96),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1742,Z7430,Z1742,Z1742⟩,(R u49 Z2532 49),Z3879⟩⟩,⟨⟨⟨Z164,Z4644,Z164,Z164⟩,⟨Z1096,Z6302,Z1096,Z1096⟩,⟨Z1993,Z7833,Z1993,Z1993⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z348 u79 79),(R Z5016 u96 96),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1292,(R Z6721 u92 92),Z1292,Z1292⟩,(R u43 Z2212 43),Z3395⟩,⟨⟨Z505,(R Z5242 u79 79),Z505,Z505⟩,⟨(R u94 Z1500 94),(R Z7149 u55 55),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u45 Z2336 45),Z3680⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5665 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z7466,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2605 113),(R Z4081 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19907 ok19907)
