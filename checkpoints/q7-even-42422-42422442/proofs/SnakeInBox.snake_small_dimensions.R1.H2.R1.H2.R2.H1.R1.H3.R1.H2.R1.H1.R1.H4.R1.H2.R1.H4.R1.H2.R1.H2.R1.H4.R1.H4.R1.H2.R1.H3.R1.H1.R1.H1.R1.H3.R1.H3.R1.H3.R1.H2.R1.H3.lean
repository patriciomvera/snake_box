import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s41165 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527037) (lf 828752502127525924) (lf 57349)) (node (lf 1368103) (lf 12886237248) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 1080973873275338824) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 1044957721445335096) (lf 1990891) (lf 1990891))) (node (node (lf 40134926082057) (lf 3490079) (lf 8781587017975575740452) (lf 40134926082057)) (node (lf 130304007577771) (lf 927825091356753944) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513093) (lf 9371954901322555981888) (lf 15906513093) (lf 15906513093)) (node (lf 128108474212521) (lf 6493893499862860808200) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1225023082331226120) (lf 3375457) (lf 8560136028093227171896) (lf 1225023082331226120)) (node (lf 1080969475564863656) (lf 864783491727163420) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762089264516544363790356) (lf 1062965519932293132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735783) (lf 6124958620587021942796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 13087473688) (lf 1269787) (lf 1269787)) (node (lf 1126004373065121946) (lf 105563719991326) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827037) (lf 1004393987374891044) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 6272631653468280750094) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 11409817642) (lf 1335435)) (node (lf 31338833174537) (lf 16107724912) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 138551351017536) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 14161510460) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3162419) (lf 101166210285606) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 9371702677753190219800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028331806735) (lf 9298239993616737894484) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960523) (lf 1044923083607834632) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190509573) (lf 3342697) (lf 134153036005436) (lf 46731190509573)) (node (lf 16443138197) (lf 14227767324) (lf 16443138197) (lf 16443138197)) (node (lf 581655) (lf 1004400582968360974) (lf 581655) (lf 581655)) (node (lf 62129856913457) (lf 882793497290637324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164998020038557708) (lf 116559171977244) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 139101174472877) (lf 8855364983772758523934) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321749) (lf 950360687585460262) (lf 6510321749) (lf 6510321749)) (node (lf 17114800375) (lf 8560054940210190172174) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 1044938478381236284) (lf 10000343173)) (node (lf 92919941079177) (lf 954870336271843392) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 131955623329876) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 1062977069569114216) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206980094170578948) (lf 3473729) (lf 114360618450986) (lf 1206980094170578948)) (node (lf 7449436199) (lf 138548666662936) (lf 7449436199) (lf 7449436199)) (node (lf 1712209) (lf 116009215262728) (lf 1712209) (lf 1712209)) (node (lf 1639378441399517284) (lf 91268592222216) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2080563207) (lf 3228021) (lf 130855843250256) (lf 2080563207)) (node (lf 1098981675520786580) (lf 954876376337989660) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2023575) (lf 1004399483859370004) (lf 2023575) (lf 2023575)) (node (lf 132507057856721) (lf 7674638245168773726220) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140077751713934) (lf 900809546275553310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 116559507521576) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 1044957720505810986) (lf 1843423) (lf 1843423)) (node (lf 136905641238713) (lf 103363622961166) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 16375873652) (lf 10134560903)) (node (lf 128104984289417) (lf 1080980471888609364) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 8855337980866691924032) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 16376291444) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113260302033034) (lf 3440975) (lf 8560172052492199690288) (lf 113260302033034)) (node (lf 532529) (lf 9150539907251877609496) (lf 532529) (lf 532529)) (node (lf 132506252353743) (lf 1071972718918615048) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906676909) (lf 101164197019656) (lf 15906676909) (lf 15906676909))) (node (node (lf 88520954929289) (lf 3473789) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184537) (lf 92369580261406) (lf 136902151184537) (lf 136902151184537)) (node (lf 14564368537) (lf 116010289201200) (lf 14564368537) (lf 14564368537)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 954855490918711336) (lf 1368227) (lf 1368227)) (node (lf 869299194305052832) (lf 8855392010868080934952) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 843877) (lf 1071979318672736304) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 747685509006147604) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 155655) (lf 1139548160517701820) (lf 792724804620124198) (lf 155655)) (node (lf 126455112851618) (lf 13826023502) (lf 126455112851618) (lf 126455112851618)) (node (lf 14295801989) (lf 1080980470345105492) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 1071979319209607224) (lf 1990819) (lf 1990819))) (node (node (lf 110512261111943) (lf 3260709) (lf 6494019617145101828134) (lf 110512261111943)) (node (lf 130304812884139) (lf 1134990677302804504) (lf 130304812884139) (lf 130304812884139)) (node (lf 15906513037) (lf 9150539933640156676168) (lf 15906513037) (lf 15906513037)) (node (lf 136904835670185) (lf 8707502788712033533960) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 114361557975096) (lf 82814444134824463330082835)) (node (lf 1378164161560985618) (lf 1080956277062172700) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406084) (lf 14161117196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452495) (lf 7010402336126691033100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579283) (lf 954870333587488792) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311901) (lf 123155906297886) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810587) (lf 950362886474530852) (lf 1810587) (lf 1810587)) (node (lf 16712114389) (lf 90169483231246) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 855780696961564720) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 16912449571) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1062965523287736382) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3326259) (lf 114360350015526) (lf 9597722763)) (node (lf 3288686631) (lf 954857689203769368) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929432590) (lf 9372081013107238862932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 10738532360) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 3260781) (lf 129755123646526) (lf 117108257235091)) (node (lf 12416491669) (lf 16912449564) (lf 12416491669) (lf 12416491669)) (node (lf 1827033) (lf 950363984509779982) (lf 1827033) (lf 1827033)) (node (lf 62129722499121) (lf 6493992581253686394892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777399822) (lf 131952334995484) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 9298113863140357341214) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 1004407181648838694) (lf 6241820701) (lf 6241820701)) (node (lf 1144050661371822310) (lf 6789194530728616263694) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 1062957274937262148) (lf 11074117765)) (node (lf 128104984289447) (lf 1080971125838446656) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 131956428636256) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 1099005866588143720) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3178821) (lf 6936804530807277813808) (lf 1171471)) (node (lf 4228177935) (lf 8265006119719660945432) (lf 4228177935) (lf 4228177935)) (node (lf 62128917192783) (lf 1004393985495842824) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 93467615510536) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546515) (lf 3408249) (lf 130857453863016) (lf 10671546515)) (node (lf 66524816023577) (lf 1144027563506122780) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 950363984912433172) (lf 5973385289) (lf 5973385289)) (node (lf 1085498367919587536) (lf 96766418878476) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 123708011454617) (lf 1008895937332641822) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187619047669808) (lf 138549740404776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 950357389721616432) (lf 1843297) (lf 1843297)) (node (lf 1121531563521802424) (lf 107761669537806) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 11208351879) (lf 3424537) (lf 7674593222366639472676) (lf 11208351879)) (node (lf 8560081976655523119240) (lf 1144030866671910996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1695947) (lf 8265069192104676802624) (lf 1695947) (lf 1695947)) (node (lf 108807456308923179341512744) (lf 6124949611188743929864) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288457229) (lf 3375445) (lf 8781587024572645507120) (lf 3288457229)) (node (lf 62126769446953) (lf 9372080980121890029592) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 14966390792) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574827) (lf 7674701293364533772296) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 101715631349909) (lf 3408255) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819341483) (lf 8855193846986918133790) (lf 12819341483) (lf 12819341483)) (node (lf 16711885001) (lf 116011094507580) (lf 16711885001) (lf 16711885001)) (node (lf 68727329415253) (lf 8781316789903305113614) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1315073083908046852) (lf 1409059) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 565315) (lf 9150666016837537234984) (lf 565315) (lf 565315)) (node (lf 942187) (lf 14966718512) (lf 942187) (lf 942187)) (node (lf 2089211) (lf 1044923084413141012) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 1044926383753330726) (lf 1138821)) (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (node (lf 5302198343) (lf 1117024660526923888) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 950363987596787772) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3211559) (lf 7010555472807673069606) (lf 110512261243017)) (node (lf 103915728511117) (lf 86871619387416) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906611341) (lf 8265096221399022469198) (lf 15906611341) (lf 15906611341)) (node (lf 9150634525732254580904) (lf 738678308946083848) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3195235) (lf 104466221613116) (lf 7748434236364146507923)) (node (lf 12685090995) (lf 1409052) (lf 12685090995) (lf 12685090995)) (node (lf 9003002017000365523092) (lf 122606285078542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374734) (lf 8781289767206029213708) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1269899) (lf 1144021517937393688) (lf 1269899) (lf 1269899)) (node (lf 1581245) (lf 139648580960286) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 1062965521542905892) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 8560036925811680657422) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 1098975076840013872) (lf 4630585349)) (node (lf 57727112224777) (lf 17046683683) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 139651399532616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547813) (lf 14161526846) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403045515) (lf 3178813) (lf 8781713119864653971494) (lf 10403045515)) (node (lf 4228259879) (lf 1144008873553674264) (lf 4228259879) (lf 4228259879)) (node (lf 113813078204559) (lf 9372081019704308629600) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 8560027915313891016712) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 3375473) (lf 127556503011396) (lf 14295441557)) (node (lf 16443220133) (lf 1008911876090232860) (lf 16443220133) (lf 16443220133)) (node (lf 1728711) (lf 1071979316391034894) (lf 1728711) (lf 1728711)) (node (lf 13577312605488242360368) (lf 8781397853597086302220) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 105014166282395) (lf 138551552344092) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 9298239963929923944478) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 1071972720931880998) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 7674638246268285353998) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 13959954512) (lf 13221798021)) (node (lf 101716705222821) (lf 1144019869408149568) (lf 101716705222821) (lf 101716705222821)) (node (lf 119311039013001) (lf 136355548954736) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 1071986468652433516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301854223) (lf 3293509) (lf 9002839867066505691184) (lf 5301854223)) (node (lf 11142328850567661961254) (lf 8265042148516679974936) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 6510223433) (lf 950357387037261832) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091621) (lf 7231916385199915925512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301641) (lf 3506553) (lf 134156391448686) (lf 31337759301641)) (node (lf 1405189058262794264) (lf 1135023662652096540) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8120967257) (lf 1071972719723921428) (lf 8120967257) (lf 8120967257)) (node (lf 1085498367650955440) (lf 7674728317161321299980) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 123158188531870) (lf 1144021518340046878) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691389105) (lf 7822284270745919422504) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348688) (lf 1004406082808283184) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056315) (lf 114358739402766) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 8560081973902582349860) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1144046259834699888) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 9371873836529263165504) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 7674476113383164837896) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219407) (lf 3490133) (lf 9003056039848619868208) (lf 5436219407)) (node (lf 132503030833321) (lf 900806791724777500) (lf 132503030833321) (lf 132503030833321)) (node (lf 679955) (lf 1004393985764278284) (lf 679955) (lf 679955)) (node (lf 7584211023) (lf 8781695088973470040072) (lf 7584211023) (lf 7584211023))) (node (node (lf 119309428072601) (lf 3539327) (lf 119309428072601) (lf 119309428072601)) (node (lf 16845889715) (lf 11544018974) (lf 16845889715) (lf 16845889715)) (node (lf 761931) (lf 122609506451536) (lf 761931) (lf 761931)) (node (lf 68727329300565) (lf 792721504877281294) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11611218085) (lf 109962706837576) (lf 11611218085) (lf 11611218085)) (node (lf 1613893) (lf 13423181896) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1062965522482430002) (lf 1925349) (lf 1925349)) (node (lf 68727732084797) (lf 7010555462912068419604) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 11141382182) (lf 1204359)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 116561118134336) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1062965523153518652) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 9002803832771928522790) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 7822176175558769311768) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298791052) (lf 9298167932724164952142) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7449976939) (lf 828750301493657608) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509587) (lf 3178857) (lf 114361826410556) (lf 46731190509587)) (node (lf 12685041829) (lf 139649520484380) (lf 12685041829) (lf 12685041829)) (node (lf 729111) (lf 1004393985898496014) (lf 729111) (lf 729111)) (node (lf 62129856946281) (lf 765699906978791436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478020865789331144716) (lf 1597468) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2072765) (lf 8855337962174994251806) (lf 2072765) (lf 2072765)) (node (lf 1663131) (lf 14966620196) (lf 1663131) (lf 1663131)) (node (lf 8121147495) (lf 6494019603950962294798) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 855785095008075832) (lf 2483200005)) (node (lf 57728185999369) (lf 900825489529700416) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 136353267253326) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1062972120760156228) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 96768432144426) (lf 7453250302387237781643)) (node (lf 7449600049) (lf 116558433779736) (lf 7449600049) (lf 7449600049)) (node (lf 8191291231262545068174) (lf 1004379691844468744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 6789149491433807593480) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1677910035) (lf 3482023) (lf 8781695128555888640080) (lf 1677910035)) (node (lf 1098981675520901284) (lf 1144019866924613660) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2023647) (lf 116009215361044) (lf 2023647) (lf 2023647)) (node (lf 132507192107185) (lf 8781415867995595816972) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191075032088930599054) (lf 10940039198) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139650863194270) (lf 11544100904) (lf 139650863194270) (lf 139650863194270)) (node (lf 794719) (lf 14966636582) (lf 794719) (lf 794719)) (node (lf 13872496542763149099064) (lf 96766553096206) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1543577607) (lf 3490065) (lf 15570567272) (lf 1543577607)) (node (lf 128105521160357) (lf 1135017068199903304) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 139654620758136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642341) (lf 15839518828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124955783) (lf 3457353) (lf 9002857881465015205936) (lf 113810124955783)) (node (lf 1450033) (lf 8265069170114444247064) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 950367282642059272) (lf 15101206735) (lf 15101206735)) (node (lf 139104396091565) (lf 8781442887394336833544) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573028832560988180) (lf 3375485) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416524441) (lf 1135039055815114780) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 122606553661476) (lf 8120901657) (lf 8120901657)) (node (lf 111830139851395719213236274) (lf 8707908114877520871436) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 319523) (lf 864783491727163427) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 9298023796645367906344) (lf 106115288670369) (lf 106115288670369)) (node (lf 8302034753247350751392) (lf 1044951123838697520) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8523833459) (lf 8781713106670514438158) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1677795333) (lf 3359007) (lf 101166076067876) (lf 1677795333)) (node (lf 15771984011) (lf 94568200765464) (lf 15771984011) (lf 15771984011)) (node (lf 15906463941) (lf 9371900858127027437632) (lf 15906463941) (lf 15906463941)) (node (lf 132506789388489) (lf 76974940848136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5436219401) (lf 3359067) (lf 130853695766576) (lf 5436219401)) (node (lf 1080969475564863656) (lf 1080950779503951900) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1728659) (lf 950362884863918092) (lf 1728659) (lf 1728659)) (node (lf 8523735143) (lf 9003083039456151584776) (lf 8523735143) (lf 8523735143))) (node (node (lf 7969822190145161576596) (lf 107212584484888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16845791403) (lf 1080958479173025822) (lf 16845791403) (lf 16845791403)) (node (lf 1007691) (lf 130856850292846) (lf 1007691) (lf 1007691)) (node (lf 136905641320661) (lf 1044923084010487822) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11611185285) (lf 131954482970736) (lf 11611185285) (lf 11611185285)) (node (lf 11953940565910645915652) (lf 16107536496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 950363987328352312) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347516) (lf 130851816718356) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 90117) (lf 1139548161054703836) (lf 882795697656070180) (lf 90117)) (node (lf 10847144904496058220550) (lf 12885450816) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 1117002670294368328) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1062965522885083192) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869319544422404) (lf 3522847) (lf 114360215797796) (lf 79791760605869319544422404)) (node (lf 103915460059301) (lf 954846689523630104) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027366541) (lf 9150666030031676768320) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803273) (lf 7010402333927667777544) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225023082331209736) (lf 3408225) (lf 103366441533496) (lf 1225023082331209736)) (node (lf 1466419) (lf 900812289282998300) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1071972719187050508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192058063) (lf 6272532573176966791180) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080612379) (lf 864780748853870616) (lf 2080612379) (lf 2080612379)) (node (lf 1126003272882405530) (lf 109961766567966) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810643) (lf 1004399484933111844) (lf 1810643) (lf 1810643)) (node (lf 16980582645) (lf 6493992582353198022670) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597579) (lf 1148555360443547838) (lf 801737501433020464) (lf 1597579)) (node (lf 57728185999399) (lf 16643981347) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 139650862661696) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 12617244732) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3227955) (lf 7674692302657953431590) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 11543969816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 9372026969911710318676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 1062937482117349384) (lf 7449960491) (lf 7449960491))) (node (node (lf 10182728842672787832836) (lf 3178861) (lf 8560226103384309628990) (lf 10182728842672787832836)) (node (lf 12685090981) (lf 15033171996) (lf 12685090981) (lf 12685090981)) (node (lf 974871) (lf 950360685974847502) (lf 974871) (lf 974871)) (node (lf 62129856716849) (lf 936836692819181580) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 116561319460892) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9150512888952648220702) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 1004403883113906214) (lf 8389402717) (lf 8389402717)) (node (lf 16712130791) (lf 8707628892800135020558) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074084997) (lf 3178761) (lf 12617777212) (lf 11074084997)) (node (lf 128104447402149) (lf 1008911880586788928) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013061) (lf 136353669906516) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1062977070374420584) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988683) (lf 3506497) (lf 8707908131370195288106) (lf 11610988683)) (node (lf 4228210703) (lf 139648178307096) (lf 4228210703) (lf 4228210703)) (node (lf 53331750412361) (lf 950349690455752712) (lf 53331750412361) (lf 53331750412361)) (node (lf 1639378441600868452) (lf 6494019600652427411464) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10268893331) (lf 3277173) (lf 134154378182736) (lf 10268893331)) (node (lf 1515577) (lf 1008919572671741980) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 950357387842568212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507057856689) (lf 8560081960708442816524) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 106113677910169) (lf 900827138461597726) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222010417) (lf 123156577386536) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827023) (lf 1071979318270083114) (lf 1827023) (lf 1827023)) (node (lf 136904835801273) (lf 7674701296663068655630) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 11208302727) (lf 3293461) (lf 6272640672762163413028) (lf 11208302727)) (node (lf 128105521160329) (lf 1135023665269669972) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 9150485886046581620800) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 16376389748) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113260302033030) (lf 3457359) (lf 107763951239216) (lf 113260302033030)) (node (lf 7583834161) (lf 9298167903037351002136) (lf 7583834161) (lf 7583834161)) (node (lf 15101206729) (lf 1071979315988381704) (lf 15101206729) (lf 15101206729)) (node (lf 16980484269) (lf 8781496930589865377800) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715631349911) (lf 3506557) (lf 101715631349911) (lf 101715631349911)) (node (lf 136901614182553) (lf 7379454321087469649950) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101272265) (lf 122607358967856) (lf 15101272265) (lf 15101272265)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 1080971124227833896) (lf 1400995) (lf 1400995)) (node (lf 869299194036617376) (lf 9150539916047970631720) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 876645) (lf 1098994319367241776) (lf 876645) (lf 876645)) (node (lf 2072827) (lf 792721505279934484) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 155659) (lf 9335178535360133824700) (lf 801732003874881574) (lf 155659)) (node (lf 1035920284480454790) (lf 14227767331) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369543813) (lf 1117009267364134996) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 1098994319904112696) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 92919001325701) (lf 3309861) (lf 6936741474914936373286) (lf 92919001325701)) (node (lf 130303739125901) (lf 1143997876691763224) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906611397) (lf 9371900862525073948744) (lf 15906611397) (lf 15906611397)) (node (lf 9150666052579048063176) (lf 8781289765007005958152) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10134659219) (lf 3514795) (lf 127555697705016) (lf 10134659219)) (node (lf 1466515) (lf 1116985074618007580) (lf 1466515) (lf 1466515)) (node (lf 8117540287063797563540) (lf 14966423564) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372026984762366017742) (lf 7674485122781442850828) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671579275) (lf 1080971123154092056) (lf 10671579275) (lf 10671579275)) (node (lf 173727132655644) (lf 131951999451166) (lf 173727132655644) (lf 173727132655644)) (node (lf 1827019) (lf 950363985986175012) (lf 1827019) (lf 1827019)) (node (lf 16980549861) (lf 6494001589552452780046) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 872488965) (lf 3162371) (lf 1044931881311469616) (lf 872488965)) (node (lf 57727649128485) (lf 16912769148) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1071972722542493758) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 3211577) (lf 8707908129171172032550) (lf 10403029131)) (node (lf 4228259883) (lf 1008900884732313624) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644899552838074382) (lf 9150666047623862812768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 6125057697579801018376) (lf 16846282987) (lf 16846282987))) (node (node (lf 14295408787) (lf 3309933) (lf 130854635290686) (lf 14295408787)) (node (lf 16443187365) (lf 17046683676) (lf 16443187365) (lf 16443187365)) (node (lf 1777863) (lf 1004407180038225934) (lf 1777863) (lf 1777863)) (node (lf 62129454063665) (lf 90169349013516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777367054) (lf 131954482479132) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 9150593953745941037086) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369885) (lf 1044951123167608870) (lf 8389369885) (lf 8389369885)) (node (lf 2039929) (lf 6936768483318561112078) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 1071964474192019524) (lf 13221601413)) (node (lf 101716168335497) (lf 1116999922857476160) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 136354475212896) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 15570985064) (lf 16040911015) (lf 16040911015))) (node (node (lf 122891) (lf 3195205) (lf 7010591507102250238000) (lf 122891)) (node (lf 7449600039) (lf 9150449835259330035736) (lf 7449600039) (lf 7449600039)) (node (lf 6510223439) (lf 1004396184519131144) (lf 6510223439) (lf 6510223439)) (node (lf 16980484331) (lf 6789194527430081380360) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671546503) (lf 3424633) (lf 134155988795496) (lf 10671546503)) (node (lf 66524279021593) (lf 1008922871206674460) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 1044951121959649300) (lf 8120901717) (lf 8120901717)) (node (lf 1085498367919587504) (lf 7674674273965792755724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105563922088088) (lf 1080971123556745246) (lf 105563922088088) (lf 105563922088088)) (node (lf 1441187618913452080) (lf 139649252048936) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 12986944728738600517712) (lf 950360688256548912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9187586568371679461560) (lf 8560226076996030562318) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 13355835527) (lf 3473689) (lf 8560036937906308562980) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 1080987068958376032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1925323) (lf 8855365002464456196160) (lf 1925323) (lf 1925323)) (node (lf 136905372803303) (lf 6272523563778688778248) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435940877) (lf 3391829) (lf 114361021104176) (lf 5435940877)) (node (lf 7583703081) (lf 94568603435036) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069898670280) (lf 1004380791624548364) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 69826572574823) (lf 104462731952136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715094446217) (lf 3441023) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685041835) (lf 9150341752166807830558) (lf 12685041835) (lf 12685041835)) (node (lf 14564270233) (lf 122608298491966) (lf 14564270233) (lf 14564270233)) (node (lf 68727597867109) (lf 738678309348737038) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1315106069458231330) (lf 1409187) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1614019) (lf 9298239969427482083368) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 950362887414054962) (lf 876611) (lf 876611)) (node (lf 2056435) (lf 10738630676) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335429) (lf 14093884496544902398014) (lf 1062940782262845478) (lf 1335429)) (node (lf 26940786663461) (lf 15033172003) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912860231) (lf 1144050656337707128) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 950367286131720252) (lf 7047258149) (lf 7047258149))) (node (node (lf 756688309476966532) (lf 3227943) (lf 8560081975002093977638) (lf 756688309476966532)) (node (lf 130304812916909) (lf 9297870665461944008728) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062970472298791108) (lf 8855392031758801862734) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 9150666052579047833768) (lf 747685508200841224) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 3260771) (lf 107764756545596) (lf 1220629)) (node (lf 12416606373) (lf 116559775957020) (lf 12416606373) (lf 12416606373)) (node (lf 729171) (lf 950349690858405902) (lf 729171) (lf 729171)) (node (lf 1144046262788341966) (lf 78074720927756) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 33537051025429) (lf 92363473354780) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953559213) (lf 7600923336363444011038) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1071972720797663268) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 8707610878401625505806) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3260675) (lf 11812470832) (lf 1409392645)) (node (lf 31339370061833) (lf 17046986878) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754491495030974873608) (lf 116562057658446) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15369543845) (lf 14966833214) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3244349) (lf 134151559610406) (lf 11476787339)) (node (lf 3288653839) (lf 105563317338136) (lf 3288653839) (lf 3288653839)) (node (lf 131405532717199) (lf 9372081028500401651824) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 90169080578056) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3408241) (lf 129755526299716) (lf 14295408773)) (node (lf 16443220117) (lf 1080969471201902620) (lf 16443220117) (lf 16443220117)) (node (lf 2023635) (lf 1098994317085540366) (lf 2023635) (lf 2023635)) (node (lf 13577312604388730732592) (lf 91268860657676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88521357582479) (lf 139651063988252) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 9372026940224896368670) (lf 17114341567) (lf 17114341567)) (node (lf 1810645) (lf 1071979318001647654) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466033208) (lf 8560081961807954444302) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 7231862348606289805445) (lf 3408145) (lf 1062977066146562152) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 1144021520621748288) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 138554572243056) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1099008065611399276) (lf 1908841) (lf 1908841))) (node (node (lf 647183) (lf 3342661) (lf 101166881374256) (lf 647183)) (node (lf 11142328842870677880846) (lf 9150485864056349065240) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 7583965257) (lf 950360685572194312) (lf 7583965257) (lf 7583965257)) (node (lf 16175177957) (lf 7674638242969750470664) (lf 16175177957) (lf 16175177957))) (node (node (lf 31337759285257) (lf 3539321) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526441) (lf 1144030862041055260) (lf 12953526441) (lf 12953526441)) (node (lf 6510288921) (lf 1098994317488193556) (lf 6510288921) (lf 6510288921)) (node (lf 1085497268139327664) (lf 8560226075896518934540) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1008911880453079192) (lf 11274616867) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691389089) (lf 8265006128515753967656) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315920) (lf 950363986791481392) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8523849851) (lf 8707908115977032499214) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1122313) (lf 3391773) (lf 96768029491236) (lf 1122313)) (node (lf 1342130965958639626) (lf 1135043458626453624) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027415749) (lf 8855392024062220468288) (lf 14027415749) (lf 14027415749)) (node (lf 136904835915945) (lf 8559919828922833928200) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288440841) (lf 3539285) (lf 127555160834096) (lf 3288440841)) (node (lf 132504104607917) (lf 927828389891653660) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 950356287794053132) (lf 1745107) (lf 1745107)) (node (lf 69826438324303) (lf 127552476479496) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119309428007049) (lf 1597475) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819194011) (lf 864785697058848798) (lf 12819194011) (lf 12819194011)) (node (lf 1007709) (lf 127557510103144) (lf 1007709) (lf 1007709)) (node (lf 13724936103172250681444) (lf 828750301896310798) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 125905692598437) (lf 109964250415176) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042054213) (lf 13825835086) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 1098994319501459506) (lf 1990885) (lf 1990885)) (node (lf 68727329366077) (lf 96766955749396) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1335431) (lf 140204578889967) (lf 792727003643379754) (lf 1335431)) (node (lf 31339370061863) (lf 16107044899) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503843527) (lf 123158187999296) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 1071972722408276028) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812294652502150) (lf 3260715) (lf 96768163708966) (lf 900812294652502150)) (node (lf 130303739076749) (lf 8264898033328603856920) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970471896088716) (lf 9298239990318203011150) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255283307) (lf 846764700003172360) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944596496389) (lf 3211625) (lf 127555966140476) (lf 15944596496389)) (node (lf 12685041813) (lf 12885426204) (lf 12685041813) (lf 12685041813)) (node (lf 974931) (lf 1004396184921784334) (lf 974931) (lf 974931)) (node (lf 62129856946257) (lf 792721504743063564) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478164980977407000588) (lf 105564055535644) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 9150485867354883948574) (lf 16980091053) (lf 16980091053)) (node (lf 2056347) (lf 1004396186532397094) (lf 2056347) (lf 2056347)) (node (lf 8523800691) (lf 6936741461720796839950) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 1044936279357980728) (lf 4630683653)) (node (lf 89464347826477860678582280) (lf 900827140743299136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 138552290541646) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 14161576004) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3375425) (lf 103365502009386) (lf 1155085)) (node (lf 7449485327) (lf 123155503644696) (lf 7449485327) (lf 7449485327)) (node (lf 8781650092566125297806) (lf 950337595827666952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 7010510420318724866056) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080579607) (lf 3506545) (lf 127557308317776) (lf 2080579607)) (node (lf 1098981675520901268) (lf 954873077803057180) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1826967) (lf 950349691261059092) (lf 1826967) (lf 1826967)) (node (lf 132507192074449) (lf 6789194529629104635916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8191210140627843104918) (lf 10603749406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 105564391079976) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1004399485335765034) (lf 778319) (lf 778319)) (node (lf 136905775554793) (lf 7674674275065304383502) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 1071986464424575084) (lf 2617319431)) (node (lf 128104447385737) (lf 1135017070347386952) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 139654889193596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454227529) (lf 1099009165123027054) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 86871016292486) (lf 3490121) (lf 103365904662576) (lf 86871016292486)) (node (lf 4362477609) (lf 9150512885654113337368) (lf 4362477609) (lf 4362477609)) (node (lf 16174948559) (lf 1044951121154342920) (lf 16174948559) (lf 16174948559)) (node (lf 16175177901) (lf 9002803816279254106120) (lf 16175177901) (lf 16175177901))) (node (node (lf 10330573028832560988168) (lf 3391869) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16711622825) (lf 1144046255204073500) (lf 16711622825) (lf 16711622825)) (node (lf 15101272277) (lf 116009618112550) (lf 15101272277) (lf 15101272277)) (node (lf 16577896691) (lf 8781695091172493295628) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 864783491928686632) (lf 352291) (lf 352291)) (node (lf 7121298999747529801888) (lf 7822320299542938452008) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1013431976714764448) (lf 1044957720908464176) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8523833451) (lf 129751902421006) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2751668233) (lf 3408159) (lf 103365099356196) (lf 2751668233)) (node (lf 1053936882281627786) (lf 10200776728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13624713357) (lf 8855446067257749012544) (lf 13624713357) (lf 13624713357)) (node (lf 132506789388457) (lf 720654014831771656) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1225005487863463944) (lf 3391835) (lf 134152230699056) (lf 1225005487863463944)) (node (lf 131953275011240) (lf 1116979577059786780) (lf 131953275011240) (lf 131953275011240)) (node (lf 1744981) (lf 950373879980359692) (lf 1744981) (lf 1744981)) (node (lf 8523735119) (lf 130851011411976) (lf 8523735119) (lf 8523735119))) (node (node (lf 7969822186296669536392) (lf 10200834072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855787295240175770) (lf 1116987276192055326) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 614427) (lf 1728672) (lf 614427) (lf 614427)) (node (lf 16712114419) (lf 1071944681774759950) (lf 16712114419) (lf 16712114419))) (node (node (lf 15369347237) (lf 136352529481848) (lf 15369347237) (lf 15369347237)) (node (lf 14295834821) (lf 16644407416) (lf 14295834821) (lf 14295834821)) (node (lf 1990887) (lf 950367285863284792) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675216444) (lf 747687708834709540) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 155653) (lf 1139548161054703804) (lf 1044925284241702948) (lf 155653)) (node (lf 127004935774343) (lf 13087801408) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907571875973) (lf 1144027566593523790) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1062972119954849848) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 3178789) (lf 127554355527716) (lf 92919001325703)) (node (lf 95119232770189) (lf 1008889885857382424) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611409) (lf 9298239982621621616704) (lf 15906611409) (lf 15906611409)) (node (lf 136905372803241) (lf 7674485120582419595272) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812111379) (lf 3440993) (lf 8560145035292481929272) (lf 1812111379)) (node (lf 168228701880338) (lf 954855485616750620) (lf 168228701880338) (lf 168228701880338)) (node (lf 134704738771141) (lf 1071979316256817164) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735759) (lf 6493893502061884063756) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946378259) (lf 878307490654584856) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372394033306) (lf 113260301500446) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810635) (lf 950360687451242532) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 7674584203072756809742) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1335443) (lf 1148555359906676926) (lf 828759099197292592) (lf 1335443)) (node (lf 57727112241161) (lf 16643981379) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 113263120072776) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 14966816828) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3277107) (lf 103365233573926) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 900814493675225112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100948774286038799349235726) (lf 9298276022413756923988) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1071944681372106760) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981044251920580612) (lf 3195245) (lf 114361960628286) (lf 10182981044251920580612)) (node (lf 12685090965) (lf 16107044892) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038938879508502) (lf 1004403881503293454) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 62129722695761) (lf 1044923083876270092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10551960965571011592206) (lf 123156241842204) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 9298086841542593069086) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 950362886608748582) (lf 6510321693) (lf 6510321693)) (node (lf 17114783987) (lf 8781415869095107444750) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 12751994942) (lf 13221568645)) (node (lf 101716705222823) (lf 1008913531800387648) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107132035269) (lf 138552693194836) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1071984268823871592) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 3522881) (lf 8781695107665167712298) (lf 11610988677)) (node (lf 7449600043) (lf 7379562404179991855128) (lf 7449600043) (lf 7449600043)) (node (lf 62127843434569) (lf 1004392885984198664) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 7010528434717234380808) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671562903) (lf 3252619) (lf 8781713156148537688168) (lf 10671562903)) (node (lf 35737953443865) (lf 1080977167783411740) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 950360686377500692) (lf 1777753) (lf 1777753)) (node (lf 132507057660081) (lf 8707655913298387664908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 123705863954585) (lf 927831144039825438) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047702584) (lf 131952670539816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 14161362986) (lf 2089183) (lf 2089183)) (node (lf 1121531563521933528) (lf 8781505941087655018510) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355786375) (lf 3375385) (lf 6494001601647080685604) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 1135023667417153620) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7181295691) (lf 9298059838636526469184) (lf 7181295691) (lf 7181295691)) (node (lf 66527500509225) (lf 5239505895649074839560) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394254614662) (lf 3490127) (lf 8560226095687728234544) (lf 927828394254614662)) (node (lf 925745) (lf 9371954879332323426328) (lf 925745) (lf 925745)) (node (lf 16174948553) (lf 1098994316682887176) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167084) (lf 9002857859474782650376) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 101715094462601) (lf 3359103) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120665752) (lf 7600815249972386922526) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 16711950553) (lf 116010826072120) (lf 16711950553) (lf 16711950553)) (node (lf 68727597867123) (lf 134149814779916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1466531) (lf 1116999921246863400) (lf 1466531) (lf 1466531)) (node (lf 869298094524989600) (lf 8855446054063609479208) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 942181) (lf 1099000916437008432) (lf 942181) (lf 942181)) (node (lf 17114816755) (lf 828750302298963988) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139544861982818492) (lf 828753601639153702) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 14228414548) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670170696942895236) (lf 1144030865128407124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 14161477688) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370117) (lf 3326245) (lf 6789194543922755797030) (lf 110511187370117)) (node (lf 97318390243469) (lf 6198817661073102192664) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832672909) (lf 9298167929425630068808) (lf 14832672909) (lf 14832672909)) (node (lf 9150666052579048063144) (lf 78074452492296) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10403094675) (lf 3539297) (lf 129754720993336) (lf 10403094675)) (node (lf 1990835) (lf 1134999473395925020) (lf 1990835) (lf 1990835)) (node (lf 9003002018649834406036) (lf 950340894765252622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374758) (lf 8559928838321111941132) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1302683) (lf 1134996726496591896) (lf 1302683) (lf 1302683)) (node (lf 173731159212093) (lf 136350046027806) (lf 173731159212093) (lf 173731159212093)) (node (lf 2056415) (lf 1044951123033391140) (lf 2056415) (lf 2056415)) (node (lf 16980549845) (lf 6936723447322287325198) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 1062946279820984368) (lf 1409359877)) (node (lf 31338833158153) (lf 16912449603) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 136352864600136) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1071979319612260414) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3277113) (lf 8781695105466144456742) (lf 11476770955)) (node (lf 3288686607) (lf 1080958478770372632) (lf 3288686607) (lf 3288686607)) (node (lf 114912858300559) (lf 9298276029010826690656) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 6493992579054663139336) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876933) (lf 3342701) (lf 134153170223166) (lf 10268876933)) (node (lf 16443187349) (lf 927847081589604380) (lf 16443187349) (lf 16443187349)) (node (lf 2023641) (lf 1044957718626762766) (lf 2023641) (lf 2023641)) (node (lf 13577312605488510992464) (lf 6494001588452941152268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86441664369572064459407374) (lf 138549404860444) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 9371954882630858309662) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 1044957720237375526) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077753) (lf 7010555459613533536270) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 13154648132) (lf 11074183301)) (node (lf 128105521160359) (lf 1135012670153392192) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 138553498501216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 15571083368) (lf 16577781927) (lf 16577781927))) (node (node (lf 122887) (lf 3227973) (lf 7674674293757002055728) (lf 122887)) (node (lf 7449403407) (lf 9371810764144247308312) (lf 7449403407) (lf 7449403407)) (node (lf 7583965263) (lf 950356287525617672) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639725) (lf 6936768480020026228744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 711652314142883974) (lf 3449251) (lf 130857722298476) (lf 711652314142883974)) (node (lf 1405158271937216536) (lf 1080980466318344220) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 5973385241) (lf 1062965520469164052) (lf 5973385241) (lf 5973385241)) (node (lf 8892402629997261095088) (lf 103363488743436) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 123156108132504) (lf 1134996726899245086) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115691421873) (lf 7379562412976084877352) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517712) (lf 1004403883784994864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121531562716496056) (lf 8707800029585975410702) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 11208417415) (lf 3490073) (lf 91270471270436) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 1135030264486920288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663115) (lf 9150512907644345892928) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 6493884492663606050824) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288457225) (lf 3424597) (lf 8707908134668730171440) (lf 3288457225)) (node (lf 7583834161) (lf 10603446300) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 116009215295500) (lf 696403) (lf 696403)) (node (lf 69826572574799) (lf 8560226073697495678984) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 101715631349897) (lf 3473791) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819259563) (lf 9297915704756752678942) (lf 12819259563) (lf 12819259563)) (node (lf 16711884953) (lf 116011631378500) (lf 16711884953) (lf 16711884953)) (node (lf 68727597867093) (lf 747685508603494414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10773348921001831055364) (lf 1409091) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630403) (lf 9372062974519473537064) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 950363986925699122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056427) (lf 6789194534027151147028) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1597573) (lf 14093884496544365527102) (lf 1071947981517602854) (lf 1597573)) (node (lf 31338833174565) (lf 15033720928) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 109964048269376) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 950373883201585212) (lf 7852630117) (lf 7852630117))) (node (node (lf 900803497552822404) (lf 3424553) (lf 8707655927592038826022) (lf 900803497552822404)) (node (lf 130304007577741) (lf 92369177608216) (lf 130304007577741) (lf 130304007577741)) (node (lf 990906280788394124) (lf 9150539936938691559502) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9150666052578913616040) (lf 765699906710355976) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 15944596496403) (lf 3309923) (lf 8781587031169715273788) (lf 15944596496403)) (node (lf 12416606357) (lf 131952938975260) (lf 12416606357) (lf 12416606357)) (node (lf 729159) (lf 1004392886386851854) (lf 729159) (lf 729159)) (node (lf 1144045712696983758) (lf 738678309214519308) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 33537051025421) (lf 13087637532) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980123837) (lf 7822284265248361283614) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1071979317867429924) (lf 1728667) (lf 1728667)) (node (lf 8121147507) (lf 8781397854696597929998) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 11946688562) (lf 2483134469)) (node (lf 57728186064937) (lf 17046683715) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 123159127523406) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 1044951125180874820) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 3277117) (lf 6936768498711723900970) (lf 13624270987)) (node (lf 7449485351) (lf 109961363914776) (lf 7449485351) (lf 7449485351)) (node (lf 131405532684431) (lf 9372081032898448162936) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023324234301610) (lf 6272640657369000624136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 3441009) (lf 130855037943876) (lf 954846693886673028)) (node (lf 16443023509) (lf 1116998268757737500) (lf 16443023509) (lf 16443023509)) (node (lf 1728663) (lf 14161133582) (lf 1728663) (lf 1728663)) (node (lf 132507192107241) (lf 7674611223571009454092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014166282383) (lf 756694358199435294) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117023) (lf 9372062969021915398174) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353237) (lf 1098994318696153126) (lf 16980353237) (lf 16980353237)) (node (lf 113643491687329514818043960) (lf 8707655914397899292686) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1105927) (lf 3440913) (lf 1071984265401319528) (lf 1105927)) (node (lf 128104984289445) (lf 954873085252239432) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906121) (lf 139654083887216) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642343) (lf 1099008066416705644) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301854223) (lf 3375433) (lf 7010609521500759752752) (lf 5301854223)) (node (lf 11142328850567661961230) (lf 9298059816646293913624) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 7584096337) (lf 1004403881100640264) (lf 7584096337) (lf 7584096337)) (node (lf 132507057823917) (lf 8560081958509419560968) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526425) (lf 1080987063388209180) (lf 12953526425) (lf 12953526425)) (node (lf 8120901705) (lf 14161182740) (lf 8120901705) (lf 8120901705)) (node (lf 7852679219) (lf 8781587004781436207116) (lf 7852679219) (lf 7852679219))) (node (node (lf 123158188531864) (lf 11274838056) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115691323553) (lf 8855301938875533361192) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 1004407182319927344) (lf 123709622460577) (lf 123709622460577)) (node (lf 8389615731) (lf 8781695092272004923406) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1677795335) (lf 3440925) (lf 6936804524210208047140) (lf 1677795335)) (node (lf 11611234443) (lf 1144052856904466556) (lf 11611234443) (lf 11611234443)) (node (lf 15906513099) (lf 9150539929242110165056) (lf 15906513099) (lf 15906513099)) (node (lf 128108608430249) (lf 8707493781512778776584) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5435924489) (lf 3359063) (lf 8781713125362212110384) (lf 5435924489)) (node (lf 132504104607913) (lf 954849988058529820) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728707) (lf 950360685840629772) (lf 1728707) (lf 1728707)) (node (lf 8523735147) (lf 8781713103371979554824) (lf 8523735147) (lf 8523735147))) (node (node (lf 6789122479188201341064) (lf 139651063988259) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16845889707) (lf 900814494077878302) (lf 16845889707) (lf 16845889707)) (node (lf 761883) (lf 129756533358700) (lf 761883) (lf 761883)) (node (lf 13724918087124272316500) (lf 846764700405825550) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11342749829) (lf 116561320181844) (lf 11342749829) (lf 11342749829)) (node (lf 11953940559313576148996) (lf 14228488276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876163) (lf 14161428530) (lf 1876163) (lf 1876163)) (node (lf 68726792364093) (lf 103364025614356) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1597575) (lf 140204578824383) (lf 882798996190953514) (lf 1597575)) (node (lf 26940786663433) (lf 16107462768) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 131954281152576) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 1098994320172548156) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294652502148) (lf 3359023) (lf 6936804525309719674918) (lf 900812294652502148)) (node (lf 130304812884109) (lf 9150341748868272947224) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472298741900) (lf 9298167936022699835476) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 7315742795) (lf 855771899257929736) (lf 7315742795) (lf 7315742795))) (node (node (lf 46731190542357) (lf 3228009) (lf 129754989428796) (lf 46731190542357)) (node (lf 12013838485) (lf 13422362652) (lf 12013838485) (lf 12013838485)) (node (lf 778263) (lf 1004399483456716814) (lf 778263) (lf 778263)) (node (lf 62129856946225) (lf 828750301762093068) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478164998020038606868) (lf 107215269134364) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559213) (lf 9298059819944828796958) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 1004399485067329574) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523800679) (lf 7231889366900686536718) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 12349341752) (lf 4630814725)) (node (lf 97318121824421) (lf 927847087293972544) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 139651802185806) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 1071979320820219984) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946263563) (lf 3408193) (lf 7674701312056231444522) (lf 1946263563)) (node (lf 4228210727) (lf 131951596797976) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125265038) (lf 1004380791356112904) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788193594314408036) (lf 8560036922513145774088) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1677910023) (lf 3391859) (lf 8781713142954398154832) (lf 1677910023)) (node (lf 1098979476094877844) (lf 1008916274136809500) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2023623) (lf 950350790772703252) (lf 2023623) (lf 2023623)) (node (lf 132507192074417) (lf 7010555458514021908492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191210140627843104910) (lf 13087522846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356260921) (lf 109962437656616) (lf 35738356260921) (lf 35738356260921)) (node (lf 1040479) (lf 1004403883382341674) (lf 1040479) (lf 1040479)) (node (lf 136905775456441) (lf 8781478919489890746382) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2617368583) (lf 3358995) (lf 15839002732) (lf 2617368583)) (node (lf 101716705222793) (lf 1144024269602144328) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262138234951729288) (lf 7822320312737077985344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738601) (lf 15973638254) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927828394254614662) (lf 3539273) (lf 104465416306736) (lf 927828394254614662)) (node (lf 401449) (lf 9298086838244058185752) (lf 401449) (lf 401449)) (node (lf 123709085573321) (lf 1062965519663857672) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980484325) (lf 96766150443016) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330573028832560971784) (lf 3416479) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16711622809) (lf 1135043453861691420) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 122606687879206) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 417827) (lf 878307491728326696) (lf 417827) (lf 417827)) (node (lf 869299194305118384) (lf 9150485872852442087464) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714698912) (lf 1062965522348212272) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114833147) (lf 130851414065166) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4899151881) (lf 3440927) (lf 7674701308757696561188) (lf 4899151881)) (node (lf 97318390292645) (lf 864774695634042904) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906463885) (lf 9150593972437638709312) (lf 15906463885) (lf 15906463885)) (node (lf 136904835899593) (lf 6124958618387998687240) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1225023080049508360) (lf 3539291) (lf 103366038880306) (lf 1225023080049508360)) (node (lf 131954281685164) (lf 1134993975837704220) (lf 131954281685164) (lf 131954281685164)) (node (lf 64327135043605) (lf 1044951121422778380) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 134149546344456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969822190145161576584) (lf 10939990040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065187498) (lf 1135001674701570078) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1007643) (lf 1826976) (lf 1007643) (lf 1007643)) (node (lf 16980549875) (lf 10738581518) (lf 16980549875) (lf 16980549875))) (node (node (lf 125905692565637) (lf 139651064365182) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369576645) (lf 16912842876) (lf 15369576645) (lf 15369576645)) (node (lf 1892547) (lf 950373882933149752) (lf 1892547) (lf 1892547)) (node (lf 14020088513050138345532) (lf 765702107344224292) (lf 14020088513050138345532) (lf 14020088513050138345532)))))) (node (node (node (node (node (lf 90119) (lf 1139548161054572732) (lf 11007164452) (lf 90119)) (node (lf 92370185240710) (lf 13423370312) (lf 92370185240710) (lf 92370185240710)) (node (lf 15369674949) (lf 1008922876307046484) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 1071972722139840568) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3227941) (lf 130852890460196) (lf 110511187370119)) (node (lf 130303739125925) (lf 1080947480969052184) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832771213) (lf 9298276011418640646208) (lf 14832771213) (lf 14832771213)) (node (lf 132506789159081) (lf 8559928836122088685576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 3473761) (lf 104465953177656) (lf 3422724115)) (node (lf 168232929878050) (lf 1008898681950502940) (lf 168232929878050) (lf 168232929878050)) (node (lf 134704470204565) (lf 1098994316951322636) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485263) (lf 6789041407241773760524) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1946378251) (lf 900827138058944536) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 1004403882979688484) (lf 2056413) (lf 2056413)) (node (lf 16712114405) (lf 8781388847497343172622) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597587) (lf 1148553160883421374) (lf 846773497706807344) (lf 1597587)) (node (lf 31339370061861) (lf 16644595832) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 950373883335802942) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3309875) (lf 8560226090190170095654) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 927836091439497240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 9372062998708729348180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1098966279136378888) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268876947) (lf 3244397) (lf 127556100358206) (lf 10268876947)) (node (lf 16443220153) (lf 16643981340) (lf 16443220153) (lf 16443220153)) (node (lf 1777875) (lf 950362884998135822) (lf 1777875) (lf 1777875)) (node (lf 62129722695729) (lf 10738565132) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960982613777399830) (lf 123158389325852) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9371873817837565493278) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 950363986120392742) (lf 8389369941) (lf 8389369941)) (node (lf 17114783975) (lf 93468018163726) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 1044942876427747396) (lf 10000375941)) (node (lf 97318121824393) (lf 1080969474624847936) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 139652204838996) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1071984269629177960) (lf 16577847527) (lf 16577847527))) (node (node (lf 94567463469188) (lf 3547567) (lf 8781713122063677227050) (lf 94567463469188)) (node (lf 7449436175) (lf 7600923333064909127704) (lf 7449436175) (lf 7449436175)) (node (lf 5436465225) (lf 950350789967396872) (lf 5436465225) (lf 5436465225)) (node (lf 16175177963) (lf 8781415865796572561416) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268893319) (lf 3375481) (lf 129757942218856) (lf 10268893319)) (node (lf 66524816023593) (lf 1135020364117164060) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288981) (lf 950362885400789012) (lf 6510288981) (lf 6510288981)) (node (lf 132506789224625) (lf 8781442889593360089100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123708011454623) (lf 954870333990141982) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047702576) (lf 136350717116456) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826975) (lf 14966669354) (lf 1826975) (lf 1826975)) (node (lf 1121531563521933496) (lf 7674728318260832927758) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10134610055) (lf 3408153) (lf 6789149506826970382372) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 1144030864524427348) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302214667) (lf 7822347334334842257472) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205487820840) (lf 720652915320127496) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739465) (lf 3539279) (lf 8707800048277673082928) (lf 1006739465)) (node (lf 4362477609) (lf 9298239960631389061144) (lf 4362477609) (lf 4362477609)) (node (lf 16175079633) (lf 14161084424) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 103363220307976) (lf 1957999) (lf 1957999))) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341491) (lf 7822176178857304195102) (lf 12819341491) (lf 12819341491)) (node (lf 15101272217) (lf 122607895838776) (lf 15101272217) (lf 15101272217)) (node (lf 66528306159701) (lf 720657313769357326) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1351717) (lf 1134999473396146216) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 9298167911833444024360) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 14161412144) (lf 876647) (lf 876647)) (node (lf 17114816747) (lf 846764700808478740) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 846768000148668454) (lf 1106053)) (node (lf 126455045701766) (lf 14227767363) (lf 126455045701766) (lf 126455045701766)) (node (lf 1630279) (lf 1080987067414872160) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 14966784056) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 3162407) (lf 6936768496512700645414) (lf 110512261111941)) (node (lf 130304007577765) (lf 774706007527112728) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906414733) (lf 9372081006510169096264) (lf 15906414733) (lf 15906414733)) (node (lf 8855486620552901755048) (lf 81372987424776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 12013707411) (lf 3162467) (lf 130854232637496) (lf 12013707411)) (node (lf 16308920467) (lf 1144006672784883740) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 116009215311886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317913796814) (lf 8707502790911056789516) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1269907) (lf 1135014318682636312) (lf 1269907) (lf 1269907)) (node (lf 173731159187484) (lf 138549069316126) (lf 173731159187484) (lf 173731159187484)) (node (lf 1826971) (lf 1044957720103157796) (lf 1826971) (lf 1826971)) (node (lf 16443547861) (lf 7231871352502177021966) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 1071953479075741744) (lf 2483101701)) (node (lf 57728185999397) (lf 16913031292) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 138551887888456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547845) (lf 1098994320306765886) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3309881) (lf 127554489745446) (lf 13624254603)) (node (lf 7449485355) (lf 1116987275789402136) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967695) (lf 9372063005305799114848) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 6789140484234552836104) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235077) (lf 3285391) (lf 114362363281476) (lf 117108257235077)) (node (lf 12684927125) (lf 954868679756480540) (lf 12684927125) (lf 12684927125)) (node (lf 1777815) (lf 1071972719321268238) (lf 1777815) (lf 1777815)) (node (lf 13577312605488510795824) (lf 8560036924712169029644) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88521357615247) (lf 138546787147804) (lf 88521357615247) (lf 88521357615247)) (node (lf 1432213955031851038) (lf 9150666011339979096094) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1843421) (lf 1062965521677123622) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164312) (lf 7231916388498450808846) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221666949) (lf 3326221) (lf 1071971071261786192) (lf 13221666949)) (node (lf 128104447402121) (lf 1135014321366990912) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 139653010145376) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 1071986467847127148) (lf 15503777959) (lf 15503777959))) (node (node (lf 253967) (lf 3260741) (lf 8560118009296671146032) (lf 253967)) (node (lf 7449600015) (lf 7822320290746845429784) (lf 7449600015) (lf 7449600015)) (node (lf 62128917192777) (lf 1004399483054063624) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 7010555456314998652936) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 3473785) (lf 134156257230956) (lf 1253401)) (node (lf 1405189058732695592) (lf 1117009263874179100) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 6510288969) (lf 1062972117538930708) (lf 6510288969) (lf 6510288969)) (node (lf 1085498367919390896) (lf 7674701295563557027852) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1008911880453079192) (lf 1135014319085289502) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 7600923341861002149928) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348696) (lf 950362887279837232) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1121530463204868280) (lf 8781587005880947834894) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 13356032135) (lf 3522841) (lf 6789194542823244169252) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 1144037463741677664) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772278987) (lf 9298086860234290741312) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 7010393326728413020168) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435940873) (lf 3473749) (lf 8781695110963702595632) (lf 5435940873)) (node (lf 106114751766697) (lf 864777994168942620) (lf 106114751766697) (lf 106114751766697)) (node (lf 942163) (lf 950350790235832332) (lf 942163) (lf 942163)) (node (lf 8523751535) (lf 114358336749576) (lf 8523751535) (lf 8523751535))) (node (node (lf 119307817394313) (lf 3506559) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819259547) (lf 9371702681051725103134) (lf 12819259547) (lf 12819259547)) (node (lf 9150593986187708924056) (lf 116012436684880) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 66528306045013) (lf 765699907113009166) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1315106069256880132) (lf 1597612) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663171) (lf 12886310976) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1044951123972915250) (lf 1892581) (lf 1892581)) (node (lf 2072701) (lf 6936768486617095995412) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138823) (lf 14093884494345342271550) (lf 1098969579281874982) (lf 1138823)) (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 113262583201856) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1044951124644003900) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812293645844612) (lf 3162411) (lf 8781442903887011250214) (lf 900812293645844612)) (node (lf 103915460010125) (lf 7084306412609045069848) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963874826322060) (lf 9371900865823608832078) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1925227) (lf 792721504474628104) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074131) (lf 3342691) (lf 9002947960054632546364) (lf 46730922074131)) (node (lf 16443187379) (lf 136350985551900) (lf 16443187379) (lf 16443187379)) (node (lf 974937) (lf 950350790370050062) (lf 974937) (lf 974937)) (node (lf 1974385) (lf 747685508469276684) (lf 1974385) (lf 1974385))) (node (node (lf 33537050976269) (lf 1335324) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548461) (lf 8265006123018195828766) (lf 1548461) (lf 1548461)) (node (lf 2056395) (lf 14161313828) (lf 2056395) (lf 2056395)) (node (lf 8523817079) (lf 91268994875406) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 846777895753318456) (lf 4630618117)) (node (lf 57727649128457) (lf 17047249022) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 131955220676686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1062965523690389572) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3244351) (lf 8560081977201117233194) (lf 13624500363)) (node (lf 4228259855) (lf 113259898847256) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092566125297862) (lf 950336496316022792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 6494001586253917896712) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3457393) (lf 8707908152260916215888) (lf 1237015)) (node (lf 846777896962130068) (lf 1135012667535654940) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1827015) (lf 14966439950) (lf 1827015) (lf 1827015)) (node (lf 132507192107217) (lf 8560054939110678544396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014032031887) (lf 10603487262) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 2072797) (lf 14161330214) (lf 2072797) (lf 2072797)) (node (lf 13872496543862660726840) (lf 8781442890692871716878) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1006706695) (lf 3457297) (lf 1099005863165591656) (lf 1006706695)) (node (lf 101716168319113) (lf 1080973874818842696) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 138555109113976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500755017) (lf 15839420524) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124955787) (lf 3424585) (lf 7674692308155511570480) (lf 113810124955787)) (node (lf 11142328850567661928462) (lf 9371846792941266337816) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14027448521) (lf 950362884595482632) (lf 14027448521) (lf 14027448521)) (node (lf 16980517101) (lf 8707655911099364409352) (lf 16980517101) (lf 16980517101))) (node (node (lf 10330573011789929414664) (lf 3219847) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711688377) (lf 1144037459110920220) (lf 16711688377) (lf 16711688377)) (node (lf 5973286937) (lf 116009483894820) (lf 5973286937) (lf 5973286937)) (node (lf 7986896947) (lf 114358605185036) (lf 7986896947) (lf 7986896947))) (node (node (lf 303139) (lf 13087604776) (lf 303139) (lf 303139)) (node (lf 106115557171377) (lf 9150449844055423057960) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714764496) (lf 950373882396278832) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8389615723) (lf 127552879132686) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4899020807) (lf 3522845) (lf 8560118002699601379364) (lf 4899020807)) (node (lf 15772000427) (lf 756688302966538264) (lf 15772000427) (lf 15772000427)) (node (lf 14027415693) (lf 9298113881832055013440) (lf 14027415693) (lf 14027415693)) (node (lf 136905372803301) (lf 8781280757807751200776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436219405) (lf 3424599) (lf 129754184122416) (lf 5436219405)) (node (lf 105564995944616) (lf 1008893184392282140) (lf 105564995944616) (lf 105564995944616)) (node (lf 1990867) (lf 1004403881369075724) (lf 1990867) (lf 1990867)) (node (lf 69826438291535) (lf 129751499767816) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7969714099905612644488) (lf 89620398440472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12013887643) (lf 954857689606422558) (lf 12013887643) (lf 12013887643)) (node (lf 680011) (lf 130856044986478) (lf 680011) (lf 680011)) (node (lf 139104933028083) (lf 882793497424855054) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15369314469) (lf 123158389948512) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115941660810297348) (lf 15033794656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 950362887816708152) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347548) (lf 114359142055956) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1204363) (lf 140204310388927) (lf 1044928582776586282) (lf 1204363)) (node (lf 57727649128487) (lf 16107044931) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 12617146428) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3457327) (lf 8560118003799113007142) (lf 1138699)) (node (lf 6936768500368374268044) (lf 9297915701458217795608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 9150666041026793046100) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 882793497022201864) (lf 7315742763) (lf 7315742763))) (node (node (lf 46730922074117) (lf 3309929) (lf 130854501072956) (lf 46730922074117)) (node (lf 16443138213) (lf 13825064988) (lf 16443138213) (lf 16443138213)) (node (lf 974919) (lf 950357387439915022) (lf 974919) (lf 974919)) (node (lf 62129856913489) (lf 846764700271607820) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020038606860) (lf 109964249595932) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 9371846796239801221150) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 950357389050527782) (lf 1810525) (lf 1810525)) (node (lf 16712130803) (lf 7674611224670521081870) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 855787294031331388) (lf 9463472261)) (node (lf 101716168335525) (lf 954868685058244672) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 123159530176596) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 14161674320) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946263557) (lf 3440961) (lf 8781587021274110623786) (lf 1946263557)) (node (lf 2886000655) (lf 136349643374616) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092016033906830) (lf 950340894362599432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639371844329750628) (lf 8781397851398063046664) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 2080563219) (lf 3178869) (lf 129756331606096) (lf 2080563219)) (node (lf 1098981675118133396) (lf 1135017065582231580) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1630359) (lf 950356288330924052) (lf 1630359) (lf 1630359)) (node (lf 132507191877809) (lf 7231916387398939181068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140627843072142) (lf 864780749256523806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356260913) (lf 113260972589096) (lf 35738356260913) (lf 35738356260913)) (node (lf 778271) (lf 1004407181917274154) (lf 778271) (lf 778271)) (node (lf 136905641238745) (lf 101164599672846) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9597689991) (lf 3424531) (lf 15973220462) (lf 9597689991)) (node (lf 128105521225897) (lf 1008922877850550356) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443769480) (lf 8265042170506912530496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 15973736558) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113259295359110) (lf 3359055) (lf 7674728336952530599984) (lf 113259295359110)) (node (lf 7583703081) (lf 8855392002071987912728) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595529) (lf 1062972116733624328) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127590573) (lf 8560117987306438590472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122774184073) (lf 3441021) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184553) (lf 1144052852273938460) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711885013) (lf 122606956314666) (lf 16711885013) (lf 16711885013)) (node (lf 16577880243) (lf 8781713105571002810380) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 900827139132686376) (lf 1351843) (lf 1351843)) (node (lf 869299194305118368) (lf 9298086847040151207976) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013431976446263456) (lf 1062972119417978928) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 16980599027) (lf 134149948997646) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4899282953) (lf 3473695) (lf 8560226089090658467876) (lf 4899282953)) (node (lf 97318390292621) (lf 900803493189877784) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832771269) (lf 9298167925027583557696) (lf 14832771269) (lf 14832771269)) (node (lf 136904835899561) (lf 6272532570977943535624) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1225023082331226124) (lf 3318163) (lf 114361155321906) (lf 1225023082331226124)) (node (lf 131954281685160) (lf 11274616860) (lf 131954281685160) (lf 131954281685160)) (node (lf 102762974726248130400632900) (lf 1044957718492545036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090831) (lf 720654015100207116) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7969822190145161560200) (lf 10201096216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004373065187482) (lf 1144008873956327454) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 104576584825608356753915930) (lf 950350791846445092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028069) (lf 6125057700878335901710) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8412490009117514285188) (lf 12885426211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495621) (lf 17047060606) (lf 13490495621) (lf 13490495621)) (node (lf 1892515) (lf 1044951124375568440) (lf 1892515) (lf 1892515)) (node (lf 14020088509751603462204) (lf 792723705108496420) (lf 14020088509751603462204) (lf 14020088509751603462204)))))))
set_option maxRecDepth 524288 in
private def p41165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae62348494a56f230c92281a8a56b18843725039a0720f0c81452b38176067a958c2e307954abe2798508a55b242c48452ab8822153c26185bb0b46173c85490eb12020acc4b388df09514aa64398866a45f060c09d922f034d45968b28158813b10642a1409b8136003c04e52a78b62201a952c2e1078d492633b92488f9f18fc31087cea54716fc06781aaa54314642e7529f8ca60d0c3e6529d8ef61e1c305529b85c60f22928c11d09da494294cc38920854a5e37e87010c154a562b68178a4b316f492c529392ce2402948c7930f9949662e7890112ce21e44b29258a4c716f4931525b8b56496a939c5c124e5497e2a684ed24bd4a3e8ac928d878a4a2e48492899216230a943c113066d4a162b486830f99498693088eaa5072404940c96712c949fe073819aa4fb1f8c93dc5b70dae202293cc389246149de4809158a4b70eac92d52758aa6173a939c55f0b5a176a938c81312ca259c45d83c4a4df1bbc40a52638b4648c4931895b0a2e257448185cea4a71704929526d85c60f1a935c41508bd45f68be87faa4d325744ad524f920645621b0c56d06c2493a476c94d11d9499e2d4926589da151c281918722b1498e2de87d32462204c4ad926192ba25a292fc50302b24976475895d10cd496e2de87d32462256c4ae887b12d249660d385231025495e3f487a124ab17141d98822a4a7159492152518a0623b44a688750339493e0e1814502f1493631f8820a4971fec2e7917da2fa256a924c7a10b8a19ac30587e70dfa2082923c7630ff54916485888090e7257443952438b62176a920c5410f9148fe0398100a47b1ecc91dc9091216254291cc3c5246f21e491ac967117548ce2e287a1104548c63e987faa45f067443c896710e148b60a2915ca35317048d4522b8f4248a63c492278abe1f22912c411086107b601e81eca44716cc1fd850aa44302b48d6521f8c9e19342a1521d8d5e1c32106c1e10c9e083290dc6050bf2018c105521992a221b6485886ca42f228444252158c421a32909c6230d194846312843b0d2100160eb8305000a07ba8f2c64523c947661c58887a3b2221a24ec64b0d5e1274107520f8e86188432282490d19483635282a4a417191412491c8a413036c903c0670a852e66295852d173122d649788b4a40b18fc386520387721c1c070520190c224bc44451ff8b5a14328fec5690d121f2a8fdc0b304f50fe61f483f891a323fc46851f9911e221223ec47d092216728fbc41708bd47d6246859ca3e70f4417f51eb8e3247aa8e7c719239d47c620c8028a3df028c06043f787d213f41fb51ed83ae18740f551eb8d321af28f4c55d0a851f3e39a868e841b01bc10647c78f8e14b43e7491d928a24728f3c191031e00a28f2c069041d478e300870c905720ac00651e180d209ec2fc820ea3bf063c1bf51dd83b20c1a416c82d0019476e31686e4a3b3251445951d78e42199a8eac945124d474e1f4861b09fa0fe223cc48b08f21672450c95511412106420886ea3a3165c24c51cf8d3218e435e880d8bda248c4aa890e900b20142c3880ca39b18fc34751cb8c7e1a324a1c8cf125e250a8e4c069041524b625a8542907b20f4496488f92aa223a449c0a3235609ca418c8311125245e2f6883d122d471e1f6806b096a192420f51bf847a077c8e281ff0bde17c48df51c5801e004410585f904f5470e354827a914b041c1824835906a22928e0c8971091218e1f580510c66103241cc83910c5225e4aa8896a37f082c24ec01704f5125e24e8585092d46f62b5845ea3770304495884d91fe21328dcc84b236f251446651b583be014431981fea367249c8d8c945110d46be30c803903dd46b6357827aa3571afc44b8955124546a62d6855b0bb1469e42891a592ce21e2071c63f0d150386070801701c5453e1a38349152944961a58ab29d9f4424762d119077a44925f4cec522952f865f58be90eda2f82762d14f0e32454275dcebb1d6a3b0c1588ec49d773b3c75d82ab1d6d3b3e15e82a91d9d468e3ae86230f21468632586a50e29467e3cb87b70792252c4a688be973317042ea88210b2e12da34ac69516c62e6c3308b98a33b24e446c46958d2a2dac32f8b688d2b198c3328bae8d271a542f78692a3371704279855b0a853ac610f82131d6146662e085650bb5465e2e084d908d212e28b8c5c322e14656056827f018d10ee224843b0a85464e357870e8d631ac413d51918706463e3f687eb0c1546368b081c108c3062c014445b88c214ac22d46ad8d5a1aac2ce518b8ad605ea8c4c56b02f9461e481918592ba23aa8c1c19b11da253443a51818b4a066c2e6917f90e645f64ae8902a2f711c425f48e58f461e7c3f0860a907f20fc47251798ac6170426e916f0b0a175a8bbc35922eb04c40bd451d8a46147440951738b86105423484d7097145c620a84bca2df10542e084dd097145b63f48824a2d7170427185af0bad45a623484928e273adc76582231da91c4638985f90e21459e0ad916590f2259c43251638ada05f21bec81302ff2204485896e82eb05fc297817486f70df42cd837aa2c305240c481c0a2bf188c34546df8d961b7430546cd8d9a1b7c305515d831a06ea8adc35902f545662dc85470b42173a8abc5b909aa154c2e940af8aa6172a055c0ab015e16728aac2cb05723ada8a9c1d703d9) (q (ReplayFast.packedGroup 6 0xeac8cf88790cca2a929dcc5c10396176a557c347068a2aba605caaf2672302a9dbc5a9023a497a9d6d3590b6205749d6532f8b7e4cba9dac5230f6d4ece4988730a7631a9498e53ad97f64d642b385c10b62176c2eb93ad06022fbc8b58bb9068e0b9c34993af1802199403f90cf02da3b529d7c66121e54eb62739358a7574dc408088d7129a21529d4c66321e54e9e2088434a74b237c42853a3929a24d2970c55f25c14d669ac93a18b6e05729cfc7830f914e763d087c8a6d316dc4055359a6d22fda43cc3ab0f2e0d1c2df813b0ab24d6443c4837801a23fc41b5369a6d22fea9cdc5a503064b662df92d88a1b1e3428651ad83c646b29ccc6210c154e5e09d8158a72b06449c9c46d0b394da65b98bef17720d1c1d39368a7231cd4402538f80f6056a9c6c11303394e2e11c8eb2a71313b40898502a6ab0bac81952c7882a4b1a5b9d3550b6205745b95385832e3c925bdd367129d2dce9aa938516e616c42e08bb916f62a3c0e585db0bba0b9c03d856309ce026c1808e9691e3242c4784b7b96f62dcc2e08bb90ace175c17384e716f20c0433090f322d61a4a42dc8c710b54e162d8815d2709237e4b388dea70b2fbc5dc9385068e2fea9c3c3a917fd4e165dc8bef26fe0d9416d82f721a54df62de879726f94e0e9bd8730a387078c8e152cf8b6205763f18783259d05560ae851902a94e063b192cea6ff16c4994c5c1038a4ca29bec6ef0e62205c9bdd28112614d561cc9354a6f3044c9bbc57d0ae606729bac15926e74b4c45f52e189e64b82284c4f30a11488e2799222a6e319942aa807f0822131c21a536f8096031a9b6c90d26d723141e5536985b64d4a9b3c731126f24e449b52418a5e49029aec5b70dae200a84bc7a30cd61f12844c5430f8a1a0c20f4f8ba1123e2c1639096a6ab4d549ae8b70a6a716e49a9535d97de1f8c1db818d06fe0e049ae87e324662fea9b2c40b00a54d769ae87e3076e48cc1b28bb9068e075481e535d83ca17140c683b7028a0704059827b0d5e45b29aacbff26aa2fbc9ae8b70a6c70b6c1d483c8a6c30d743c1880526c21f22970c78125c14d769ae8bb905ce0bdc1d490dca6bb4d745fb53058a9a4c129aec3a5031a171c2de8bb926ca0d0c1a28bfb13d62a8c2b682db028a1e0c17b935d037214345fa91591202259c4b2936726c60db49b48fb9058e42e29b3c3430b7a4d9c9b4c8170f261f229b3c2cd1f71143627985b50a194d760a2856d068606d40be817926ba017c09682150446025c7ff902b0cfa07fa9b2c3a50b7a2ee45fd936515460b6c98c92dca6cb16941d285bd17724d9c0da82db079222ec46189671216259448485cf0ba2145c2a784c1102e1b9c9b2917117e14d9e17b8bb905b60d7481253658b7a2fcc16d86fb079222ec46189671216259448488170a2e173a9b1c34306760ce4096816703fe17bc31382090e27424c11c8712a6c31b4436292d0a6bf0b74848535d8b8e06e48048069040d4d6e2db8808a6ab2ffc9aa8beea6a30d1c9a8535587524d529acc9671176251c43283c90f6e08dc0ad535789be45c29aac5bd17720d1c16d83c91186242c484930317ed4d4e98c9302a6a30b6c1e4489f9272227a9a7c11d03394d3609d83a7247316fc91c534b89e6143299dc7970fa60ea4938495b8f664cec4ad52b78b7e0b8406792b7078d0df62de837ca69315642d584ed023a1db42819347a6461eca938c5bd24e14d163b18806a66313b408e9330a68704cc0958028a68316d4405533f88d2167299ec59909354c062dc85a30fa64c0243cc87912ca069c2be881291d7169c475533b92ba2522475c7d30f2e13b42a5876d11d54ce62d4811d0276497a979d2f30f5d0df61be81a6a66f15840bc530d8b8a4c3299ac5870b120dfa999c4ed26631db428152df8aa216e42d292df0b9d4cbe0d39237a46e0f22996c5c126514cae25780e0a653159c2ed5327a46a0f1a992c3a7078923ae28188eb11e22574485894912d2258c3d788110e321fda991d1851291492e2dc85510b46492a990c9490f654c7e940894691eb259c47a8524a63b1e943d3860aa63722c41c75319a5160f2298bc5c109d2158c2eb48c5918e231298ac2e107914c4e4b688e39272238a988c11d0eda497a987c76325954c363ee8822a61701f40ad53098f1a16d440353078b624b2a982c11d02b14c0e2a885a50b9d4c0640992830b9d4bfe2e383b722b91436098850ca5fb155432f87b6a5f716f41d6926e8b97153c26785caa5f313dc2ce52f78c8a1a3a97ac0ab005135e63888d78a5e7147c21a52f18b5e139c2eb52cb872a4b2a977c8ad0bda24bc48952ed8a42055a975c07d02ad4ba629792e38b8e4b8a973c54f09a21732972c5390a824b8e1d8915ca5c316d428652df9202259c4b286ef102d4b762d29274a54322ec4618967121621e448492a1034d4b6e3778730a3ff13cc8ff52d9a4ea04ec48681a71107231c44152d78b4a154c93a815925ab2414969c94d10d14b463d1879f0c1548e691c81a6a59f0e6440352cd8b624b2e3f18806a46b48d44b249418ee622cc4a28940a5930b8481952c78e0a12da962c5c5076a06ec2cd8822a5274a4c43c52c3895e1c3a960c7e70fca182a944c4f70fca1d82440c88125120f1a95fc5c50fd20edc41452bd89e616cc28652bb89e61432284c3fb0a11) (ReplayFast.packedGroup 6 0x2404a1fd1a5034950f6408852302ad50ee2809439a30a240c2e7543789524c4c40a54358a02461448185cc907f20fc49d5429a85220a2a19c149005150c63cb942f8fa6204aa16c18d037150ae9bb87faa8531b9c25454278aa6174a981c5690d124c0c22e542592be1feaa11c469096d508620884a8a83f1bc425453218a9a1db42d3850324be46142919320a83b15942ef541b8af61292a0cc61322a5505e2e691870a055056325820ea8271ab438754118f1a4abaa07c7dd1049503641b88f8a817485c1845409a786501e922896f280b1bbc40b54038b6250062b185d6a76b4b4c47e8559276a4c129ffc559023a4cc492ed25d02ad4fee9fd87aea7fb16b42ad85d6a7ef23f49fb93f907e21d8c28853fb8a3e10ba9fcc65f0f714fde9d688fd0cbe10bc28f87b6a7eb194c13753f18b4a4fc29f3c68908be4c0e29e87caa5cf1a243e352d78af21ff2963c53d0f994a863778810a4f34fac21a526588ea167292dc5af0bad49463e992faa45f105422b51eb8b5a176a8d7c5b30abe46ba8f0c041008a142a8e2c0650a8546be3c492aea31b101c95751818f1214222ddc5bb27cd224e30b8892921315b448449f3898e27ca8bbc5b925ad44962df922e9d6316a492849678b724a824aec5c72319255e2dc918092ab1684932494d8712496a4a5c4df258d25162dc92e683db187c0f6493d8b5649e249cc5b9260524be0f191e0924b18348f549218c2e0fe224ec1e3093924561a391249227087475848a583ba2292488c1e32389243e0eb91ae921715848bb41a98b7e06a22e9c5b90ba50c1e0ee830686130774184430583ba0c12139c1db04e50fd61f483f483d7075c0f541ef83ae07ba252c5bb0949140e276850289ff13b427f45d18b721742409c5bd102506b62df81ac834b16fc0d241ab8b7e06aa40ac5bd102920462de8810903316f440c44ab8b7612aa254c5bb0951128e2dd84a2894f16ec25341e983ae07a242cc90b10b1236e48588da905f251441748f792ae23da416c9571059232e4ab88ca91ff255c49248579272215a292c94d0a4904264a68108912b253444a48fd929a252a3acc95d0eb121764ae885c90bf259c42f483b92ce20ea44ec967113922e645c892091a722e4469484591fe2112456c92f11592186497886091f7255447d482b92aa20aa3acc93d0eb117b648985ec91f7243c2f648f9922a17b247bc9110bd915fe47e857e90bf23e42bf485d91f615fa292c8f70a49042642f810890772174084400d90760032419c833001920be417800ca7e718ec101c1d90405172e2dc85ca834f16fc0d353f18aa617362dc85cc8a1315742d98508902f16f440b524d8b8a4932916c5c72459490e2e29242a3a700ec8e951e583c247928fdc1e323f547260f091c8a443078c91053ef8c96464a358c1e30d6145b62e2916ca2f7170c8bd440d87d610323b0c4f70ec1044627c811083ff077c0ff420f83c2083a2eec5c10bb9176e2e085da8bb317042ec45d78b82175a105c1e1041508260f08208840f0784103451189e61442285c4f30a15143e279850e8973170c25c45df8b82177a20fc3ed083d09ee0f1827a8977170c25d44b78b8612da25ec5c3097912fe2e184be9053171441448218b8a2082412c5c5104906fe2e381be8373171c0dc515d8b8e45720ddc5c7037506f62e381bc9047171441148278b8a209a9e9c56327a54fb63ee9232a5131e94944520b83c2482a8dfc27d237d45ae2b1916aa2c3171c8b053eb8ca61f1a9f4c5690d061f2a3f2c7e70fca1c04924929d0f8d07062e381c0a7cf06942bd84a4815f154c2dc815b25aa02ba9f2c46909314f8e34187c4a7c34c7c3d953df8c461e449eec5fb0d1949363d3924ca7b71b1498e53d98b8610542a153d78882150a9eac463017612629e9c5c10b5e138c2ec53a385d61cc28eac6bf119b475446648d7a746235a978c5c125e149d6313868e92131e841ae87c90f9a1dec92448698b7249d44848905121625344a8886927014b762dc92dc91b324e428f88d908691ed62ac876d26624c8c3da53318ab216ac99853818ab20d2c040866527014f460a292fe8b9f16e42e753cf875a0df29e6c15b24321eda9e5c4690b5e136424953c98c5e1e429e3c5c1038a48b29e2c9490f5d4f0e2df813b034d2ab6556811d18114f0626193a6a77f1b9c9dec4cf0e614eee91a83c8a773044c95d47e18cca1eda3efc7e10fbe182a9d6c94d11ad4e469c887c6918f4b540aa486f90de10c446388dc90ef231c43b53ab832e03ea9c0d3b502b54d662d89316a4df0c9c199817892cb259c2de8965102549662e09242914725144514c0ba4761eda600c5bd24dd2dce92c85190a2e0df2557c783154b0d743e349f380fe4eaa286c5610a191406276850085f34d642d8815d05f121e69ba83ca85f321e45dc8bef275a2abc5b993590b62068c4f893b90ac61a4c4f98c031822198c1b282f9219d27ce43c935916e6068c2d88bef275a27c49dc856305f21a4c5dc8aaf275e30043328365219d27c616d8bb890f32ee45f793ad155e2dcc9ac85b10b82068c3f19317277214b42ad887905b60e6440388090ec61df43c58c0b154a20841b287350e72433c33289f313e24a5a552cab12672303243cd35916e6068c2d893ad2772156c2a2931717722fbc55787e305b621e49c08c0a90f3))) (q (ReplayFast.packedGroup 6 0x24023bfd43f15522c443bf9574aaf30d2c03d8154a49f21cc92755358b6e1b5c249477f97ee04742d48bef0efe0734a9a957b0a462fecabc9347072a1d8c36b8804aaf749e4abccbfb06962ee41ca82f52aef0ec41ee5535823a0d0c8ac890525a60d4ca9a8154a4f304748bb477f823a16a4abb89eb13de49e4abc8bf10efe4a143d187df072a49eaabcc7c70d062fc2abbc11d0b520d0c1af8bb900f6055443391850a061d8c3f1935caaeb02945fc543f962202945f7943f154555c63b687b2a87f50fc5fc527980fa25142689278aac715a43418456a87f558c5548bf7023a16a48ac8903120a46149d692d30a061d8c1ab87c70ca61a143418bb917e2134403d92ec8fcb1e8441187e5104d492692487c6a813191410740a5814a2fd29d8c3ad2811460e3ee839507664ec496540a597de2c448c180a4a4ff04ec0c1854d023a16a492e850311d223cc8d2887724fe06928c1d18315464c3e0e38b710a9a04742d885a9027650fc9878bf0a87f158cab8530f80fa4c3c92e5183a3062a8a9ffd2690ff5460e0e3957516e22ff409d818323064cc49ff80e7287d55d60e38bfb2ae72dc42b2854d023a55c62d7916b0bae2fc426084d900fa2fcc20894b8814b02945fa556f817a55b61fa88d3001927a602480c6814b02945548b1113d22a8a96dc2e525b555ae0598028aad3022401449e997de2fdc08e85a922b2240c8c289e90a0524be059892eaacb16dc40352a18f061f1a603c621100927a63b185b72595029658880a52ac91bae48b807500191ba635c940c814b2fd45518aa916222fdc5fe8bef24ae16a408e92dd1206461428187690a02186c1f4887312024a042dc84ed17de4a840cd819d006e1fc442f80a513d22ffc1ab8c070a4604e409e8811106e1bac37488f8aacf23ec46452a1a5ba24049408bef0afa2ffc1ab8c070a464a82603c5a9023a4b7448191850a061d8c48292d322ee055c03d807d1772301c5f8556597ea558c55151db8d52476aab1cbf725ba240c8c28bfd26622feaab0c3ad16e55266a4c84a8a4f3240c4829185275a4b4c93c538f86964e3aaafc0ad04f5557626d84baaab704ec951555987de1672aabc07f020155561f88494aaa7243442d8100aaa30eb4951554f8b421732aa6c705096d552e8d289011289552633f87c6aa8f0b94aa2c0cf0201550e3298730aa8318fc96046b38c7e188c305423b80f608ea05bc6b3016e09eaa9fc7970f6554f6044808f005154ee33a86810c154ec64048629261a4ec441255398c5254de352860aaa6b01ec5dc553391f223441fa55318d020ff422b552f8fd20dfaa66c0d1299a129aa96c6890f9954ae3e992a0a99703440d24c0780e6054ca659302955708a48694aa995562aa42a98c06955715342a38aaaaa531db45fe552791a62232a92d0e309fa3fcaa91c7090e0e182aa90c18b01ae06e2a8fc183034d107e20f8542a6474c8c3d7551d86b205f2a69d4d30349546e06781a8aa3304c42855517819e3ee2a8ac46d0935544e1d2915caa2345fc2e7550fa55a173aa86c147012d542e05480c6aa1301cc0be55078c86457aa82c415096d540e3ef8802a85721cc934942aaa0316cc95e850b0ec60fc49fd54ff91fa4eb49fd54fd830606729edc6d127b553ee2a08178a9f318bc20654f78ada1a141b187cca87350e428154f5881a18ac24c54f380d2083aa78d4a9101545a626d9168a5e701fc33292f2a9df1adc39954eda5261732a75c80d0d8153a63ee94e78f422082a72c52b0a7e05eaa71c67f0c1551769d688fd28b9538623484bea9bf15b41b1817aa83f1044a0f54dd8122536e1ac8174a9b30cdc8d18340a9af238c48354d5828a05f2a69c521094953460fa8028a99f194c3d754cd8af60692a65c3f10a0153261d286e7105147ae2ad91eaa98f018c13354c58ac613a42ef54c387e21d8c95754c18b5e4662a5fc13b03065292a5ec6850f8d52ee31f870ea68f4d1c281547ba8f625b2a5cc13b01a2055c2ddd2d30b7552de4b494b5a30a140aa59c541037552c6342835b0f8d52be20880d1295a16ea92ed25d0a0552b69d68434a9574eb421852ed886e10d427e92eca8d3155c3b1851107e210dca348430a953165c24d54a7808a0252a52c0cf0349528e3f18802a943017c04a54918fa61e5ca48549f876e526aa4ec78906b61f22a4dc7e910455266471887e813b019c04e54978fc616729c4c763271149e628181570ec6148493c54958fa62042a49c5230f6552463768810a91f011401f8496a91b165c24c948b8926012c206536f81524dbaa44c047018d521e46f9281094652162bc8810a907182c23786ff096d520634c860d0cd251fe35f947d91fe246aa3dc8e3094d51e63e994778f2e20421bcc3790b3951d606783ad035605fc409547380820252a38c84112e151be01f8494a8db17ec3c8546b91be12a2470c0b3235916ee43e88e10b7551a629087ad02b5519e2908430a8cb1adc39754638f2e204a9dcc763277151863cb9300a8bf104425248f791ee246aa2ec76d28b7197c979545985ca0402a2bc6290dc95156235859ca8a749140d5543fa87e23a2a28c5650bad513e8cb852b0bad460e2d5811d23064cc2a26c3ad2735512e09d8183034951268d289010b9d511e1d29445831a07028c3c5a10eda45648c384fea88716942e781832883) (q (ReplayFast.packedGroup 6 0x9fc72a83ad074e2f2cac08c229cab17142e38b61172256041d48b809c730b2c6ce9637059e34726a7ccdf1a9e395471c85072c1d59560708d36aca7226430c91b103d559462e185c50e6a1c42b24c5291b313796367860a9bbf170c2e286af2c912f7e2e185c50d5e18fc38a45298a520a146854581830616940cd45299a160a6c14685291bbe0a5c6e881f10b8616342e385812ca2594c18f880b1bca1fcc5b680d117bd594e2c7858d0705594614685290b86171cb26c0e11a39592e18f83828a53592c6e385292c99593e3e687c90cd64a72aa7c5472a9d14a60f885c5179607c42e08bc3052e0a6c0f882ab0b8614a429181ab234a24045df85170996174a294c58f0b1a16042948383063a0c7c40592bb17924c042a38bc0ac9b07c42e38b60ac970ab46e356498c961c52b23c2b31b35591602f80dcac871fcc58656418b861714b1fc7170e2158f632591c8ac7700d40f456378b86171c059806901c93806b1b8e011b9a08ac6c356398ada1f32b1bd6371bb608bc6c15637844e08d46c75635805e454ab19c06f00d212e2b18c6a9050247eab17c6192c5658b68d986bea5871a943258737258558ae01a91528bc317842f386beac531bec40a51838822130c252415f80c2057c8c156278abe16d43c092ae8e071c0c20d84b6ac4b16cc23484db0da6101c249560f889a1894022840cabdf153c26185ccabdb04340588028abb3153caf554878a9e174a8e7c60d239d41562a7841109861bec2e9948712013ab603495f293f7155432f94fe93f31d548ee49e5a0b640bc3939054814b0e5405287dd26b502962db8ead13ca180c01186e304f602924fbc31f06f502963718ead13ca1adc00a8023018e1f741ca927b1d5a27941f783eb092a130405249f58aa257642e94995926e241a052cead13ca4c343ee8395100e2094373852d27da0eec4fc89fb2c1e0c5c1ef83dd26120b6405289f5132a582c2a585a913ee1734aecd5ef120d3ade210868a9d5b078c1ca81e506f53aae315862f1009301e603822b043e08dc7554c079d5a08c410c8eb693cb0e54b15930d0f4a1e9c60395ed0f16201436689e49d5b576475655ed872a1f749844c07872a4c343d387a52c5658a4603518380820262603cc072c561f741ca9624980f589cb15962d0fba4c341ca8c070be21504af691fb06ee0bec8c181c106a616c41ef878b03ee07341a0816704d558b63ee8395104a1ce4a1f562b872a4c343ee88252c564c72b13c3950fba2094b13962b8d4a1abcaf28808ac4f0e5498687a70f4a4c74b1396298d9a50fab13c7dd104a0e5424e96258f1657944035623801e006409a52158e6a4852b10c1af0162036a4f2c3bb07c20f741aa877e93c74cd440449df8ca6007400a83eb13c62794049845d0cbe277ab0fc1670125587600d801d2639586e31681feac330d4c17783dca82f151ca0b561785ea58561a983dcac27216c4865611838606eab07c39506f5583626c85d6ac17072492c517fa2fe067ab04c085005157661129064a9e715443308c0b0b9d02ae05595d9018d068632594f2833306642ba81a0ac0f19043d45605901e563455f56038aa2173ab00c4a72bff15c42e655fd81b2035c01455fb81da3df247bc8f70cd157e60f081df04d157de31f868b2beb17c438755f3841e1e9c3258828abe30e94373916cabdf24dc39755ed86f60dfc0c8827aabd7168c2e6457783ca078c1bd452590fe238c43e85bf01a210442928577094957a62ac8158894715e425155e7831a0732af2c5870b120e02af1c7d30f664c7c40855e1895e117aaefd21f041d57768b095dd038225742cc841d0971577629f814b0972576e2388028a44715749114f3d9e7a065c86a501585664052aecc0470096142aaebc65f2291570e310826888c3570c0df81bd02961182aeac0a901bd566e268959aaba743ac0798f56a4ab1fa492a55d191722232ae7c3b1031a0dfaae6c18d0379572e297853f08b9572648293f0ab8f0ec41f055c58c5e1172ae1c189029206eaa1cc5a128715706a9383f4ab7f0ec40de523da47a173aadec13b22ed56ee2db95b98dc62022adbc6e3093555be05f956ea5cb1fa49728822ab6b240c96e55b38db22022ad8c0cf05ca03faa19c14b286556be2a58555159d56b609d8aecab571e5c59555a98de2325a962d4b30bb614b429792c4a96716242c383b529660ed4411557d8b5e55f2ad3c65f20b156960c193c2835b0354a4c81aca9731044a5c55a3a362212aad0c79718b5567e36c82a6ab3b197c9be5165827645949e1559b80fa02ba3dbd31f0f6d52e603e94b8ab3315cc2e75597902e4a0c2e6444f889e10f42a155958c8619042a155938b42140a731c5470a9a15245684c078c46301a554caa90b99396672c87f31cc51ac617786b0a7c31f4c9f08812ab231e5c623558f8f6648ec2e6558d8f2e2b0aac5c797189d5626008827aab0f04ec5c6558589c21772ac1c28b2385560617782a6aaff09dc305557d89ce177248bc917111955ee2b185daaaeb10ac8264e7b9dfe39ec0798f70aae7105426f845eaa5313542e8548d8b4a24e48bf94fc8eff1dfc5fa53db904620943d293db252e50fe3c588048eff1dfc5515359a6b216c427386d7291a49ea987c6d722d11dfe5f7877f038e2c44987957316e249fca948bfa8eff1dfc5514aa992ca) (ReplayFast.packedGroup 6 0x19cca714d8f8a9a3ac23ffc63f0d56182a3fcc7f90ae61ffa6c3c5672485360e0c18d209b03174494981a89af315cc2be92d89ad702140bd4bd197ae2f443b68bd89acf01cc0814d63863a0dfa6afc1e503c60e0a6a7c0ad2b0534c63b0860a9a5b1ad43054d2b879248d440b4d258092586a68ed29d0f95346e313804903fd34666be83bb1c7934560cb8b109a230c8c6b34cff8eaa0c2267bc22b1771338e90b915299bf189c12d804303fd333e1278dd09997048c900963a908b21144454b658c3a2d92662c1070eaa502a65cc453012d2f7e3aa8107061100261cb800896cb1d54083858fa81607ba004cb6500120c4c2e285c71972163c2c6837e85170c741c1400980122f7c1454cb9ac6e0ee25efc2d91c1d2d9614582d900122d945ef8cb90426333a65ec13b279932e6004828b1b722f7e1088209040e19140318bdf1b1e08dc6624bdf842208ac1148e2c8b170c1490b81ee851739442e185c50516162c6f482f307b235e2360c64b0411162e1458de90b86171c1e883d901c234441678d6a851737a45ef8e550516002410885c30b8a0bcc38886c1197232f47048d950b16391c11c8e3919c5162e00482110c8a082c00e85c30b8a1c440f0858d0b1607ec147868d0d6a4a746b18d4e997b39545ef800905161b042e185c505e61c4465e8d1b2c8a347265ec00905162f7c36082cf058e36fc1ea8d5e9973002414586c10b861714179871103ce32f465c8ccb19be08bc1638dc0999700242e185c505e61c4465c82110c8a082c0318ccb045a337e1638dbc99970b1c6654cb9842232e470446c18b8617141798711042209f4140827f0d8238246ca8cb9845e08b47238dd119c51b066cc8cb91c0a1b0467b4cb9842208bc1168cb900c6082c3228cff0d82390a65cccb919be1b0601a86990c3207bc446883d0d8132f61088d251a2a08bc1168d2d1ba232f25efce550012170c2e28bdf05e61c4468c4d1d9a220f546954d199a3a34646988db3057e370a68ccd19059a0b0468d4d199a320b1c6cd4d1d84fa34746dc82cd1a4a085468a4d1d9b66382410a8d9497bf39540048d1d1b9a36741118ddb059a0afc6f08bdf1b75359e189837e9ac7163429c8d59861a1d82682c64504113356034820685170a2c2e185c72ca90a2e66a828b1c650b0e34c86be85170b0c2e185c5059e3414179828a9a0b171c68283a9075a2e02682c5c50b8e2e442e185c5074e035463842c399aa341416182b7055a36fa161cdd5058636ea682ccd5019234146ef8d591b520adc6ce4d5985920acc6ea4cd58b8a171c66a83b89a6f010404b4cd58012084469b8d631ab20b647008cd51b0e086c1198d811ba2331266ac2110426089c1148da31ba233526accd631a6e35640044d5d80c6082a6accd8307aa359c6ac8211045e08541168d5c9b0708447008d831b9a194c10a822d1c5a36726b1cd3700120f441e98d631ab20844109822b045235767168d5c9c73018c1034d378b1e163469b8e3906260e0a71cc0091c720a3c707c2111bd2383c1198235043633a47268dd11b7138e669b858f0b1a592c6a04d3780120a1c13e8d371b7235041958de91c1e084411982351c5b33a4031820b0c8a39326e8c0631b5b19141054d419cb2389269bce251bd2086c72c832b1c1d2d9669b82a117be377c5b24d378b861714b2891a116cb2d9469b8d81045636b269bc21f0426363a5b2cd831bb608646ce40098012170c2e38b652ca9333e6c082b51b2900267288397001202ec0f8958105de0d4c14f8e3923da34dc66782bb1cbd333e6cc963b111222d46e88d4101ce333a6a0c3bb0716065c6b18d4102ce38b28f6c0b323d9591e5e583ad16c12d962e185c701a6033c5b25645858a0b0c698563787a635f28f6c5c30b8e58dcb2282649c5b17042e381cc9a0b34147164e39aca2377c1334d059a0a0ae471c4d059a0a3752716cd311c5a0adc6f04e519c7a35f262ec54f18b938f62e085c703a1353e105801d0c1534863e98b729a170ee41bf4d0585760ad469596371b5133c61238ba180c6192c10545298eaa0c1a004c39700110a2e3888e5e8013342c8f680092c9200bc0f48885111e14a414585c30b8a2e843578ddf0e2a18dc6dc8ceb80b6080a664c79720a92e868f68e5e85170b641454009a3da342c16c852900120a2e1508e550b86171414591a11742346c1548d1897430ab4b23428b9b860ab46984009a3da342c004828b1a0a32e42e185c50b8e468467882b319d602ccb224009a3da342c16c96490a52170c2e082a7015a353c442888f114200246718e512cb234c45d087170e4e1ca47238e3d08a613aa5d0c2b31b660b642e185c7019e034c5b2824f0e962e82004c0ad0b86171c6ef800919920acc0708cbc80131abc2e185c50e2a18dc6ef96591b720acc1588d2b06da34841018009060959662e185c72c89595e2e185c50e2147b6b2b8d0a9a9f075c0f681e903d647b401c86130c32353ab2bc5c30b8e0aecb2a4e558b86171c0704dc78c7219a26a7cd4f1c85342e6f48dc704fe342a6e3cde91caa38cc2e185c50b8e595c17983d501c235e46e382c71a6d595e2e285c70771593603180289cab14a42c7858d074a0e0472a85c30b8a171cb268b61170a2e4437d83a91bc22e045ef8ddf06a6099ab26c5c30b8a171c1d68c3d01aa593272ac5c50502)))) (q (q (ReplayFast.packedGroup 6 0xd242d98b232e06241496995e90226488c58e84cf27ed1dae53d811b8712410c1cb8aa30712410c1dd87ab0692156481e92a906ca0c9c1888323023604541089061206a401c182876b19c55cae30981eeae530ee4822571b8b5e139c2ec536ba6d65c6a9c9ca1d14424e4cb305727872e2ffa2f2c3090bca07bab92ca7903e229dab91c0e11ef95c86378883eae3f187c0f756df8f265b7ab8dd71b2db70d24b6d571d80d2036ab8dd39714f5220644081a6ae332e6438284e10b0a161c25b97058a7a20829cbc3892df14aa69cb92a92e095c1e480970706f95c5e2a89702ae0b060c1c49704ae2b169c999532587124c92b89c5310b395c46239859cae1f0d248b2526d92ce49b2ab1c5af09b2558ca11554589a20b84aa25393a3ce4e4ab86c4d90bb15c2e2b385d8ae13101c71e54aba9562412b83c5750b9d5c162d5819cae07168c2e757018b46563e2a8958e907f1cc441f84a8adff0e9c171932ea6d716bc9964953a6d6254aa49c51929255bf61d381a8adf740cc7548229200d1ee632f855511fa1ee428f92fcadf3060c95b56f783060e9c0d356f585d20f2a9a6c34926995bce1a48ac0ade30d1ca7951e98cbe47a2b77c3592d455bb67a48edd01ce3ee2b75c137231559161a38bc2ab8b033c1d69644a9cb15ac048835903e2539481c834129b257129fdc55527f55ba63c5877d0c155b9e2b184dd0bad4fee27f88ef230a46744a493faadcb19843d856e385c203fab70d18f0b394eee17093baadbf1b9c41351ff8ab647fab6ec563082a137422c56db827648da8f8c3ed23e1530e42880fe8f7323f49d687b9298610bab6cc65304d556168d380fe997b32f446cc8d910d52e6638284e12b0a2e642eb56d7a52e2082b6ac6f11fb948663b18e3c82b7156403e865f02b648643d856d38756313a5f2c2db05c62f92b68c3410c5240e2b67c76d0ff55b361dc8380ad971e9c41456c9875a50c291bc2e1246d4f0e8d29281278556ce3ee95b2ad8f164425f56c5841e106c32584bead87487c10556c18bea17f434656bf8bfa181c3d4961aad7b17d42fe868aad7709948f2826e9c0317f41f6860307de3802b5cc5f70bfe1a329a3c54b268d5ade05496b580be036a54cc07f15315ace1a982ef07c95ac63309058ad5f4a0440b56ad8cca5aae03f8ef2ad53026c75456a780f632f2b52c4530d255a8e0f88340ad4302a406d569fa98e0224137537d8cbe4df2a3ac13b28e95a763af87a8ad37081c104806d243d44de20c9136ad33077c0f1829ead2f197c89d515f84de0994322915eacbf0eccb2f85daad2b2ae41a58bc0ad270db4150537d85ca4df28f4c66117b525868f48960ad2307c4ac053338a964cca256c4ad0b3957ee75495fb20655a3e17983e4ad1b1fcc8a3568b81a21292b44c05f01255a1e2f886010f215a1620a84beacb7099cb2d826ead071d8ca0b48138f2e0eb4409568184ea0e02ab9c0db00be55cab3fc34307b959f620e84beacf70f4c82156798fba2022b3bc2dd13e559d61d9916cace709bca63803f2b01531ea63826eace301f4618566f80fa30bab36c2f307b959ae6dc81f1298f531c04a5669846a08e4080566787660f7ab32c3b307b9598e3cb8c54acc328745108028acbf14b4a4d523d8f2e48f2b2ec2ef07b5596e031820eacb3077c19b48139af2204ab2ac57d03514eee1d493bb2861594617187970dde0ea46955649801e004406d526b8ac613749355237819e0e9c91b81aaaad354ec2b184dd082a115c22f80452ad14f0ea31857d278559168d29281035215f4a314cbd8ab232f2b1bc7971845587e6ee8e410e42393ab0dc3ed09ea150ab0cc30b0223050c08856118a4e14d40bc54fb8a5a53eab06c14700e1582e02f803f012d578e4d089a30051576e4cc8997005117b618488350bd91ec63d885170f7156be4dc89bd0051560e4e689cf0051558e29585d8aa6b1e5caf1538f8ab24e3a9fcc54f27f14ade1d392b69b730d4c6dc54fd8082587aa4ec39d2c31505e2d09416a5cb0edc97251878a8e461a41dc55f293913c62d294fc821313c4084475989e220ea277c4ef0eb125360c1894c9cb3171472c5519873e390a283c62f0a0d485631f9214a9c716bcb065459828a5842a1ac5592b5d252e2b2939c83db17144a541d783ae07b2490c037124123ae2de88eaa817151c2d09434a2ff05148bf4d9b8ab6366a9e6c5672c154b160e392c4a74f16c4a2853118fc64a4e1cc9308a5130c3494452438b564c4290bc6ed09462052900c7d307562dca8f6c4bd09761074aed51e9926e1cca8d0c1c923d545fe0e192e2a2731e9c3d292c1252e209289bc4f323d140e61a083370eba1e42758c18d0b8e1f8c2db859c9cbf01f4a2c4e5989ea0fb42b687a10a85391e81c83bd077e4092721c783100938f62ad85ad255d38ce1ce83e49c5b16bc2ed4e0f87d638262b095189c0b44dc872871d2271380638684be9bc3094c0ff4dc18b362022603c6f10df629c2489cc071b82244c83582291d79377e29181a69bb70bd41f24dd586e616726e6c4db07d60fbca9a4dc38db20e8c4024dc1980e3b548388217212536fe1f583ed2ac536f62d0917f2a9d36ee12a8d1a9b7307c4177826e9b671e0c2b6835d273936a61a495e89b470e5c6cec1f10671235e26293a711ae1cca6cdc5ad0a15141e283840c9b2b) (q (ReplayFast.packedGroup 6 0x5442bbdc8df234a5deabf5c2e72aad52ae43f94ab11c61454254572f8ba2174c2b8972eae27168c2e854cd81a2469446f9713074a209c37394cca31b1e142af918cafd30e5493e55938a8e564abcbc5472f2d422684b9088a5db155c97649df87da277a055c4f301554bce2aa92f2a8bb1524a2e52018b464802292c4c70a4953fe2aa94fea4bb153492e489383b6224abf3c5a3128957fe2a784d101a257fabf2c46b0d695f8e3c08508af9b1fcc76d5655920258961d69654a58f14ac9635465a8ca03fa8b4c4690fc6357c8b45465817651929e1c64b243945a636b84db278645a4405862f2c4959568d296552f995f861d58c46ae3b02ccb8e572f8a325cbab2ac0cf2ca95f7e2ba85d0ae5f0344b9784a6afbb092417f55ff882257fabedc4cb2e2514760d481ab0afa1472a43c4d1290d5f6626585d12e262402bebc6db09ca1262beac6d30ea55f4e03e8eeeafa3365413553ffa7fe22f24b2c96511755f3e8d29281102a205c2be8ddeaf9b4a048d283ad0a3a5542be5c7a30f995f2603f86631de55f1e48085d0ab731f8cadc57c59b2a09ba5edc07d17b55f0e33887ccaf831fac3f68d95231e1e8c3e557bf8fa61ff2bdecf0b01e63ec2b14c3ad2c515eee2e287e92ab2126424a862b25f14fae1a193ea8ee724fc3b95217902e147c90b57b98ec62552b14c7d32c52514c4b78519255a5c0aa29d62912de0354a2954d7a9ae1292bdbc41b097159f6234967caf6b157c95e57b38c5e124a9e1c7ed0dfe4f0ab89c8df234a03440d581a90a42506ab83c35707b94f0e2e1846909b65c4ca114d799af204ec2a8879727865c1abc7c3592f1d5ec606796e2af5319e4bd457af8ad6572c0bd57ada9b209babd5c2dd02015ea6336860aadff04ecb7f57a788da02e2aacc4f52ab15e9636d8498adcb0d1cb7257a389aa174a6b3c0bb1acd5abeb57890098c3134426a8c60af43126c24b846909d554069d688fd0ac25402bcfc4ef281959660f29658af3b021c8c5579b88d212eabccc6e31015233e43088ceaf2f168427f579585da2fe2bc9c4d5099630dabc8c46909b61262bc7c09123155e36039817aaabb11a4aae55ef89e6170c23484db0e0657ba99fc5c3267d5e2e204850aa2d3170c23484db0e0645a436986c725f15e261799664af0f0eb4a02578581361a4c4895783a2321fcc89f57818a7a01c2bbfc8cb12355df63c98822aef70344a665779869653caa2dc07d28b5519623484d72ee212643739464aeef033c37894cda99a14842545775819e397abb9c76d0f5d5dc623484d72a095b8603e8100abff21fc8d288e3120257fc25256258b861c0c97c42d583520b5444f887eabdf5894b7052f98c16463c97c55118aea1732a69c0d129a552ae43f91a511c62404b0050a788d2136caa6507f898652acaf74eed9dda41fc10b90a68b031694a888580a6474c8c28153f786b24fda97ac535028e4bd2bb7c41b0a855db6aca868caed71f7493d5769823a140abb3c78d29455a8e1d196a2a27344e4411576588121442a64c79329915d8e803821320315d861d38880aeaf5d5c81e575f8c3207aabaec3491575141e0278506aeab133cbaa575b869229ea4b3c967078d5d6626785d2aeaf40cc1e19042aeab2404a43531b91424c6a494c8b512514ef632f93bcaea7199482c550faa1e230aba8c2bf20415d3e7549007042e4062ac2c1272b0956662a89598a71b4e3495d55999176230c94092ad2b315d361ac826aae9722f44399376ae9326543985747877a0f048135745819245caba1c66105d21cc2ba0ce47207d4d063c69340adef04ecb7b573fa33a241ab9ec1971e4d5cee1cb8beeae7304c49115737875a06a2b9ac82125124a5ab99c0d52e415cc60238134ae5f239c44181a4ae5b16cc2ce56f3ade62542b94d31d0a854986a1892612e295bce9569716a2cf04ec8b381a4a40f01ac90352d98b464b62b0cc05f005155c62a5957092c325843fc55e982762b02accd59928c556160c79618a9eb0e5c5dc548d868e2f229a6d4f509294a8e9a6811725465bcc2b38b2903060b841d3971b18a6033c0d4887f126e4f4c2d78c2f0bb2197c26984d90e621bc461d53f7811604b40ba52a3a69a4a8c0c1948d27ee55161d383c911764694a8d53f7822e4fdc2b38d19034635ec81e85df06b21384b4d80e129bb40641598f7ca91b060c08b82e1158204ec1d3932ea7ef0b8c629536b808204d249fc8fb127d4d369a6811718994d369518939266724048d2932583064c561d3951aa553047c56052a3822e2ca291bc4d1020140d6ac281a899c7203c1d59728822f4e5c08b936b1645045e08b93970aa25c0c48191850b46338c089813126662c82671c5512e06243442d8ce306860d1c0ba807315fe5374aa28b1c99c7338c2a89703120a23f4590876d292648da671c5512e0624048d2856119c60d0c0bc8137074e4a8a671c5512e06243446283a726291dae34e86be82370b840804117a6d6046c0c18389022e4d3455d4117823616ac1c48183022e1544b81948d120624340898873118a067c05d811f264a0d0c8a78aa3072e0bc40f89027053e0cdc1e0836d207d047e1d3939a82375b6c53d41178f560eec9b5811b0eda41843b58349264240f408f811706ca0c5c1958211206a401c0f4888511420c1208dc11b0ed62c9459085590276) (ReplayFast.packedGroup 6 0x4eb448091a50232461c01d84ed0b7e053c50f8a1b31aa07441dd839131b630ac26892f308462f141a688f5010a022c45781412cc2027c41b58db8a5a15041a1817b2b0a2874510968117f1635ec6b8b8ab1b32fe43668804b1af1e846288551164a5fbc48091a5164a060cc3f93151839635659281832a370e94a8d58d3819203eac68c3a9285d633e0ab850300fa1d8c8fe8c2ab19b57b461b58cb85c20f2ac64c6fb186d631e09b978cb18b4c0c5e254f18b6e1b8ca7855b78b6e56dac61c4af0e210b5606782d4837f05140df576d8c4e5db2c60c543088205f2bfac6112fe941a60c687e9076e0e0229bc5370a5614fc298959504c211043474eedb18241a41128eecb183079c1188eecb17f060c06891669f8f3f1c7e558bd9df645242159134b1771e5c40b58b98a7a14ac1ae87cc9f8f3a142158fc6b16f42a41668fd0ad97082436096cab16b16cc1fd8492b167447c85d98b185824292c57c3ad25f605fca8f518986b202448c458ad8286049cc2d58ab853e2fba463c8c70b9d62a63b192ccb14f0e7c3c693fd1c7a120440253a38cc24e8a946d28d25b962960738156b147142427552cd87324b32c50c1e503c60e12c4fc26102e962760a281b8ae43034cb904c8385ca320ac4dc03f02ed626605a80deb12f1fcc39958959e36039c74b51b9a3720302c49c147238962461119098b11f050c97a44ad836e12b2c46c12d00a5622e1d581830fa60e2493892398a4648e2b53c66106965a9a948c65306864a42accd599078d10ee3209595087610342af8692b113440c83d82152149621e0c581b8ad1b5a348a5588581365d3ac41d1210f5a446ac40d631100961fe1d980a4abe70bbc6dc826700c657cab40c087011a50fe01491e72d011b46368943eb0fb1bfca8241ad8822131c0d6587b899a5deac3cc5b70dc6528a8e3c56d0f4205142e381c5265a160c2c385890a86539c8e381b891470714c24458b8ada0d8ca964163836a0382002c17102c6150a001c005113209cc001800b0b1500168d888a3000961de0b59876a3f300bc67591f922a561de020825d2d1161d630c962aab7f071cadf547b8df6034ca3d8810b0371bb4c0d9490af5b022c09681f52f595c362d7970cb0e709d40145871875a51826bcc3ad1af10e861d0966cb0df1f4c600586d87a244429b0c56d26c1543e1db93ec9c871b6472154618aa2518249fd50f078d1dd61d487d30b46154cbd985cf26022404481879d0f364a0493488150ffa1fec37a8615127e1dd2c35c763127922061d38880b0d303540e88f7cb0cf1a143e2488183060e244405865838a4f42c31d4550c1557b626c979aab3b0b8cace41bf838a159caf681beb0c30d24b28406f80de082ac2fc7a1293d61763d097f6abdb57b40dd585b86ba4a52c2cc6ef2f9d5d662a784cf0e6624ec9569758b0af051c0439188af671e5c1a49270a6b3139c36b85b1101220149ac85972f6561562d886d930a71f8c1cd8808b0a314d4293915ab09f1b4c305507f8a9e104483f57478f0e18843e3574181860314014553387d254ca723d7411c8e5d1c81b4d2d8f42209a2c7c5e30bd2163a5edc64523912b3e27a84f70b22164c6964a99953201ec5ed4a9995322b3ac26c6250819612e21483f4b093159c2ef494389fa0fdc4a187748bcb22648d888a30bc9611e05198458d3e09cac1dc20d041601b42a151b3a36607ba80ac44d30753dc67b8902f202a3dea7b8cf7105760b348044f719ee20ad47b65843850e337ac20c0170022024ac1fc71d0585233e01d88ceb07b1c6c161417382e6115404d43cda08641141e69032b0771894348530b8aae4c2ac1cc56b23e200a40438458ad5301f4b54583780be5752c1ac1890371530e068977b298560ce0e4932caa1b05e4a868174919f049446783f8b063041c091582f9dce10ac889582d8032007c06f582b8e421c9c8a658298dda6022a20c18328821742c13c551288536060c18d8085ab060c1d682d4b04b584c07f58238fd24cfc2348533093212bc4135821876e0634a4d916d0a8223840e0523b8aa2197c2e5923b0f5d57b60be817900be0104af6581f8f5a3982c0ed81d21e61c7c875581d8e461c8489d581ba62612a2c0cc60d0c7610b43928668b02f132cb89581580be025400880deb027146429084349ac706343f492bf11c20e02197c32f1ac56046af98ead02960702c07c5570a42054421a534b8ac24d2ac06c1c90efd09e613c860a9ae335bc6b8859c92cb1f4c1d58183071222041e3852312c9602e2a885d2b013237c9409484b00f169c1c497ecb00b15641a487b28d4f1aa43538380897712dc25d841d01b5600e00b820ab00315b43e457ff845658aa83bd06f20ee087c83352a78fba4a9a721c3a31c85534e46f91a529a548be26b922ea8cb45cc06482ed28c95ff61d49404aff707140a2942c9cbf134c72f57df8d1249ae048926aadc31344b7054858952129c28f94849a571bec1d482e11a555cbe265977b12025f7cb9744ab835606a429085230af615f4255931310315fe64809510837f05140e281beafef1fa441057f588560fd26edc23f040d0d7e1af8dda98bf318462f84d318f54b2e2da8781259553de3d094f6afe70bb49b69528afe31aa48fd5165823a4592bf7c5a50b9d5fb608e91248a3b0eac94091a50a3954460d581a90a32))) (q (ReplayFast.packedGroup 6 0x6a443f888311c625c45fc987909c613643c18c2b186e3144208968b0af2518a933d8d90afe31242b3851d09820eec1a68c55028a0714bfd80c9318654249338c36aa1315fc62484d90a39499e37d9809205e214417f810106b254222bfc51d098263641a68c55164a16942e88903121a4614462885b0afe032417083a9078e03fcc6f8bf88b0315b41ae817a8aff16045c592671e4615faaf9d87917f1499e0a294468aff0d3462a8b2531b2314c1c485a50a3a13042e8890324d248c43b18901250215fca30942f18a245c63c998009e472fe46b5c5b72be516061a68c5531b22c942d2851d098217444819185120246942e483bb03460eac0c197db034e0744be79201186e04dc28c86e718a614341cc8c410afe160408981790a5653822c0cb2531b20d3462a81832402314c2d292670b0214043b180bb07e253c45fc457fb1b22c942d2851d0982174448688c506860d648b883c88a3b63641dd834d18aa2c9450e8a210afe31242d28d6b171607441d581832fb22dcc9008c370fa2314cac2850d188245644808903234a1474be79185034e032437398db026e512425e91ed1e4614ac096989aa89351242688c2a9ad762dc6b58b2531b215fc624834d18aa0b841d498c909a230acbb898cd117624041e3915907123104bf18c52b19b1b9cc6c834d18aa0ea41ae9281102a205c3e9879318a61e0cc0058c9b1b20d3462a83a905c262dc6b5835d0ada0514592857f1892169450e8a210ba22404481890d25024614462885b078e0e2462995850a1a1f8c620854731b6637408180c900e605ec089812d12ae47b42be86e7102962de592857f18920d3462a85a5186e5e4c2e889012b331bec97ac0d330114ace8b881009ad72c94c6c857f18920d3462a8c51127224049408d6b075262ea6b5c34d18aa35acc64517185ce2f126b5c6e70afe31246b584bd22e2106c20e8c2b041e1344c5b4d6b964a15fc624834d18aa63646289585127224344628145143a288406c80d705c200a41d493512b324d4c0968bc5070e0d0c9fb978f036a30ac2688ece8aff63641a68c55164a61240e28b8b0756060c2d78d6b0afe4694be781a90dce032406898cc8aff2c940c198d9069a31541d585bd117621c44ac83c705b20b9cbca8bc503e24acc62985ab0fa62534c7097bf0ec602ec07486b7269612640d48c4108c6220c276857ea5672c9428686e30746310415385a9256535ae2b398490b5e63641a68c55038a2e2c1d58b251a322874510838918a62fe49d3850d0fc65614371987918a231043b196630a9616a4b1288bb128e23a49a887b309fe140c5e2834307e2044c24b80c501864bd46b59660b1c3060c1d58389033e21c48d292812a3e148ca1758d9983a108c62485138b5e60ca211cc1d0846144ab42c08b02f5144e59285a50a2557161f897a08a27144c61595c51289578606797368a27144c59285a528921734ae2c901069a31548bf9625171523d63c4934a8a2723d459285a52bc20d3462a85bd0a32144c28b854f0aa2151c6158c5118825124bf18c530fa621742e88463120245fc8d292811716532c4088c370dce5a12a24d1732f2523d68bf8b8b120621ec59285a5069a31542e78519075a547a211cc1d164a1694af0834d18aa108c62987d322fe55845c5442391ea314421192cb188123d659285a5069a31542a885cf11ea2402211c355084523d6ae2944888472c94af085470192169447a83a522fe108c5c555e1964a060ca24d17f171523d659288f50302060ca2c8b8a91eb151c59280c90b4a0d3462a839f07be070c5c583ad084751240d4434d869a108c8bf8c1c88470d340a288f5189206341db949f038214b43d080c918a2578461584d105c22c9449c890d10b6231448191850aa21694c6e8101017601cc5fc98df07965e3421181131882502c1cb97150a060fc4629876329e1578659288f518920d34a4f87a118a224e448288fd0aa21e943d38793143a288417095e1178a0d1c9b687b3070e0e243b198d918a557861708b2511ea31241a6949f0f42314449c890d118a05141db818d038245b43d287a70a7a14b43f48a1d14420244af09069070a0e1c1e583430636462aaf0c6af232654ecaf0536d92720d1c9b658df964a0e240cb8c5330f214343b1959318816376c1285d0af1b0f2c08083432f19636e05d8bf90dc60e8c2db84971016635e1f887632f2d635606480e903820e941e348f5b0ca0d361a68c4911ea314cc6a8bf8af634c548d397b0b1ab16c4af9c6e330a523d65c588f5069a31240e48355115f0e44b33434d869a4954457550183e257ca457cc1d164a2e2c0c188af18a636cc62892f3927245d648091a5262923d660e8b2507125be459248af983a2c941c496f917150d362e48b8b164a14b43c987a118a215441a68c41115e30740e88939026253ec482834311fa1ecc3b192bb0b6a4a8a457c7a118a2154429985410a5a2c940c185c5143a2884098850d06aa314c0bd9717120a16fc1c38bf90fd20eccac29681185613442d9950123c24e4c3328085178916feb8b8905275a23f4481926910e62c942d2819f01762fe495e9223073a1d8c61587f909a24bcc35b96911789108e1a19174869b14b42a087a118a215445928b8b0b92635c629876d2872044c3c99717120a23f4ab8834302f653ec3d795850fd2) (q (ReplayFast.packedGroup 6 0x287c50d95b50b5221cc8c2819b0a0206140c3861b2ad9054608484c102563104353876302a230743ac8c53118e31242d881c70bb9231e26084d12f2630ac23495050b6e06341d887e3072a0e0440586e311c11d66260834d157a1534592811d0ec61db4628835710aa31242688759185631542b4939c90ab15940e385de8eb31f4c260834d157a1344bc99703185611a448089052a0a4a0496986e72879054608484c1069a2af40958c410a9a2c9408e85a90ec60544629876d18a21d6462484d12e0630ac463890306860d1442a8bc518aa1e848fe4759964a0d3455e811d0eb20554433885530be31523acc34d157a1534592811d0686252c62a885510ce1d640ab4855964a0e241a68abd0a9a04742d48873230a49a40cc85012f7e02ec1f886b7092d1d66291896931a105461dd8109164a0d3455e812b1882047435398a918920754bc980d701b211a475884f91a723304020966082131a9c0958c41021231240a88759183a1d8c9668c530eda31445fc8397164a032462092cd18a60e241a68abd023a21545928389069a2af4620811d06860d143e38bc50d123fd47738957ac4651ca42ac34d157a0554881886b06b6215c95947598ec6071c3ac930718a51d663b694c118a105460848c49025631043b1834d157a01f403d8c2b178a158c0a88c1d06a62354629876d25ce31420a8c34d157a01f4615807500e60424624812b18821534592811d0b521a9c0648763143e286c3ac815110a2214c42a88df230a4b4c280895707e2186c29081392dba55bc61b941b03351d661a68abd00fa30ac03a807900e61534592811d0b521d8c50f8a1b10e221d446f92d311da255c280852102724e4a0a8c34d157a01d403e8079025631042a68b25023a16a435380c90ec6287c50d815112ae219443391852dc6140430d83f52ade23240c2905b0eb105461a68abd00fa30ac03a807900e60424624812b18821534592811d0b521a9c0648763143e286c290813902a22aa447388f30a024e4e1f8861b2dba30dc25284672ad92aa659288c52dc603cc5fc83cb071261e46294957869a2af403d8bc500fa30ac592811d1b524c14628834325cd04261a68abd025631042a68b25023a1a9c0648a1f1436553ca058905121a186c42d8957017602fc5fc8aa9183a046c03e807507ea55bc46481850272042482dc8a10a512aa6592834d157a553c486885b120a4b4c4809281023a502c1f8854d0b521d8c1c994f118a61db4628835724ae31543e9905b02ae04042918aa90572204282dc34d157a01cc03e807b318a30aa4abc0fd12ae01e403e8075030a061cab6412b8d4e03243b18b25069a2af40958c490aa6416c912c4d12a11416e9f88905121a4eb4969885b09f61d8c592834d157a287c50d85090afe30ac089807d01fa05540ab80bf017a148409c813d301e0034218860f11a60fe22bfc763069a2af428485b32f6a30ac628807d28d104ae3538763143a28842ad8e3d23fe013c095857f183a071c96288d52352315462987f325c650ccc6180d7186e1bec240905a8aff15fc59248dd81b24d0a46ac1c724b104ae1a68abd0ec61424615807d17f21a9c0958c1d038e0e4c8d48e9b09b26052095c5c70b5a1d8c71e91ff031a0d3455e8509185601f4b848bf9009e044c2ad84f30d4e287451088dd18a223541a18345178a04ac0f88da32f820c342ce939308d6017c03497d091ab0d3455e807d11a94806263945e91bb1d8c8ff8113069a2af41a488d582aa4b4c45f98ca8d4f1d8c3538819240121be4378154903347fc0898e3d07e216b4592834d157a2874510818d2b7e307491295ed26ee1424ae58c2b186e155c03e84c7082210c446a88dd25022104af98157288a148c1d283b718aa1bec40c55ed964a0e249888c52a44b063471e83f1143a28849128c372b9716b427997092bda4cfc8cb8649231d489643a93ad069a2af42848c2b0aae01f42639224a4031a9c2d786a71882480460e87632b9631442b2834d157a171c50e8a212d160d0c1a287c90f8e2f14299879f0cfe3654235818d2f821672b45c5650bae1304592834d157a04748b58c2b00fa0554435885709b230dc069811aab971a9c62087630eda4b3462952018ec6071c900919918a21db46299259073e14bc403859b037148060e387630b1216c40dc8c530eda31441ab92408d4f1d8c592834d157a31242d285532892173448292d32402310408e940b07e2572c1d886a7288a04dc9828157068601cc03e807b18562f149818c510eda16dc62955cb98925124592834d157a04742d285530b9a24149698903230a30740ea942d026e15049828da906860d1462898cf17891a9ea248c41031a2c941a68abd023a502c1f885a50aa6173448292d30ec6287451083b1288a04dc9828157068601cc03e807b18562f1498195cb18a219d4340876d231e314c1c8880b06fe1a9c186953aa8d351a4089815502ae1eb4c0752018ec60d3455e8c490aa6512459285a50b9a24149699201183a0ec4a2285b32be704dc297834d157a4aec089815700fa54262848c2aa4cf16d42ce520198925124592834d157a16942a985cd121a23143b183bb03aa06340de82e1074a2c941e3857f871257cc629451d830648021a6d8d905c215fc624851d31b20d3462a8b2524ce2e2c1d5896518a6033c59281830982) (ReplayFast.packedGroup 6 0x2244a48b251e46314c1a68abd12a24ab496e8c49230a054426093310aff4ff462045118b525da2044c15109820424592834d157a15fc2df8c510ab202246248819188216a408e927f2ed22e2c47488f3250221043ac8c1d038e4b1462a96630f660d0c1a58bc510aa314c2d8851090ab0e1ca188bf9074a597240cc57f0b7e2064044c34d157a31442ac8151098204245928a1d14421694a2484d12f264b746158469082a5dc448191852ed231042ae85b307f6488cc5a922f08b2125490a808901524d0a2dfc15102120d3455e8b25086a31242d2855325ba240c8c2976918821e24912443582a21304084834d157a2c949d38c53071210d460e457f82a213040848b25069a2af42df8c490afe307442a8c410b5204742a697691b1e23cc476857d1082257c3ac87fb18a24e9c62948558b7e2066624815109824ff23acc349292636a22dfc15102122c941a68abd0b4a154c26892dd1856240c43991852ed23104912922326f216fa2bfc151098204241a68abd164a15fc21a8c508aff05442608109164a0d3455e855927fa1444620859f0b625da46c78c530a0b23b42be9424886b21549fe8b8b24fe3102218d37302a905462828c1d02a204241a68abd22d630ac2ab807d0eb231042ad94e3186e10442bf8c51069210d498581550226366c1f88431233a253ca4944358a0a30741a68abd069230ac208807d0aae0544592886b25a6467445f8431086a4dc41f88653178a366c71e832d02660cd43c694c718a60b64353c389079515fe0a8916b18561d64620855b29c630dc208834d157a01f42d7857f0aae1e2455492af02260fc4437457f8eb231040a885af231a156ca718c3709e61a9c1a68abd22d630ac03e857f0a0a30742e08109143a28841a28bc510761e243cf87a10f46206462a860b035e1ab4c0a86fb1df11d661a68abd02a245ac615807d0aae16bc2828c1d02122c942d4811d2ed2497447788f311da14848ce884112be10d40aa865306860d24628856502ba1f3462987a1127a3152353c34d157a05448b58c2b00fa155c2d78505183a042459291eb0bb631042b285a9023a5da462888f3069221040aa457f8a0a0544084834d157a2c945c581cb24fe47ac620451182120d3455e8b2527fa177462081c724fe2e2a282c151164a0d3455e81090a0a2e2c93f8c410ab604ec2bf86a70a2221f49d692d302ae044c6cd922307e230ac218841129c630da353c34d0eb22af22bfc34d157a155c3534511964a0d34a5f8abc8a0b05440848b25069a2af40e392e30a5e04dc46a8c530b561414620811d24ba01f49e98c2a8a0b054496281c7076206340de91a918aa0d3455e93d309b230ac61b807d302a630c37d8ea482a3231c084834d157a2c9462485a50aa64fc448191852ed231042d9890d10b624149d6850502a2142450d8c2b0226065c03e8aa90a22040c62883f108120b6421884370a42194c33280af178a0d0c46e41518a0a0e1c463857f0b8e04241a68abd164a31242d2855327e2240c8c29769188216cc279890111be1e243c68bf9031a0ec40a887e9267e16741bf8c3708c60c8491180d3230630aa50dc8c70afe04241a68abd164a31242d2855327e2240c8c29769188216cc48292d3275a21cc50f8a1b0a1257cc615807d02ae05542908139027a603c1a184310ca618441f892af0a22157c0998c5106962f1477280c920b6066c0c083b10381416e05f80bd105623241fc4ee5869a2af4615807d118e2c9462493f1121a216c08082d911bb59ac5fc4505918e15fc084834d157a2c9462485a50aa64fc448191852ed231042d9890525a621cc50e8a2107220ec4282811326ee16fcaf99117288a628c06b88dc8b7f04243c4878d18a2492c6294505918e31241a68abd164a4fc44818873021216942a991852ed231041c885b324d2488c5548c511dca1e34629924b0ff215f435b819f0b7e02ec28297a09dcb0d3455e8109164a31242d2855327e2240c8c297691882488c615807d0afe231c1d885b3120a4b4caf985111dca445ca228409012a0364c514aa98f125ed2463c109069a2af45928c490b4a154c9f88903230a5da462088c7072e2fe2463cc1d0b662c94463838918a62fe43719766918f0d34433c1d5208515fe1a68abd164a31249f88901234a52fc5c5415198a63124628834d157a2c949f8890324d216940848c552cc624f4a30958f183a0e941a5949d17890426592834d157a04245c5813b030605442bf807d1856219c62493f112024694a6581a52e8a30da433c34d157a15fc3acc07d0d4f45ac615457f82122e2c0a886a718820d3455e813b0ec62c942848c2b0aae1d640ab811323fe15fc62493ad2b911d660848b8b164a060c1a68abd027621948d294a48d4f2c940c1834d157a04ec2d4811d0a9a055c432886725a646944399185120a532c095850127e230dc05d83f1189211a42d784d90929054659281091716060c1a68abd02761d8c0a886a7188204742a6815710ca219c8d28873034a03ac09546a78ec6130491293fd189105465928183069a2af409d807d01ea03bc61581a510f621cc0958509188104ae2d4811d033504263b1834d157a04ac620810909820544039807900fa01ec03a80f518562f143538c530eda31441ad856927cd1a9e61584c10d4e500c62446a7869a2af42a68b25023a))))) (q (q (q (ReplayFast.packedGroup 6 0x29a43b68a7494b71db452d50d78eda4f1214ec56307d600541f783ed004616bc271849508ae116424980c72d82098414e90d693df0fac1f78a2f2b6e27bac66c3eb0f1a38f2c64c0d11fbd63162d98e0eb16f139436d98b4a78b1fec93493c4b1530fac00a83ef004616bc978916b09ce156c9a684930db6031abd5c0d32f55604e06f81c09d1f047474756278dc65462ac1c98f00fa296aa76d4ed2a3d271e1f58015004e008c00e89c72c4e560a4d3d813134e16ac2d48a5eb027168cc0958a78466088484d58138b4a1684c0958a3828a3962c4dc015004e008c00e95da89d313a46df5815aaea45ac52b55758aca4bc2536d57520b1297e1f58a6d2c4e297ac09c3eb002a009c011801d2bc6589c4d856f5868a5bd2c07c3eb2fe95fe63f19558afeb1e2471e52a3839e4a8abf6d49f27495faebfe817f26295f8e2b0850aaab3171c0c6955886f315441bc57db8b5a383ab48c39d2d215f662e085652c3555860c195609b070eb46c1458d8b2616342a153c18a9e4f02bcad8250b9937062c48dc093c71f8c4f15613ac265b82bb9c6f118e152be09d94ae87ef183c21583f6ae6715943e256f38b4a53cc2919176ad530f741f295cb836a5ad2a81c27d1bc150262a4865f2ee54d760748e66a66f0cac3e252cd82624cda964d7030a2e50ba5ccc22721352df6132940904dd255e2db933e91cb0b8caf94781874a57322dfc7e30b7d0e7e92c8bfd0b620e7c5f78b7d038a2c4417c8b9917f64e9c2b2916b0f0223944ab478193d627bc3c0495795462fc403e8b1117ea04744ab84e72f29255e7f989571db9239697882fc8f03589c3c0918d11ca1204339950291cb589c3c0918d09021f14472880297332e64772d16b17e12fe609b944497332fbc5be81c515460d245888bf917322ffc3cb9311259a5bcc5fa4b998b621f745cc8bf3098e139c9ae927b064e44225fccbf92f2a4b2477287930f2e0e949868bfe96fb494c2d88b7ca5930d244a74b7d97f657bc210932d15460d2403e96a9207a3aa412e92c8873f49640d18bfd0b624f345be957b154657bc9298bfb073e5aa403e83531d520f9413082f520b2197c044525997fa4964b9993cd2b955cce5b8925917fa072c2b3973325e20d32b99c56717de4b3c2d885d709822fec17694e322d62fcc5f884110cbe5cca5becbfd279a2df2beac39924f95bfe1a98bb8a5fb4a04bfe525997fa4bf42b39258a5fb2ff497e95ef0842494cabe808915462fec32f807d2d524164754839f06a609841f252fdabde494c5f7957d16e22a8c0448cbd17f547c60c196fea33b117c22d83ff23e1128e20884c50dda128ca3b494f80fa197c26992fd129e25448ce886d1b51572e0e598a72b955f4610a90ceaf6b05fcaf0579389a65672bb4c71121f15d9e28888190ee7186c3b9559d87525672b87d8c320bd5bce3b185a9023a4d1ab71c599092549de0e391ea985730ac93b56dd82622aa2b00c4cd2c015abe397968b8fb21f6ca7556638f1247fa90bd28111be1bb42669216acbb0e245fe5601875612aaaffc2ed25620f1c1a183a5037d12ae3768c1d01a212aaaf9d327102934ae1a48c5291ef1e5c69547678ede1d9c47b55efa7a62fc2af6c6ef28f14e4e08e88eaa5d34ba492c4b7d838e4e4c5be549988221bb406894992995572e0e583bb0efd4bae2ab92eaab930e9cc03530b874e45922ddc0d1098e104409d85bb261552be2ab807d295d56d61a49164aadb16a49a754838a7a1e7ca41530f8b6e4c3aaa0c4db092d140e2d38502aa4f40441178ffaaa130344aff97db2ff153c63d1866b0f9952fe3d1879f0ea654e43a84eaf9d963ae41098eaea94b00c4bfa54858dfa1ad2a2fd821073241a2a24c6792fa94e9600e8027029a586a254c07d0822034c2638101274a12a2a1ed09f04564232281c5490a0550de0d28901284b14642e650b58f4234b4aa088229f57423c7d582bf2169506e2e286c12d36164ca735317a98a4c5c2d6877ea2cb060c2a69164a80716ccaf753e784121b043268826a7c3188c3c885fb0d214e4e1dd93110efd4de62a9807b05ba132c069810110a2215c46f89072c014dce27393fca68716a4bf641ad830606b2990c1cb23d500b60a9802d01054c1e15f8ffaa5ef53ecb1c52e7844a40321fbc03b07ed4ace02d863b044a080a0b2c06102ca024a92ec24925ed491e46988470105489627e904c9bc3010c6f0505ba0c241643d6903c9e47108404a4cbd827615641a4865f09a601f465e930a9df30e9cb874ee580fa0d24269865f079222fc9d692d31b53604c9854c53823a4c82628c7d1248d3126b79957092cf060c1c485a512cd31068da850e986f07148f54c2b87565f3a60ec88312e221fc47180d10dda52125e2d5e1171705fc97d4b25aa4e075a55ed0091ffe085c74b46eb80d2037a03cc0790dd528860ea81d1028a511250fd4330a85257e2b6895e943b104426384a894371beca1b495f86c605f2476d6132fd52376b0985d091ab00a427c93d8918f152c437c76d0f2e4f8242ac71d0e4e391240cc11d0a0116fe2da84f30f02589c23c88028aff0eac9cd4435ad5e4b721bcc76d28710dde3d0949a82a304ec0c183ab06f904261bb8378811305442608109164a0d3455e80891292254493492ad25ba31247918c530b5616fc62884350ff615f46c7857e8b7f) (q (ReplayFast.packedGroup 6 0x8c00e80dd319d1516603972e8827169406a83a71b01009e20998e5031a008c00e8545004e28122a2c0df2b7d009e0d698e50ade15140c68c51004d1ac66cd832d1c791516c72854509d31504a4f4027930228bc51b83490ab20fac00a802700460074aed8d2b09d248645084545b1ca008c00e8545076e037ca2245d5869226022a2d8e50a8a17549718a048bab071c5024545835a1eacc7285c72d7e156c2b185450baa15bc00a801d012a0eecc72818d18a206b452a86070f5617d43c88a0907d6180c2fe87150df63bec8a89141226a10a451d4545835a1eacc7285c72d7e156c2a2818d18a215bc8ae83a5145e28444c08a37069221ba2b7d8e50b8e06b43d581450ade104c2b396be8827104c50c456f93466392209d8e5082645fc4bc81ad0b92171c3d58a09004600741d886b10ade037ca228975140e15046648989035a5fb4adb497592ea1ac61d8818d12f2171c0d68a0907d6008c00e80df288a14bc2d99559255e142c3f487630d62261cac69055132125e64bc87630a1225e40d6898914221db4517497992ea26040d6855d076206342e3850924461ac61c887ab02260c84196833506f60dfc3f496bf026e26642a8802325ba45dc4828a37069623f4969879713ae055c3d786b100e64fd24bac1ad1302154450889990de70474a1c4413b1ca06b42e387ab1412270c20986f314a626c44c28975133a4b7448092810df62922379c5c9138606b4209897512f229d44d98389127224344628a7113220d241e283a50de614bc0ea915c8de726cc49c897514ea0e2448192690b461bca538c1ad0b8e1eac4d8c1450ac25afa4bcc41312ea06b4504897912025c5c49c89b092f34a044ad8a2e92eb16d4bfc4413835a25e420986070f5617d4bfc8791138629c45208a4f0eda25d2538c1ad0f2e28245388dbd136129c60d68a5b875251824bcc4132ab21f440d697f91386294c53a95b712f226ca4baca090c0617f44ba44138b3e270c0c681ad0f56282400a86030c0e009c01185fd0bea00744c48791082629c46df89b114b6578a6dfc7971b7b24e44809281102f1bec1d4881694e328240d6818d1386167c4c484130c0e1eac2fa87910c0617f45208a4f14b71db44bac7150df64542209ca5312ea29a453a95b7136629540a2841294ab294c5348a75136634ac4c84a498f2e51e440b83a9149d28ee52d8a5493972884ae649c39332270c3f495590b6628424e1c7e92ab2167c0d685510b9e240c8c2898913864cc451749c39302268e1db818d004600740a29812933f0e243b687f893130fbc27a8eb092f30e24925495b8df651e2274c79712b624f21f3c6030bfa1c3cb3a41ad87ce639451389c3141229c44bc898914a61e841bb97f713965f641d286e709d204dc4ce81ad147526264bc8a2724ae28da4bcc9c30b5e25e45048a7101a200741f3802301ba270c5139575101e282430185fd14921c2c3768fdc92f3289c4e18565141260cc2eb980f098225e44d18989030604ecaba916b14c2526452a4979938660cc5048dbd01a225e400e83e70046037440789c3144e282400a86030bfa55d48b5870b1356267c04a86ed00fa3a2a6dec0151386289cc198027301e04d42b285d7098200741f3802301ba282440789c3144e180c2fe95750e162604068854d023a52e47b486ed302931462e083ef09ea16c4a4b4a71944e270c5048015004e008c00e95752cc2272cb008a368957133425549cb944e180c2fe87a10e1e5fda4e3c18303510f9e1f38a19144e271caba8088938f289c4e3980f1412180c2fe871730be1c2c51b86ed002a071401381351ff22604c738998938f530451349c387ce28624d3d8092f8d25ce956981681fb243442d80fc8fab0e44b8346f787260bccb8343e7944e172474783e70dee25cc51b87d514121becb9747d58b920f9c37b89731412132c4e887d513961bb44d385d125ea24024b9d25703a11f566df89c30a9e132c06986fb143a237c480954f2e06271a37bc01d00460f9c00a80270dee04dcad78a0901a6132c2e48015004e008c00e89a72882576a37bca0907ce034c00e802301ba17f41078f6d0c06396438a8f7b0de2132c37d82cb13a229c4a848dbf14b90f9e50483ef09ea3ac451783e7314628da209c5470712132c2e8890d118a240c93491851202237c27f94170ff61fe401d857d0af21f5c3ea86171b7a63548c184a5082654ca379c3eb0b664abc628955887cf45fc26585c9134e174448192690b8e15b40a2961b0f260f9c1f58015004e008c00e95db142228142d9986b255d0f9e3e984cb0b92269c2e889012502204437b86f30dda240c93483e7002a009c011801d2bb625cc50298df127a185435f876910193a3e4c08a271ece638c00a8027026a007404a8023140e576c508807d1d1d3d9e5138dbf0112154c50484cb144e17247b389a70b9a24040ea9257146e1bb497a4f67802a009c011801d31c604d47b395db31cf04745084f678046007406f8a0901a63d9a3f8c7f126ed36fe2728dbeae6f0354b9b58e5802a009c011801d2b5d4d3e4818873269d638e1f591aea69f49e41de934eb1bf0e24bdf58db8276060ca6558d9831a56fabbdc5a50306132c0689437a9565deca1b534f8b4a4d3ab79c34b2de563462b583eb07da115c22c80912d81633e06a8fdca82316d41f59410ab6f) (ReplayFast.packedGroup 6 0xa6429483070b1e4bd419182a91b49163e1548d7e860f0a6405181e7006a163c08383071a8914a614c80a30a5217946a28d850066041c2c745e58a52028c1838033020e163c1568d1303420abc6c9458f8b1e179413943078146351c69d8327006a354c30e81ef060e2212294c2990a5235141918d468a530a64051827103b602ec0198107114a229c41a889b055e09cc2f5883700aa14a4103823f1c0d179e669832319ad14a60f085950b2213d427c864b0342082c05c94d085330c0c051834305320c1c442930b0a5200cc08388a503b6229c41a889b308a09cc34b85eb055220dc02a8db709ee13d40f0864b0416182c0fb833d0c523642294c0a305320c1c442930b09ee13d46a38d3b03be0cc42948835113661141398d4d0d2e0aa43168d3d0bc7192c30545298a52354a183c897114209cc2f4830685330abc0518d511c36041c14c8d932616221444b88a104e617a41844299814613dc27a81df0662396c5ef88a9106a22e444d984504e635dc72786970bc6179c15482ab0c5a0a643058db11c5619141e78e4517de08d43d682e30ccd4c2e01a822703d14bd61548da0a5d316542c98382a5471dfc660528381d2343a93fc5950b260a2a92cc8973089247e468892b123e178433452358a62149c22e848308bd4866210809aa3b718fc8ed520d8c4a11628edc4f709ea1884a9b518d8e7245de352870ea2d3091c6e8515180823cb28a5c59109e6160c9a6509f8fe62ff284ac03f09ea13e40549618a12734fc0a98ccca113060c3e98bc4a0ef17bc2f8870ca0e342cc8a582251df9007600e802301b541aeb2a91588963170c29884b10b39419e47e92d3270141961e4923510294156386921d2419058e0da83d5039607442b394e302c53fe601781e9108b21140414f7ba656175a7b4c63d23f137562f1827286eb0dd46ea4f6787ca5d5cc554f2d821e04d277cc427140d0a4e14982fc9dbf0634a974ebda50651e2375c0a9095e1baa492c60d0c722494a3e866887af0f5cc404d63876e358a75cc5a5288129be2db8a6e940f00f450346f38a8e1bca747c5ab31bd38f605995ca9c5b1f9ca4248198a9a2062700c61730950e562db839487f3187c1fc4dcd850e476a6dfc1c725d136f63d097328a2315342884dbb88de61f20b9c26302e509361268d049b03380400a4d25851a36ea664c29b1a4931462d9918c983b00548444c078aaa516a55ec7e92e6929d6177966a94e30fa4ab74a6f9b9a45a2535c4cd2eed29962a5932294c3003cb4f4395872a56e2449c69f11250fe601e83f894bb20449898a1c94af099c0b6826894ab1cc44ca954e94a7093c6ae4a4fa07a40cc1198a49199e3aa2524d033207a086c80c4a458b4a53b2476c8ed128929064618a3ba55a54a2504c03f2a15281e30f95c103ad279626986be938718648a949b3a0be417438c905892872af44d989431ff526ce10e821b1d5d26c62d9978a9357549487d49a39c5a13aa4a1c2272019186e30d89428e27268c4d58713046a08cc75e49ab93463ae48468237213d268e4d189ab043a087c76f49ab93463b2c11290ce9347086c11182211da926764d1899d20ee086c11190709347268ca1e8227045e424a4d1d06720ca08d4835499d84260864be849919dc2085c83c498f8b8e167429a81ba88c3078c0088023016611824c5c6192c6926264f289890e3a1c848294989a05a1c648154985930a42c415d8f92930b0ad41598fd892eb3cb47a382cd1e091d6684a90f5059a3ed2303d05f20a21c6c82e45f58be64f722eac5a51b010d3697f8541257d06b61d4986e81cb16a405f81210335009e0f8835904c900560d6989b1412009c00a80e5127224048d28183140a0a7606a96fc81cb06b401380e5313600540c1829d069a1754527898f069217d49858a648beb263c2ac83eb1b36044c77c45d5802a28140d6989b053a17d42ea898118a628422fac1ad004e626c1c485ab01ca005414e834d03060fac6cd8e3d02261d8c0ce887511fa4b4c3ac8980869b068c9518a44853b286450481ad004e0394c4d801503461eac30380230bea0074bed879101ba0a74527898514810a76517838931520d34c5486070f5617d4bed8791099a0bb414e96bd1422281c3b68974802b005450c80e5145e262451b80272c5228224c4c989004e2824b3a86e72e5d262600a8a1892f30eb4a2945fd83e253621f3d13b227e1c648a040158c0e03942fa81ad0f5625e41f587911b36044cbed85ad0ab662a41f380150bad104e3e9813b315d005630185fd0e16626c013801d0346008c06e818301ca06b450480150982138c04a80d11312104c4c386ed2b063a2a209c98b0826295a4c4ca5d1322104e2aa8412930f0344c0d8c1d0a42532a4bcc0e5145e28240d6802712f200740d1802301ba26163b698c892f30fac71e8a1092eb197c8a54413898e52e2072c0e5082635ac5f74413afd2104a072c4130fde009c0d180e530aa4962437c567039515beb9b817f102d03960118027034600740728a090776068cc3444138fde104c50c85459ad60e7a209c0890a8a009c50484c9140a104c4cc45458ade009cc3f8545141115be30185fd30fe1c2c1ca87e3004e21bc2b78a6f0b624f344d98807319a26443b1927f14d121be53585b1279a201cc66898b13561d8c93f8a608adf282437680270346))) (q (ReplayFast.packedGroup 6 0x59322f1ce410fe63922294c59109e6160c431844509310fde0f184f709ea1aa4316860a879f0f3c10883270532371427986370c8a0fdc11982371bfe3914189832b064637bc7248e1703ba1d540cb849d050e46d458984fd1c69127670b8e490b26160c4058e410e3a1a643f986150d7a26bc40643f78c8a0f3c1088327053237142c9858307ee338466d82350bce334c1c3819706260cac6688ce503ba1d5424e828719ba202c3f989af239d127627991b5162613f466c43f784220a646e285ef008607fc27a84f903c6018cc3943cf864e0a646e281e309ea13e46a883cf093a19146a58237197e010c031802901660fda24ec3cf064e35441088529197e08dc6a58bdb07ef0aec68643cf842234ec1158d4b17b603a468643c18d524e62193cd550532371419383c111c20e5c71043c1864e065c1e0430784260c1a1e0c5e31c7e06846db8d97042607a417091d8864f178c1938197114e0f0410880e91a26345c114864b1aba32ea1e0c8a70bc638fc14c8dc5017603a41c386af03c60b6427b84f51a26345c0f4864b093a222430582a7116a18a41c5833f077e0db46944327914e0c9c2f18e3f07820a646e282d901760e5c35781e309ee13d46fb8d891b4a0a9c32591db0c16163c70b93130c5638744458e1311a20fdc104824b19ad0c9e2f18e3f07820a646e285eb079e1acc1888327093a36d46cf8b651afd1ace24e8da08bd7178c71f83c10532371470681e30176164427985830bd6084c10e821f1b1a330c8ed8697ac1e126a2f5c8a906220c9c1598d131a3e34cc66281e88bc70f0414c8dc50bc60c8c4f685eb1b4a22a40f184f509f202cc47081f90052017c07985e68bd71a5c2ca85830bc60c8c1958313053237140f186af0bd6164c27b84f50d6620e46a58d53043e201c470828703e207ec6a6880b0e4e1fcc5f592971a720f4c0da8d0a90730c8c19583131072229e1598d349073078c35785eb0b26160c470828703e2202c73081970bca37bc6f8821f2c8517960cb803317be229c4508839116260c41c5838f029e0eec3f985e51ae91ace2f189ed0532371419583131b6a34f46cf81970d6623841438daf17be1fcc98d49ed847e1b0241bc84d114d1a5e2f18323062616542c9837e8bc70f042f18df90532371434b88e101d2348a34bc1e30d5e13dc27a81fb0c16192c1588da08bc70a646e281e30d5e0f0427b84f509f2178c0fd81f90c16192c6d082b31a4602cc014805f01e6334a2f1c3690d5e078c27b84f511c2348c1b682b30676368431885e28bd713dc27a863f0c4e182a1e7c49d1b490f061e782991b8a17ac141836b0662238424e82991b8a0da41c88bef0782369c6948d491c5e37b40ec80a100ba00cc4fc8107114e27b441b45eb879e0a646e286af03c613dc27a85eb0c96182c0fb86c08bd70f3c14c8dc50d5e078c27b84f50d2e182c0fb81fb0c4e17ac5dc4697879e0a646e281e309ea13e434b80e91a2e02cc47081f90052017c0798cc68d2f18fc31b83cf0532371434b88e1100e345445446978bd60a646e281e309ea13e40f881f904ea00a402a869700be2bfc55680f3197d2ab60cb88b381e6335a34bc80711521a5c4598831040522a61598d26900f0acc68646b381d2345a2f5c21b046a36aa1e7c3430532371435781e305b202ec1e785eb06820a9c155858f0c96099c4ce8343066e0a646e2836d0d664c2c6c48d3b032e2bfa359c889116a1acc1588e110d2e3522359cda51a7a1a5e1e18197071517ae1cb83cf86860a646e286af03c60f3c1b5833d093a0aac1a182d906cd0f3e14c8dc50d5e078c16c8341093a0d9c155c4f709ea1aca14cc2d9017613cc29a852704e222a46c88e2b06860aac6c28299053e0f3c39d8e211b2e3d9c72583c30efe33dc0bd808528290f3e45482ab05320b6405d8271053e0b942f58b14853322a46c2864b05560b947158d910532079413882d9017613dc27a831f0d2e0d0c0f285330a4e201c39b91db079e1f2c6a98d4b0f5a3042403c27105b202ec2c985831016427c5fe83cf25ea38843f98e60879f149c1a18533079e1f2c4038c111c3a1eb470b43cf89e614d4293873b19be2c540bd8aac86cf099c4ce8bb885570a6418c82e51c56364445482ad05560f3c1b392591b1638a4113869f2c5d0f3e15582ad055222a46d38d17079e356a92cd2c306ce34a284fcd531a8e164c2c18d4d10160a8c84f4f7b8a4e0d0c29987cb046a607c58548078b060d0c2c984f30a66149c0cb8b13100e39843e48bfd0eda2c5a715c2991c5638341898d969c5738ac92c8f7b03ce09c405d8e0d05b20bb417596ff31554c4eb9581ef0c3a39227bdcf7b053149660f3829904e20b6405d829f1ef70c447064e2b85323dec1558e2a9ef749640f38d91115209c416c80bb053e4bd458a88a90bd70aa41568f7b032e17aa97ac7371cad496601a80a30c3207bc92c88849ef736940d08d269c570c447154e3f806a00cc69d4e2b86ce37e26fdc84b23625caa6c9c0632829364607b8e3e9b0b0aa46db4299853237d26bbce0b09fa37ea454c2af1cb9226e31c82350f5a475a41ac61d03dd0a6613885950b260c0c14c838707051a5e0fd9537054517ae69e82af055a35440d08d0c8bcb06d40e5458f89ee13d4a9c43cf879e06d42c185271ef60742294c2411ab90c1e10f8d8c8533) (q (ReplayFast.packedGroup 6 0x2a1e1d8839107bd29062d5942a93f307140a2985a93db15b41ae939e93cf0edc76f49af80be12bc49242c38e320b0a4c9c617006e0fd24a2c7192901249605980de92432eec8a78bc6922318b41478de109020a3c43191b504aa117a47cc6130462454a3bbca870de22a023b0c7770ec122ce2db849891533d847ab87251eb9229e1ad87cc914b078c1b68d30913716cc99f48558b664f9241cc62704aa1a3a406c62704aa1a32403c2432c7920063c792ba8eaf0abc81046d3a41a1a4a292c52529951a5e86d8fc10c570acc852462981a6460a2f6c3ed002a007438284be86d314bc1b492408bd7189431192ae8bcf189424945e589aa02222f1d6130b4a251227ac5a507ef290495243cf859a42921b5c7a10aca252c1b4c6230f990cc603495de864f4ffc958432383424292183c5ab0fa2161c4399269033a4ee43fd42998c5a570a144c4d908d2522c9f242839bbe50ba13cc61923661afa0fbc6192c5a243a0fac1b503a107760fb830703ba38fc0fa82991b8a07a444488b5110a22847108d55032e0e2c1df8e3106da22946fa41f7860e077471f81f5064e0a646e2827903ee355414182890d5207a444588d1064639841cc86e50c56474c71d43239002515a141ce5d1aaa07a444688b91116234416c82831c961d4431c861323ae1eac27b84f30da6120436b87911c76474c73042838cde0f020fbc327060e077471f81f503d2223441e81f684f30c1ca7a41f79cba395c30c983e83eb365c0eec1f703e2077414183cf060e0c9c14c8dc504f2386c0fa97f10576349a13cc1f703e20f3c19382991b8a13cc298853304f20fdc32897f1048208fc1b4985107861dfc9414279879e0c9c16c827910aa587a13cc1f703e207741e78307064e09e419182d90e962c5213cc3cf1c9507de0ee8283079e0c1c19382991b8a2ee414381f504f2352c720819710aa07da13cc327060e0f3c14181dd053237145dc828703ea09e40fb8323832e35446a686390c1a60fca3e91d683ef0b640fb427985b21c9cb0f41f59c32386c70b88550d3218e4306947f0ccd07760fa8283079e0c1c19382991b8a0b645dc828703ba38646a6961f032e07de3a58b0883bb0a646e2830703ea2ee4143858305060f3c19382d90b2621540fb834306260cac40582790646396c7248e1d1be618e43068197020e2c244c98b0d0e9a13040ee87572e02139c58341dd83ba1a642f643238f5613cc3a58be084f335446a58d471a86354c0ee87550fe6279c8e741f7860e07d45dc81fb0532371414387ab05060f3c27b84f303ee1e4413c8d4b1aa61eb46a242798f5613cc27b87910646065c5828b0d0eda178c7bd8e0a83ef160c2c982830532371418381f517720a1c40441f585060cc40f881f50b060f3c19382991b8a078c16c859309ea13e40fb80b3125e00a402f826d06260cac1a9880b17de2ff413c88b3077e0dac7148d4d1be21794729436b8fe60ad46da42799c36393c3f98e5a83ef0c9c0fb8369047e09e46d882b31a5d09e615a82bb1a2d07de0fa81f7079e0c9c14c8dc503c613dc27a84f90a6214cc29a852706860dac0bd8085048200a4328827886d707c42ca84f30a6a1a5c3bf81b916e2033c68743699c0e0aec691433183e20a0c1e783270532371429885330a6a149c1fb8651048208fc0bd8e0d05b213cc34b8bef0efe0f92191ce171bee1eb470e4283879e0c9c14c8dc50b2a14c429985350a4e0a0c19883230bce0dac31483f70bd61944bf8824102f60e441b481c1039635ea314c6291c8117ae14185310a66201a1b5c5e70a4e0f3c198853306461f2c14c8dc505060c1c19384f30a620dac8da8be30bd6201e31683f703fe244432845eb9a9a394c27e8e3686d7179c1918331053237141b583cf064e201c7208d4d1c9e37c47298e03020e183c44d85eb1231201e29383cf0a660c8c14c8dc505060c9c2ca85310a6a0fdc32897f1048205ec1c883690382072c941469786922a8a314ce530f5a380a2f3c527079e0cc429983230f960a646e28283060e0c9c05d859109e6160c35b85e707e2218c24c842109ca138c22388551812304460780f319c2336c8c389248bcf1adc05d849d8b22160c24d43cf817616442c1880d060e0a646e283f7050e0f3c3378bb8879f0a646e29843050e0c1c24e83cf17720cacc288ce71c1a35540a98aa2893b0a646e28dcd073238821e7c2991b8a0fdc3229843050e1aa418381e309ee13d42798bb904b23654a9d985110c60f3c69e91fb100d0f3e279819716262c5cb928d7702a60d249514307864e0a646e285310a660f3c314821d060e12741fb82870ca2337c673449d8c52084c6cb43078c52087410980bb0b2213cc2c1849d060e1a5c661449d8c52086c193849d056a381a24ec5e7070e18a410f81d9064e0c4c19588391a9639146f78e49032e18f43aa849c907302ec2c18591101b14a424d45e78c52087c10e821b03b20c9c14c8dc50176179c4068d471bee386470d8e1706260cac34c863d0a5237ac70e8e130eaa185427e83e911f22344490480d85060c8c66f8dfe8c530f3c6db43c183c613dc27a83c08bd7228467f43cf879e17ac32286290d67084471c46298c5208ac1148cda8c53330c11b8d8c8bd7084410443cf853237141e78211064e03cc0f198030bd633848e482bb197517ae27a84f90086) (ReplayFast.packedGroup 6 0x49460c818325e6310a092c1251b6630644218c450dd31ba404448439b660d742b694f730ba1c1438086fd06ee4e7400a83a5253a298c4f0883385b6259a092c12507320e5c4198bfd0a3a3032092ca0f10862fd46398d83024a1ba46544c738f063432507c1a30772172493e88332fc2282c0e8903e94170e246224125824a328a421c18318e631e41d686ef2f9e2404bf785190a2e501c0d3483398f2045463b442383a2410a041c083015d049608a8ca0810737bc6fb808322fe2e1a041cdef188e0eec6218df9084624e44838937121a216c48288fd120621ccc3f8c450aa2282c50785a5029e0b9406784d528860404c6e8523027e050401580bd106620ac4308843024a13c46ff865f0cc2020a6ffc7330fe61eba6fcd6750dce1c14bbd8c329bef45fc5c38d83101e0eecbf484231886564449c890125025e1a6f7d2571bde311a6f9d4bf0f8d37be8bf8b872742360e2d28183075a2dcc3e98c449a234e3c291977894231394a2442d385ca0b4a506c7d3285e204416582b921351ba61d382e312cd04562d28d82815f37bc55c80af188a2c8496e890d118a24048d28c190712282c50796f7170e1dd4623985f18860d2417086a6819b15042979866819709b46888268815f2ae42a98c452e06241c49b890525a623f448091a50b462c841c880af188e495c1d987e918860334b0b808901962e1c0c689e7302237cc5fa40cb8aa604ec9cd944301960adc16793bd184d033692b8c43141a28445e096952702309c0658b8720d2033404494f30a464e3a066c3b309ca331cc1082f32891032e2a9813b2886636c0649173186502be2a99703120e24dc48092810b462c845058a0f07761f4cab08b870762032c1088353019a310c08a80890dde0b9426a80af17ea4b6c03982ef03e24fd208ac2f50fa90336a3c94610dce0ae437d82cf1866178cbb88c2681972c842d187d32ac22e1c2a99703120a4b4c47e89012502282c5078bc11bf2310c6fb80890dde2044291879b0f3a0b7c2a99703120e24dc486885b120a4b4c03d84d51a46040c0ab872f019a032c01981150d761ba26fcd47927021b9c37d8c272ee230ca6fbc3b10faa0bcc5fa4df589060a9a6f9c35305de07c4a8094d91be345441324def9bde2c8455c85530b6e4b744808905121a241c46f88fd118a216c49b8c190fc60e646f88c472ed602240ae8c4306922fd4c3c87630f664fe461384d528ca4a6c61983a501a62c5a6f8c3990fc6306496e890511fa16dc6f88c430f2e4d14c024df187321e0c6868bf49bdf61fc6238ab9164216dc0ae97e925ba24044839281126e022462184d51416283c3cb87ef0dde0b9496d88110e5e196432a968a9bdb60848344deb875a61626efd7a325164a6a274c4e925fd373617290329b6f0ecca4e4db589a6033cbba91a7289536c63498b6e9b5f1c447b84dab8ace07140a2817683a7074c8194b258b5e4cfa258c06b0a621674258989887f32c941fc4da79dce41ec118911a9b4b089c4ce47a9903e1d6c3d44da1844e2ee26cfd00720b208ac8194b998b120e0a113cd9f044e333c5cc90d3042642825ccc2151731367e83c90730466086c7598ccf20d92aae113907920e608cc759422795563b841138edc955708b45554d9187da0fbc25b80149b1b0c2c8ef4d8b8d5e1c526c4c35725413616ac481fe9aff19bc3054d778e9e18fc3a94d538026009409a96589aa3408481982ad1ef93536159908a9a9713cc9334d49aec640ca6a3c4690e05351635287352409350eaca86909a7b574c7774d3b80966132699c2d901f203b4bde4d318bde51b267fd25707661a348e587a7104d33de313868c99cb24dc9d14bdd844204025b7cb6f2a4e40325b7cb6f207608548024b6f8432088c8004a8d99ca0e741ef83b319ee0bcc1778a8d16c633fc5b780cf1efa0384c61956296c716bc2ee4a8d85e602246728cf7073a0f7c17982ef0dde417c38890771a2a34c45ee98c309ba0ec47be809b019e3aa4546807d16c52f768f585dd0bbe507482885b10ac6472c3c884d320b62f72698c71109b26122694c3b107bd33de1ce8ce507be0bcc1778cf71efa033c1d88b609a4f134c8284d2389aa554c8ab40af8b46525439785230f3a1e6c35d86b9015e4bbc1a74d1f89aa60948ab4b6d8a120c849114b698a463ae25b3c4d50e65062e02f80e101be062ca2c984091d72dbc5b48b6d11d62d9a67fc3b119fd345e06b917a9a2b17ec8f14d1392621cba686c7e31a1716dcbcc4cff99ca0e4c1ef4cf781122f0c5e584d50dde5c3c8284ce587a20bbc67b8ce52c8e4112672c3d119ee0bbc179808917961bbc82f92e32b9a14bcc618ce499ef0bbc179808925ca2d840678f7d01c259d492a84af0a5a33962ef905109aa2f0a670c35506a6026a66ec1472f39336e3f4924c99b316cc2af92ae99af1b8c2db97a09437034c50d4cd3a30a1442668c2e30111331e3f49138998b24e448389370b4a0d1c17496f12e8653249a940fd81fa553a661c85110ae46944839425034932fe2b294e299770f1c45d88c325024ab49644c1185c20ea49939430981f197c26987309813312c8ac8c4297d73cb419c427b84f602dc0c8859c877f440486783bf22092f8e57f8347164d2f86490914f068a2afa5b2c3592d092c5e3c9851f28512c162b487a127c52ab629986ad25a1)))) (q (q (ReplayFast.packedGroup 6 0x1b9c1c483c7118224dc3988e3f8982496a227c56d0f4217140a291c711464ca42c18543089e62e2718ce31011138de96094e69c6338c40e983bb30be07446d985470b52173c48091a51c6e0e249928b8e9c6f1354176835d0a8e16a42e78907126e243442d856d0f420fdc1d288270dce1cc432987cb0ec61e1c3bd8955022605d403981012df226f44dc952301a62e12715c56d07965e341a18e2b0f9538d6a9180e09c63074cc2f8db31c5f38a416b4e2d8fd2171429a853f028e00a48f3827508da030c2ce8383054a02e418686cf0dc21214070860b0e1212da16bd6f91711080606984cd05ae0404398820100e65b62715c1132f7119f617186530f4238ac1e3867d074a0e9c41389bd13721b9ca91873109922e12715c2e3078e0e941d38827277e2e0a714c3891899074e1dd81d330be072ca6041d383a6617c2d48abb0a8e173c48091a5264a2a4270bc39705f9074e0e987a12fee0ddc37383a525ba1bcc044890d120e1d8c462893705c613541e493eb0e61074e170985f0776074c70b8d6b05f938761d393429c2f385c5c44e1bb00e313270cc6010e1d385eae48c4c9c2b04ec0c1939b269e4b72401c5b129d21f743c1894b1b7a200c1ad87ce9c275484708c0d900511b5e62186d71571375e98e82771c591b5e36b8c892db62e1a648c6d50cf61d4a36bcc4315721b5c52e8c891bae034452dc1d509d11b5e52d8a5d1912375c52e8c470ab20d240c6879701060e642db86d714de528c6488763102e4c7ca9f4a5b94ba32246eb8a5b187d375e6eb8def8fd20edc411852d25e1375e5708c47188a0ea43e983892f6536fe27397a499430e649ed4c278de2034c50e4a5d984e32246ff8567194236fc5c381c52e1a071452e4dbf9912309c6ff8ca130ca2e1a69dc5af26513286b7c838917ea35ac6224c9f876e272a5bdc65f09a62dec3d84c27984e022264ac18d0b6217041db930d22da14b429987a729c6504a613cab9188632246ff8349192a309cc308c46984f527c3c9916b129e309a64acc89069247c45c34c938de21334069872f094e03fc35b93d49913034460c49338e5e24c449988df24d24b5c2534c73aee21054a9895229867016ca064881a50206b2149c13b05c62202148c5911bae38541498291093111be23786b496ef147ca564b4f8d0a07c4b2d4b4d81222df259dc14702f92b863f79855073d2b7e1c883e495070c4c1504a5d8e22417c2ccc5990df61bbc649498789ba177a2ccd5a919451516a3082b928f114962cb859906fd03460688dff0a4a36fc6b58b768a4b37fc29285452982310a2a2c0d11bfe1494abe93d30b5e597c5c392e331b214bc06485d909b2311462395910fa6309c0448def1865104e96d937b28f103466ff80d10fde1512068cdff0a4a55f49e994c10b5e597c20985670bb213644c38b4d16a22d3c5a98b3b16822a0c3e9879701a229724c3cc43188e31140c18089130e30ca209c41316412a0e37386ed2ac62d02209cdff0a4a55f4a6085af2cbe2a0c6528c9f194e104c5704a839bfe14942d7965f03062a0a292cdff0b5e0eec0e4852509ce496c8b5852d24aa1dfc36d82f3153335dc3a78d3b08d231ca541cc4702fe3112292ca831bfe14942d7815d18852a0e2928dff038e2e1c590808903922ae4c3f959103064ec4c3f8c468a4b37fc0e485af01062a642928a8319422d345a88b4f24ae15948b58cbf28a22d4c59d8b4109821f4c37680d1295e16ec9488a5c8a4b02246ff81c7170e2a646ff81c91572060c2d7813b0a4a310c8b58cbf28a213046238c27293230ca292c13b24ae0ecc3f4882322d614b43c98c8929c6155c2928c9495332c840448dff038e2e1c6ff8a99188a42246234a99838e07241d987e9104645ac29694e315be2a645c34adf877652743bf4a99a86a1eacb4a809b15321a4c77991e915be62fc6494987899a261a705c18302ff57840bf96c89c0f18fc3e64dff810630fa6fcc6d308bd34ee3a984931a7612626fbd0db07aa44426f7c6ed14b9377e32f8d8388220b94b904cc589a64df2650cb4b038e2bd263cc5511bbd31de2d2952898e711ac38a4c0d899644623efc7df24f5298e03e907e94af1e5cbbc423b8696198411d439d85e60e72510c2f31c65020e0418b20873b0e741ee412585c60ea43779405035a2054398872f0f361e743ed860d29d5046e06a941e815f552caf04083815e020c092811a8d8f1b1cc2749e18116099208dc9e114ae306460687e90b4a17245318b8701123114621818d028a4f441db949f05c60e24b8b8a21302245b429697f326da243448380c909aa1b9c1a18bc1118a216c49b873102365e343298073065e09aa531cc19181a1fa42d285c90b6e2e1c0448c43031a4f441db82e30aa224e45108901120a243406484d511be23f442d8cc531ba046c5e08bf5017601cc1ac86e314c6608c58b8c32981b296c6b58bf494c707c41db818d0fc66044c3c8763299e09aa52bc9e11832295c60c8a5b0fd22e1c6228c43031a4f441db838930220b849b68bc1141e2fd252dcc47188a296c6214a5787325dac2d28b87031a29bc6238c4318660ea42a895910df6132cacb4a0f86b20e5c0f882f1004e295c0b385fc93c34e8460c89e105c2311c62283a9071232ea4f0d85f170d259e1d484f4824b020c09280ae9087311c28e8c44824b) (q (ReplayFast.packedGroup 6 0x1f44be088150ec6334c4b44e53917622f494091851ca53fbe1a2807b08624ac25fcc15701922fe27bdc073260659ba619c089071223946194f678b5e0a9424d849909c6218a796c7930a4647f49758bf0986730cc1804d8f83e20e5c934887314824ddc0cc87630ffa02ec6d186b706da0a92619c38903a616a4561811d18660d0c1a28bcb1e5a1d8c282cd8f0a0a1442796c5650f8e194c3448c3109a6360ca718c3c98670bb435388bf25a645acb3881548ee70d1403d84310d4d0c06180808887ef456448191850a8e1dca180c30106ba30cc0e983f7189a456426a8901120e4a0449b97fd1c9f4b6c3c98e498ca658e23b9c9550ee61402619c1d30602316c1fbce5b01120e241fb972720850fdeb9383bb03a205141ae83890ada16a4627854722b2240c486890710e6461493488c510b624dc17683f709aa436c1d289cb01925e3408080ff022602fc05e8a4126ee067428087630ed21dc43fe818507d21f1c35c865324161cc485281d90c7a30ca180c1d3060239245608b8f1c2a3132724c30107760e240ea90431c9e0e5c5b8430187760754044830105da0bfc8194301860239241c38bfd06b6316c1dd81d509f62b04626811d0de61bbc0f88feb0ec6417c5f587c70c7e011c82a4e4986020eec0ea89f19c92410a180c3bb03aa0e248218089072e3cb41ad89f1060240ca796c38911ca0eec0ea83890b521fec627876307ee4904a894edf823a3682731c1e103be09926d0c2e307523684ba583c69cb70e2472d4e5d8fa60e246d04e5b8fa636840444e538b5202245148a2d15820ea43779405102a1e743cd87db2ecd393e72783ab26862aec28e8ac09c9f393c70a8ac29c9f5b4c9a18ae49c8b0ea45c84d8785824082472c6ef07521f4c47247fb8b52361c72289630afa1fea724c39717f939162d48d8f1b0e2b0456189632461368637783a911c91fee3fd8c4d0de62b026c3d2ad11e245642888aba96cb16dc36f840b09250c46382935683a70c445b28da11b0e07140e98e451ad61b42722d6f9171909e601e827896cb074c5b28e198712315a6f2d71905e203847dc4b659b420c440e996f916c9375e17890da98131b846f24b65b0ca2e324d5c1c520851b461c4839e89870d9c1d187dd0bda56cc36c86d10b0a130c94b8dd72fed0c460e9831109f630249998b8c8efb0a9c15080bb06da4a1c0cd43678efa4a22188c36706220e8c4d58da1028a0edca2289e70aee032460682e116ca02242a385a90b9e240c8c284d531ba065cac98ca18ec661e2606cca11c32503a5b2c0c90a8e16a42e7890d10b6231448191851b420b841e58343011213542db98790dc663740808763064202ec039979723165712188c31103a6315a4d5c1d318950d9e18881d328be315a18dc5ef0cf6596a188c1d306220c6c1cb838905c2272486d87050e7e312c6068c388637074c5fd4319825a2d92188c08903a636843f78145076e51144e481a107120c442578c4b09aa44641cb8bfa86230edca4d87a70a5a27240a287e9077613ec8c9870f20d2273419e968705fa0c4418c831b05c605ec1b3960f135536860e98da1157d046e262811a9c3b0e5c8884df18dce0e126d0cdf11b42074c5c683a71c3a5bdcc03838710f6315c8c292a70ec614426f8cda11bde368464a8df103a62fec4e6828104fe39046add49f1ab62722720c5af09b24f926f8c1d318ae0edc0c687e9302204740e983bb0b5213ec1c4808905c639041a18be117f60e5c0f889e71be23fba720c389079622f4439926903324ddc05d87fd17f61adc1cb82a713ce0c4c8644c9185e23242650c7e9194138c609b81d525fd368652281d31b4137061d38b8c9b432afc6258e151719356e3d3919295bb017c4924a458776296a1c2c385257d27ae31f95f5239527361cb906893930edc8b649c5a93e0e161db854128890cf61db818d0709074e0e995750679130e6e08d5e867b0cf426181d29383356c6b082b31a1d250e23b84870b39107e00c8143083d130e26181a30f420d74b1c94f730ba1cd439e85ed1212077c0f18943072e36824a1c2a11b41130e2b694f71b661e841ae9639250a53c4c0087870ef61e84c2e949f0dce1c1437e873d0e76506c2f6860b139227344e292ab13810cf60e9957506790dae03f8ea8867b074c1b5833d0f061d8c0d187a109f66174a4d86fd0e0217b41d2929d0986354c1a193391c620e244c644c3872e27aa19ecb051cc6068c3d084fb30ba526c4a192890e0a17b41d2833d0686459471883892bd22b8c56a8add09862912718d28f15750cf619e924886d70dac0e945ed87de17b270cc7050029273e8be9702867b0794009802503be04d419e436b8f42527c4a1836b0bf70e245c7436b8f42527ca4d83a506d60d0c2fd4943b0ba1c1400a87e90f420e643c1815d0da216246af8abc8bf74a3c5c4436bb0ba1c1400a87a10776527c0e787010dfa0dac3e389b925390dae3d0928530ba1c1400a87010dfa527c33b86850e7a1b041b5929d15790dae00d801303be26d404c894283a702240e9836b1c61113e2fd8e1886d7113c3d0856d06ba1f34329894b0ef60dac6d987e92fee49344e7818305da1b9cb7c8389145e28aca919315187621fc2669366939f1e84bfb8377074a0eec72089cd139e182ca919203174a034c2668d831fa2138c5ce4e4185da) (ReplayFast.packedGroup 6 0x1dc43b495f3078e1bd437c88bb117a22fc940887325a650bc0ce8523030e061403c815692ff076c4bf8abe93db5ff4044497f823a24f66d0808891e70c640f894d51c261b8c04295d5124a0a92477cd0b31ae4c3a46ac6d9028a56143f1818d1abe07c417886c50542567c91681c104ea5aec0b7803f00be5afc01442d185a221046b5877c9083076c5fd477d87121b760ed8c568d8b07c4178877c860307c41788301066e5ba4096866f005202141374333955a0ce2168c2d1040a1b748ac42d183b6312a102c1db03a631620edc1db2aea0ccc0ed820505a21b14420906b02ba38a2420d6f90d8b05742fd83a902ba2e3c1ae8b890a8e498c980876322e10cce168820503b6074c199815d8fc61e0c1ae89ed155e0e640ae8677272220142c486c50e82357c6c892d0866755d41994833a5a2593a199cc5b17220e241dd8c4f22b2240448191a510e613c40898333026e10d4a8f433383a2616a168c1db0c520b4216ac3a710650b460e981db040a0b4416a9159121a23143fd897f171d0b560e981db040a0ccc168c2d5086a55d416847fb8a3a15fc560464f872e30ca16ac5c905a90cce0ed82052aea0ccc5c48e1b15750cce1d58b8885a32eb4658980715c908160ed82d1040a2abc1ae87830fc606341cc9391100a357c3a08d9126c1081616881db040a05140e293290b1206e4a62856d06ba27e4a7894d500be34dca5e8333208621dc368420585a2076c0e995850ff623bc327854722b2241448693ad118a216c4bf8a2f14560ea417092a52cba08145e488f306ba05142b686db09b6235406c80d7005204b442048f38ca61a0c617807f09a210dc08183f101761b6caa0420586ba05142b683190409193e4798c4c840b1a140f882f104ce2d3c32782050c96345c01448f38e2e0e243e982e1142e284c1d483c72be622ec45e86f50df24a04934942f127a3a3c3cd877111f6248c35f48ef91de456448088f322b22434462897f87121b2a479cc3b09965662477cc4d07121f4c61a83a90df60b84af94841a91e16023fdc841189e23bc62d85472b0a05142b683892e061fec48683a5118a216ca2280c901b2035c51b8a33179600a4173812d0b025e3404684d1186123beac28a3714660d740a2856d0d0a0c64afe88d588d2136c381955d09721bfc29e8d1c908321046278c5b0a8e03242d483892e062434462885b11aa33545e58c3d05ce132c1e588ed2f5630c45ff822109ca0e5c85148d58a8e5c0c486885b118a0e24064835d028a1a141708c3d099638ac5ff88c18f4621de1788b4e90830eec4e583a5189e316c3fdc54707125c0c3b9c90d118a4a923b0c2e1127d0b460ed957505a2076c314c3bb0f06390ca5882f885a3076c0e985a909f60eec16881d50c52313456083a90a8e456437982e1023a240c4868763127e4614462965d10320f241f88343068a2f247bd8da305e23a5c185936b1fc518a61dd82d103aa0e243fd862915761b7e1d482e1197518a63b183890b5204742a686292e061b7648688c50d970ea4952462987120ea41708773078e2f0c45d88bd117e0d6c066928125a64574a178d8f1e590b462d48c5b189e2b0c1c485472e060474480890311be21cc8c2926926ee06740cc88190ffa15ec05d83f10d6e125c26d84e5187a18a46184271859a3e2a0edc1db259e09c20edc08903b60b44138878303a621043778c2b30f22dc221ac3a71721076e1689159120e24dc480928103b60d7413887830ada0b8c21a86ef2ffa1e4c3e5865309aa1cc221ac1db04e20d743c1856d03a661e43f18399031a357c1dd89fd07ee0be2168c2d104e10fde3b087830b6e528c36e86df0d964b4433987ca83b709c40e9884103b62aec4bf897b22b213544808cd3120d076e17182710fde16a408e83a90dde076c168c3990f0634345fb41dba2b210d448089030f3a1e6c44e9281230a205440c87db07d20fdc0ec81db05a121061cc87831a1a2ffa16ac2d515851d863f1879f061a1d82180c3a31b390b566278e151721049608e86ef075215342d497fd102a148c3ce879b0afa1f6cbb388ef11e624dc4208877024a055c07a812a84e302240e9830111aa230462d82ed0aca0eec1ae8d951c4e0bfc5c783ab2c02060c2e08bc9077230ec8658dd30dde033c5e2969b05aa3eb43e8909104e22c9411081912d6a3aea713cc5b1b2a2e3cb008183145228b461d95e12c4a5f7c4418931185e25c42698124851316bc1444d13899a1bb490b8d129b2b56141ae8565278e5fec0a281c513f20e94a6a812d00e603246ca8851242e30ec5158a2f1c253656176810109822d8a619c1f11b462ab69c4833692d31364a1148c181123974460406f8a86487c03748c183a60c0446a88c1272e2e42460c35d05da0e242b293c72ff605140e283a5019205f41e380731182215c08084c1114514162d4850491ab02246198ac11866074c1808c5b0776153476f83870da2394c46a81cb171e4f4c6da8c2e91ab063417683a907920d145e483430dde28bc5168a291456159427d88d512d22ab43b1851111d223bc669d281126e0492556c1f11b460d04186830b06da5cc415286cf0dc2365496887ca91ab16bc5178a2b0aca170426084d3099a17746178c3b0d1248bc20a91732a625dc41ff81b301ae036455688d492d316bc2b2912b0e2241dc26c8e27267e))) (q (ReplayFast.packedGroup 6 0x38642d282d103061da2168c0b517190a4e0448079016a29742868e191392271417081a1076e0eec16882fd05264372168d49f0f4e27144e489cd072e464c25784d522310a4ec1082fd21720af484d42058776075405a82e120660bf403c8a5d26220e5c70c904283a702d462541518fd25b5a0a6cb9f1b062e9a05ac14d02a202d40d3c5ad11e902d60a68151016a0eec9904151829a4b3c05a807914165be45c3414d829a18a40a680b500f205440d381d3040a0a4c97081130a1a0b441d581830b4a2dcc3e8878307760be41d18d0a85a32f2c56183452b790a4e2868e4501122a445b092dd05d20d1498c4205840a0e9c9cd835b0a1a157ca08897d07ed08161ad855f282226e41fb41d3810605420d3c7a10fba069c9709229064a4c220d3cdb327da0e940a88b8727362ae20a8c7ef14be054461f8b892da614340d384ad1576060c09d8be5265d069e1ad855f142a0fda0a8c7dd187e4b8498483252455053605a8079052610c40a6838902a217ec0c183ab2bd2069c8d2890103a61e2471485a50afe173c2a7850915a9074e40782d082a305341c483bb03a205440e9820515d219f465842058f12157c1c495e91a321e842df8b05274a1e1491485a506862af44c6959b14b1074e1c481d282a32edc1e28ba8829b05341028dff0ff6203c0a84205970e1e245c3855f1712169454892dd137a26e448188730a2e142466c940317060fc45318b84829b13d46ff86e90b4a053462d87890a1208120a6c7890abe13cc68c87a1274a1e1455e801b004a053460e870529ce34b42c383a52576044c892897c8dd3313c2dfc7890abe34643d093a50f0a285455e44f5877607445c38b91078b1e242af84f31a321e8458293a50f0a20ec84b809b3076210c55e4293816a01e41e2880f05265b74168429389ea0a4c1c487fb18990a4e1dd81d109ea0a4c4f844f59bfe16fc5c443c580f20f14218d6dd1bfd0f161e2843107124aa462644318526060caf482e12ec10a4e3748292878b02d403c8dff078a23041c48431176610d427a48c188622eda3c2c55f0f0a19dc3e242058a3a081448091a52dee2b0a0a8c15111821e4c41d84ac91835b4c0c1923902a112b62568aba82a331346278abb0fa60542455c70530b9210e0ef974f13691e7e09789b08ed30e9c936467d8afe316a2dfcb8f152202242d283890f12157c96e890310e6145c48688c51a325bd45b0883b0f461e7c4de89b9108110c65c78789251210c41a18a9125ba24344628cd10d4d10c62af87a10f962a44044838925ba241c49b890d118a19f2149cc4d01120a4c55d43c5816a2e22168cc3f10862e1a05ac0b5259e01e405a84310b5a4ca421882d1078a55d40c685c7301e2b043c491ff022616b42b2893d0da21e242798c51145612940c38bc906b6368c3e5830d0ce621021e2d57507891666c169160886355d462283c59cb60b46c2f82d1038a5fec06492730aca32a4aba838914ce29a40e28ca32bfe22ec46f93d32e1a322c64b859914390b463b49575301e0634c2f85c715861e248ff81130b5a13cc2b28c5b146602241c48fef17960d6c62884a50f965f043398d59108102d603c80b5086237fa05ac0791bfe5b7405a807905a237fc2df8ac125ba24044869281118a0ea417086cb079259741a283c5179116fe05a807905a20e2436f42d19bfe5b746ff8c4d07122aec0c685c707520b421a8c73f22310c1e38294e6816b01e43b48431016a0e24c2f8c5a816b01e43b485bf30be02d41a880c9028a06342e3855f09e628dc62d8a3318a216cc36e84a5187a150c265830686a305142af84f3031a171c1dd89cb146e316c51983a518a216cc36e92a5187a25cc46140b58b4a617c279818d0b8e28dc5198c510b6612941a88089016a5fca420c4f318a216cc3bed18f30c50c1e207830686a3617c1a843078b4a17444808307120512963d192d1231e5152183c8df094a13cc2bd8463060e16723b5c71101a65b5236ed33f0fda463c968976e8807100c28745178b1206049c643c58f12157c36e883b0f2627b2168ca1514321e242af92bd0226368404497d505a2313425687d324e20f14291851726e91da6c2f8c468deb04a408846dd8d0a0d6c46087ca8b7f617c62745b1857e42ea282c4b9002912b61a28bc28803100428744318b8e06342df4351b1c606342e3878919b214241f88c4f0b4a28cca0182d1158630c461e8bcb010241fa168c7890b6631442af84f30d0a0d6cbe087cb0b3a11ac96842058b4a4b742e7854f15ad076e1c48c5a83a7020c64e40b5868648a203cc2d100f20e7c6b586dd00f3081405a83ab030601e40a785bd0b5213b41c487d331c2622c4a6896501d21dc417682e7138e0d4443d88ab24d2217447f876b2f7d02d60ed884108622e340ed82d105c20e5c03c95850ace17040e983bb028a071491697fb031a5afc36e85b10fc661542ec8d5f0a0a0bfc6b0859d095a02d406f805f1b5605f419698788a0b05141ac88f2886321040ed8b8d07120e5c16889ab00f106562d78dbe830f0d1403d843126c504960c0819531a6070203cc1db157e01e41c482d10da2061cc2a87e3070e076c1028089144a288c2a6811d0b52342c0928763296d061e3be8079840a01e41cc82d109f64d644bf4079840a076c2d48abf18ae2894511811d0a9a14143e983a905c2) (q (ReplayFast.packedGroup 6 0x1bf40d08c91135e032a04ec46f029a02745c782e11bde06343f483b7314261940a8854b07ee02d41dd981102720e1c368906913ce09dc13a8089158228bc186830b023a0d2433a86ed187655a4617966f0cbe134c4a788d902a91bb6517876f185e158c376476f899a377a376d53b09c654f48ce467595820d9417f8bc9204a3fb403d9623065e53f475744318b520544560811d06921bb209cd865158228a409c429189b24ae204ec46f029a0a443ca879919a205443b683890f3202243b78b61137226f41dd809d01c22e140698fb91c2e3f0204ec5af02a20e242b385a90b82136423487b3086249ac639916f0cea1a0427b86010f4a592497c809d23cd1ece3b6865f09a64fec1f884930d6e25823ccc56725e11e561c481510eda21e2148c291129a2a423b7c34712a65b92193c6c709250a4617080b51bde05443b68389011225344bd807912fe06343f483f7064e0a4455a43278fd216bcaac818d076e62842b184e3064e2adc99f84f718e50c9e044849f099a1bc455189cd072e09dc88b91151a621c3a148c1510712253404485af0776197c2698d83156e136499f8291154501e61c481510eda16a42a587b307960c9c3c987990f2a22f42be87d7257e21cc8c2926901ca1b9c27f807916f61aeca99414d83b60532376d25f0a464d1a0a6cc5b0dda159c23781510eda1dbc43c8bb322d6496ca718b9f0982197c0a648798ace05140e2906124de410a3b7c76f17211ece4a987b28edf159c0e2971a827305441a4811d0b52152c43c83cb0a4604e409e88bd117e4d1c439918525a64ed43b78199103205542158a708ddb11bc62d894d158511be1fb80b508de1b5a251c6ed0e6224c446f9281094526c632f90f287ef4c441fb49abaafe0e02476c4d111d9269e1708c828c3700ec30d499f842e47e24c6cd9123d91ea632387a885871834161497f87762f824bed36d02a125ce112981892cf4d4c0a8433d8fd20cf247cc02f11f125963f58d5886d315041b4494d9a56054240cc5a9103125160188e00927b01a46ed49338c265ffa47bc0d1165d1e7e2b0879e91eb137c6dd47699272054205ac7ab016906a60a883ab28621da40c1896512de491407481a891e71554a3448e786a65402472c5772d0123062b598c0887717bc21d484386b25eb241dce632f8920062698c068ff70d4c53a478581665aa23bac7a329051da62d598e08a7714ecc474079933e01e2374c0731dd91b7e31c89448d4f131ca5743f787ee47aa345ce7b312a03b49ae467d87760ee45e496f9019e0b841c386d105e207c47d68ff12d765adc79e4629864214922dfc1510b6b0e246084599875210d22bfc19108da4be21fbd37307ed14760748e8c89633f0415990da87ef02241fb81c50b5a054425893fd098214745c78c5b2c0230ecb73959d185d147625893fd07ee07142d6934b0ec64e5c27183890b5605445c88b830f2e1f4c32f8555278912c61fb81c5096204c40a88b8f0306488c0988d9b07e216b49a58763185e197c26994ff10fa4c52258c3f70262366c1f885ad26961d8c176838902a2071491184310cbe134ca7f88bf126a0f1caf8873088635be45c143f787ee05442ad94e3086212c45738c9b19660d2447b44b1886205448b593fd098212c4574959d15a912c61a495a1129e61846474431811205442ad94e322d64ff426082ed08622ad455b8ac30cbe1bb49c1949088630bb40a8855b29c645ac9fe84c10b5a0d2435388bb117e4a043dc8c31292230921fbc3bb03960edc0c687e90b5a13cc1fb933f0b3105460a8843088df159c9788a5c82a34c4405a8e1902a10fde2e085ad09e606343f4859d08d611b41db98a12ab2156c16a943300525114035919b2c3a1e3cb844151816a315c2d583f702a206349b9808911ca11bc62c9865157d11be17085ad09e617044728c590fd2167499f84631872034c37884cd1266129c35b88e710b6397c07f8c2d01760fec271849687ef02d45c6939718ad0c962f5868a85ab04cc4d842d18fda09dc35a41d389ca074cc5a42938dfe09dc237420589961bec4d341d388da488c1fd84e5025260e20a8c43102a20a4c192850d016a0b44625415188620a4c0a883250a1a02d465a83892df22ed20a8c1d3064a10c4286829305aa0a4c1dd832508620fdc1cb81d1040a17b4098835903e20bc4a7d965906360cdc186815085ab02d45c68c5705aa2f1a149c3250526074c21880b50a1a38642584517855a42ea258c6df18ad0a4e19280b500f212c41c485170526329a28bc389070e063419281451a32081405a80790fd20edc83498a1288a3034b2e8ca514e609dc2b084f5826212b2258c1d3016a12c462c83b71c3a0c9427a81310b4a02d4170893f0a9e488c60144f580f2020a258c0b518b20c940a283a5288a063468c80b50fd26284218856102620fdc4e68277144e12b62d984f309622004b944431816a01e46214325816a2afc192820500f202d436b85b50f1a528c36c83f7816a2fea192c32503a602d462b80b500f20e2462c8a2514461dd2192c1d3016a29146e08324878b0e5c86d4325816a2afc05a82e9a7362e32065d8a1019619ec6bf4205840a0222149c50d19690816149820503a601e405a8a5d05d2143470c896685d302d462c42d1816a2e3428e8c56852708140e98293011201e405a8a5d0a1a) (ReplayFast.packedGroup 6 0x67e03c809d033e35ac5fb419f813a05442da8c4c815716cc055412586f2297203cc079078604940cf83bb013a327c180839920d202cc05a850d14ba03240a885a50aa20efc04482ed09aa5e5405d819712aa502c3b183f130f202dc8e185b709350efe180839920d21fbc1dd809d193e03240a885a50aa2022417684d52f2a02ec4f783bf05fa02dc6e78eb0877f0e6483480b313ce06343f483b7314209dc1e282ff0dc661e418f82a6860302741dd949f0f2614b44e486e7193e03240c687e9076e62842d2814502a20c041c383892cba41a413a8277011228bcb7883c517910c063b48907126e243442d88c502a202d404482ed09aa4ac4bc68731022604c43d6895514b9067e0c687e9076e628460683bb013a327c064818d0fd20edcc509811033e0e1c1c4965d13ce41a4186827504ee56143b4890d10b616941708a2f060230bc26888ed02022f24039839b85e2009a180c56b09ca2394bd4919c833f05141dd809d193e03240a882db05c2067c5fe8bb906021d8c3b681db17e90c063b4890d10b6231448088df120605449258a410af2044cbc78bf109a2460cbc68bf30a56429a0cfc1510ed20b6c0c687e9076e6284c0883bb013a327c9e8890324d221cc0a285c7016a27341cb827713ce067c5e48a2f05e2009c507816702de12b20cfc19f0ec61db404181db8ac204c495e419f8e2e169492587f90afa1f5c0cf962f20f609f418f90d8824b0f0c03c81251ad62ffa092c1db016a0eec0928769121a216c46281510b4a15440a28bff05c20e5c49f897d0796436c1d282ff288a316c04481f10192135483d97951d8a0404b1d98c300e6222c88f890b11a20b2c52e90a5230e4794a52911a824b0e6c1df8bff05c21f8c0c683991abe1434ac28769121a216c481918510e616940a88551028a171c05a86d908620d640f882f111aa0a8413a8277024a0db4180833314d10496a22812500e65aea218c3992b0a1f8c0c68769121a23140a885a5028a28dc5e59351074a51141bf80c911da30c4c3c856b11ca0c5c190817a877f076c1cdc2e112fa2ffc5e583971bad0d9e26987b880f30f0c0a2809d02a20e6c03c838707120efcb228c4f17ee286450a8089189a279c834827706ce10c4c3c43bf80f20e241c3809d07360b841e18145189e2fdc50c8a15189a279c8348277077e129c95f87a72dd261e2253c089013a054437398790ec60c845bd978f18510efe0a8809d077641a413b89e70fd20edc0448a1514320b840c680b505fe2f0c33083be88df3284b7243bfb0f216dc3c58317263a372c1df92bf267e27aa03cc39b078602740a883bb00f259146278bf7143228544e68c9f016609dc1e244318f160c8498e978f257e30a4a91876f18690f163f483b72b0a0514412949f0a5a1e9c18c8e110e1d01e604e839b05c206342e383c302a20eec1e588bb117a22fc46f918511fa313c5fb8a1301121fa464f80c9078a08442188c3f0a9616a403c8c4d073261e41ac81f10ec641d427f87b10cbe281a218c4f30b66167499f8463186a1bc426684a6878b0b841dd82ff07890e6e04e839b0712313c50a814d18990e6e0c683c3013a05441dd839b0862632c1a18c4f17ee286450a89cd03e256141db87e908de327a218d64531950e6e0c683c3028a02740a88431288a0e6c1a19645189e2fdc50c8a15139a07c4ac287e908df6044178827513c25824b5d439b813a2fdc218809d08de0e6c6278577181911be1e181450862511445f88fd031a02746268c4f0fd2273413b8823013a285450c81450b8e054429687932ae213d461f4431813a0edc62743c3954605442378797078610c43b492fd120110c604e846f07860544bae965087871314044815108de0ea4a308ac10ed2240494094630afa16942188387013a0eec0ea890310e61b642598343229e0f0c36282f1205112ce1d484a385c2259a237cac3094612cc0c1846f098912ce548839b20d209d404e83bb03aa327c1a692ff0a6a052c06f84b31d61131604e8aba894702741dd84a315860e5c52d81cf25322a4a251c151013a0eec0d181cf022e060c571846fa2ea1da216dc2db12f904ce09985b32ec910c62a8876087ef1fbc1cf985501110eaebda9462852316a40a8854b03064c54b7c97b110f6065ca5a41a9898a197c251419b97d65a8a0c3c39b30a615dc366414d876e303204ec187029a02720c3cd6b013905363f7839e813b0fdc04e8187101e068c1dd83b9029a0eac0d4818302a21e5c05a8a2b0ade5fac1709585262a4adcb12839f187602244418387117613844b883c926a262ec1a1948d0dce19f40f882f110862634b5d8167205105361d581a9016a1b5c0a68ac0830f061c0cd8d3b171d061e0cd809d030e054404498611581061e0cd809d07521c5c0a883f7016a1b5c2a582e1086228a45168ac1023a0d240c383c9233e22ec45f928125a6518cc5d81550fb61be403e8766833716fc04e414dab6a054204ec2e1029a027423786750306068c2d481510a960fdc05a83a72df24c54067839f10f621fc8d28873230a215c44f893711760f249a8834306922f2456081f11bca02242d786d10336140405d83f104020a4461d42018de20802368c3870306044c0cb94e5206a134c617467598b605369cb809c8273134ca2e40cb8fd2527c4e489c5076e063466389cd0f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f24d5c2b5223e23844dc4807900e3b9c86d892f925e282a4b3d1730e1d24be2448798900f3b9c86d88070f31090e1218d04923f24bc7e0489fb05e5294bbf8966900f436c7738a0b223a26ac77390db0906444c30b8807113e446c3938237305e247ca52489fa1b6447444f911f1a36090c852922114270aa485d48078906444c30b89ab1dce436c14290bb0d3e201c88d872723aa5292403c9ab050a42ec86d8ee7113e447c86d89ab1dce03b44038fc0913f120c8898617307e249c8db82b5294a429488d86450486346c14290bb055a227a4d5cee721b626ac5098798942b0dd48884a13a1b641ec1148489091e44648898a0f8852281a4d5cee721b61e6486d8ee71356282e07c91189357436c88e907b0c323b9c01782291386223441e983f223e26ac5058fc1055a488485d4a0ba1b6238437589fd931a42ea4d5d0db223a41ec30c802f0452270c446883d307e447c44588d10906444ca52911b0c7e27f415086cb135527f638b873b0d7e1a6488f49f183fe09042fd49ef909646c443347b3a1761ecc82149ed82da07524f0c0e71f8126e61598fc0902f1cec40b49b580d22492403c8071319108e21190da935703b47e0498d855242924c3c3f500763fd24bec03f1971259e38c8dc68ff31fe435f4961855a0aa47e090a5048258f24a9c0a30d3e3fd435f8033237522eec2188bb2175236621086171326234407b88ef01d224ac88c80a31f82236485d494d8c5a0a3c6f0493f84fa2382477c03723720fd246cc453135e446c46ac2c3223d22f60798ee691770aa485282ad0c8a090c44fd1c91f8121e6073920b1f81219e83d861f006e07ba421c2411741205e31f825b24e91fe634f90ba894312845a247b9884642ea3d9ce3d057244423ccc0f31e991e5617082e516651e2e07a91188ee7111c88947699dce41ec6d382170c424974852476794ee01f4581476185fe47cc1ea988915191d7e3af96068df3447c4d78fc08ddb444c4a291188da30afc7e046cb895e464a362c163208519f653f807f14ed19d601f96888bf70ad485245bf859a447a2dac0d3165915be2b18986894f1bbc25344ff855e42ea27acac500fe2a5a262c0cf01a62e4a261cb0b118e2c32259c1631f8112b61638fc0894f2d6c3788b48894733c4852446f966a1db447b443584924292218d10320f662241168cf11dcd108e157911e87971e5c3e990d6833f01f42ab93ad25a6067a1e3c03f298d0f1603c8bba878737dc82141d38f3e074a1dfd103074759ec8884399a11202221c4c2ad1f810c8e03e807b1799056e4a7852302b50c0637786fb18d50be68c789aa85c7440c16dc3d92085067ea3392ea82a301e4610411f80f246845f740b580f2308a04ecab300f301e404e811f05b5027604e819f16e1027616d82e30fd2063468c819f00f205441a4814f013a02d41dd82f9073241a405b8d4b0dae38c493c42f98ed22434462819f00f205441a4965d31950b8e0cf815100f20d249c384a285b702745fb819f9ad6067a0cdc1f10746066a15bc1f30635067e0cf8079029e02741dd82db0ed224048d282b707125bdc52d8b8e856f0b6c3b4890d118a01e40a8834907964a341d2819f029e02741dd82b705620e5c3f482e3039e3dd4756900e85c71fa41cb818d3022075480742db80f2053c04e8c4d072e0e241dd8866833f01e40a88349033e0e241df84b318b5067e03c81510692067c3b4928d121a23141e582b9056e0ac41cb911f06463f020cfc09d00f205441a48c4f26763132092d1c1308901e60cf876926660f1403c83a905f101e617c8079086a0b6c1d2808905c6049418083bd073201e404e842286030b6c1e183590601049604483c306b2067c3b48907126e054403c80b5171e45b4a4d86e70a824ef45c180912316242c089812485f30b6c0cf85a50ed2240c8c281510aa202d41e182f90a1a29741ac8079121a2dc432781f101120b8c483893710b6240444e809d077607441008b85208a01e404e83bb03a20f0c1b787e30b6e61e499f83212c210be60cf8769121a231403c8089171e0b8c1c483c685b701e41dd82db07122e3c17c8089033e1da448288fd00f205442378b60878b0f1403c83a9101e02741dd83b903a241121e2c3c5086201e41e1809d16e20e941ac83bb072e0bc40e88e46886310c403c8b9109862dc2218c0790bf6067c3b98768878b0f140cf8769121a23140a8807907524d445b043c580f22e4416d807907760e245c784c305f10c0603c809d07890b6e03c819f05b62d820cfc079013a0eec0e8819f19c60c02211c3bb08450f161dd81d120790efe1c4809d18990c0604e807917110b5ec3d84cd27650a4627e8a5c833f0f0c03c809d077607440cf82d706024fdc2869585070e2e245fb8c4f1432285461f81f109860224716987923121d8c61484d305210c0604e81512c8a0b845c481832a890b5e04e807905ad067e04e8e2f00f30f0c03c819f0752054425987970ed2240494097fd0602022448688c50d960e1c40b818d077e29bc5f943bf896605443cb876912024a04bfe83010112143448688c50d960e1c40b94630fa215f41a383431206461443985a5101e171c05a88d5178223bc5df43018ed2243446286cb070e0b840a8879712024a04bfe94630afa51841a1890310e61694b2e948d01120bc486e86db0d89) (q (ReplayFast.packedGroup 6 0xe8e082804d07462534773828f047a33247a680f522321d1417d43cf81ce3b9a1d1d07b009a0f3c88d8613074642ec21a90a5043217ec7a6860389fe568cb1545fb8912123c2fd9118886b013421a8ee7223e041412382c70c0333547e0443591f2222c42688d109fe529430043a3a0f60f3c1d184350099180688984ad891e3d3221ad07b2236353c8e18f4d013e00d46fd80c0879f0f3c85d98b3020a12b488f43cf820a013488f96311f8210d48b483ce8aff46c4b8f4435809a41ec1d181050e861aa495a85b72c623f040f18621223e38947738435042e1da485297710c8a00542bf91c2886b2ee416684348747013488f8105052a0a0436d8f4d217613fc42591b1058e62cc1628fc12222482c88d86132c56084411791f3220500b67128e2126de02b488183a32232447488989450852234ca448847005a3fd21d1d1fb0c0618042fc85f1016e078c0568747090e0bf41ba877d07be031c007962086c33b9c44f9112809b447c88e8105009a446c1618927236e0d841d18ee70d8a4294c59877384a6540c13e86310c662ee489091130446474c88183291fe91b161298e3887470d8488f82c31256213449391b7123a388471294a522260e8c8528973223262cc165847308fe28521d1c105047a46fc8da90bb051a3d34051802b01810d8688f82c31256213449391b1020a41ec47c8ee706c242ec1638fc109fe3d341d198b089ff00d48f743a3848e017caea97712c150d861618927236241ec47c8ee7020a0d84852821930ea0b347a68fc104fe28221b0d07b11f23b9c0828247243607fc7a680352e5507fe13f955e809b447488f810506c2189c12a804d1dce540c85d8dd131610136082911f09fe09543138699237e09f485281ff177246d40ec863d009a08848898ff522060fa430b832b0626448487e91d30eaa559a1b0d11f020a13fc082911f223a0e8c7739169214a1de4130805f01665ad449297711a6e025c04d948f0e8e5a941b082fe8d3b60f401e862b919a0fd21d1d07b223e0e8c7a6869d0c56429234ec105059a0b2c7e086c5222118ae43c81048747447c08283a309ff42ecc5984ada41612b21d1c619020a3884712827f0496429410b9635111a20f4c1e82cb2232444405b848706e9092e08282491a09041686d824b0746041440384ff0c5a010c14388e10f6513fe4b090ba849741ec86d824b223608ac3b991190c560412125d0db100e0e8c27f90a514261dcc88c810521b6353c12544ff8c7e294a1d1d0db223e13fc3b9911f07461a743a881052232436c391828716291a7608288071176436a1d1c7732232041486d907b0746446c115862b81ee3d3424785fb9df2444a1d1d0db07463f0434e862a8747436c88f85fb0746201a3bcc2cd1f811dce0828773100e010c2448f4d0902444c24290db0ef2447c39b85e12236184443390bb014623bc2108843214a0acc7e084af294213ac994932a90cf201c3b98779223e0414316804321b60a1c4d787b383fe3f04120862a8ef304143b9862d100e010c86d82af21760a1c4f84773820a12247a68481222627bc3b9911f020a12247a68481222600dc40390db01d203047e080a3135e42ea3b9c10509123d342409113006e201c86d88671116213407480c11f82028c3d943a3849e2f6a082d0db0ee6446412590db020a201c3bc83a2894328247e043a3a23a447c3b98d9107461d4c86d911b0e4e201c082804303be1284054805f005217ec02f80431c42389412080972d1215ac0a196c28ee7436c08288070ee6447c4218a2321491dce88e8807020a0e8c1f58f4d0ee6436c2fd804300c6090404b4773900e436c46c877287d7120c1f590db0ef3210c85282a921761be6142922087d7444c88d90db223e17ec021911d21b6018c12080970126108430686df058608d44939103236e05ac4c343a3820a077c403862719be096c1d182a30df218fc2f086af092e0facb0790150c161de4554855f25a20ca43e446f987460414403825b0c4e010c7108e250df21d3c24b960f089a1a3c349843b02be2aa237cd0db100e041412d804308a61be485289b9102f017c04b46f988a6018c04b45e188a6205a1d1d0db020a201c66f82852176096c6e8898c849703dc7a64105a0f6436c2f0911b045604143a9911d22321ca412590a516120b84158826707462cca125d07b0bc2041488e8807291e018ca0a824a8bd306d4b5b424b900e018c86d911b045644643948619223e60f436f8639124e1084213809723622474889824b1386199c88180393106141c7fa45e1a23a436c08291190e5241ec34e90a51426436c0f5c2130c3207ac30c8885111a228441e86bf056217a4888836d23ba43f2250d11f22323f04bcd84a0820b447486d907b020a3d3415380350bc2429434e911b0e4e08ac499962f11161a6434f884d223e42ec060809f2359178601a90db0c32201c10989c3111a20f415485e08d3b333c40345e181d260fc37c90ba820b447486d907b0c32201c70f8e23007e120c889803d142e446c393822b1386281c1fc8889111a1084430883d11720b0c2f086c30d7e447c33385a70d3e1a6c34e90bb2d9e26bc4ac89631f82217c47882b32e2a4294082812300c6053c04a4a17a0f600f488e90db0c32285c85282131386223441e983f223e288e5098a1d935e26e250bc063049e) (ReplayFast.packedGroup 6 0x2ee413e90bb05fe23bc5464637a14a00140638f4d223a41ec5dc82a530ea2214447888b11a21e2c31b8ee705fe1d8454691110596447c1648fc1135e017c059962101b65164376d48f2d1118de5dc907b0c32429402d876122220b2c88f899f27e60b2431b911b1f821a3436586250dd91e2e88e80c71e9a00143c5907b009a1f5c42788d9114a013403c9103310618c46f082f31775213e7a68ee701ea2ee488c827d0e7e62ca3ebc07917ae0bcc5dc478b8e2e013403c98750c322ee444682f3107a2f4c5eb962f0d86410c3eb87ef249607543b181db17a1001685280050f16233442788bb1dce0b6444f827d2176410c17f88ef857a37da466d0a50f1622ec77388a5311122ee1109103109f410c321c3d905fd00163c590a5000a3b9c17f8643109e446c11182e2909f189c36888cc8c87213c17f40059c4a388410b8225044241ec88d9103101a190c320904307b200140ea478b818e3d3445d90a50f163b9c46c911b0446229488148d98e7a189c466d50331651e2e112911b0e8e1e2a45dd0a520f6622410b8ee7114b410c1ec89ec913f378466f86310f8d210e05b8711243a238442148798abe15a443148678b0e47421d1c5872951031e06383a304fe0bea42acbd500f22c2240dcc7b00f22d521d1c0c7214a42ec17d828d0ec20e8a385c9ed20850bde356864710361c2a063c855214a07fc88f911d015a09fc4f480c720f6012c01f86191dce085c02d836122361d1c88c80ef1f820b2c016986d05ed2156c59873d223a000488d47df88f647d2193c7df24f616dc2f98eab0b2e0c9a427c2db3111211e31391cc8d571aac38648438c9212e241cc6bf241120862349632903b46ec16147cf80d257523d9c63b0c26199cae8962a8efb5a1c69887148ed305bc0b085428dfb0b741708bd48dcb4cdc3e646d18c4e472a35fc5c7143d0706a1981c08aff1c1400a87010dfa4c744528cc6855b0ab47cd82a91f190ab61568d4c8a6f18fc3138690878f0f1c13744a392d214aca7144318a66164c410435180c20594049816107c909ee0ee8cf8831701840494125812e026c2b69892820b1864b16898a809b0414026812503160a3c4a68ee70e7218b435286e506a242947128e210b6e06dc85d82d9057a0f0c17e418b809a041409287391c42389483d818b042210c413d8ee719e2429410c911b0c4214dc3e7921508421154229844d0f7a44648898543094600f430f83f52176234c427857f09fe3d322bfc03f02c909ee83d86a50e7201cc10b8da70ed2429431f920b12cd062e83d8125009a04140c58ee704f6446425190bb0afe3d3401a84ff109646c48a981d70c26444c88d8261089a1f3a2bfccf1214a1b4414a8a088947049408296311a9e3f040758f4c84f7049402681051c4238942408489090a444c7a681b7217613fcad181d6836f1a9439c828104f61f8c3f490770dc9062e0828073036e42940c590bb079f0afc2fd8fc08317049408296311a9e062a0dbc073009a0494082864b231a11a40db9633041d06de092804d09124b0c0c5cf4d079e3f02092c04d020a4474092911b0c1a00047a684a30afe06dc7738cf1214a088c881818b2232125c39286332a060ca44a990ba8317013408281b71dce33c485284a30afe08440c5457f89460414026911d024a446c000860d036e3b9c67882530086429431d857f2232125c39286332a0642ec34f82bf0d7e3f04493805f123a025c21086688aff33c4852825303171cfc0c58fc10b6209f417d418b8e7e12bc99598c305fe0ed40c541b7820a013488e8125223600047a6878b024a446c2bf90a5020a013488e80011e9a2784082804d0e7e4474092911b00023d3401584a31c42389499598c3127e42ec8f7884b236e529415e9113222211cc23f81b7103a16722bfc105009a128c11e86c08947049488d804d020a41ec2bf8da70432128a2bfc105009a4474092911b00023d3401a9875110a222c447884d09fe030485d800701423f04250911901ea3b9c67893f32149128639f932b0d96630c323949e8003000483d828d03fe42ec2bf8ee719e2429415f84a08aff000483d828d00920d4485281ff21760afca858fc086a308f4b1e8fc101de0d4417d400183fe42ec34f824b1dce33c4852821919e242940ff90bb0d3e183415f8fc100be575425791190e4a1afc4918927111e46c44e1800127e5092e30688f911162234468883d294a1afc889872509064462092d11d009a041439e863f049642943628f4d0efa15fc41c8843020a01341088627100e42ec051802b024a47ba2bfc77d04220414026824b214a1b1439e857f054a0bea2bfc24b214a1df483d82171dce041402686c51e9a00d421882110c7e1cf48c987b31f8245cc050868f01821894425857f22251ece8c98469243a017c36580b305fe036c24c83d929651df6082804d049642943628f4d0c7e1cf488e877d20f6189c12a8839100e42ec3d988439dce178422684968f6700ac3d9884b23dd201e13e86af1b091ece21091b7132603d4889844522311df6082804d049642943628f4d0c7e1cf488e803530ea222c42684ff018242ec05091931f8212bc42a9119092e03d4b078ee68aff00f42bf46c583fe42ec36881ff217617ee821816307470af488841ff8d5e07fa026c105223e01341d190a5086b0b347e096313165))) (q (ReplayFast.packedGroup 6 0x4474002800121b61c9c88d845523ca3f02000c23d223a00141098249048e446c7738719223e00047a682b381ce0c9a125d07b05c6001211ec00504960acc17e823d048208fc86d8ee707ca0f7422a8fc102ca1e6217ec2b3223a42ec34f800520f60bf486d82af223e1154193c1a11f810bf61088247020a3b9a162c2c51bed0b8e1718257845a08bc12b424ba176013403c80050566092c11e824121b63b9c5f7845505463f0421186eb1415092e159911d21761a7c0268079000a41ec5f782a505420924123911b04963b9a159d0bb000a084c86d82b32c7a0e22159c2130f72436a12bd11b1ba23b9a109c0050d8242ec88f9043058a0b1c259911082cb01a40da96a0813306d4b8e405d81323a6a016d0770e2245cc8e64005800a429402e802d21b60bf40b28f4d05663f0410982571179084e86d82a706a1059686d90a502ca0acc7e0844121b64294109826882cb436c1598fc102ca3b9c131878485fb00b44fe90da805b0174852911d000a0b64016911b040642ec17e87190e4a447c88c84a11f820b241e142fd85ea022215ac60d2442465488f804b007e0d82101d0a505b207ae15e83c2805b017400282ef214a4474108825504c2097c83d8ee70c320f3c85d802d1e9a039c7e088e11ed2447a016c05b2442447c016877880bb013403c800500ba0c9c02e90db214a080c0f582b5050a28244dc41eb840607ac02e80050e16099a101c1eb00ba436c852800504d20ad414289aa80bb44740f5911b214a18ec0268079000a084417e8f4d069e094c12e907b220661d45f7888505e20a94447850f0e321c9488f9119135e3f0402e82028a1f61d4446883d0c1a1ecc40d87ad2c5e1b0c34d924a869f4294773850f009a01e41a790bb04fa2fba1a7c2bf1f820af41a7450f85fa3d340f5911b009a01e4852911d000a084483d987517de2234152883d1172039c4b98fc12232128446a44558a2e436a220c28506a3238414841eb809a01e41a881eb000a0c9e5f781f1054d07ae1a890db214a44740f587170e3a1ca488f91190c7e0acc7e086cb142507ae852832703d50ad650990da83d7447485290db009a01e483d8bef03d60a820b2c2b5223e03e488c873b02c90d46852804d00f2001412a82611dce0bf47a68bef05e20a940738fc101ea44640b2911f05960d3e88881f520850bf61a88717069e42ec13f82fc869f42942fd834f1f810d4605d90a5000a0b64026807906a2110440d85a50d8a637462f84cb2ee231aa220c04d00f20bc45f74351a14a0d3e36285be84af095c3c242ad8a825e020e9c0ad050a27a20b9c7dd2b75059631f86ca81333c7c0738f74800b00140268079223a429486d81650132446c393821f17aa074c1568043177205cc151834f05663f044d78817223e108436f434fa1b63d3407b911882e7436c88d821f177205940268079223a1c9c5ea81d302e60ab686d821f17720a9c109c2b1056644447e083b12d6d074e86d821f0c763b9c0e98799043e0d420e9cee7223a436c39381d31415026600290a502ca436c88e804d00f202645dc834f04263b9c220845517aa0d5c15682a30f0a26e2156c07917aa0d5c1ee83e517720a142f482ac88ab1ca438e91190bc2447a220c2131dce436c026816501322ee483d82a7088210842268a072225084e0b2804d21b6084c3cc809906a305cc5dc4213a1b6013404c821317710d3e88e90db009a02647128e2100f21a4c210834f1dce5a9422684552232444c3948a0717aa41eca4783512ed90d3e86d804d01322ee410986d105230ad488f4213a1b60a8415a80ed223e03e47e0863f0d96446204cc213043a086c83d8ee722060cac194831322423fd487e875505221eac04c8421089a186c88942919fea4484349844d08aa444c287829082cb436c88e871702ca1eac1a7911b0ea61d2c31d860d043e0acc3338fc11232223c29b89af142514de86d821f0c7633ac773434fa1b61a0c04c8bb9069e18dc7734441ac1626e204cce251c42084c10e821b20f63b9c881835d00861f0c3de809907d701848e24165a1b6059488d87530e96087c220853707d62ee450e82a28a6f436c10f8bb9143a0a82220c71702ca446c3a9863b21b6087c0e98ee70f320c9e02490db05663f040b9950a83a73b9c88e860d20f623e45dc888d054e22e43348483305d059686d8165069e3b9c3b082b31f8218fc80a91130ee614dc02181df17720134b4481d306aa0f941ee87850bd20a8a0e9c4410e76446431f8e251c4201e45e989dd09960c9c0e99043179e2f443b4870522421d6cb034773977241ec1538a070842582a3b0d0db17721d3c229863785663f0440b960b00860a9a1a7c2b5223e1cec5054173850a284a0b2d0db223a0134109821d043641ec773910306520c4c021862706563fd487e9121020e18540b28d77202a1a44889845509fa143c467814f0dad05967128e2108a61a440b981652b290ab61568faa824b1eec3df93d70249031e2c496e2800b1dcc00290a50ec21dcc31b87ab000a013403c80c71e9a447483d98751772222445682ff151a0f641a791028ee71c5c31b87ab000a031c7a690a5223a1e2c83d884f11b2446c31d860d0cce246c47f88cb0c1a1dcc3fc478b8e2e1eac02680790f662ee488d82f30e8e1a0c5e9911909a22f3231bc0050f1618dc852876185b2) (q (ReplayFast.packedGroup 6 0x241c55f8ce515291e2e04482e50f1602223d9c3b129391e7653880fa8f171e2c5fe8ac10f3a0d4c3d98c5a8f3b2f243ce8c5a8f67135496e8907126e243442d83910dde1e745e487ad85de07c43cc479da5ba241c49b84d525b61bbc03d93790cc6348c61d9745185d1e2e3c592dd1202241c94089370f3a1eb43d983b1293a2ffa3d9d2dd120e24dc4828895179608ee26a807b18b2348c9d182cd04751eb63e986ef28f220545fd83a509aa527496d8bc70cc601ec9bc8c2d1a465d1461c479da5ba241c49b890d10b60e441ab87610f8e490432983b1288a03248f284d502021cc4399807300021e743f982cb22591e2e3c58ac30dde5814a4a896f255a31da3c5c78b15851e763e390b30ca6625a3bcc3b103e20bbc5be96bb0ef11e6e064923f2d751e66398872f0ca61adc1378d67054d1e2e55186ef0fa60d5c1c884d518ee240448189072502461449b881125b61cbc3c9879b0f3a194c35b86bb0d721e2c2108663152a07c417796728f1725ec1ab8ab50ad21f2c3b1878901a25e5c4aa803b2a651e1666a82070ef3052ca224773818a1a5a3b0c7630f121bcc0684737885e13f491d470b8df612a2375cc1b0dbf01e4591466b8abe13cc0c685c70b66314425289650f9619ac42043e39402256ca018c16879b0f8c1d283cc8da32e5c03c8af68d8b162499e46c380f22caa354cbbb1846295c60f46a786b61e1caa4469b8a8e317219ec1e503c60cf234bc1e32ad62572348c5a3139d19f604084cf0cc64bb2334c4c90de22952333cb31022e2bda1e6d03d079a293c11a905889e3044c09884f1249e034231dc23504364042099c7630eda04cc06844038aba100a200c55d080118de269807d11fa4eb496988f3100118b612e87cc8c3714f42968df88c030bec5f745fb89824ff406845b18b6219f22dfccb703ba333228ec51d1cf116ee10c8ec08b63053c03d87668b4f3fac91290608aaf01e460a454d96ba01e46434537968e01e46374517990a01e45ac44b180fa155c1a484b08a1f16ec94f86a68a0b0b9437884a8872f4bc4296925487230e441cb44b380fa134c77744b189a64ac44a7865f16ee22fa1cbd73b072e0bea256d4a728dd115603c8b2680cb01948cb4061812a0184032919a888301e45894111824e044221dc54d023a055a21acb9500f22bd2211c14f122a307a1f7c0c526c90fb63888ea486030c04bb943cf9d2e40ac1188ffe87873a6478e80e71ee50efe03c8b1c87131334c144361926a1cca1a8c3490cbe01f42698da8869f11b40618194864f01e453d42fd826e242a17dc07916210b8e03c8a78858b03c407b8e64857703d478242b5922a2482159ce9925ce40ea148c6d711ed09ee2d396ce84db0b1c1668eb484af01ec03f8ad283d707ac78880f51f9d07ae07780e71ea901360268f3501de3c0a026c0e701ea3e7a000c291000207ac17f400183d63b9c02680790002095c136911918be03d4256845a84db095c88d829100023b9c0f5804d00f22fbc147907b11f2222c46894a50902444a12bcee70522095c7e081eb009a01e4000825f04da446462f80f520863d340ea81d103660a540549489231509b677382571f82482c85280012c6242ec160911f095e09ea12bc26d000107ae14882d903d6000412b96312176068488f82c5208509b607780e704d9083e410820e856310843484299850e46d2148d0db1dce24bc000426d9e9a122488c42038276154ca2141eb800242940f582030e720a62101d0a521b60a4477381eb21b6000439b8a0a83d7429410181eb04d90a6621a911e83d70b6400082992c6207ac85d429980023f0415f90bb05020bea13dc63f231909b685290db052242942588ee721b6282c15882993185080e13d826d000258c410190ba84db3b9c86d826d14150a661d9911084db000414c90db04f6429415995f904da0d0c14880010d4a12bc00a98c3263a1fa441183a5077d0ace86d800105221a9425794ba84f742947e0869705de09ec15982c9057e444485d83b310850ace2df8fc084f73f0485285bf214a1a5c7e08e251c42000424281b70b61095e7e08ee704ae03bc88c42579f823b9c000848901ce3d32125c6a9050e18b46c2423f847e2692120c5c506e908fe03c8a4282930524c1a421387da0fbc282415f889a0114347914b02be10ea0b2c6850d06025a04cc27b1b9d001629a817a800300140008165237e436c10982411dce026437c8798813305940028213000246fc86d823f223e092c1f283dd057602647e0424b82ca084c0f8804d047b01e45f74213800a1b0400281650002447c30091bf0576436a0b2c00504260acc11e824b0426436c002911f04ae560415c82bb22223f040b296b284af084c002800121b6447c15d891e847b084c86d8005047a095a159d0db047b06847e08d930479095e109804d00f2436c5f782a7000a447c15c82bb22223f040b290428497084c86d80050d82447c15d8600847b03b47734213a0f6084c000823d03fe3d34002824705663b9a11ec0050492446c88e911f0e321a6410882570001084e00286c1000241ec88e911f0d32084c125823d22361c6412bc25704fe0ad211ecd050009084e88f8005000241ec88e823d0426447488f8699009a01e45f7827f04af58bc7a6423d800a41ec12b9103049a38e46d342138e32341488d4001847a) (ReplayFast.packedGroup 6 0x24049408079183e3084af680888cef172496e8907126e24149698903230a2404940855300f23084611808918321f4c37786f3023a206440887630f26148c93c8157068601cc3e487c7000215a432987f3182a10a4396466b86b60d021f1ca05183e0f8c61045e380f2307c9988c2082ab1e245028a010cd62aa4284834306b6044c60a815501022eea1ebc7630f1a1bcc52e43a18b4a01e43548088813b01d404e42cb8fba4a4a07ec07917de01d61c8807501fa0bd41a9957681fb0b2c03a839101fa1b646e183b113c60c5c1d040fd80ea0b2c07e83b10dee2b0462b8bc90b4a580c48292d310d2178cabc42cb859603f41c8807917fa06341d887e326220dfc1c0877f062e57341eb83e08bc730bc089811d24460342165c0fd00f22ff4988877f150d0b0e1da83dc81fb0e441d880752c2e01d41c885e305e637b45ff80fd00ea178c33b83b10f0a0e4417992dd12024a04a3c946105b201e416782cb107a0d2c09982c28cef01d42f182f30faa01d42f182f300f220f403a83b10bc60bcc3cd8bfb01fa0e4403a85e305e60ec42bb83570ec21f1c91486770e8e1cf46c887750daa2fca3cdcbfb072201e41ab877f07bd178e07e85e32e2e240c4829185266203443cd889525a62f2c8338830912b0e444f3966524aa0c5c18a852d257920c661895790226488a3eac3911bda2ffa3cdc5e30df70ec43c2971712024a043cb8a0c8bc701d41d887d501fa0e442bb86fb18b21fa44f390692cca27148b68317019215fc5088bc7185a0b742f146fb81fa154cb81890525a601d41d887d5072215dc0c68a27178e01ec36a8c392806034408e967f02a91b5637d937885870b6c84e40fd80ea03f41798aa281fb0e441d8857700ea01e43ea82c32c2e1fa44f390692cca49544e2916d06260c5c18a9821068614b43c980c90e0a15fc36a82a70176284495e829118922a7456d8257099603f2161c3b107225854161479983e20c6c3e842c395860b0c2a889812b1a0ec43c283910aee063403a87d32e2e4c04480928110221e64068971712024a044ad9403156d1e66b8b890511fa240c93485510b4a461c3b683790f5e1fdc01d819b0c1a249c8db83f5294a108404d915485870ec43ea8abe83375c5c48288fd120649a42a885a50eda1fdc16187ae830b08c4839413d8ec252c2099c90d10b62414969807b016f4eacabc40a5920a4b4c481918510e60474ab6881902ae06640c2813d14e101d604480b7076a02941c884d5113e225403a879903360bbc0f88c77121a241c42d89370265066e26a85a503351e6626a85a506a6066e56093f1120a4b4c0cd43afa8e62df203ac89f09aa02dc1c89713121a241c42d893700ea0bbc1a981f102670b943cc407580ea04cc26a9713121a216c48292d3113e02dc1da83910f360b941d783d915190ebe1c880b7076a1354b89890525a6243442d813300ea22543cd89e7062a227c4e68275120e24dc481918505b62f1c9988a5d075e032468f81971fe51e6e03d82eb114a0b6a03ac13309aa5c4c4838937121a216c48292d3112a227c05b83b5072227343c2807505b209f43cd89c522da032437384a102021cbc3989083178e42a435d8655133d1e6e16c807b114a622203ac79b05ca1354b898903230a4cc452e85a5120a4b4c688839113ce241c49b890d10b6203c03c8075114a01f45b68bbc875f06341c88577288a0e1429786e70e62277c16a81c080eb1e140d190d5211e0ebc16482cb116e0404398883100ea4fca3cdc2e507221354b89890d10b62414969879b114a01ec5e348a58aa613540818d23032e2fe23cdc78521aa43248478bc705922f72099c89f016e04cc17281f106a60bbc26a9713120e24dc486885b07221e663cc879b1be10b6e16d90da8267229405b889f139a2a542a8839113ce0c2c3f484d52e26241c49b890511fa0ed433093a313021b9c3788829070a2adc2a0879301b21a5c09987ae914b225455f489f816e0e446f64895816e0ed41bb40b78b9202da180c71706011fe61c8911a884714cc3fc4213842657721a2c34508450a4e3f68292911b0e44b77484f8722354a21ac0d10869210e1c89340867f0e4419f433b87220cea1a0c39106810ce61c88338866f0e4419b48418722596241ecbb905ea2fba36ec5c30db9208e1728c92894b14cc25248218bde2d922fec3910bf9206e1c896cc86670e44199481787223d9a20fc4f9083d1fe629388a68fb70e44b6847d7872253623e8c39120711ee62698d828f17085c7b4457d8722436a11dc07917c5066e62b8d11179102de044878b0f7208ec05b857d2622066a2bec23b17fe02de96e890125020e443cb86ef280a20442be83a50fa2527405b423ba5ba241c49b8905112a1f5c3fc87db05ca08ec3d98bec8ff3304c3edd2dd120e24dc6c495190fb3194c35b87bd85ca2d9a3dcc7bd15861eac3cb87b9154652741d292de8f7b1e2c55f96271545066e06886f30f7a1d8c1a9819b2d4601043bc40b78b8e01e40c68381016e352c3bf85b7131d15f696e890125021bbca3b87d90fb61f442be85a50f2e5de4483893712064614439839113aa274c17284d525b64ef44fa86550cb21adc47d93411192034440c899302551f5e96e8907126e0e4437782e509aa1f8c39786b726820344379876326d11ef608e96f317951ee637784d518ee)))) (q (q (ReplayFast.packedGroup 6 0xec5b840d781ae316211ed15912024a04b64944d1581066e0cd80d1007604843b686f31521066e01d8b8c82af17f447341518722363209ec04300820d02090c03b171d02061d2808082334a143418df28103151c2d285cf12024694940808103064e6c56182831581020601d8b9100762e3c2a385a50b9e2414969835700762a44980811d027a1d843c9852302ae2d849f480811705035e6f58088816b07940ef833281071e5c940854709da16942dc876d06f251e48c387d30f5e046431c861110be066c3508923114223ec18284ee80eb33dc3eb40538722410a01dc0750076014c2868151016a07a401d80750a1a05442e48c9f072241a405980c9028a279c3f49585031a01e419e85c7002a020c49c890111be048406b830307e608f42e6892487e713cc5e6920108c65cb2181c03b00ea14340a881e90b92327c06480831272240446f87e9076e035c2658b17121a216c48293ad11fa15442d293710aae08f43b187af2cd2563a11ec5c700ea00ec286815103d20cf42e48c9f028a0edcac2839120d202cc00a89e7061a06340988403080200a489b87a705f208f2090c56112160c64b044083872200ec03a850d02a2279c186906903d2172464f8079067a020c2d28c6d0242132c46e403b8c5600ea0aec33d029900ee0a8803b00a602d638292bf0a7a429a01dc1e900f230640f485c900ea054464f839120d2249402f89b500a600ec1cd823c807707a42e4807502a2327c02f8055080a05140ae8939120a23f448088df120615441c889e7060603243f483b7010601e460b8b1708ce2f645e889db13b2461c1bc84650f5e00ec1f981190cae02d2233c939120a4eb447e807903d201d40a29371184211961bc957102260d0c8c58c14880b07a403c84cb182d05760a8839113ce0c3483481e90b92327c03c833d010631d48ac890d10b6048604181e900f231b426589b5002a02cc03a958500a6249402f823d04ee0e6c5eb877f18c615acbd48120816b460c2bc846508ce5e7a029c053016a1fa40c6839120d203346ad4053811201e40f480b50b9201d464f808317de0cf41c89585139a014c0ae841501b215ac13b87e9076e0514a4f89c9095e63444728697263a101422c45cd86420c5c66e4053816a01e40f485c900ea327c0a284d5010629742a385a50b9a2fbc4e69585120a23f430b80530d3603641db818d0b6e1b8cbfc877330451a6ea4f8793182a5024610405383d202d42e48075193e020c52e861701b20e444f3830d00f203240a284d50a8e16942e6890d10b62fbc4e687e92b0a0edc0c68a4b134e318c34b80ff020201fc09681f9017601cc5eb9851111a014c4ab93c88c2f01e40f480b517de05766ad89cc816b07a430b80b48107185c0f4807500f21a6cc2f8a5102ba020a34dc1e900ea172434d8c9f067a1e8495f81451cb20e44ac2835d13ce41a46b1830d0dae57f4a91812d03f21e1c1a046d786ba15b48c989250c7e017c3e583210b011a6e36b878307221f8c0f480791a162fba1f7c6e1291e0fba0a8c07903d2054230bc6170c5707a46b5823c8c2f07a403c880f02a3280404140d783d201e460b408383d201e4611808303d20542041c0830e5a1e3430b81e90b9251841d289cb01ae036403a9585318a1e7c014461783d201e42d28205182d0486272919c81071cb40f4869b02a210842d287d30f1a1e5cb8b890112064a0493494790106461c1bc876d02421fdc0cd86170c551a6e39681e902a216942e481e900f21a6c2e7890d10b6241447e890324d2240494087d30f1a1e5ca309479074a272c0648083230e0de413d876d0336065c3d78927236e52942a280fa8f1b07a403c8c1e8e5b1b5c39681e901691dfe03f97aa8e5b01d4b6e81e900f230840f480791832169410287d303d201d42e4807922b224044868c172502216c39689cb074a2054373955c8e5b2814ac2856d028a032406c80d7005204b418c8581177601cc04682dd246e3052102c0d304091b5e03a835d0dad1b6635b97470d9e1ef49688e488daf07a403c8075011230846118c7709aa1bbc4808907250224dc72794948d5302ec0cb849707e2502a33bc2e501a6040232ac1e503be0ce22e5c5a5033a493c04144cf8b96133c33197488beb1a4c2b5976c8bc740f480c8d7b0446416434985f52c0e23021f1c71921d10f5eb9e8fea874307942fb81df0c121e4419c41e9a2fe01d20ddcea9206603cc793415580f60bac69140fd8d3e46ac13940cd89e6226a04ed2db0dde0b9432c86552d5e51da03ac0fd0722063404e80cd0fc6357c03a83b72a1e30341eb987880eb03f4066809d00ea390c98886d719421bca03ac0cd0fde027496e8903230a03f403a83910b9201e40ea815526220e8482186d7042207c4803838d103200f444381e882ab1e0cc3c40cd819a01d42e48a5a819b19dc03a809d25ba240c8c2818d00f203342f186d718464b74480928100f20f8a066c07500f2308c33b85c900ea075404e92dd120a4b4c0c68079184203340aa8c18819b4b7448292d312024a042a980790de604743b180cd03760e94a1787930a4649e4975834327d23052066c137019a055c03d8bba8cef027403a80790d5201d403c8c2300ea02740c685c725ba241c49b839100f2281450080890cee135496d87890abe31442d98653094a1f12354cc2325ba) (q (ReplayFast.packedGroup 6 0x100206bc3b30fd20274b6e81830b4a022426a8c77019e24044838cc3234a237c49b80d70609155e04e82b32dba0d540988561022a3164b8b890d10b613be04484d5019e551cc639826880b16946908c592e2e24048d280cf138d0ace15984ef0aae0d5c2bc827b2cea1c1455f971712024694202457989de0acc01d85c904f614061798391076614022abc4ef072200ec2e4827b039a599a280c1cd07c113c6110823321310ace159834306a60d5c27785a501122a5455f94f309aa033c5b442b385662a8c277c0cf04050ace2e4803b039a0e4404e84ef04f60ecc3f483db151a0bbcb6582b301361424911878f066a33fc5b742b387220ecc1ed82ef151a13c474c900d0566085c67f81fb200113c62808221045a08e47fd84f1202114067498223042a3a8474884f183f633fa277c5c9007607341c8818307be0e9496c44ed87ae410a233c577287d11962ae835706a60e4467f85ef0bd6100418a9334880333fc9098400880b2a8cc6d8bf287e70c7495e4379822a2ffa141c18325b209ee08a8ac2847b0c7462041998926353c24a40e581ce3bba04ec00d2fd2022400685b701a2151c2e485a530fe173c4819185013a240426a8183121a216c8d2808330f21b8c3b1979707e256c405d8cd7092e126c26b846329a6578461e409d811200ec006987f01a2151c2d285cf12024a040728907126e1fbc5c6803b137600ec4db809d1721048666e8b4c813b135404e40e5a7420032040d7490b9d0036040839106aa00340cc80e52cca0bcc5fe40e581a204840c185470b4a173c481887301ca243442d8905275a02040cc9257001a0d5403c8a2d011228a42f28c572b62033caa38eb9017a01cc09b85210a46050409f882b11620e3427885cb231630bc32f873682430034090419981a2151c006819380761694095cb8f014b173c4808059ac4a316a006c08106aa0e440068059076659948b682f30dce1c14052977b17e50296179828280b31694068800d00b2060c2a385cf014a243442d890511fa2404040835501060bcc0679625288628c462c8523028204fc1bc876d230e1ebcab8811303321e645e540a58a8e173c48091a50106546c37b4083ac4a2ffa02cc00d0102034402c85470b4a173c48288fd120649a4480803b137626dc5c88b8d0fa6020c1bc819304f501662d280d10a8e0d542e78903230a02d4486885b12024a042b6835529e200ec2d289bd17221f4c1028b8516e21bdc1798877074a08f45b08209102a2e0c16e807f213613441668100801b0224068805909aa553c4838937121a216c48088df234a020400692570fd20ecc1aa8547014a15ac09580d706f2044c0679547318e510a06bc56b2b0a0e4451382e514d6239461c841501ad04ae06884d52a9e243442d854717f6033caa38379288601cc08996ea814b034426a954f120e24dc486885b24ae1fa41d9812b060a0de408981570eda1354aa7890d10b6241447e8547019e0b94a2180a50a46524c5de96690f5d0c1626a8c2d019e56c4aa38303017601cc5e396910fb236e2095c4d52a9e495c1d98bf117f60b94052405981120344006925701020eccac283550722016206bd77109ae1b9caa1845e80b3151c2d285cf121a216c3f4803b137a2dc45c68379230e0b9408983f100b22e140528b830ad6105447284d708b102964838937120a23f4a0496df2779016617284d50ede19dc3348b8300e6194cbd7400d860a02040528c5501a20d5406b84d50306151c2d285cf120621cc0728907126e243442d91851202237c8d28a351462033c17295b12a8e29aca2180bd00e6016461e8137027e462c00697710226234c3738501294a1cc206bc0d10a8e16942e7890107e6035c2a385a50b9e241447e8c31019e04aca04440385d6133a1f9c4d501a2151c2d285cf12062ffc486885b230a00ec51b8c31019e56c4aa385d5060602ec03996472d22193c0f882ef0d9e0c3441d40a5860a029406843058102169401d80d10a8e173c4809281060a0224199cb910dde51e45c643058b4a00ec06885470b9e240c8c28355016a241c49b83910ada022426a82e5060a2e0c19989d116fe0fcc36c84d722e6446406486a931b90fce070876b174d0c1601d80d10a8e16942e7808909aa0d544838937121a216c182433389aa151c2e78907126e240c8c2890125021f4c10292db0dde2e1432988110f261f2cc6b922e860b0e445c8808925b61bbc1728b710cc61eb45b0430385d6555a11ec4df0231066e2c6882883330b7432e866504721e72052c5470b4a59542e74081810203448ac8547014a2b04068854722b2241447e8901014a06640cd8343047a0ecc3f48abf2efa55c211ecabf2b1a55c20cdc0d10a8e172401d81cd22b22404052819907222afc11e96671585066692b9625158504ae2919442814b2414969890310e624048d28183023a04eca2598a5025502060cd80d10b9200ec0e6839124ae0d5c052808107bd02961ab925700760a0c5c7808901a200ec2a38a91023a16942e7890310e61bcc3f88391120e24dc48092810b92073405287f303322a341ed83a518022e420ccc4d500760bac39786ef17210296068803b0a8e2a4408e85a50b9e240c43986f30fe21dc41c892690b9207347f381990ffa588c05d86b72d22081c80781d916c2241496993ad0a8e01ec33e80a48507) (ReplayFast.packedGroup 6 0xd4c08981752d6a38e480c97511ef9063e595800d189d00561aa828d04fe2a34179917f00da0e4c1d987e92d960e040c780151b62615cb509172802b0054ba098571b610f3e111900886ab01b47194353a4c2152c62680a58b42029218bd69306710c568c281130a050bf62a8866118165e8a16ac55b05a90a16142808885eb077c0f186db05410a163cb96a684af4b54688422b89aa0202114c3cf04523a4411b900480db35ac03642079c725bea05bcfe1043e3fa2036c06d016e071c1c983b1040e2a341f0420780da02dc0e392e3029604dc29798d907620d4c3c292c522fe0e4c1a1822b05e647ac2ed85df01a24cd4af298c3062e09fc140827d124a137404d83570d260c5414282071b4e0f5c5944207840e095c754420781a2081c3b68be9276e2d6a142c693157e369c14283d715110a163d5876d0d2641c2115c06d016e071c17a42078ab203443b680890dde54d208ec55922cd01b61ab811d016e01b49b980d080db047410380b700da0f6427d8185a2d6139c36d85af1531047610380b700da07241a9834305fa03440c29647050a08ac08e916511d62daa115ca9d1542231c54f418580da02dc17e82dd03920f641e98353072645ac2d7809b0d2608ac76e81850a450bf61ec83d3016e0e4c2ad93fd0d62115c16dc4811be908ae18988630a4a08ac1bd4207816e01b41e9949b0a5a4bc403683d329361e9c29683930fd2209405b83d929c6464c387837b0d4a2a0a036c357016e0d4c10383d123d60344036832906560b6ca6282fc85b747ac06882db05fb218c2d342db876617042b7957b0ac6038438885832d363dc2036c355016e081c1e883b306a60b6c036957d0b5e177426c80e11b5d0b6eabe91eb076617041c985af0bb6177429384d901c21c4416d833f1a6208247b842db86e20dbc1b6859d08ee0a7a142c4c3161d081e05b835307260d542028a8d050a081c18a806d266a55ecc424285862609f41bd4207816e47ac0688353050a081c00791eb041234c42f7916b081a169a142c285080a5d3c5464285816e45ac670420da63a526a036c209040e0834326962300da466a115c287050a126a099cf610fe63d9205bc35705fa313411582fd02661f4c2ab80b705e60f649718a8d026e312c04486ef28ee51c49c740b786a604cc17e822b0aae0ec43c284e90726312c3cb8bc307620b7403d82db141a426c86e896b12da0b249698857016d155e8bf8aba84570bf41158c4e89d32c8c17ec357026600ec594813300760ec48bf82fd05e60f6454695cd019229ec0aa808885fb04cc01d8b2705fa0d4c37d813285fb04cc01d822b16550ace75e8938826708ac1aa813305660d5c2ab42b3964604ce1ab835506a60acc2748355045604cc62d8b8f289a0bf2099c4e906aa08ac1c9808317222a440998b8c89d30d5c11583550a8a13a22abcb89189e0bf409d8c4d03061f4c625958b279d0ace1598b608a8b2bb45959871164d13a65ae8b5f09d22bf2099c79712722404940949528c2151416781328a03169420080a4826704cc16d44e99af22a22232d717165108ae11584e9112a140222bc32906560c4c99a92ba84570ecc1c9822b05e60f841aa81cc84570d4c1158355039a11941d9839307c2495c28084570fd25b2c5939059203208648038329051a13b2280c22b24ae13be1f78c4a8047008c00b8011003e119a232d257178d115e92b86930aba13ba1f7c09d164d08ae1c983b30aee1fa41a9834308ca0344280917f13ce41a4274831706262094a4d89c50dce1e4c064822b0afe1c1436d8a11054e0fbc329857908ae2a6c58387b517cd115e2ab85b70f6a326422b8c8c8b6f2b64b3b8ad08aaf2a145a18b3d08af0b7425443ef8ea6120c31a422b8a0206341d9949b0fd2209423289c50f4e1e4c29e852d0726279c1a9917f06260c540a8981109d241a406883431ab61b2c06c845707de08ac4898a9b160e4d245f3422b99c208acb4443efa4ae1fa41d983932d8233fc1f7846688af00ec8ac890511fa55c4594422b87fe115a114c3cf045608a4750450188ca034492b87e907660d4c1c9835502a214040e696cb0aae0f8416c80890cc2148c9ef8cff0c4e1894ba7936b0b4d15e6068809d22b2241447e87b10eda2ca22abcbc3013a2bfa232c465112a13a61ec84e888cb0d542324523a0b20f6487944efa4ae0ecc1828cff062a4cd42f544658a0207341a9846509de0224b588b6089df07341a980892d620ace5e18aff05662f22232d25707661194349440587260f8217ecabb14f60acc56042f58726571a00ec01d1b0108f613e89f6810702741c882b306aa0bf420096dd047a0bd4b3283f32e2e020c480423d88020bf41598355013a04c44208561007608f43c78405076617b46634405813a0acc1aa84012dba04c42b0823d0ec62fec5ff9717120a23f42a887970f5e2ee4332973917e1100604e82b306aa0bf417996dd072259940c18401074a1012200c2b306aa0e7417e43f3822a316219dc1310ac20d041f9833a85fb0acc1aa809d0262158420096dd09de0274b6e808917f65c5c486885b09aa033caa3982700e60bf2277c09d047a1d8c2778bfb0a46033cc1344ef81122fec2a89717120a23f43d78661177108f61a0823d067510061598557013a04c406b9717121a216c1aa856109dd0c163498cff0bde))) (q (ReplayFast.packedGroup 6 0x27244e282771ab609fc14087a7263a1b2cafe840b092d035e08c807503d20b0c16e83b5002a070c2e3806d2bce41a44f383d10fd215dc0a8981104ee0c3450c80d709e6055467f82f9263a1c4c4ce92bf013607e4324855d107207020aac1fb0f1e1424bc240d780da03443b680d719fe1e44868989121e1035e0fd899d0fae1884b9882a680eb01d408c812b01ae0bcc03a8119014a24e42a88901250202240c982b30665035e03a811901ae04ae0c78c4a81af046400a81cd05ba02742b084f300da37a4869969b21363694c5382231dba43cc0b381610c4e488c6a140a5971a0fcc62b4075802a073408c827b00ea312c06b8b8c80eb005409596750dce0b6413d81cd0232022433081551432313403a80cf171101d608c85ab24aa1e943d387930a8214b4b3a83b30fd25b2c2bb827b07a201b403a80a506761e3c71a83d680eb03443b68a65022601d40bd96b51fad05562d28551045504ae1d987e92d9600540e681190256034400682dd189601b413d83b30fd25b2c50c958502aa022462686610eda089c0fd81f919fe119c389805f1712033c7d94227933a1f5c9ef816709e23b6a0aac06d04f60ecc3f496cb1432561484680890cc2433c67f869303f6239483782171dc104ae2b084f3076615dc13d87e90b8a01b419d81310f1e0c14389899d03f227dc18f8277266a0dfc70791e7263a624a092c2151d6504660928155002a071c0e4806d1656265c4cc8b2915da0b7453d87d3027625e4095807b28ea2c7c17995ab09c23b7459381190135055600a8125044e2c8c0aa81cd00da0ec4b3641559652168c595808914f61bbc9bc815508062c7c06491731639089e00a81c3024a01b4113856d047a0bcca78820915da059616e80cf21a6426c7dc98a70446592476e90f300be059211ecb2b15da0f845944227847a2c9a0c5d085221608b47794125802a01b412b827b03924b142e282dd050615943d0894b0f9a506c1bb83d521a6379c11398a71dba010c0c58124850749543c98aed164e0224b538a7a84af095c14142c380da0bcc1614283a4ae09ec5938b2316525c5c2d189050112104c53d4257802a070c13d8257165109ee036978884af495c16e8b2715da2c8c04497170b46154426a8661019e2434040885b0dce1bc41818b1f2ee22c7202cc6610dde095a00ac06d07220d4c13d83d900da0164510801501120a0c1c8807b05d20b7cc6c92e3019214bc09b8387079a0d2c37783d3087603448d485ad31863a948f0968887a721941c4970d18710f3681b8e992d1219d40208f1d032e3f921c3c07b0112316c62c834b0cc2490c74c903b01a25a948d442e98b8250742b2903d1af63aa4b4d809b2032114c111905885bf047481e834b18ae42245c6411d80f62e4462c8183019e0d2c08e428387222b0c0448ac1211234a4548427b87b201b45108391002a29ec5948d290255095e3db947882572cac04487d32b5a2bb45c5955080b30164546835480b301b45108015025601645918c4d07220224627806d211234a45c4405980da095c1c9968f01120b7c13d85a500764b74480828301060162141c15501922e4436a86ef170a133c8b98b8284f700ec548827b1581095e036825714f62ca459585532e06240494087d30112055406486ef25f620543c08aec8257495c095425785e60f941c383cc825701b41c98d2907b20fbc0368393002a095c17983db074a04ac1748abe825704ac0c7cc4f031e2e22095c5a50aa204ac14183d284af01b41ef903d074a022412b834b05d30ba4625425795822aec2d5808318ee2e3412b8a9088274b4c68843ef80da0e4cb338b2707be0ec411ec23d15d9005600a94c10726104c1f78015189a01b4b4781e924ae2e3c62d85e5019e0eb42ea44138726104c00a83ef24ae01b4b47917f08af022462790891711104e00a83ef080b5b7404e43ef9652005403683932d1e495c8bf8b2b15da0f861d68089019e49444b792ad248a2c8c26a9510802b01b4510801487a751845c842b38aa2140211ecb2308ca24049408b292d922caa00ad17f047a2e348bf83d9047a00548f582b287971bbc20942b395da02245c78b8917221bbc159423d80da0e4c11e8353951a0f9211ec01500da0e4c1f2823d06a62c9a11ec06d072600541f2823d06a715842798d7d2d360f4c146813109d908f6036801507b2158427991eb164635f4232969b1202178c8d28b2b026e5542052c23d067500568bf80a5171a029400a80d122fe01b41aa82f3115e2bb41a98b91171e4f4c34986950f2e16a42a5876d07964e14532435395da00345c440a5814a01b4510418f9c163132052d17f00da0e4c05283e5151a22bc0c785c127a6159c349970d01c2033c7bc8f731a1e088cb4d8f6c814b0054036839307b20344052800d0a260f7c1d284ed02260d4c62740a58a26152c59183df014a0e94a308b2a87b301b44574015802a0d54179917f00da03141ec8baf15f600345d593d30ace2e6c34a970d0f722e8a1ecc0d122fe0f642d4800d115e2e443cb8b8927a6159c34a970d2a1a044c532876d17622e743dc8ba487b345fc576401580da0e8400a43d79f7e3e5c10a8f8887a74064803821520790f461c983b30fd2008a00ac513002a13ba0c7c3ef164632ac6569089195d0056061835504fe03448bf806d072600541ef83a5031e) (q (ReplayFast.packedGroup 6 0xf2c55840ab802a0e7c2d680ab0c6e25acaf68b7f038e05fe5f78079163102ae1cf855b0b5a5c343b78c050f2e18dc4b5952a802b00541cf8b11030605fc5ff401585f6156c2d68bef0bae60cc0d183910b821fa4b3a80ab03f24c5cb8c873f01c25994670801483f32a8c58880891b6a3b92068c0d108822fba08ec2d9023a04aa0f4ca4700f226a20edc1e32afd07267798217215d070e0e19063058e3dfa0e1c2cd05823e020c9cd991c9a08c4674418fb03a43e48a4872b2281055e0ab90e521da1c6c877415782ae1c9438f90f482af0f8c873412b9c0a1c8c3949144823b1c84395913c81d3047407480f11e9504767dd80f71e0d03b63748eee81af2ce41d68aee814b409411b8e9880eb1f4c348406d9b4a38e455540619bd65d5202cc7a31c0d007606780d315e500261ca8008802b5bb428e80ed01e63c4a006d0a11d8208b4836400980c200540f882ef00da495c004856502560072004c157002a0bbc036805900c2035cb6e800d00123132030c075014a00540f882ef00da018203ac075014b005417780a50239007600e949c82af0054177811c82570e440e383b107b504760368393023a04aa06bc009165102960048c4d001245fc06b8b29014a15440c9405983922b7a004c00907220054177806d2cca016456f8565038e0f740f8801d82ca21dc00e856502ca055c92d41658ce65f2a0abc5af07221704b2d867f02ae0a9c14f83c108ea0dd20abc5af0722170424484770542078c13b837325f101660368009002a0bbc02c81f100c3018415b916b26e6055c3e84061802a07c4177806d22d605942ad85ad05aa1fec19286410c8a01841324165802a07c4177806d02ca36e453083c728e61f6cb48416583e217f40abd623075d05567308e3b09fa355209ed18f23ce00a41bf830f05f101660368059001104660428b3a80eb01b402cc391002a0bbc0e483e48013046400a82ef00da0e4c0f880090d0a01d41af8db92cb607340b794f080130054177811d0012046492b845700b100261c9811900b20054177806d013a00ec279800903e25b743c481cd1b460f6c1b6836f06e204f418b4119802a0bbc08e8391002a0bbc0368119025707341f24119802a016406b811902aa04ac02c415583e200241c882ef00da02742798131066e0db41b78371054204f623e829e8233527400a40d79b6e005202cc01505de01b402c81f101ae1a146dc826700c6505417786850db61d2a06bcb23027a04641c88059002a0bbc03680d707b60ec42a240d78b4607c41c882ef00da0734af38779063601cc5958b2728c2580c480890d2502216ca3c86e71332035c167820505722c7c080841b0982508a09ec119164645fc2a2411982320162090c341021e0ce202cc0590f66005208ec06d072655da02ccaed00b20f845954059a4ae00541778355039a2c9c02c8b2309e61fa41d985c5002a0bbc03685512e2e241447e88e703e2076c098865302421d8c3d7950722be1e4c3b44059802a2c9c3f483b3164603443b6806d12aa044c0ab401580b200545e4407580da0ec41ce4015823a0bcc02c801500da05541c881c9038e01d417a83a515fe16ac08c8a9513ae2f2c5b085bd0fa6060cad2813b06fa21ec44187930a361e5c42e8971178e118c40a85652c9e1b9c36482d0823b01645e4811d002a055409e8059038e2d840448db522d62ef20aac059027a053c00a81cd023a07a45e1413d80b2005409e81c9152904f602c8015023a055402c813d16c105560e181e9153504f602c84011785047602c8afe82330e4c13d40598726016203ac06d2cd9016600a8059038e072408c806d023a159492b815505e601d4179808900f60f540e381c90b8201b40b28b910dde063c09e8ce71dd607e4b4d8ec083f3085415e8eb304fa3b220c7c1c703923b84887809b30825ad48bc871082cb04ec067944b10fa21fc9698857087617ecaa341558aca0b742e090d31bce5a6cc538edd027b45ac04d411d802a01640e381c9023201b409e82f3031e01d403d8089023a05943e98155069619849c98ee122160344b5293fc831f0054036811900b204f41ea82f3038e07241e881f90112063c5c68db522d630b20c7c08927ce0d2c88390a10cc20b240c741f9a7ce49543d3967515222afc04480cf0cc2063c0fc8227044208b4857880d20d9089e7608ef3042a203475941f981365ad48bc89eb1fad063eb3a92551f7e442cb5a932b0d26186c67f413d838e0724b32813d05ba01ec0e381c921a63b741a598412d6a545c5c6416598ae0a145c74155ab0e62bc5c6413d95822a4455f8e0b158501d65608a9107322b0a02cc06d002a01d40e1811903d2016492b83b12cda313caf38abb1432022403d86ef027a035c0aa809b18523bec331863f1de505563d185692f8504f683b8efb0f0e0da4a22813d2d11035e1d88577231e0be418695ce80eb01d402c8015039a15b408c925701ae3134179925708ad035e626806d08ae53c41048165171101d600a811900b210140e64059823201d402c81e91895016608c807503d2313402c8075023207a400a81c315760d2c62980d10762070c036807b1dc2026cc5b85090c52488a02cc0d7023201d40f480150386562c6278abb0696156402c808881af01d408c81e9189a01d408c81e901ae286416183b520d21fa492a857702a2) (ReplayFast.packedGroup 6 0x35e2cc80d6858b130416243b181de0ec21cbc22327e50ad62f982b486df07841ea41db83c6076a149c36f05250d160f2875d045d0806172820081970bc406542f98aee0be218bc539062d0c962538088856b004c192428980f22c7a0e3c079077615341a38b0c830b161c5cc40fbaafa0d1427393fd01f6061415a916b07ca55d457081c71a760e4411582f10e92026c20093e107c614dc1f984c705123a121a2c4e727fa03ec0c282b522d60f94aba8ae1072e071c69d83910e721df4178809b0802104215ad1970a564bc2144c0d30a6d065615a897f068a248207dc0fb05e2061207dc3e509ce55d45708397038e34ec11586ed032a03140c2919505b202ec0da81af019216bc1c885c127fa175c8b58527080203ec42888df080a1d243568413051217dc1bd830b06a5104e38a8d3108230f8c7778537098e0fca202c3e5038e55d45708d3b22d6100427393fd0b5e0e4439e984d27c2128c24983e308c614dc90083f2830b0e5c27393fd03090d3e3f98510832b45ac1f281b5032a08ac273849726e6218a0cac19508d608ac27384970b5e4f94aba83e5038e34ec1a783910106078cc1680df001e14941868365080a4ff4b1194f906811016273856305be4672200c32300f216c21a2c3451595071e0e3957c812b11a42d7809487e72cfc03c8c6487df002429b43e58b5e139c2eb85672afa0f8600481ca872f4bc429685af09ce0e5ca4f83e086470c8c27a43e39dce3bf43f98ef681d303a479d8fa901d643321eec009184508f602f823c87a3055c77783d107b90f862eb886f0bb90f7e2b385d687bb0ec474042bb80f25d6a0abc15705750cce1ae833287b700ec58043d984c20bfa1eac0a900d200a21e9c2cd07050f461628d331ddd0f3659a803b18f900162938004858b34cc16241db8c7e076a1e5cc1b078f00ec58d415f8c4a057a04ac065095a0252032c05f00c90f062e286ad29cd0ed61da87230e5245321dad13f0e3a45021d9c36304410ae615c97f6876303c40758e6c82af03bc0ab42bbaf7a03e415d43af890a49921cfc75720bd0e7682f902105824062094c12900510e3e03c8a8a860f07b42cb830680eb154403a438d871e01e41c641579a665ef40738f4082571ccc4ca85d2823b055c08e8727025505fe03c803b18fd00560bf801487375f5c00a413d827a00521aac355002906160c2801485b70b6c00a439987360052011c02300290d3e1a7801482e705cc00a4293852600520c3c18700290be617c80148197032c00a4395902e005218dc31b002906560ca80148727324400a4387ab7600521bed05500290de62fe8014804f009c00a43739b460052152c2a500290dc6367801485370a6c00a428f851e005214bc29700290a361468014852b0a5400a40c5818a0052143c287002909f613e801485030a0400a427f84fe005213bc2770029030e061801483e307c400a436f8d920052178c2f100290a9e153801486d31b8400a41f383e600520fec1fd002907ee0fd8014853f0a7c00a427584ea00521b3c6e300290d7e6b5801486af621c01441db8d5e08ba0bfc17f03b504f60bf813c86ab05fcba0435382fe57f2106c17f04190d2e0bf86be838305fc0e0433b82fe38da199c17f1065061e0bf818685f305fc17c40cb82fe032a192c17f10410c6e0bf8c08862f05fc252430f82fe1b72182c17f0d8d0c0e0bf92d085f705fc66342f582fe1dd2179c17f216906fe0bf81be85df05fcb7442e982fe50ca171c17f0a750b7e0bf97a885ab05fc97c42d182fe500a167c17f0ffd0b360bf91e6859705fc3f242c982fe548a161c17f12110af60bf929c857305fc98e42b782fe463a159c17f23210a960bf86cc845f05fc305402982fe00a20c5c18b054a08bc1188ee0854b4e2c83c42a388421a3a110c56d0f95049614691b4801b00344c8822102490a863a28082850b01e44cb4283ad32005213dc2a10029099ec3c801484af17bcafa423d82fe078cab5422b8db60052113c3a9286107e61c8911c833f390c00a417f801205fa0cec391023d05fec4d80791409047e15180148013002400a409d8912496a041c2a5002b020c5fb8b1100762dc4588807917de005404e92cb17fa495c1bc4083802a020cbfa8b1100f22fbc00a916b197e020c9fe84c124e6071c8d0839f07e212041ab96630f12044c3e3865316e216ac0c18bf1023e06744388875234a4eb40bf819f154d05fe208842f0a32532a08fc0e1019e03467ef87f31fb5020e588807901a2530400acbfb002a2fdc588811f007624e4480928100f22fbc04e8aa316e2020c165881317fd020e03c808317dd047e00a8b1100f22fbc5fb803b013a2dc4286808381062ff200ac39116222fec00a80790a262fba00ac07917de2a8c00a87930f2e49545ff4015873e00549989185129201e427d80d12bde2fbc9a4940906860d2c044883d07c90346c068bee8157132c1d482050ae615c450d851f28f50056068801502fe2bac08f80aa82ff30dc055c601015657bc00a81c722d62dd2055c015015605fc9628b7082ff2fbc03c8a7917de156c2d6839f069205fc32f84d309620bb40ad83670fe60d820bfcbef00f24dcc58a40ab802a02ac5bf927702fd02ae00a80ab03f24dcc5bc41f9802a07e41cf927717de0d249dd41f9951e0b8c93b8bee81570e7c32f84d30156))))) (q (q (q (ReplayFast.packedGroup 6 0x15b41b1816483630e1c1b383a2805f00bc42296348303077c0f1827a82ab305c2668088824b3df40758f26823f3d7479582191e6502d62b68332813b0f6c5e9407ba10a41b41128eb280930244ba64047a4ae049405a80470fd2539c38387090579011e02387a101f6012417f85650fd2539c12b844f00f61b9c16c839130be072c1b1858b0f9a059412a81db22ee020c05d8e3f003a03fc42888df013a2bc457c8c2715e50276a618b1e808f1e8407d804905fe159405a87e929ce095c227807b0722171403c985f03960d8c2c587cd02ca107c12a81db22ee020c023814706a9011e1c88565016a012407d82ff0fd2539cc2f81cb06c605948bb87a10f9a0954227825703b6020c05d97dd098a48cc0b186e7074a016416c812529be0c8402382b3030a0f4c0c085d700e2130420780ff206a2144a358b9280f715942ef89a306b654b202cc2610c5901262d780590aca0e442eb807b009209ec15385c506ee11dc1ba40498aca1e8402481550f99012609287c1016a18c43bd83910aca495c02c91990bae01ec19a804919b608ba024c2f30bf21f9c1dd833b036217840ed811f0092072c171817a80f7049405a80fb072210c404e82ab03d207c403d8846813b04943d085650f9a0cac6f38565086201641c8827b01f60274a7193ee813b15943d087cd24ae03ec04e826905ca1bf204ed2570b2648cc1db919902da072a02cccbf00b2159404e40598aca16bc2eb80590722071c14f847504820dda0e3c7e902aa15943d087cd01f6539c926917682ab0cac09240598aca049405a84310b1e016419584310aca049405a858f00b2192c8ed925722d6108c196835d013616fc489832300f21d9a092c94b1b7a02d41c88125038e0964339867f067605540f4c6af0d4a09ea0aac0b51b7a071c339867f067603ec2b28154838f45ac6de80fb0aca1fa4a73924d239a17c40aad4e30e1d04964a58dbd01f6097c09285870c864662092d1f3246502d68b5985f100603ec3d08565001207a40aa8285133628e42d584d329c6049405a96dd147d02d651c8549137e1e840928a3d06ba533447480b482ab26b403c8a4c824b28f44df89830a1e28e2079c05f005102660428028800b001403d8251024901ee0028313072216542c985910b0601ec256839a80f700141c883130b2a164c25681f1000a0cac18980f300f6055404c84650fe6071c69f8ddd19e637240198299032e371405181dd818220dc5ef41c7800a0cac079846500f602643f9815503e200240ef84f703ba34042408299063637141578d030c7e192c67e8cef08ce087c42a40f3865200160aa85950b2607c41c8800505320a2c0aa81f1000a123c0928296800b07c40928155001213cc2ca85930b22160c0798483038e583c8b5800503aa35c466080f91ac100160aa84f3038e583c07981d3072216542c9828b0009071e0f880f303be13e41aa8125001248d484a8063010e27048b581d481e705541c8807b0fde18cc2c885330b06149c29484990736111c27180f3066a1f2c1c181c7000103ce0f88125001214d48c580f2824b055400485910b060494261438389ee13cc3c88e60838f1fcc72b40f383aa0554298852708be13942408d611ae635d4393808880f70e4427981550c6613dc29a852700f603ccb0784450012071c3c883350b02496c22b41c78b260e1a079c07b0b2a164c2c880f3038e0d9c45981d32c95071e293807b06560554279863309ee14cc0e340f380f60cac27981550c6613dc299852701e6071e3e6879081e70554240859326b501ee0aa85950b26071c03d8313094e0e0a03dc155038e164cab2807b088e1184079822b0ea503ce0e385932aca01ec0aa84470012145c079916b13d9119e0ee872b19f5118627985910a62160c2938911051a1262079c4f30a62149c6b78d730e561c946b089111ae901ee00485910a6214d42c18527246a117c1cd84e30a2e03cc194807b0b0205dc2a681d11c9619840bf8b0c80f7075469c8cc119da35a40cb8b0d00f62a22079d23504a203cc6f341c788c213cc0aa85930a6214d4293831d038e583c8c5956508ce1294488828d0a51119e279815503e2002429a960f2316077c27b81dd08ce123c18d8cf50ce20652233c15503e2111423344a5894a372a233c0090a66133c9f48466899f00240ca8dfd1aca380c0ea8729099703ec04444a783a60a1c29444a5a1262b020e3c5330a4e1f2c2c980092aca07c470681c7184111862ca859308c21292233c2e108ce1bf2252c155094a16442c184a70932111c079cce701e63422252c5930b2a12946f344c387360bfa256c1d30705129e0e992e8894b09f41c1447d87220e0a233c2eb17b1119668381dd1bc5118e00482fe88c30a1c1c1409987220262220c0b9005105562c8858302aa126c1478287072249fc14bcde703ba34220aac44109ca077c2c984f309f214d42c1829b06aa0a5c230808708c6462c195880b0b0238840aa8e611cae1fcc52e8b5088c7074c14b927e88c3002422084e308af07546bd44418b22160c249829b092910eea6e903288273e947d0871f1f3d00c621594a50062491a208d15d08c20ba2150c2a1053d10162b694f088031d1c3a082a687e713e41a943ab875a0eaa1f2c2311b2d0eaeb1289012c0615d42b983aa87ab158ca7143c1876e57321ddc7e70781) (q (ReplayFast.packedGroup 6 0x1fcc23086bc8b170844231935e827b017c022813c8943128403c8af28b030224aeb82208aff2d2403c84c284f31a6413c4465838a5c2a004c00908c9107e004841e82ab00240aa43d980120f622bdc0090b6915e600486d0847f002411f40d78012035a2bbc0090ccd0c06004830088df002423741f5801207d22bac0092c6d15ce0048e508ae3002451e41cf8012073a2b7c009130515660048a028a9f00244ff451380122802288c009165913d60048c668987002463844b180122b1a250c0091725119e0048c1688ab0024634440380122aca1edc00915990f360048b30879700245c043b980120ee21e3c30d05650e66004881a84d3244c13483c486cb401c754974f046236b482c43458a26450a086c10d2e610016279800510c50cf61ae82208663002459c803b19010c8e22d83be863317dc0ef86090f22119a17fc35b072102561df84d30129024604883be853b0e9c06a84c90de252ac0d5829d2a2214842bd94d685df1c5c0bf42e1a7a60efa110c45504410b260c185a5286d0ad61778332812b13641df80952fa50a468b583be8443002460f41d588d254141df41958fc613d20aec00905760f2a09cd73f2781026e04d8511013632540ae86df027105760ae809b827201e404d8b2882bb057400483bf02720b24a438907126e01e43ca81950dce07520cac3b7281d05fe6ad8498829b00241e5413980120cf404d83bf027261940bf814d2a1e02241e681950ede00242618b2c832b619415a4139801204e407d8a5a827304e40adc009163504e6004803b0a6e3254375409d8cbe0bb42aa807d069212c40ad87f311ad026e4e4809d09da026c17083bf059201e4c3286e702720654607893b11b60d4453d4195813a132c276413985c221ac49b8c0f0995026e04d949e819701f4269865f05ca1cc449d893510da236c47e813910020a442d688f2813700240238c1f001215041db94450192619402383bf01960f141918365032a026c16e8ecb13e60bfcb8c8c1681970edc28682af03e612644e485330a8251142e2852d06620efc110831904d226bc065815101110c661db850d055e27242998047031a1fa433d8b252bed08864e483b70a8251143d39865008e126425082f127fa0a443b6808909a605441dd914282a3134cb4b412f80fe0f1204ec0090b9205442d183bf0a9e00ec1db84990a2e45b464f86e70d5e03243ca831918c20224af5840312022434483809d11be216c49b94212dc24ef43988b2d025e2cd4329870906c61e84110878706890c66004803b076e45b43ca86e7077e0b24b8b8907126e07569de808882a3054400483c682a30efc16483db001217242aa87ab0fd20edc2868827069a05441c2852d0a821e4c3d383992e2e0d4c48281d511fa0c641e2823b0fc10f6e1df87010e0a0edc28683998012126428b830d002a07ec1db87e9031a604413a85a30b920c142ac80c901be0f6c007841103aa0e6447683c48ab3002464f42c9b0be115215ac009076e06343f4895708d2327c29984f909ee209c1a982c9095e0ad22abc3a72ab50efe1df800918290cb6342835b03e20cb203ac76d28c215442d18075077a48f22a6c00903a90b46168808889bb5f3426e403f807e010c153417f801205fc59b454980122cb42668b3283a300240e84545801207540dd453b8012306a29bc009184114a60f8866a8a4b00246268b891836045c625452385da0ea437783c920ca230c2b98a3a878b00241e28afe8a3b0d0466c851c89db002437542af93920edc1578498844b464c041411d823a08921c8c7c70f9a1e8c15e41f983f21fe438c84ec85430e44150451f87225d5a0c0c391030106c61c881b088030e4420043e387220f8a0c2c39103090f4e1c883d285070e44141413d872204f216dc39105b5008e1c8802280bb0e4402e4173872205ca17cc39105f114761c88bea8a370e44b3c437d87220df228bc39113cd0a9e1c882a68a270e44bc1451187225daa287c3911c8d14361c885768a130e446af450787223502281c3912bc90a7e1c8829e8a030e4476244fd87223b3a159c391056513d61c8880889e30e4488a44ef87223b8a276c391223d020e1c8808284f70e4413d438187220e021bfc39106fd13a61c8900e89cf0e4481344e187223a6a26ec3911d990dee1c8837a899f0e4488c44c587223f02261c079007631a2256c5690ce247da253c4692f6d12961c8829f091209ea000c391000112661c8906888cf079419f4465982a307c60b81a918451186494838c88af00eca0b88f6889f5f941174431889a583c5548692883f08ec1e5440f87223b9a1edc391306e017c4928082876b1a641da41c1876e07021ddc39104ee0ddc4f343b58c3258b4baf4099ab0a02621cdc03528310e1e39f98c28707108428343778c460d12071d16b094632fc83b80e286770e448204335828e0fac0bd433387222012196c2f104dd0c6e174942c81e7191cb4e40a9807e02a4079430b80be6262179c2c11f2d0b8e394903285570aac8a491470e3a43ca157c6af04190aaec1590f70e321c9c87c42a99f9e058c827429992ca08ba14bc363313e4bda145c30b005109664c2875884a30adc324858c84830aa480f40fd814603f2112c74d011104be53e803b159104a6097812883d3297459041db87223d320e5c3b521ee43e438d90ea838f) (ReplayFast.packedGroup 6 0xf3c81240a58422086c11a80a5043e38e4806421ba07608cc10d8ea11c724042208c1e105361a2c031804307a60b342cb80b900525614049440d83da0222165c415059655321ffc22b10cd0ff605f858c872b11a41ca43fb90da236c6d443f780c6025a1f7c56724b50cb6196808887bb08ac04443db8c5e0c2a1eac13b0a850efe17880888777105425e43ad82360eae20a82de827f04fc152850a872b105425c438f9f8e0c8a071c0fb01c507060c681c087130eec24c41338266076a1c0c5470b410d3e0f18410841b143410643278b0610b204bc421012d0c4621084ea86171084206430788421a4a16fc45f077d0b5e22c83be85a7135c1df42cb89be0efa164c445077d0ad622383be854b0fec1df428987fe0efa142c449077d094621f83be844b10e41df42038d0e0efa0f6c683077d023e04783be839319b41df41bf87fa0efa0d9c679077d069e34083be834b19c41df41a3887a0efa0ccc44d077d061e22983be8307110c1df415588a20efa0a0c44b077d021e04383be811b02341df413f8aba0efa09dc419077d04b620b83be823715a41df4115864e100a03cc4b100f22a0206ac28908cd032e1c783da817b1b0c1ee40af8ade01e44bb409b850a144a036c21100d90266b2b9412812b155c777407b80f6072411885ba810314c4b63403b8d120efa004c00901f6025401d80d50346127c0e8972280130024044403b8012022407d803b00f2025427683dd022a05640cf83ab044100ee07d8081077e02f401d809580f205341e5403b807607b4238859106220324183822111ea15ac03c81a30a2613b4c13813727b21e9416f9572810302042768099012a108404d800900f2022423383cb0e0a134406785d5074a45b204dc07901360cc204cc08101320f2c27681830b4a02ba05ec07908cd025603c83dc81030024265403b80120224040803b01f613b2040c009099602040048079012a100c2768159001201e496e8901234a02241e5811531b60fbc09d4095833e0222040c07901020f2c0678403040613b2040c08100120fda040c009011203ec1f080790796033c20182030a49018638b8000804745dc1124009804645ac004402380f213b40a683cb054a119c004802322e6032426a8186801300240b98022801300241e5807907ba0eb41df8023198a12ac030822108ce02042764009804601e404d814d00124dfc03c80950805020626c93a680130b941ee83bf08ce002492981c50e16100a011c0bd02b202041108079004605342d784d908ca100c08d83bf0136032c37783dc823701e48b5814c817b0204110807900460534233876f05210206172802300f205340ac8717008e0f743778081080602f423381550e2212a40698389077e23a449884e323021cbc278834f191102f60118079029a011c08d818d074a1c5c04084030aca144c2d780bd09b211a404a91732ee206cc83b8d15062e0c3c12884f905f20e041a984ad008a066208dc07902b2008c0a680470102100c1ee86ef0fa620544b688e310ae24dc08d8cbf08cd046e2d782e50952208c05fc4e3077d02f69e9970d077e14142334081808e0f74172851313f205140e297fb034e0d74c56812d0aa20d4c0df9837047a0c2c23383a51a261adc1ca402382b201e41e58023211202041ee804709d9008e01183cb00f202f409f84ec817b02041e54023877e008c1e5818302b201e484480cf05ca020426983dd138e40d4276887f0176011c4718937017e046c165846680470f2c0c18079074a0eb41ee87e9017a011c11080bf02820efc3b7802308ce134c17280cf0aaa16bc26c846909761b9c60789311276469446d8859034a56c429080bb2aaa10ba0a0c0bd00f20f2c1d683dd008e04fe05f813f07aa119a09fc2e50de20b5a05fc2210cbe0a4205ec3cb09da020603c8159022a0f742a785590b4a060c06784d518ee0b94c6e85d519863ae44808907017a02fc1d295470a32050409f889d126e20b4417916d1122226437380810e5e4accc2382d2830f01e42ea83ad030e0f72152c4c90de203541644187874a4c343d387a50a1a061c28182a504ee0ad2249c4931cde03ac741449381de03d4784445b9f863d3c0738ee886030c04044442d8b220014249442788b60efc2af842709c23b4a213c427085a3b422afc45b077e439476a842921c1155e89d842b225d154e8a38ef7085644ca29bc151044114462ba80792b5513d63a9808889873d447388f5308b616aa1f7c8ab07b90b2ea778e4082b32ca403c85368277154c1f79703120246942ab85710a224e6c1d2813b06860b2c261413b8a22154cb81939b074a2414969813b02b24c1408984f50abe1e2495d85872466130ea2684c28b7f15ac1df4299857a0c0c14c45bd94da3aa22dcd03320a21cac82c45b786b60cda1e5caed00f20f2a2a8c35d22c50b8e82882e320b9152e2a8854b1695026603c803b0a75022e04580988b431684a1d44e1a1be10ac872432589ce138411b833a86030c9403c830088bb11741df445588aa01e45a144e589ca0efa2dac4e11d2a3a847538ea30d3e1c9c23045b1828a05222d6c66504410d5e1ae8654829305241ab45ab88560efa2d4d1bd077d169e14784968b334c64a134415882a0efa2c9c34707890126329865f00920efa2c7c0470441158e2b183be8b1b50041df44618c2a))) (q (ReplayFast.packedGroup 6 0x3bd43928ef083d709241368ec7057e3afa0abc08905ca01340ab80ef01e23b6438d8ed71a9e0b1c76141578112134c172804d023a3edc38d8fb51a9e3e641608f8b048634147c18211140e123c7d7411d809a022408e87230e361c7c7d982951fa5047602680891faa1cac3928fb7052a3f62078c04d01e204740ab90f90112118c123829504fe07ac39290ad057e43120f5d0b1057e431a0abc3d901e243e208ec0f1009a1304044871b0e3e04746a78157052a07ac127827083d7353c0f541579a9e118c0ab81eb858e42da0abcd4f1ba209c208ec15708c604746e8825882af055c08e824f04b1055e123826104fe42ac15f90c2809b0224269804d0406055c07880eb03d61c6c38f82151eb20f647a24215842a118c7a18d0512e9085610882151e86066412d8f3f140e3ca210ac2470502098479782bf1e6d07ae07580f101123d1c231824704c23cc47ad8725057e3d7c1408f3882af13040448009009a080c0ab8f1101ee3edc2318253042209847c38fd50e4a184c7ec86030502104a0abc0890e363f6c044871f0e461304269804d0406055c2318fb882af08440ab8fb30332096c7d78a071f05055e04482470502098420982c11f21013604484c101ea03bc0ab81eb08c61c6c38f8f0f1e1a0a04124804d05823c02101c089042a1c6c38f822901d60ec473a8e7308c60a041248203057e39a2114c0890e3e1c6c1628e811d123a1c23182810492080c1608e7c842b39dc0758e8a840f1c6c74442039cd603ac73f41ed8926116a0f2c1e503be16da0f3c4d108a9076609682de836f134c04a415b88563c92092d20701b903f6004815a805f00bc09281b7011207b407e41b7a0a21354017941d09d90496828812509a60222092c02f283a067c0ac805320a208ac82e87f320c2131c268823f08aa11a41498703057900be0db802f0112049405b83c503ce401c0ec822b20b9079e819905104b603e475441d9824a1adc0c081b7005e022405b83c5040619bc1c9903300a641440f3827b054e076482684291d52098c28f8009040d07660568d7d1af64144025830b0b6611ec07c80f11d523df41ba813c824b00bc04481b71afa35ec82882f10e861cf41e2905d20be049480381d903fe41340cc82852d365d3a0ffc6190d3907660178089036e1d0c82e9051024a401c30c873d20be1a6417883c5098e134403f89e51d52249c8b4921923624064c24890f042a11547f5903d30ee5572092c0890e864174178828d04fa3c9c092902101ea224c754904d008a017c04b8198836f00bc0db80fd81124164828822b0e921d4c82e82f10c1a0f140ec8ea919e2406410c9007051a3c9c24b81bf100e03f481041d9846203d4803828d1e4d06de017808920b2088433283c504560bc43a9402f86be1c5c110905102b22d8c0ec81b7020e07fc303905d05c618fc8e586bb1a4e2034108826104be092426a90071d5240f480c805b001200bc1a483cc83ff056411081d9036e041c82881ff016e0f146938229200e281c826848f033206ea114c25b053606ea0ffc717241e406426981ff209a08a48e5905f0502361a114c21104aa09848038a0f1d5107fe2478f27033203d475441b79afa35ec82885b920b21c94330871f0cbe196482e83c520be06dc81081ff091e3c9c147821d200d07fe826832304a608a20ecc22120a207642dc90590e4a198432f865920ba0f1482c849109163c9c8268323006e0fd412988d1200e222c1cd41d982b2088482881ff20be181c3919033241e40640ec863d0b6612442458f27209a0fa401b82331a620a3c1409061200e408430e88350eca1a8c48b4233820e1c5c693868d101a0844114ca07200d07fe31f871702b2041c34682111a4e16cc0ff8491091641345039007101a096c0dd41ff8c7e1c5c0ac81070d1a014c828905d05c61fcc13090611d52468c07a818503fe3c9a083c0530c42188c083421f84f6123c14f421d8012180a0afc15f0861086e004838a840f4764baf4197806a065c66541dd8406022205bc0a526aa0222052c0b71a920294103873503ba0e7c81942078e2e0774029902120ba081c195823520c107760ee8ea9016e406410e903283bb077405b8d4883bb0774103c0b714910776052832b30860ccc0ac8053020f41743f99060816f029408380a50c8a08448e4868b016e074c6a841078c8a08446ae40b78422081a052cd9f014a08a405b810704220a1c49e8410820f02dc10881070d822622083c1070d6602da083c0b7006602941088325020e3354345410783a60cac2da823720a6415c11a901e816f02940198229016e0cac10d81dd0466087c0839012846b1a7c2304233a0a6041e3f9833302b102de195821b03ba08446648329016e0a1c083821f0481041e8058f170eaa041c0cb8309114222c4173838a84530c4c052421ba02e087c82b41dd89d2087c19d4033814a40ac10d900904323ffc195903109ce0844114901b0466332478d83290626028c7f190230066065c0ee4233842208647ff822920360cac818860f09ce40b434f87f30626408c3aa8461071a19844a0422984960cac81884e7205a1fcc133815881af002406b421b89ce02941088e390d823354114868b205e3324195902d131240c434c8460814b084410d80a52056409411c8e391d2d086e10d863b2076087c806421ba056) (q (ReplayFast.packedGroup 6 0x11fc0b5848304ea020a105c20b00f505ae1c1804f09020694002848308e60b6c04181e32946056411d82f12f220f1403f83e302d62b7404b806307ae0c6c00e423b8106078c18885c304760d3c18d83f306e908ee18885c30106118c11d84af01b6019c00c805f05360dd48b680d720890a6e29384f32a3a04d211dc5c30106528c11d823d9af6042211dc463011205641b9816b04be0d6c02e82210cbe5a320ffcd0919ce039c69a41cd9eba3f5c0738ef2834b132c38b812d08c6120424184d9000a020c0f181a504420734312867304ee0a620e6c56503c609dc17f41a58ede03520c2c78907b505e602f80de82ef309c233415f8cbe27ec1b0412d800a0b6a074c0350173568c0604093838a007407084c481030ea4065406b81f6118a028c4330a2a10da019c0e9005100160f880510c6600140ef812d00660854035828d04fa02042c28589030a16cc2818313063a0c2c23195850ae65a6c04980b9034a03a604382ad0669024e0b18179028a0e6416580e0810301ac13e80332b0a18cc0288215025a15cc00281df272a00a40748147010203ec0e8818d08fa0c4c18f831d269605ec1858086810307c4231806b8066077c0289585000a15cc09681770052051c0f880e90c6608541e2808101120bac0af806b04ee073404980a5060608842fa93ae839b0f1404482eb03be059c04384312751057eac280e900a218cc10a8573000a120c24687df031a175c0e8406b810207c41e2803303be0144ac280050ae604b40bb8029028e18cc10a819d06e212040af83d10126481c03581fe82bf02241758573010e057c269866321c905de0c880c304ea11e40ce408180665614115808101d2030c13a819c81d318cc028821503be00a40a380e9010e0c2c11d92cc81d305dc194817c810303ec0f88051045600ccac28633042a04b42b9800503be07440c687df033a09dc13a8029010211fcb884081ab0a15cc0ef808102da0fac11e8303083e03a2040c081036a0f42040c145031a0cbc1bf831302f500ce0f88081078a00cc07d828a80670204019812d03e215cc0288633000a077c1e28093039a0a2c2d782e1046a4e541f0818d05d24cfc2ce846b08f60f4406f920700d60c0cbb682de8517153405b41cd890602fc2a2409381120f1417580510c660c2c269807f0cc63bbc76a8481060e3b5c421878909ba0562040c03303e2118c07d83c50a9a0dac272802e806707c490c82b50066118c07d822c806707c490c82b500a2024c02f83950332005c0ef808101120f14175803303820c04388804d21d100ce01983e105c100ce0e683c505d600ca040c1df01f60a2c0e680808517153418d423b86560ca495e41cf846a175a0d2c3d32f4e0a2a0a0c1cf005d04b631981df056e08ec1c9812d045607241ff828d0ea504b611d858707fa02241c9823b054a1fac3f181f10c6604b41c583c5028221e417580010f220a6c1c8412d8fc602241c9863303be0adc11d812d054a1fac2cb81f1059e06640d284b727be0f140ac82eb05360d141c6c4d5099a115214dc29b051e092c69e438b8fc602240ef82b70fda07c41c5838d078a088417586610ff243cc1478390872708ec152863303be0adc3f187ed03e212040c182c909ca02fc15a808900020e2c1c68391878a056411086612d190e362cd858703be0c5c372438b83be0cac1c88d3084771f8c0f880510c660c2c1e2815904760e2c115807f07c60cac3c48ee104420d1c07e438b847607c431980510616077c15b838b0c820c1c55487890652489a1c5c1f1078a022433181f12d560f1211dc63300a20c2c00281df056e161c0f883c50ae6486404b96dd0ac2051c9a582212b2a0cac332910b047603f20f7c84b109246c444b8dd503dd02363ee804701190cee42680c0831f063c04440098012152a192c0090af50076004801c864700242bb430980122072179c00908dd0b8e00484fe858f00243bb42c58012578a091c0090245030600480c085830024590429f80122d02149c00916950a1600489a084e30024542426d80122d4a133c00916ad09661ad803b04d5093e7958eb301ea420a0dbc1b706450936886910b0e32443a125cf4901ea3b72121c2f103e60a9a120c627080108e603380da846f0b9421342358ac6156c185416b84ba05aa119c1d120a1079e26381e684633f3c7e587191f9908b62a6802e845302440ec421788c60a9a10ac5bf0ac20c2a103c4e508c505ae0b59218840715342de408da49a3ada043c08d010d07fe16f83030be907ae2848298838711a49f28369092a0114185415786a60e52038c13b00e1021e0438028823b1c5c23141058bae12cc2b140f18bb241442698562814b051c1ea4081814a0f1202dc27f1fb601347ee8d2509820bc4078805b0b8612f4040852b0a7e14f47d3806f05e503c634c804d0e2e131c0788e8d1f12041410b8d051f2d03c60cc8f8903fe3f2202dcd2500b63e2430c983d124e46c47468fa713160b041168f97049a3efa02dcd2522d2070c02d81ff03323e3c1608f9c80b7134407d8454809b130404484d307760024026815708c60a54108827f051a03c408e83d90492097c01d81eb04063e547c38fbd00b63fe42a483490441080e38d8fa305823e4a0f5c2071d1503c6044804d02ae09fc14a846301de03c40f582030e361c7c16390c28407) (ReplayFast.packedGroup 6 0x16602c805d017e01dc03e821101f6022426c800f098203f404683010e2202ac018904a815703f417280ab0442494c0ac87310f7224c4440857e815703f432f87b92f2615fa046c0fb011205cc02381590442045c3b780791a76128202ec059002603ec04484d9017e082c3298161011a011c75b863f0156097c770805d0f72119a02ec047044205641a4811700ba0ef474e83b70795017607d805d09de038469d82c6815702ac345416181f613640b0420b802603ec04484d9017e3a8432f8221008e058618083ec82031594110405981f602241e282eb017e01fc00984631db9004e07d808909b202fc2d784c100e6058435b8013078a486433182eb26521ccc49d8859003a0402009c16106ce0dc435b807301f6022426c80bf0b5e003c26082e50416004c02c82210aaa197c46b873308ce01e449d834907f5082e04482e5265a4ca40b3816d003a0384bf188411f72016414787d084030fac04b416181f6022410583c505d602fc33182010ace16bc007849b0b221704996816103b6118c879420b8402003c2d7951501f6136405f820b010a4ca406e801d03fd080605f9219041616bc007849b08d6545407d84d90401082e12d8261054d0806009921901120b940bc81ff064a0164110865f21e6097415d910a80b3011c2b2830306021c4402c90f883ff02247eb81ff0cbe163c38841ff9fb63f5c38c8fdc8027006c0098f228173028405c41ef8c3e08720f5c0a10181033e067840e83b7565415141c99d223dac0738f14837b416480390211e4e06be32d821c834b14cc0d241ab936208820d2c539128504e6233853b027257620cfc2ad0111028e01a82e3014607ba0cdc22b02e9065600285a6832709dc0f5418f8afa1fe439584ce83071f0c92d417582ea125a0bdc22b0e9d05d600282a6825309d4094413780be025a098c1d508a904b684190a9043244ea094c2cd088103560e4808881a71d440c740cf898a039c0ed40ab869a0382027c6f108cd003e027800f017d013e00782c9044a0ad40c1800507e2013c24083c5025a0bc404480d501fa033c0e885c7028a13b4094822106c6537c1358113070204c4169819f27de0a7c05580d30de209b43d08543033607d4697412989da03f406782c9056a060c260980b121a23140e882d907e204dc241808303c602cc0ba811302d20e04135806902520b020bac14522b504de0e88145026e05ec1a19447079104de3d583f102260e0409881e8819f13b415a81830326022426083f1032a033c110836302ea044c1c082a505a610d414e829e819f31e4c0583cb06862404067817d234a04dc0d54195828a53544af834318f208820c9c3a5245a069206ac0fd032a003c02783c5000a064c09682f101121b7c08a84c1284e24044868907113a216c49b820105a603520cac00f000a120407e854d032a06961d383ca832b0e94241808305120d3a0aec15d0441064e07e8193032a15341d483a7079645742a0949b017906562a69044832713b41d28343009e0f14240812d05e2022416c84c101fa0f242cc88c3255a148cb8985d1019605642cf851a815f144c11f80af0a1a0e942cc416b85d208e20afc36d04f503461f1813301ce0342058c1d10739006605880190312036a084c75b0f210146893912b0e3244a2027c00f05920ad4002807b000a003c0c182b50592012e10881932d36392c1f28ce6801f01440d2854d02d6042400783db061604b4312804b047a2a94110404b83a20c2c2fb862507b60c44231804b095e271483b404b8622120c0e8854d009656141a9404b8112538429e83b30442197c0e6400f800a0b6c16c847f0902013c0258011001e04240b581a500a215340e881450b8e13041f881af0112118ca6f8221037a1d8c0af8195047506bebc88401047a037c11081ff0ada06ba084c409021106be20081af2bbe09a20d7c2f1078a082c90f807a82131204096816b00a20694002848308fe11cc203808309e615340e88145021206162e38375288904260f1854d0ac213cc0e881450b8e02cc0d7859d04ee042416a87e90dea487caca838700520364178807b078905ae00280450902120c041847308fe0694028854d02da059c0e885c706820cdc1ed84f30211014600281850442014424182db080205aa11ec2f12d5a0f120b5c2f12ea60f12028c18502d6069400282db09da120411080890cbe155426083f1047a0ccc0de815900e657acb9f8050847b15541f8876306be53fc0ac89052bd508ee11080890cbe53fc482855502b20004af587f527f60a4a0dec2210112197c199815900025a34183825f068106160028185033f12042418082830b06f40cf815902d60014240847f08e60b6c1788185067e141c11e4185878a0614007804506c906f613b81e3047606940028297001e01140de847305b6102c231831101b60d6c14c8673053506f60c685c7052e09dc0f1816b034a0014188847f08e60b6c205846305aa0c5c20d82cb095e50b40de853506e90b2e33985c70ca2091419b842302110a5e0b581850a520f1423180b68417082c1e240d986220364b3e423b84760044240801702d600140968483010602cc14b429b800a5b14135429788c6022414b83d905350a5e14d8f23052e0ab6ad3822085373df475480e71e4d08ee0088017000a0b6c17883c5012e0d920b5c0050902)))) (q (q (ReplayFast.packedGroup 6 0x7c145856d01120bac0ac8489030203140618edd00fe0b4c0d180370003000487b87f321f500de3dd8de91bce0d2c09281d12bf5007e07d80bf011201fc1758edc802f074405b4013802212240c080c5090e030c0548e550cea425402f8143012e25f427282d302aa094404480dd0a8606240d282f70555004600b84e500220da412183c500fe090426d80130bde472400f863103fa0d7c0ac813707c5007e0418add00f5005e009801106d217bc00b821103e6020c365801f017e0b4c07089c90169007e008801f0c46004c1b4801703e6020c2f786cb001e00dc56e80e1317a272418040378022007c311801306d2005c0f980830bde1b2c00783a309b200dc8b694e703ea067a01bc08903f2020c153803704ba09344d98e3d029a0ef402840378106022400798bd0aa61c640b99058803f00440098369002e07cc04182a70bde1b2c00781b102b218d41ec81a7020e058c8b6801f09b205ca00fc4c100ba0c4200bc01106d207ec10b4013801e00441b4849d0d8a004c153801f002e16bc05f84d90362118c0ac85ef013200dc31183d901a2033a01bc1ff003a0e1418086a70b01005e008836900260a9c00f800f0362056400b862307b20344000401780220da400982a7003e005c2a6800f08c608441d1803705a602442df8257016a5c1422e4037801e004c0088369054e007c00b854d08c60844044831108d200dc1b192c72c7212fc3d09076806f088432f90851eba3f5c898963b007a02e200fc01700220da400982a7001e17dc26084db01f6139412082430a9a18d41e281b100fe056400f816102720b0c2d6401f878a02ac3c38220802f00441b4800f0d8a005c26d84e50482090c2de8f7d2432627400e40178022003c0098369054e118c108904d013e3c9a009c1fb00230164021801105a6005a008c01f09b60224008804302fe056402c8013006e12bc06d805f00d206ec047806720ba1aec803905f1d521e2c80c406783760a040584037803e136c0448059001e019c231808f01420a0407480371dfe3c6415f8f17048e09240ad8e66806f084401b8ffd1ed607241239306806f00dc30f81d7043a222c7b7884d03d503a61088f771e42400c80e80e7043a3a7c32d8261208d028600f84db00ce023c231821100b2003c79381291eee412480180a101d261d2094c01f09b6118c1088059013f00dc8038f7d0172075a047c00f051e09f41d186c5011d007e0218059002f038400e8f7c8023010c00b8011003e0084236809f01c204a204fc0210022005c02c800f09b60b3413a806708c6084404783a3051e4134793900703de4082047c4db0b86019c2318211011e0164007828f075e33b46b68dc503de355a021c14b0086136c04f846305a60164007904d1e4e16f475482550492039c80390191efa187c257878b20bd052e02184db013e118c108808905a60164007825304c2413479381bd20b2401c01b8281073641744458719109a417c06084af01423df204fc04309b6019e04482e500b240ca021c0590086022417290330086118c04f8067011f07c40414067802601640218463011e084413e80b300ce02d204fc04308c608440c982810931023e047801300b2010c23181cd0622003ca16852f0a7e117412f803b02ba0f0a047c01300b2010c23182110622003c0aa8251011e094c04f814b0d8a127404181b903c6150413a834a8297016402184630422094c04f83c10325027e56e80830932064a021c059001e139411586c500860bc439f8747209a3c9c82f905d0b7a416401b83092432027c0bc989c80870a9c0ce81bb15ba010cc4e81b902963c8a0e6c145062216fc048951c8327004c1158089016a0b9414781c682ff003c0d84067a5fe0f0403380de819b003c070801d1ed6281c7bb408d8a9a0d0c1ac833d078a144417e84ec80b3023404482e500b2004c2a681d1028a171c066817f078a064c16981c786025da20c9cde7011201fc3318edd21e605bc0ed417f81120b9400790e30506153410881f1094a41cc05a8275140e022c0b940cd811a02241728059002613042318211029a07c406680b50d6e121423a837105a605fc11085550cbe04acbc9826682ff118c04481f105ca07442e3854d038e0d8c1be817f0ca65d6411f818d05a905feb1c92c7060612fc0fa850c829b05340e840cd801e1b141d1808d08c608440d88059002615340f88083016a0b4c0b980cd02ce05b43e881c7032505ce0f181d10a9a003cac28275311a00a41a9841d01b24f0cb0640b5801e0c041888711226a281c843408d80b2004c2a6800f09b6139411583a30d8a12740d8815902c20234150819d03be0bc439f83c52fca02ac05a8220811b023417881f1054d02360e885c70a9a13041e2808d0e8e09f405582210ada5a6c03d816d29e2064a055c7470cca0d1c11e816d2215023603f854d011a02ac110416183a214ec23383310b460812055c2e71dba064c0b68404811b01fc2a6866502720b9c1a38edd02da434a01fc463007e025a03bc4570a75016600981d100b207d428682ae80b3004c4e281d08027003c26080fb017e1364044801300b2017402382210cbe01dc0e68eb70bf217fc31f82b880ef03ec05f84c1001e1364009805900ba05fc070405d81120b9418087111ec662f477d913501ce194c03e84251fba20fc07081c500f1) (q (ReplayFast.packedGroup 6 0x420c05190c080130d7c0ac800102ea125c002811d0422058489f8f571dde420c267905122121aec01580e722a63f444448163116a140410d400186be004400483c50002132c0b981590176130403f82dd009d00060088009078a009c16e80250912121c007801f06be056400981a3002e061c01b80011c1202e200bc01f00120f1401382dd06be004c0d385c5004a068c2df800f002e117429f853d0a6201bc4898713065600f200bc01f0026004400483c5004e0b740d38489030203140618017306e0702009c01100120f1401382dd004a03142e182d300fe198c009802d03563b546ec856d0f420802016c1891dba15b43d080971bce0faa009c01100120f14331807f003e009c16e80c521e63b7400b8097002600b406c401f802200241e28027003e122405f803f00be136416e80250062071400e8fb88063004401284872659009e004806b00220d7c0ac82d90176130401380730062013e0818857120e5f9c27640318012081a013c011051a00940048207078a0474058818b034a0cf2012c009001e009490c8027023a02c42658202804f00240129219078a007c145402580120f140b980bf023a0a2a004c0270442009400484cb017e136417280310dce303c498893b11be21b446d817706a21dbc03c403186be002426c80bf09960094013802904420564018804f026e027465e89c9094100c6172865f181e43e48a4893104be237c88782bb02ed00a617282210cbe032c0ce963f21f2452403e81611df5009e012800909961364008848908ee03140078565008e0b940ce963f21f209fc14691af06b6213c28e878702ca0af415b86b4804b009c0048025038a0d640088487001e38240f884cb017e13641af81590422122405d84c105ca0384049801d03363f6c7e48f8901fe0de43f983f9062a214a013c009004a071426584d9008e038400e80d707720674b1f8fc4804b0044243932d0013014c0a7835f004e0094008822100c605641088489090e02ec06280c3001e1304704812706b200241d0802900aa02140a3806100ae0744038876305e61db43f983e305da0a4c8998031025501c6089807100ed015e030815902fa41742df87f3055a015c830405386be009c012801102b20844244800f0a9a014c82e904d0fe641840f89007140e0fe415684fb00af041c6988192804b003c8d78063004e0044062800f00ae074403a810d2c4604d40f8835b021604843c3808f1e4600943df85bc811f074410882d30199009627c80250022121c18781a280eb004402b81d100c6044c06280c309820d8c2b68119024e00a4162823f2d060d5a02bc02700ea144c29d8c8905ca015a03ac063022613041ad8075047e213c1ab9683050901d601382ed09da0b0402bc01106be05642d180bb098263742e8890d10b6040c02b8073120e24dc1ad81f100c6044c0138211018a030c0078381282e1d8c28e8121029e15b4014803100ea1cc437380d880eb00ec09d845c80c7009c008835f090e02ec061800f0982018c2a681d12fc6051405080750116537a03ac15901fa01c6110800909da0bb411085a32f2a03240aa8075138a02f2031c08f002201c4013835f0912003c05a806302b2084413f828d20ba413481090070d72075c4428897015e09ccb5b80a71ef902d601380110422003c8268a07200e0a346e640af9d5201f408a408f86be004424380c50186003cbf1808f0286051c01480a183ca0c62047c011090e003cbf1802706be536c048808f252a0de4156408f8122098c1b182ac80e3023ca6d806305b2004406280c3098202841748070814302bc1a1884080e3023c03182d906be003c050825f048a16f400881590176031426080b510ae03fc0648071029102d6483971309d90286008808f00c60a3416c835f02b2121c05d80c501863aa405082d3027e50b43e7826b04b21f5a050c4c100fa09c42d198dd01920c6a047c06305b2009c008835f02b202ec06280c3098201cc12e884105d2040c42888572502241cb89853b035a4bfc13340639b9a009e008848902e6084400781f1004e153403185bd0142417480383b520bd018e00880270a9a03141df81731e46018c02f843a804f0efc00884890302030c0458011018a12241df8181018602d40e882e906b2121c0078e0903e212941af847704de009c1968051011e1f5c093836f002a13dc0c240b5877e00442448181016a031406180df01c257ec00880c309120efc0c0808a81bf0efc0d4983701be01a401341a98b620214afd40cb819606a403c403d8e2e00f201bc717006d000638b8000834f1c5c0e3403f8e2e00fa0cdc71703fd02260cd808880471c5c011417b82f602220d2c23d0111036638b80d883471c5c188419f9a8e0222026c7170099067638b830083271c5c75b41898e2e0c1a0bfc1b3011105ce272808882c31c5c1ec415d8e2e162a0adc7170d55055638b81e882971014044402d8e2e00b209cc305011104de38b82c682531c5c83b41258e2e345207dc7170da503a617d808881bb0bd404440d1aaba0222067c7172d7102e638b93de816f1c5c8c940b589b60222058c747011102ae39e808881431cec044409f8e6a022204cc6ff0111023e337808880cf1c5c386405d8e9e022202cc7490111014633d808880871d0c044403d8022007c04482eb02b2122400040378022) (ReplayFast.packedGroup 6 0x6600b85af052a030c0628001279600642f785ff083608d401294230bb213e4323834b07c1006600b84cb018a0d7c08e801909f213cc01281350141006600b8001003200945b181630a1900962d780c500020d4c1f085dc8033005c14a93cb0b8200643ef8025099616bc001800102b600ae023822102a20ff2012c4a3002d007e00b82950186031400081e10f9e0dbc0b593cb09f2083c2e085ef046a487a00bc013002e0efc14a828d0006000402c801f00560f14012800d0b8e0004017800303160884061816702de21041a087a92b0a0d5404383eb0cca392a015c003051a005c1df83c5052a000402c827f004a007c0c5800d028a171c286837b288a12649169837212a03cc0b7892c803f000c0008059077e0f1400f80278d8201ea00fc001003d00963d5833d00060f14360807b000204b400187c70ada1f343ad814b001a171c000818d0f0e561417c802f0a6615b406180c50002059c2f48841006603740f34017852a000c000811d002e134c116802502a20f9c110856d06c61f3496387a12c7e053423484b902c613f2012c0011a4e005e08e8017071a10540098003000202442d440178002414408e8295000600042a680910b7e0b7c09d84152baa0004119800307ce2714b1f4013800208b2001c013000208b40128017000600042d7818303120ff2012c01300020086265822c8027000c0008013003f05b4017401380060d0c329835f00420884012801f07ba004c3b187b112a24ab44a39281002e0f1403f817f099600340ac97170a7608fc11382af04cd004e00b83c500fe16fc00f817f01aa132c00685c700420d7c0ac800300020d1407a80ef01f200bc0998169257a0c6401380ab002609fc0ea8acf00b60cfc0da95d501d21d7c0524027a1f615f43f990f6804b007c1af8159004a0f741f14025804a16fc00f817f01aa339c265800d028a171c01080170002009c16b813b07ba05fc0008497018e00ac2d98e0880570d7c8d18791022218241aa402786be0a940849210804b0d7c0008eef003e132c0108017078a056416e81e71dba067c02182b10c460f8a010c35d0005007e000802f0006007c3d5833c803f007c0e2800302da05c400b8001011a033c157949f0a7a03ea00fc001000607440b8925a802f000c1ac801680370f8407840178006005c2d7826304be0ff426585af0002134c08290eb05da100a00bc001045a0d64001401580020fba008c4d509a60a4429d4009800200ba001c0090006132c006c001003d002600180010012004402180ab03aa508c068841d2416004c1df83c5001a523c04b4013800234940ca401180060f74001800100ba0634004801103be000c000819f0c4e0adc04c822f00261be4186847c80270004044401180060004004819f031a0f740c0827b054e0b440568011013203140098377066e083c03683c503ba099404596231e45004e0c083390242057c1a982128023000c00840098006004c004801109960d7c0008043002a00140ac81e7227e420c8a083450d320e0c0fb8ff6802b132c0f380010086125c692913f2106450413c912e8027000c05580090026189c028806d0789004e055809f0c7e132c0c082af031a0d7c0008d8b056609ec0ac81e7063e0d12004c003081a07740048221078a004c05582dd21a6164c07e4013831a161c284800302fe035400a81390025005600181dd078a063428480d5000208240088043002a09f413f800d0332125a004c0030012000c0bf80d5002e026c15b4017800607740bf80d5031a000428480110086004c104801504fa09fc24b82a52c1e005a00ac00302fe03540c683c6802700542274011800205ea004c17f01aa06342e380010156027c0c082af1b161c5413d83270d59000e00184d3000200241ca8291071900260088009002658fc24c80e08027004400d835f02b2002400184d309aa0004009818d004235140638005043e047401d822101c6074419140218322063406d85950b120d7c00881592c82000c26984d500420ff429d857903a2143c08b811d00760882010c001103e0ff490385bf0281006e31f801b0042181432a80db0712019a009d6410c7e0004009812900ce351409282f9004a1ab4193827b02c635ea012c5af09d9004e234800109321fa438380130b5e007e0e8802e802718fc000859d05aa476c2f340118006134c26a84cd00020042004c00309a6133426a8001001200461488130801300440048001000a0a1c24b40098006134c31f80b7082a11a413b8067002209d40f18001002606341c480092f760d0414485af0082125c16b82810b7e1512009c2e506be05642698001072a135406d805f04960a0408e8e41007607441918220802309d413b81e30006134c00080c504fe353c0e98011002618fc03380b7072a002406d806904ca005e00683c48013000c26980010012055a009c0010395004600184d3000200440ea9837009900460e9827703c6000c26980010c7e019c05b839501525adc004c5170712043c1a04003800600241af8011051a09fc14a8159000244fc84190c122120d1435c83211fee00e448788851112225c43082730016058409181531ddd000e004835f00220a3413f829502b2000489f9083218243fc35c86bb00050046000800e80130004004800f85ca43aa004c0090002065414080011eae))) (q (ReplayFast.packedGroup 5 0x147858fb11f963e141408613043a104a008c211000e004c2d7800b07f9003e000800f045a003c00385af002a019400840158b5e000400a852d0bad00562d7800f00020054a288024802b006c00392be8023005c000846903aa070c24a84091e45003e108800700160242006c007002e390400c400b89a6005c001800101a60f9c7ab913b032a0a0432d9083043a4302003c001001a003c000800d000644ec00b8f570016065408e8cf104ba420c10890a9221200d41cd88851116223c42680c1000e0e5a006c00b002a005c001800109a600347ae872b1e920474048822c801b134c00580150006000407b80eb005e008c0c790f31f7215340b6809121a6003400883c52c7a088c0da83bd02b9008e000802f09a6002c00a811d01221532005c01700060004015824f0046002c73c8ef301ee184c392824b1dee04741408ec904220872005c0230002005400181b7005600a40308017049e002c14481bf01f203d4077802f049622a4789811d06e2058c106854d00ce08541144023802a00ac0148061002e0004127800b0046000c69e90511eae44ec777811d01ce3f44110854d03420122005c0170006000426997c91eae44ec7778ff7006a0e6c03e81971116002c19d40238056005c0018001004500ae00b8003000200140ca82368047046c1d681d9004500a6014801500060004015841505be16fc116402b802a0034177963e8053134c0018001005200ac1c180948057134c00a8003000208b43e38eef06c604ba014c003000214da00fc017000600041c780e50985005600f85af002e390400a800108d212540228369039d005600080170b5e11a424a80050006005432584a70bba09a40b180171c82000c00085af08d2125400280150c9600ac269826905021c242ee80ed00523bbc06b807d038a0204201402b800600042b183aa8053000400b85af08d21254002800303da00a425a856305bd00a600b80030002134c8918f4f217a06bc83e4015802e39041b8806700520a0400a8499003500a600080170b5e11a424a80050006083c1344017802e132c2d7800300020ff492d81510201005e0008003002e00a41ee84f480530b9400b800121d61354276401980060004070801d009a08c200bc001002e16bc1ef80170b5e000400c944f002e006c00c84cb04fe0a541468029005600041af815909320474026819d04220aa484090bf227a029c35c965304e500ae00b801b0032030c06294450a1a0ba2014c01f002d006e26585af0002006a00fc4cb0b5e000c000802b2c7d006600b84cb04fe0a340618003003e006408e817901c209ac24c835b004b132c2d7802907f9) (q (ReplayFast.packedGroup 3 0xc00483c5004e523c04b83f700be003a005c001002e00141ee8497037e022400383bf032a000c00585bf078a0024006800f19e2012a007c001002e00140448195000601ec096811f02da03ac1eb400d800a0f7400b800101120654041800703c60efc24b80032c7a02cc0b1807b027a067c56e400b800200140104007800a00041ee800300b100160018001000e001408e80d2800b08440038001000a002c0ea40058022003c1088001000a038445180110422003c002800d05de0382006c38d000e00040064005800e0004026800504660e14006c19d228100160008007009a0b9400b80030b5e119400f800d003a) (ReplayFast.packedGroup 1 0xb8003000200140448195077e001c00580092432009c1e240098016000400b80050112001c1df819507ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41165 : (runProg 6 (evenMask 217) (s41165,get4 s41165 0) p41165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h27 h64 h78 h87 h90 h91 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41165 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3202,(R Z7297 u16 16),(R u1 Z3 1)⟩,⟨Z936,(R (R Z4474 u27 27) u91 91),Z936,Z936⟩,⟨Z1771,(R Z5477 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z161,Z3465,Z7476,Z161⟩,⟨Z1125,(R Z4914 u78 78),Z1125,Z1125⟩,⟨(R u102 Z1981 102),Z5782,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2670,Z6736,Z2670,Z2670⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3758,Z7736,(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1253 u72 72),(R Z5078 u78 78),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2177,Z6086,Z2177,Z2177⟩,⟨Z2818,Z6887,Z2818,Z2818⟩⟩,⟨⟨Z618,(R (R Z4076 u27 27) u91 91),Z618,Z618⟩,⟨(R u93 Z1516 93),(R (R Z5248 u27 27) u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2313 109),Z6296,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,Z7069,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3258 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z997,(R (R Z4500 u27 27) u91 91),Z997,Z997⟩,⟨Z1837,(R (R Z5670 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3553,(R (R Z7530 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1143,Z4951,Z1143,Z1143⟩,⟨Z2006,Z5858,Z2006,Z2006⟩,⟨(R u49 Z2693 49),(R Z6774 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z477,Z3800,(R (R Z7796 u64 64) u128 128),Z477⟩,⟨(R u90 Z1343 90),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2223 43),Z6128,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2847,(R Z6925 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z697 u16 16),(R Z4166 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1560,Z5294,Z1560,Z1560⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3031 107),Z7102,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R Z7365 u16 16),(R u65 Z63 65)⟩,⟨Z1018,Z4568,Z1018,Z1018⟩,⟨Z1873,(R (R Z5694 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3617,(R (R Z7622 u64 64) u128 128),(R (R Z272 u22 22) u38 38)⟩,⟨(R u23 Z1161 23),(R (R Z5000 u27 27) u91 91),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2049,(R Z5966 u16 16),Z2049,Z2049⟩,⟨(R (R Z2759 u22 22) u38 38),(R (R Z6805 u64 64) u128 128),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨(R u43 Z530 43),Z3845,(R (R Z7841 u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R u90 Z1359 90),(R Z5172 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2240 107),Z6188,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2878,Z6976,Z2878,Z2878⟩⟩,⟨⟨Z776,Z4218,Z776,Z776⟩,⟨Z1630,(R (R Z5357 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6432,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3093,(R (R Z7144 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1034,Z4680,Z1034,Z1034⟩,⟨Z1889,Z5757,Z1889,Z1889⟩,⟨Z2646,(R (R Z6710 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3683,Z7668,(R (R Z350 u72 72) u87 87)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5044,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2083,Z6018,Z2083,Z2083⟩,⟨(R u102 Z2779 102),(R (R Z6847 u64 64) u128 128),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,⟨Z1458,(R (R Z5196 u27 27) u91 91),Z1458,Z1458⟩,⟨(R u107 Z2272 107),(R Z6246 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2942,(R (R Z7033 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4290,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1675 u128 128),Z5404,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2490 49),Z6484,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3139 109),(R Z7174 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3208 u128 128),(R Z7308 u16 16),(R u1 Z9 1)⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z4488 u27 27) u91 91),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u102 Z1775 102),(R Z5495 u22 22),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z177,Z3493,Z7489,Z177⟩,⟨Z1130,(R Z4919 u78 78),Z1130,Z1130⟩,⟨(R u102 Z1985 102),Z5804,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2674,Z6744,Z2674,Z2674⟩⟩,⟨⟨Z429,Z3762,(R (R Z7758 u64 64) u128 128),Z429⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5084 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2202,(R (R Z6098 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2830,Z6893,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z657 109),Z4100,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1535,(R (R Z5253 u27 27) u91 91),Z1535,Z1535⟩,⟨(R u109 Z2317 109),Z6314,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u90 Z2988 90),(R (R Z7081 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,(R Z7335 u16 16),(R u65 Z34 65)⟩,⟨Z1001,(R (R Z4505 u27 27) u91 91),Z1001,Z1001⟩,⟨Z1850,(R (R Z5675 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u113 Z2553 113),Z6614,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3561,(R (R Z7556 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R u23 Z1149 23),(R Z4960 u22 22),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2021,Z5862,Z2021,Z2021⟩,⟨(R u113 Z2714 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z3814,(R (R Z7814 u64 64) u128 128),Z489⟩,⟨(R u90 Z1347 90),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2227 107),Z6138,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2856,Z6934,Z2856,Z2856⟩⟩,⟨⟨(R Z748 u16 16),(R Z4174 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1581 23),Z5301,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2336 45),Z6372,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3047 u91 91),Z7108,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R Z7379 u16 16),(R u65 Z67 65)⟩,⟨Z1022,Z4576,Z1022,Z1022⟩,⟨Z1877,(R (R Z5698 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6682,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3632,Z7643,Z300⟩,⟨(R u23 Z1165 23),Z5016,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2057,Z5976,Z2057,Z2057⟩,⟨Z2764,(R (R Z6817 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z551 107),Z3859,(R (R Z7847 u64 64) u128 128),(R u107 Z551 107)⟩,⟨Z1432,(R Z5177 u78 78),Z1432,Z1432⟩,⟨(R u43 Z2244 43),Z6202,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2887 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z822,Z4234,Z822,Z822⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5361 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,Z6450,Z2435,Z2435⟩,⟨(R Z3101 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3434,Z7405,(R u65 Z126 65)⟩,⟨Z1038,Z4692,Z1038,Z1038⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5769,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2651,Z6717,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z356 8),Z3707,Z7675,(R u8 Z356 8)⟩,⟨Z1219,Z5056,Z1219,Z1219⟩,⟨Z2092,(R (R Z6028 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2789,Z6857,Z2789,Z2789⟩⟩,⟨⟨Z603,Z3882,Z603,Z603⟩,⟨(R u93 Z1494 93),Z5204,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2276 107),(R Z6258 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2952,Z7050,Z2952,Z2952⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z4321 u22 22) u27 27) u91 91),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5412,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7183 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),(R Z7315 u16 16),(R u65 Z20 65)⟩,⟨Z989,(R (R Z4492 u27 27) u91 91),Z989,Z989⟩,⟨(R u43 Z1789 43),(R Z5503 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6570,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3500,Z7504,Z187⟩,⟨Z1135,(R (R Z4925 u27 27) u91 91),Z1135,Z1135⟩,⟨(R u102 Z1989 102),Z5838,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2678,(R Z6764 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z455,Z3767,(R (R Z7775 u64 64) u128 128),Z455⟩,⟨(R u90 Z1334 90),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2206,(R Z6108 u16 16),Z2206,Z2206⟩,⟨(R Z2837 u87 87),Z6898,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4120,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R Z5257 u27 27) u91 91),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 Z2322 109),Z6334,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z7090,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3322,(R Z7341 u16 16),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z4509 u27 27) u91 91),Z1005,Z1005⟩,⟨Z1859,(R (R Z5679 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2557 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3598,Z7561,(R u65 Z231 65)⟩,⟨(R u23 Z1153 23),(R Z4965 u22 22),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2035,Z5868,Z2035,Z2035⟩,⟨(R u113 Z2725 113),Z6788,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3826,(R (R Z7826 u64 64) u128 128),(R u90 Z501 90)⟩,⟨(R u90 Z1351 90),(R Z5152 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2232 107),Z6160,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2865 u64 64),Z6956,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z753,(R Z4184 u78 78),Z753,Z753⟩,⟨(R u93 Z1601 93),Z5308,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2358 109),Z6390,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3074 u64 64),Z7112,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1026,Z4586,Z1026,Z1026⟩,⟨Z1881,(R (R Z5702 u27 27) u91 91),Z1881,Z1881⟩,⟨Z2626,Z6692,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z309 8),Z3639,Z7650,(R u8 Z309 8)⟩,⟨(R u23 Z1170 23),Z5024,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u8 Z2067 8),Z5986,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2771,Z6822,Z2771,Z2771⟩⟩,⟨⟨Z573,Z3863,(R (R Z7852 u64 64) u128 128),Z573⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5181 u78 78),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u43 Z2248 43),Z6222,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2891 u128 128),Z7016,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4252,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1656,Z5376,Z1656,Z1656⟩,⟨(R (R Z2459 u16 16) u64 64),Z6460,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3105,(R (R Z7162 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z139,Z3451,Z7429,Z139⟩,⟨Z1042,Z4720,Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z5773,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,Z6725,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z363 8),Z3713,Z7680,(R u8 Z363 8)⟩,⟨Z1240,(R Z5064 u78 78),Z1240,Z1240⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6048,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u23 Z2797 23),Z6875,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z610,Z3886,Z610,Z610⟩,⟨(R u93 Z1505 93),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2299 45),(R Z6272 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2963,(R Z7056 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u90 Z920 90),(R Z4334 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1731,(R (R (R Z5445 u22 22) u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6518,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3165,Z7230,Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z993,(R (R Z4496 u27 27) u91 91),Z993,Z993⟩,⟨(R u107 Z1819 107),(R (R Z5666 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6586,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3521,Z7510,Z191⟩,⟨Z1139,Z4946,Z1139,Z1139⟩,⟨(R u102 Z1993 102),Z5845,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u49 Z2682 49),(R Z6769 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z466,Z3793,(R (R Z7786 u64 64) u128 128),Z466⟩,⟨(R u90 Z1338 90),(R (R Z5101 u22 22) u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2214 43),Z6116,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2841,(R Z6919 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5281,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 Z2326 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3007 43),Z7095,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R Z7354 u16 16),(R u1 Z43 1)⟩,⟨Z1009,Z4554,Z1009,Z1009⟩,⟨Z1864,(R (R Z5690 u27 27) u91 91),Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6640,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3613,(R (R Z7577 u64 64) u128 128),Z244⟩,⟨(R u23 Z1157 23),(R (R Z4996 u27 27) u91 91),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2044,Z5956,Z2044,Z2044⟩,⟨Z2736,Z6796,Z2736,Z2736⟩⟩,⟨⟨(R u43 Z516 43),Z3830,Z7834,(R u43 Z516 43)⟩,⟨(R u90 Z1355 90),(R Z5156 u78 78),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2236 107),(R Z6170 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2870,Z6968,Z2870,Z2870⟩⟩,⟨⟨Z772,(R (R Z4206 u27 27) u91 91),Z772,Z772⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6400 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3397,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1030,Z4614,Z1030,Z1030⟩,⟨Z1885,(R (R Z5706 u27 27) u91 91),Z1885,Z1885⟩,⟨Z2639,(R (R Z6700 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z344,Z3656,Z7658,Z344⟩,⟨Z1201,Z5037,Z1201,Z1201⟩,⟨(R u102 Z2077 102),Z6002,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2775,Z6826,Z2775,Z2775⟩⟩,⟨⟨(R Z588 u16 16),Z3873,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1453 90),(R Z5188 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2252 43),(R Z6236 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2916,Z7027,Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4273,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1668,Z5380,Z1668,Z1668⟩,⟨Z2483,Z6474,Z2483,Z2483⟩,⟨(R u45 Z3117 45),Z7167,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3460,(R (R Z7452 u64 64) u128 128),(R u8 Z152 8)⟩,⟨(R u93 Z1088 93),(R (R Z4906 u22 22) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1975 102),Z5778,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2666,(R (R Z6730 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z372 8),Z3733,(R (R Z7686 u64 64) u128 128),(R u8 Z372 8)⟩,⟨(R Z1249 u87 87),(R Z5069 u78 78),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6066,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2805 23),Z6881,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z614,(R Z4052 u78 78),Z614,Z614⟩,⟨(R u93 Z1510 93),(R Z5218 u22 22),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2309 45),(R Z6284 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2975,(R Z7063 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u90 Z926 90),(R Z4356 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1756 u38 38),(R (R (R Z5450 u22 22) u27 27) u91 91),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2511 113),Z6538,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3180 u64 64),(R (R Z7291 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3205 u128 128),(R Z7300 u16 16),(R u1 Z4 1)⟩,⟨(R Z960 u27 27),(R (R Z4475 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1772,(R Z5478 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z6554,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z165,Z3467,(R (R Z7478 u64 64) u128 128),Z165⟩,⟨Z1126,(R Z4915 u78 78),Z1126,Z1126⟩,⟨(R u102 Z1982 102),Z5783,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2671,Z6740,Z2671,Z2671⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3759,(R (R Z7740 u64 64) u128 128),(R (R u8 Z379 8) u16 16)⟩,⟨Z1254,(R Z5079 u78 78),Z1254,Z1254⟩,⟨Z2178,Z6090,Z2178,Z2178⟩,⟨Z2819,Z6888,Z2819,Z2819⟩⟩,⟨⟨(R u45 Z622 45),Z4082,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1517 93),(R (R Z5249 u27 27) u91 91),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2314 109),Z6304,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u90 Z2985 90),Z7070,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3260 u128 128),(R Z7332 u16 16),(R u65 Z30 65)⟩,⟨Z998,(R (R Z4501 u27 27) u91 91),Z998,Z998⟩,⟨Z1840,(R (R Z5671 u27 27) u91 91),Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3557,Z7533,(R u1 Z200 1)⟩,⟨Z1145,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1145,Z1145⟩,⟨Z2017,Z5859,Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z6775 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3810,Z7803,(R Z480 u26 26)⟩,⟨(R u90 Z1344 90),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2224 43),Z6130,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2850,(R Z6926 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z724,(R Z4168 u78 78),Z724,Z724⟩,⟨(R u90 Z1563 90),Z5295,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2332 45),Z6364,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3033 107),Z7103,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R (R (R Z7369 u16 16) u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1019,Z4570,Z1019,Z1019⟩,⟨Z1874,(R (R Z5695 u27 27) u91 91),Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3618,Z7623,(R u102 Z283 102)⟩,⟨(R u23 Z1162 23),(R (R Z5001 u27 27) u91 91),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2054,Z5970,Z2054,Z2054⟩,⟨(R (R Z2760 u22 22) u38 38),Z6806,(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨(R u107 Z542 107),Z3847,(R (R Z7842 u64 64) u128 128),(R u107 Z542 107)⟩,⟨Z1413,(R Z5173 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2241 107),Z6190,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2879,Z6977,Z2879,Z2879⟩⟩,⟨⟨Z809,Z4220,Z809,Z809⟩,⟨Z1636,(R (R Z5358 u27 27) u91 91),Z1636,Z1636⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6440,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3098,Z7146,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3418,Z7398,(R u65 Z117 65)⟩,⟨Z1035,Z4686,Z1035,Z1035⟩,⟨Z1890,Z5758,Z1890,Z1890⟩,⟨Z2647,(R (R Z6712 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3684,(R (R Z7672 u64 64) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨(R u23 Z1210 23),Z5049,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u102 Z2086 102),Z6020,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u102 Z2780 102),Z6853,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z597,Z3878,Z597,Z597⟩,⟨Z1459,Z5199,Z1459,Z1459⟩,⟨(R u107 Z2273 107),(R Z6248 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2946,(R (R Z7035 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4300,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1676 u128 128),Z5405,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2491 49),Z6486,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7176 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3209,(R Z7309 u16 16),(R u1 Z12 1)⟩,⟨(R Z985 u87 87),(R (R Z4489 u27 27) u91 91),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u102 Z1776 102),(R Z5496 u22 22),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z181,Z3495,Z7492,Z181⟩,⟨Z1131,(R Z4920 u78 78),Z1131,Z1131⟩,⟨(R u102 Z1986 102),Z5806,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2675,Z6745,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R (R Z7762 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5085 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2203,(R (R Z6100 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2834,Z6895,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z659 109),Z4108,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1540 u22 22) u26 26) u29 29),(R (R Z5254 u27 27) u91 91),(R (R (R Z1540 u22 22) u26 26) u29 29),(R (R (R Z1540 u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2319 109),Z6318,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u90 Z2990 90),Z7083,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z7338 u16 16),(R u1 Z36 1)⟩,⟨Z1002,(R (R Z4506 u27 27) u91 91),Z1002,Z1002⟩,⟨Z1853,(R (R Z5676 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2554 113),Z6618,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3582,Z7557,(R u65 Z225 65)⟩,⟨(R u23 Z1150 23),(R Z4961 u22 22),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2022,Z5863,Z2022,Z2022⟩,⟨(R u113 Z2718 113),Z6779,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3816,(R (R Z7816 u64 64) u128 128),(R u90 Z495 90)⟩,⟨(R u90 Z1348 90),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2228 107),Z6140,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2859,(R (R Z6945 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z749 u16 16),(R Z4176 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,Z5304,Z1582,Z1582⟩,⟨(R u45 Z2339 45),Z6382,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3052,Z7109,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R Z7380 u16 16),(R u65 Z68 65)⟩,⟨Z1023,Z4580,Z1023,Z1023⟩,⟨Z1878,(R (R Z5699 u27 27) u91 91),Z1878,Z1878⟩,⟨(R u113 Z2614 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3633,Z7644,(R u23 (R u8 Z303 8) 23)⟩,⟨(R u23 Z1166 23),Z5018,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u8 Z2058 8),Z5980,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u102 Z2768 102),Z6819,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u107 Z556 107),Z3860,(R (R Z7848 u64 64) u128 128),(R u107 Z556 107)⟩,⟨Z1433,(R Z5178 u78 78),Z1433,Z1433⟩,⟨(R u43 Z2245 43),Z6214,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2888 u128 128),Z6995,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4240,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5362 u27 27) u91 91),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z6454,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3102,Z7158,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3436,Z7406,(R u65 Z127 65)⟩,⟨Z1039,Z4696,Z1039,Z1039⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5770,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2659,Z6718,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z357 8),Z3708,(R (R Z7677 u64 64) u128 128),(R u8 Z357 8)⟩,⟨(R u8 Z1220 8),(R (R Z5058 u22 22) u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2100 u72 72),Z6032,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2792,(R (R Z6862 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z605,Z3883,Z605,Z605⟩,⟨(R u93 Z1497 93),Z5205,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2277 107),(R Z6264 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2957,(R Z7053 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R (R Z4322 u22 22) u27 27) u91 91),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5413,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2500 49),Z6498,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3234 u64 64),(R Z7316 u16 16),(R u65 Z22 65)⟩,⟨Z990,(R (R Z4493 u27 27) u91 91),Z990,Z990⟩,⟨(R u43 Z1801 43),(R Z5507 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),Z6574,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3501,Z7507,(R Z188 u72 72)⟩,⟨Z1136,Z4935,Z1136,Z1136⟩,⟨(R u102 Z1990 102),Z5839,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2679,(R Z6765 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z459,Z3771,(R (R Z7781 u64 64) u128 128),Z459⟩,⟨(R u90 Z1335 90),(R (R Z5096 u22 22) u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2210 43),Z6110,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2838 u87 87),(R (R Z6900 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z677,(R Z4127 u78 78),Z677,Z677⟩,⟨(R u93 Z1547 93),Z5270,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2323 109),Z6338,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,Z7091,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3323,(R (R (R Z7342 u16 16) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1006,(R (R Z4510 u27 27) u91 91),Z1006,Z1006⟩,⟨Z1860,(R (R Z5687 u27 27) u91 91),Z1860,Z1860⟩,⟨(R u113 Z2558 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3601,(R (R Z7566 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u23 Z1154 23),(R (R Z4992 u27 27) u91 91),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2038,Z5871,Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3827,(R (R Z7829 u64 64) u128 128),(R u90 Z505 90)⟩,⟨(R u90 Z1352 90),(R Z5153 u78 78),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2233 107),Z6162,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2866 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z755,(R Z4188 u78 78),Z755,Z755⟩,⟨(R u93 Z1602 93),Z5309,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6392,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3075 u64 64),Z7113,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3393,(R Z7388 u16 16),Z87⟩,⟨Z1027,Z4588,Z1027,Z1027⟩,⟨Z1882,(R (R Z5703 u27 27) u91 91),Z1882,Z1882⟩,⟨Z2628,Z6694,Z2628,Z2628⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3641,(R (R Z7651 u64 64) u128 128),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u23 Z1171 23),Z5026,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u8 Z2068 8),Z5990,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u102 Z2772 102),Z6823,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,⟨(R u90 Z1450 90),(R Z5182 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2249 43),Z6226,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2892 u128 128),Z7022,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4265 u27 27) u91 91),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1657,Z5377,Z1657,Z1657⟩,⟨(R (R Z2460 u16 16) u64 64),Z6462,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3108 45),Z7163,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z141,Z3452,(R (R Z7433 u64 64) u128 128),Z141⟩,⟨(R (R Z1067 u22 22) u29 29),Z4724,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u102 Z1970 102),Z5775,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2663,Z6726,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z365 8),Z3715,(R (R Z7681 u64 64) u128 128),(R u8 Z365 8)⟩,⟨Z1242,(R Z5066 u78 78),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6054,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2801,(R (R Z6877 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z611,(R (R Z3926 u27 27) u91 91),Z611,Z611⟩,⟨(R u93 Z1506 93),(R Z5212 u22 22),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2300 45),(R Z6274 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2968 u26 26),(R Z7058 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z922,(R Z4336 u22 22),Z922,Z922⟩,⟨Z1745,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1745,Z1745⟩,⟨(R u113 Z2508 113),Z6526,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3176,(R (R Z7237 u64 64) u128 128),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3248,(R Z7320 u16 16),(R u65 Z26 65)⟩,⟨Z994,(R (R Z4497 u27 27) u91 91),Z994,Z994⟩,⟨(R u107 Z1827 107),(R (R Z5667 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6590,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3522,(R (R Z7511 u64 64) u128 128),(R Z192 u72 72)⟩,⟨Z1140,Z4947,Z1140,Z1140⟩,⟨(R u102 Z1994 102),Z5848,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u49 Z2686 49),(R Z6770 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z470,Z3794,(R (R Z7790 u64 64) u128 128),Z470⟩,⟨(R u90 Z1339 90),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2217 43),Z6120,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2843,(R Z6920 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z693 u16 16),(R Z4150 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1554 93),Z5282,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2327 109),Z6352,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3011 43),Z7098,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R Z7357 u16 16),(R u1 Z44 1)⟩,⟨Z1014,Z4556,Z1014,Z1014⟩,⟨Z1866,(R (R Z5691 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3614,(R (R Z7604 u64 64) u128 128),Z247⟩,⟨(R u23 Z1158 23),(R (R Z4997 u27 27) u91 91),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2046,Z5958,Z2046,Z2046⟩,⟨Z2745,Z6798,Z2745,Z2745⟩⟩,⟨⟨(R u43 Z519 43),Z3831,(R (R Z7836 u64 64) u128 128),(R u43 Z519 43)⟩,⟨(R u90 Z1356 90),(R Z5159 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2237 107),Z6174,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2872,Z6972,Z2872,Z2872⟩⟩,⟨⟨Z773,(R (R Z4207 u27 27) u91 91),Z773,Z773⟩,⟨Z1625,(R (R Z5353 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6404,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3080,Z7131,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,(R Z7392 u16 16),(R u1 Z91 1)⟩,⟨Z1031,Z4616,Z1031,Z1031⟩,⟨Z1886,(R (R Z5707 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2640,Z6702,Z2640,Z2640⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3658,(R (R Z7659 u64 64) u128 128),(R (R Z347 u72 72) u87 87)⟩,⟨(R u23 Z1206 23),Z5039,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u102 Z2078 102),Z6010,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u102 Z2776 102),Z6827,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z590 u16 16),Z3874,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1454 90),(R Z5189 u78 78),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2269 107),(R Z6238 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2921 113),Z7028,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4275,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1672,Z5384,Z1672,Z1672⟩,⟨(R Z2484 u128 128),Z6476,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 Z3119 45),(R (R Z7169 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3462,(R (R Z7460 u64 64) u128 128),(R u8 Z158 8)⟩,⟨(R Z1091 u87 87),(R (R (R Z4909 u27 27) u78 78) u91 91),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1976 102),Z5779,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2667,(R Z6732 u16 16),Z2667,Z2667⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3735,(R (R Z7687 u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5070 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2155,Z6078,Z2155,Z2155⟩,⟨(R u23 Z2807 23),(R (R Z6882 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z615,(R (R Z4073 u27 27) u91 91),Z615,Z615⟩,⟨(R u93 Z1513 93),(R Z5219 u22 22),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2310 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2976 90),(R Z7065 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4360 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u102 Z1768 102),(R (R (R Z5451 u22 22) u27 27) u91 91),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2512 113),Z6542,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3181 u64 64),(R Z7293 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3206 u128 128),(R Z7302 u16 16),(R u1 Z5 1)⟩,⟨Z972,(R (R Z4476 u27 27) u91 91),Z972,Z972⟩,⟨Z1773,(R Z5493 u22 22),Z1773,Z1773⟩,⟨(R u113 Z2517 113),Z6556,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3488,(R (R Z7482 u64 64) u128 128),Z175⟩,⟨Z1127,(R Z4916 u78 78),Z1127,Z1127⟩,⟨(R u102 Z1983 102),Z5784,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2672,Z6742,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z411 1),Z3760,Z7743,(R u1 Z411 1)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5082 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z2195,Z6092,Z2195,Z2195⟩,⟨Z2821,Z6889,Z2821,Z2821⟩⟩,⟨⟨(R u45 Z625 45),Z4084,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1518 93),(R (R Z5251 u27 27) u91 91),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2315 109),Z6310,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z7076,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3261 u128 128),(R Z7333 u16 16),(R u65 Z31 65)⟩,⟨Z999,(R (R Z4503 u27 27) u91 91),Z999,Z999⟩,⟨Z1841,(R (R Z5673 u27 27) u91 91),Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3559,(R (R Z7538 u64 64) u128 128),(R u1 Z201 1)⟩,⟨Z1146,(R Z4957 u22 22),Z1146,Z1146⟩,⟨Z2018,Z5860,Z2018,Z2018⟩,⟨(R u113 Z2708 113),(R Z6776 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3811,(R (R Z7807 u64 64) u128 128),(R Z483 u26 26)⟩,⟨(R u90 Z1345 90),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2225 43),Z6132,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2852,(R Z6927 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z746 u16 16),(R Z4170 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,Z5296,Z1572,Z1572⟩,⟨(R u45 Z2333 45),Z6366,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u107 Z3037 107),Z7104,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1020,Z4572,Z1020,Z1020⟩,⟨Z1875,(R (R Z5696 u27 27) u91 91),Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6678,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3619,Z7624,(R u102 Z292 102)⟩,⟨(R u23 Z1163 23),Z5012,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2055,Z5972,Z2055,Z2055⟩,⟨Z2762,Z6810,Z2762,Z2762⟩⟩,⟨⟨(R u107 Z545 107),Z3854,Z7843,(R u107 Z545 107)⟩,⟨Z1430,(R Z5174 u78 78),Z1430,Z1430⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨Z2882,Z6978,Z2882,Z2882⟩⟩,⟨⟨Z810,Z4226,Z810,Z810⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5359 u27 27) u91 91),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3099 u128 128),Z7149,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3432,Z7399,(R u65 Z118 65)⟩,⟨Z1036,Z4688,Z1036,Z1036⟩,⟨(R u45 Z1904 45),Z5759,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2648,Z6713,Z2648,Z2648⟩⟩,⟨⟨(R Z352 u87 87),Z3686,Z7673,(R Z352 u87 87)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5050,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u102 Z2087 102),Z6022,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2782,Z6854,Z2782,Z2782⟩⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,⟨(R Z1464 u91 91),Z5201,(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u107 Z2274 107),(R Z6254 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2947,(R (R Z7036 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4304,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1677 u128 128),Z5408,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2492 49),Z6488,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 Z3143 109),(R Z7178 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3210 u128 128),(R Z7310 u16 16),(R u1 Z18 1)⟩,⟨(R Z986 u91 91),(R (R Z4490 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1781,(R Z5498 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z182,Z3496,Z7502,Z182⟩,⟨Z1133,Z4921,Z1133,Z1133⟩,⟨(R u102 Z1987 102),Z5809,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2676,(R (R Z6747 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z437 65),Z3764,(R (R Z7765 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5086 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2204,Z6102,Z2204,Z2204⟩,⟨(R Z2835 u87 87),Z6896,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4114,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R Z5255 u27 27) u91 91),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2320 109),Z6330,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u90 Z2991 90),Z7086,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,(R Z7339 u16 16),(R u1 Z37 1)⟩,⟨Z1003,(R (R Z4507 u27 27) u91 91),Z1003,Z1003⟩,⟨Z1856,(R (R Z5677 u27 27) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6620,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,Z7558,(R u65 Z226 65)⟩,⟨(R u23 Z1151 23),(R Z4962 u22 22),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2026,Z5866,Z2026,Z2026⟩,⟨(R u113 Z2719 113),Z6781,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3817,(R (R Z7817 u64 64) u128 128),(R u90 Z499 90)⟩,⟨(R u90 Z1349 90),(R Z5150 u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2229 107),Z6152,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2861 u64 64),Z6947,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z750,(R Z4182 u78 78),Z750,Z750⟩,⟨(R u23 Z1592 23),Z5306,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2356 109),Z6384,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3067,Z7110,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1024,Z4582,Z1024,Z1024⟩,⟨Z1879,(R (R Z5700 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3635,Z7646,(R u23 (R u8 Z306 8) 23)⟩,⟨(R u23 Z1167 23),Z5020,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u8 Z2059 8),Z5982,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2769,Z6820,Z2769,Z2769⟩⟩,⟨⟨(R Z559 u91 91),Z3861,(R (R Z7850 u64 64) u128 128),(R Z559 u91 91)⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5179 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u43 Z2246 43),Z6218,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2889,(R (R Z7008 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4246,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1653,Z5373,Z1653,Z1653⟩,⟨(R Z2457 u16 16),Z6456,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3103 u128 128),Z7159,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3437,(R (R Z7410 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1040,Z4704,Z1040,Z1040⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5771,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2660,Z6719,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z359 8),Z3710,Z7678,(R u8 Z359 8)⟩,⟨(R u8 Z1221 8),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6038 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2795,Z6869,Z2795,Z2795⟩⟩,⟨⟨Z608,Z3884,Z608,Z608⟩,⟨(R u93 Z1503 93),Z5206,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2278 107),(R Z6266 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2958,(R Z7054 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4323 u22 22) u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5416,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6502,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7228,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3235 u64 64),(R Z7317 u16 16),(R u65 Z23 65)⟩,⟨Z991,(R (R Z4494 u27 27) u91 91),Z991,Z991⟩,⟨(R u107 Z1815 107),(R (R Z5663 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6578,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3510,Z7508,(R Z189 u72 72)⟩,⟨Z1137,(R (R Z4940 u27 27) u91 91),Z1137,Z1137⟩,⟨(R u102 Z1991 102),Z5840,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2680,(R Z6766 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z460,Z3773,Z7784,Z460⟩,⟨(R u90 Z1336 90),(R (R Z5098 u22 22) u78 78),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2212 43),Z6112,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2839 u87 87),(R Z6917 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z679,(R (R Z4132 u22 22) u78 78),Z679,Z679⟩,⟨(R u93 Z1549 93),Z5271,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2324 109),Z6340,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3002 43),Z7092,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1007,(R (R Z4511 u27 27) u91 91),Z1007,Z1007⟩,⟨Z1862,(R (R Z5688 u27 27) u91 91),Z1862,Z1862⟩,⟨Z2574,Z6634,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z3602,Z7569,(R u65 Z233 65)⟩,⟨(R u23 Z1155 23),(R (R Z4993 u27 27) u91 91),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2041,Z5872,Z2041,Z2041⟩,⟨Z2731,Z6793,Z2731,Z2731⟩⟩,⟨⟨(R Z507 u78 78),Z3828,(R (R Z7831 u64 64) u128 128),(R Z507 u78 78)⟩,⟨(R u90 Z1353 90),(R Z5154 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2234 107),(R (R Z6166 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2867,Z6965,Z2867,Z2867⟩⟩,⟨⟨Z758,Z4190,Z758,Z758⟩,⟨Z1608,Z5311,Z1608,Z1608⟩,⟨(R u109 Z2361 109),Z6394,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3076,Z7114,Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z88,Z3394,(R Z7389 u16 16),Z88⟩,⟨Z1028,Z4600,Z1028,Z1028⟩,⟨Z1883,(R (R Z5704 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2633,Z6696,Z2633,Z2633⟩⟩,⟨⟨(R u23 Z320 23),Z3652,Z7652,(R u23 Z320 23)⟩,⟨(R u23 Z1172 23),Z5027,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u8 Z2069 8),Z5992,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2773,Z6824,Z2773,Z2773⟩⟩,⟨⟨(R Z586 u16 16),Z3866,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1451 90),(R Z5183 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2250 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u49 Z2902 49),Z7024,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4267 u27 27) u91 91),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1659,Z5378,Z1659,Z1659⟩,⟨Z2479,Z6464,Z2479,Z2479⟩,⟨(R u45 Z3111 45),Z7164,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3454,Z7444,(R u8 Z146 8)⟩,⟨(R u93 Z1076 93),Z4732,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1972 102),Z5776,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2664,Z6727,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z366 8),Z3716,Z7682,(R u8 Z366 8)⟩,⟨Z1245,(R Z5067 u78 78),Z1245,Z1245⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6062,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u23 Z2802 23),Z6878,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z612,Z3970,Z612,Z612⟩,⟨(R u93 Z1507 93),(R Z5213 u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2301 45),(R Z6278 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2970 u26 26),(R Z7059 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4348 u22 22),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1754 u38 38),(R (R (R Z5448 u22 22) u27 27) u91 91),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2509 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3178,(R (R Z7264 u64 64) u128 128),Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3252,(R Z7325 u16 16),(R u65 Z27 65)⟩,⟨Z995,(R (R Z4498 u27 27) u91 91),Z995,Z995⟩,⟨(R u107 Z1828 107),(R (R Z5668 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6594,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3536,Z7522,(R Z193 u72 72)⟩,⟨Z1141,Z4949,Z1141,Z1141⟩,⟨(R u102 Z1995 102),Z5855,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u49 Z2687 49),(R Z6771 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z472,Z3795,(R (R Z7793 u64 64) u128 128),Z472⟩,⟨(R u90 Z1341 90),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2221 43),Z6124,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2844,(R Z6922 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z694 u16 16),(R Z4152 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u90 Z1556 90),Z5283,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2328 109),Z6356,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3016 43),Z7100,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R (R (R Z7361 u16 16) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1016,Z4562,Z1016,Z1016⟩,⟨Z1869,(R (R Z5692 u27 27) u91 91),Z1869,Z1869⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3615,Z7606,(R u8 Z249 8)⟩,⟨(R u23 Z1159 23),(R (R Z4998 u27 27) u91 91),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2047,Z5960,Z2047,Z2047⟩,⟨(R Z2756 u22 22),Z6801,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u43 Z521 43),Z3835,Z7837,(R u43 Z521 43)⟩,⟨(R u90 Z1357 90),(R Z5160 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2238 107),Z6178,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2873,Z6974,Z2873,Z2873⟩⟩,⟨⟨Z774,(R (R Z4208 u27 27) u91 91),Z774,Z774⟩,⟨Z1626,(R (R Z5354 u27 27) u91 91),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6412,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3087,Z7134,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3401,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1032,Z4620,Z1032,Z1032⟩,⟨Z1887,Z5755,Z1887,Z1887⟩,⟨Z2643,(R (R Z6706 u64 64) u128 128),Z2643,Z2643⟩⟩,⟨⟨(R Z348 u72 72),Z3660,(R (R Z7666 u64 64) u128 128),(R Z348 u72 72)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5040,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨Z2080,Z6014,Z2080,Z2080⟩,⟨(R u102 Z2777 102),(R (R Z6828 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z591 u16 16),Z3875,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1455 90),(R Z5190 u78 78),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2270 107),(R Z6240 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2928 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1673 u128 128),Z5387,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R Z2485 u128 128),Z6478,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3134 109),(R (R Z7171 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3463,Z7462,(R u8 Z159 8)⟩,⟨Z1122,(R Z4911 u78 78),Z1122,Z1122⟩,⟨(R u102 Z1979 102),Z5780,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2668,Z6734,Z2668,Z2668⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3741,(R (R Z7704 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5071 u78 78),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2175,Z6082,Z2175,Z2175⟩,⟨Z2815,(R (R Z6883 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z616,(R (R Z4074 u27 27) u91 91),Z616,Z616⟩,⟨(R u93 Z1514 93),(R Z5220 u22 22),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2311 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2979 90),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z928,(R Z4368 u22 22),Z928,Z928⟩,⟨(R u102 Z1769 102),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2513 113),Z6546,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3182 u64 64),(R Z7294 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3207 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R (R Z983 u87 87) u91 91),(R (R Z4480 u27 27) u91 91),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u102 Z1774 102),(R Z5494 u22 22),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2518 113),Z6558,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3491,(R (R Z7487 u64 64) u128 128),Z176⟩,⟨Z1128,(R Z4917 u78 78),Z1128,Z1128⟩,⟨(R u102 Z1984 102),Z5786,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2673,Z6743,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),Z3761,(R (R Z7747 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5083 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨Z2201,Z6094,Z2201,Z2201⟩,⟨Z2827,Z6891,Z2827,Z2827⟩⟩,⟨⟨(R u45 Z627 45),Z4088,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1519,(R (R Z5252 u27 27) u91 91),Z1519,Z1519⟩,⟨(R u109 Z2316 109),Z6312,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u90 Z2987 90),Z7079,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3262 u128 128),(R Z7334 u16 16),(R u65 Z32 65)⟩,⟨Z1000,(R (R Z4504 u27 27) u91 91),Z1000,Z1000⟩,⟨Z1849,(R (R Z5674 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z6606,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3560,Z7552,(R u1 Z206 1)⟩,⟨Z1147,(R Z4959 u22 22),Z1147,Z1147⟩,⟨Z2020,Z5861,Z2020,Z2020⟩,⟨(R u113 Z2712 113),(R Z6777 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3813,(R (R Z7811 u64 64) u128 128),(R u90 Z488 90)⟩,⟨(R u90 Z1346 90),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2226 107),Z6134,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2853,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R Z747 u16 16),(R Z4172 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1580 23),Z5297,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2335 45),Z6370,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3042 107),(R (R Z7106 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R Z7378 u16 16),(R u65 Z66 65)⟩,⟨Z1021,Z4574,Z1021,Z1021⟩,⟨Z1876,(R (R Z5697 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6680,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3620,Z7627,(R (R Z294 u72 72) u78 78)⟩,⟨(R u23 Z1164 23),Z5014,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2056 8),Z5974,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u102 Z2763 102),Z6815,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u107 Z547 107),Z3858,(R (R Z7845 u64 64) u128 128),(R u107 Z547 107)⟩,⟨Z1431,(R Z5176 u78 78),Z1431,Z1431⟩,⟨(R u43 Z2243 43),Z6198,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2885,Z6979,Z2885,Z2885⟩⟩,⟨⟨Z813,Z4232,Z813,Z813⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5360 u27 27) u91 91),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6448 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3100 u128 128),Z7152,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3433,Z7401,(R u65 Z125 65)⟩,⟨Z1037,Z4690,Z1037,Z1037⟩,⟨(R u45 Z1905 45),Z5768,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2650,(R Z6715 u16 16),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z354 8),Z3688,Z7674,(R u8 Z354 8)⟩,⟨(R u8 Z1218 8),Z5052,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u102 Z2089 102),(R (R Z6026 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2787,(R (R Z6855 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z602,Z3881,Z602,Z602⟩,⟨(R u93 Z1493 93),Z5202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2275 107),(R Z6256 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2949,(R Z7037 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z883,Z4307,Z883,Z883⟩,⟨Z1678,Z5410,Z1678,Z1678⟩,⟨(R u49 Z2495 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3145 109),(R Z7179 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R Z7311 u16 16),(R u65 Z19 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z4491 u27 27) u91 91),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1784,(R Z5499 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2524 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,Z3498,Z7503,Z183⟩,⟨Z1134,(R Z4922 u22 22),Z1134,Z1134⟩,⟨(R u102 Z1988 102),Z5816,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2677,(R (R Z6763 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R (R Z7767 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R Z5087 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2205,(R Z6106 u16 16),Z2205,Z2205⟩,⟨(R Z2836 u87 87),Z6897,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4116,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1544 u22 22) u26 26) u29 29),(R (R Z5256 u27 27) u91 91),(R (R (R Z1544 u22 22) u26 26) u29 29),(R (R (R Z1544 u22 22) u26 26) u29 29)⟩,⟨(R u109 Z2321 109),Z6332,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u90 Z2992 90),Z7088,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z7340 u16 16),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z4508 u27 27) u91 91),Z1004,Z1004⟩,⟨Z1858,(R (R Z5678 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z6622,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3586,(R (R Z7560 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u23 Z1152 23),(R Z4963 u22 22),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2032,Z5867,Z2032,Z2032⟩,⟨(R u113 Z2720 113),Z6783,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z500,Z3823,(R (R Z7822 u64 64) u128 128),Z500⟩,⟨(R u90 Z1350 90),(R Z5151 u78 78),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2230 107),Z6158,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2864 u64 64),Z6954,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z752,(R Z4183 u78 78),Z752,Z752⟩,⟨(R (R Z1595 u27 27) u29 29),Z5307,(R (R Z1595 u27 27) u29 29),(R (R Z1595 u27 27) u29 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6386,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3073 u64 64),Z7111,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R Z7385 u16 16),(R u65 Z70 65)⟩,⟨Z1025,Z4584,Z1025,Z1025⟩,⟨Z1880,(R (R Z5701 u27 27) u91 91),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z6690,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3637,Z7647,(R u23 (R u8 Z308 8) 23)⟩,⟨(R u23 Z1168 23),Z5023,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2066,Z5984,Z2066,Z2066⟩,⟨(R u102 Z2770 102),Z6821,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z565,Z3862,(R (R Z7851 u64 64) u128 128),Z565⟩,⟨(R (R Z1435 u26 26) u27 27),(R Z5180 u78 78),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u43 Z2247 43),Z6220,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2890 u128 128),Z7010,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4248,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1654,Z5375,Z1654,Z1654⟩,⟨(R (R Z2458 u16 16) u64 64),Z6458,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3104 u128 128),Z7160,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3439,Z7424,(R u65 Z130 65)⟩,⟨Z1041,Z4708,Z1041,Z1041⟩,⟨(R u109 Z1930 109),Z5772,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,Z6723,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z360 8),Z3712,Z7679,(R u8 Z360 8)⟩,⟨Z1238,(R Z5063 u78 78),Z1238,Z1238⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6046,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u23 Z2796 23),(R (R Z6873 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z609,Z3885,Z609,Z609⟩,⟨(R u93 Z1504 93),Z5207,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2294,(R Z6270 u16 16),Z2294,Z2294⟩,⟨Z2960,(R Z7055 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z4324 u22 22) u27 27) u91 91),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6514,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3158,Z7229,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3236 u64 64),(R Z7318 u16 16),(R u65 Z24 65)⟩,⟨Z992,(R (R Z4495 u27 27) u91 91),Z992,Z992⟩,⟨(R u107 Z1818 107),(R (R Z5665 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6582,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3517,Z7509,(R Z190 u72 72)⟩,⟨Z1138,Z4942,Z1138,Z1138⟩,⟨(R u102 Z1992 102),Z5842,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2681,(R Z6767 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z463,Z3774,Z7785,Z463⟩,⟨(R u90 Z1337 90),(R (R Z5099 u22 22) u78 78),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2213 43),Z6114,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2840,(R Z6918 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z688,(R (R (R Z4142 u27 27) u78 78) u91 91),Z688,Z688⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5272,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 Z2325 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3005 43),(R (R Z7094 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R Z7353 u16 16),(R u1 Z42 1)⟩,⟨Z1008,(R (R Z4512 u27 27) u91 91),Z1008,Z1008⟩,⟨Z1863,(R (R Z5689 u27 27) u91 91),Z1863,Z1863⟩,⟨Z2575,Z6638,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3609,Z7573,(R u65 Z239 65)⟩,⟨(R u23 Z1156 23),(R (R Z4995 u27 27) u91 91),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2043,Z5954,Z2043,Z2043⟩,⟨Z2734,Z6794,Z2734,Z2734⟩⟩,⟨⟨Z512,Z3829,Z7833,Z512⟩,⟨(R u90 Z1354 90),(R Z5155 u78 78),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2235 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2869,Z6966,Z2869,Z2869⟩⟩,⟨⟨Z764,(R (R Z4205 u27 27) u91 91),Z764,Z764⟩,⟨(R u93 Z1614 93),Z5312,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3077 u64 64),Z7115,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R Z7390 u16 16),(R u1 Z89 1)⟩,⟨Z1029,Z4608,Z1029,Z1029⟩,⟨Z1884,(R (R Z5705 u27 27) u91 91),Z1884,Z1884⟩,⟨Z2636,(R (R Z6698 u64 64) u128 128),Z2636,Z2636⟩⟩,⟨⟨Z341,Z3654,Z7654,Z341⟩,⟨(R u23 Z1173 23),Z5028,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u102 Z2076 102),Z5994,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u102 Z2774 102),Z6825,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z587 u16 16),Z3868,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1452 90),(R Z5186 u78 78),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2251 43),(R Z6234 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u49 Z2908 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4268 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1662,Z5379,Z1662,Z1662⟩,⟨(R Z2482 u128 128),Z6470,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u45 Z3113 45),(R (R Z7166 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3458,Z7448,(R u8 Z148 8)⟩,⟨(R u93 Z1077 93),(R Z4905 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1973 102),Z5777,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2665,Z6728,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z369 8),Z3719,(R (R Z7684 u64 64) u128 128),(R u8 Z369 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5068 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6064,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2804,(R (R Z6880 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z613,(R Z4050 u78 78),Z613,Z613⟩,⟨(R u93 Z1509 93),(R Z5216 u22 22),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2306 45),(R Z6282 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2973,(R Z7061 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u90 Z924 90),(R Z4352 u22 22),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1755,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6534,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3179 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3255,(R Z7327 u16 16),(R u65 Z28 65)⟩,⟨Z996,(R (R Z4499 u27 27) u91 91),Z996,Z996⟩,⟨Z1833,(R (R Z5669 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R (R Z6597 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,Z3540,Z7526,Z194⟩,⟨Z1142,Z4950,Z1142,Z1142⟩,⟨Z1996,Z5857,Z1996,Z1996⟩,⟨(R u49 Z2688 49),(R Z6772 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z474,Z3799,(R (R Z7795 u64 64) u128 128),Z474⟩,⟨(R u90 Z1342 90),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2222 43),Z6126,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2846,(R Z6923 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R Z695 u16 16),(R Z4156 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u90 Z1558 90),Z5284,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨Z2329,Z6358,Z2329,Z2329⟩,⟨(R u107 Z3028 107),Z7101,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R Z7362 u16 16),(R u65 Z62 65)⟩,⟨Z1017,Z4566,Z1017,Z1017⟩,⟨Z1870,(R (R Z5693 u27 27) u91 91),Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3616,Z7620,(R u8 Z258 8)⟩,⟨(R u23 Z1160 23),(R (R Z4999 u27 27) u91 91),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2048,Z5962,Z2048,Z2048⟩,⟨(R (R Z2757 u22 22) u38 38),Z6803,(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨(R u43 Z525 43),Z3842,(R (R Z7839 u64 64) u128 128),(R u43 Z525 43)⟩,⟨(R u90 Z1358 90),(R Z5163 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2239 107),Z6186,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2876,Z6975,Z2876,Z2876⟩⟩,⟨⟨Z775,Z4214,Z775,Z775⟩,⟨Z1627,(R (R Z5356 u27 27) u91 91),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6420,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3092,(R (R Z7136 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3405,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1033,Z4676,Z1033,Z1033⟩,⟨Z1888,Z5756,Z1888,Z1888⟩,⟨Z2645,(R (R Z6708 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3680,Z7667,(R (R Z349 u72 72) u87 87)⟩,⟨(R u23 Z1208 23),Z5043,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2081,Z6016,Z2081,Z2081⟩,⟨Z2778,Z6843,Z2778,Z2778⟩⟩,⟨⟨Z593,Z3876,Z593,Z593⟩,⟨Z1457,(R Z5192 u78 78),Z1457,Z1457⟩,⟨(R u107 Z2271 107),(R Z6244 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2934 113),Z7031,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4280,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1674 u128 128),Z5401,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R Z2486 u128 128),Z6480,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3137 109),(R (R Z7172 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3464,Z7474,(R u8 Z160 8)⟩,⟨Z1124,(R Z4912 u78 78),Z1124,Z1124⟩,⟨(R u102 Z1980 102),Z5781,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2669,Z6735,Z2669,Z2669⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3756,(R (R Z7722 u64 64) u128 128),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2176,Z6084,Z2176,Z2176⟩,⟨Z2816,(R Z6885 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z617,(R (R Z4075 u27 27) u91 91),Z617,Z617⟩,⟨(R u93 Z1515 93),(R Z5221 u22 22),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2312 45),Z6294,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2983,Z7068,Z2983,Z2983⟩⟩,⟨⟨Z932,(R (R Z4473 u27 27) u91 91),Z932,Z932⟩,⟨(R u102 Z1770 102),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2514 113),Z6550,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3184 u64 64),(R Z7295 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41165 ok41165)
