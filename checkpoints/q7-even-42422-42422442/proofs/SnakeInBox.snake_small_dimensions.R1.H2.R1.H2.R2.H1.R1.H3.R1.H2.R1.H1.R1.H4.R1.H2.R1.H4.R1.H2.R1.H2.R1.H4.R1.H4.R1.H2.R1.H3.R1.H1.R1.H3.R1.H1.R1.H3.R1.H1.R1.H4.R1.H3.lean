import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s14433 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 8523341855) (lf 7449960491) (lf 10200776728)) (node (lf 13892837519) (lf 130306155323533) (lf 17114833147) (lf 138549069316126)) (node (lf 12550660251) (lf 103367511432038938879508502) (lf 3522845) (lf 1135030259722092640)) (node (lf 3959857203) (lf 1827023) (lf 3514795) (lf 101166478721066))) (node (node (lf 4630618117) (lf 97926681079912863791333380) (lf 139104127590605) (lf 138548666662936)) (node (lf 3422724115) (lf 8781650092566125297862) (lf 1153060609606975708) (lf 138550545711156)) (node (lf 8191210140627843104918) (lf 6510288969) (lf 3424565) (lf 10738565132)) (node (lf 134702591025331) (lf 1892581) (lf 3187075) (lf 17181425726))) (node (node (lf 11208302727) (lf 1646665) (lf 62129722695761) (lf 1008916274136809500)) (node (lf 117110136283269) (lf 12396716465226540220488) (lf 141304359002337) (lf 954876376337989696)) (node (lf 1466531) (lf 104576584825608356753915930) (lf 3293509) (lf 10738630676)) (node (lf 3825639465) (lf 7315693637) (lf 1335324) (lf 3825639465))) (node (node (lf 7453250302387237781643) (lf 13758980235) (lf 134705544077493) (lf 917532)) (node (lf 31337759285257) (lf 1744981) (lf 3178765) (lf 139651399532616)) (node (lf 10994736881380117200906) (lf 6241820701) (lf 3424597) (lf 13959954512)) (node (lf 102816351084699) (lf 7047274535) (lf 927851487487967304) (lf 102816351084699)))) (node (node (node (lf 1335429) (lf 17114325151) (lf 15906726091) (lf 837753097870065688)) (node (lf 13892706439) (lf 8707854109071898132676) (lf 17114816699) (lf 524328)) (node (lf 15944730714125) (lf 1777815) (lf 3490079) (lf 17046683760)) (node (lf 133603213615283) (lf 12986944728738600517712) (lf 3309923) (lf 101167015591986))) (node (node (lf 11074084997) (lf 125907840344261) (lf 138554371817676) (lf 1134993975837704220)) (node (lf 7748434236364146507923) (lf 8781650092016033906830) (lf 14093884496544902529118) (lf 112162668904506)) (node (lf 10805829785) (lf 14564368585) (lf 3391803) (lf 6789167508031340363788)) (node (lf 134702591025317) (lf 1925351) (lf 3416479) (lf 129756331606096))) (node (node (lf 10268778631) (lf 57729796874249) (lf 16443662515) (lf 1008918473160097820)) (node (lf 954862087049461892) (lf 14027448521) (lf 17249042656) (lf 14227767360)) (node (lf 125355399856260) (lf 1728715) (lf 3539273) (lf 93468420816916)) (node (lf 3825541145) (lf 15906709733) (lf 10603749406) (lf 3825541145))) (node (node (lf 5167620109) (lf 59928820162629) (lf 9298262528114529304756) (lf 10603528222)) (node (lf 101715631349909) (lf 134704470204565) (lf 3244303) (lf 1008918474234003532)) (node (lf 2885984269) (lf 15101305045) (lf 3424599) (lf 140750240350270)) (node (lf 1126004372998013082) (lf 15638257831) (lf 13826023502) (lf 1126004372998013082)))) (node (node (node (lf 1335443) (lf 175926223028280) (lf 16846250155) (lf 83570400428056)) (node (lf 1319055) (lf 8707854109071898083468) (lf 1711436586065756252) (lf 1008905279020466228)) (node (lf 1279072873654468620) (lf 2023623) (lf 3211559) (lf 2097363)) (node (lf 1482805) (lf 141302345474209) (lf 3162479) (lf 104465953177656))) (node (node (lf 13221601413) (lf 125908377182341) (lf 13503521126143666995278) (lf 102258876825628)) (node (lf 46732801155093) (lf 62127843434573) (lf 115457101795695841518534718) (lf 12483166266)) (node (lf 123156108132504) (lf 14564270233) (lf 3408193) (lf 129751768203276)) (node (lf 1098979476296204436) (lf 1925315) (lf 3383707) (lf 17181769832))) (node (node (lf 1006739467) (lf 7969930299079227113608) (lf 68727329169461) (lf 1008919572671741980)) (node (lf 204823) (lf 15101206733) (lf 3252619) (lf 17046683712)) (node (lf 126455045701766) (lf 9224371956932425629850) (lf 3490125) (lf 107762072190996)) (node (lf 12416614552) (lf 16443613413) (lf 12080930868) (lf 12416614552))) (node (node (lf 112159649513604) (lf 100344237589254090412032012) (lf 17114783987) (lf 9297996769550045495326)) (node (lf 7969822190145161576584) (lf 9002984002601856041108) (lf 3375385) (lf 116562057658446)) (node (lf 1400999) (lf 16980353237) (lf 3440987) (lf 93469494558756)) (node (lf 35738356244511) (lf 108807456308923179341512744) (lf 15033983072) (lf 35738356244511)))) (node (node (node (lf 872488965) (lf 1630403) (lf 8389533805) (lf 113259898847256)) (node (lf 1712269) (lf 100949364644900102929465414) (lf 141304224768237) (lf 113261777895476)) (node (lf 10551960965571011592206) (lf 1777753) (lf 3195179) (lf 114358336749576)) (node (lf 64325255864341) (lf 9445746397716005191840) (lf 3506545) (lf 17181376568))) (node (node (lf 7231862348606289805445) (lf 5302198343) (lf 1144045712696983758) (lf 1135009369000722460)) (node (lf 117108257235091) (lf 53331750395977) (lf 9445881521099733975230) (lf 109958679560256)) (node (lf 417827) (lf 1007699) (lf 3547567) (lf 101164599672846)) (node (lf 11437512781245633052694) (lf 1876069) (lf 3506559) (lf 17181818990))) (node (node (lf 11476770955) (lf 1663051) (lf 134706483601589) (lf 123152819290140)) (node (lf 10268893319) (lf 1745107) (lf 3178761) (lf 8265069196502723313736)) (node (lf 57728185999399) (lf 8389402717) (lf 3490127) (lf 134150351650836)) (node (lf 11585104751532957909018) (lf 16443547813) (lf 13087752250) (lf 11585104751532957909018))) (node (node (lf 10671480971) (lf 130305886871693) (lf 8523849851) (lf 113260301500446)) (node (lf 3959660571) (lf 974931) (lf 3375389) (lf 14227996756)) (node (lf 1958055) (lf 778319) (lf 3408225) (lf 134151425392676)) (node (lf 69823350956063) (lf 15638233288) (lf 17047249022) (lf 69823350956063))))) (node (node (node (node (lf 1106053) (lf 12819325087) (lf 7181262891) (lf 86871619387416)) (node (lf 1695887) (lf 130306960629957) (lf 16980598971) (lf 139648580960286)) (node (lf 12550627475) (lf 1777875) (lf 3359007) (lf 138553498501216)) (node (lf 3557187603) (lf 2089183) (lf 3539297) (lf 114360618450986))) (node (node (lf 4630683653) (lf 97926681115941660810297348) (lf 1135037413930598604) (lf 139648178307096)) (node (lf 3422773267) (lf 8191291231262545068174) (lf 1153060609606910172) (lf 139650057355316)) (node (lf 8191210140627843104910) (lf 6510288921) (lf 3359031) (lf 1062937482385784844)) (node (lf 134702322573477) (lf 1925349) (lf 3219847) (lf 114362363281476))) (node (node (lf 1122313) (lf 57729796874309) (lf 1657386792662171728) (lf 109958679560220)) (node (lf 810731505810817156) (lf 114912858317001) (lf 17249059068) (lf 1008919572671742016)) (node (lf 88255274414891845003001860) (lf 1810635) (lf 3342661) (lf 936836693356052500)) (node (lf 3825639449) (lf 7315693605) (lf 1597468) (lf 3825639449))) (node (node (lf 1155085) (lf 15772278987) (lf 1135041812513980596) (lf 138546787516444)) (node (lf 10330573011789929414664) (lf 64327135043605) (lf 3195149) (lf 8265069198701746569292)) (node (lf 12550758539) (lf 8389369933) (lf 3473749) (lf 15570567272)) (node (lf 855786745484361882) (lf 7449927719) (lf 13423370312) (lf 855786745484361882)))) (node (node (node (lf 1597573) (lf 175926223028280) (lf 15906726059) (lf 7822257240352062128152)) (node (lf 13892837519) (lf 8117504253868195217548) (lf 16846250171) (lf 17046683688)) (node (lf 1279038238836817932) (lf 1728711) (lf 3522847) (lf 139654889193596)) (node (lf 1089973376486105250) (lf 1585320401457348696) (lf 3211625) (lf 104465550524466))) (node (node (lf 13221568645) (lf 112713432342661) (lf 138554371768524) (lf 327708)) (node (lf 1220629) (lf 1712209) (lf 14093884496544902398014) (lf 113262180548666)) (node (lf 123705863954585) (lf 14564368537) (lf 3506491) (lf 93467883945996)) (node (lf 134702591025301) (lf 1990887) (lf 3506557) (lf 130855843250256))) (node (node (lf 13490004103) (lf 99135754527527676485877828) (lf 9224480056519836713138) (lf 112157702848540)) (node (lf 954862087250813060) (lf 15101206735) (lf 3162371) (lf 15033172032)) (node (lf 1026919682161262724) (lf 2056395) (lf 3375437) (lf 101165002326036)) (node (lf 35737953542185) (lf 16443580645) (lf 13087522846) (lf 35737953542185))) (node (node (lf 9887797112474035109892) (lf 44535388872717) (lf 1135041811574325428) (lf 98966650126366)) (node (lf 6789122479188201341064) (lf 9003002018649834406084) (lf 3293455) (lf 123158993305676)) (node (lf 7315218469) (lf 15101305037) (lf 3490135) (lf 1062957274937262148)) (node (lf 9224227823600260169882) (lf 1908841) (lf 14228414548) (lf 9224227823600260169882)))) (node (node (node (lf 1597587) (lf 21475369016) (lf 15772246187) (lf 10201071640)) (node (lf 1712271) (lf 1695823) (lf 1711436586065690716) (lf 12080119860)) (node (lf 10478164980977407000588) (lf 1630359) (lf 3227943) (lf 2097375)) (node (lf 64324987412501) (lf 141302345375905) (lf 3342703) (lf 107764488110136))) (node (node (lf 11074183301) (lf 8412670172896167502018) (lf 17114718443) (lf 954865381221548060)) (node (lf 46732801187861) (lf 53331750412361) (lf 141304358985975) (lf 138550948364346)) (node (lf 303139) (lf 1007709) (lf 3440961) (lf 134149814779916)) (node (lf 3825623063) (lf 1925283) (lf 3408255) (lf 130857722298476))) (node (node (lf 2885787659) (lf 8560226109437932765320) (lf 13724936101522781798452) (lf 113257214492700)) (node (lf 253975) (lf 15101206729) (lf 3293443) (lf 7600977402648716738632)) (node (lf 22542605918217) (lf 1810525) (lf 3359055) (lf 114359142055956)) (node (lf 1515672) (lf 15906676933) (lf 13087703092) (lf 1515672))) (node (node (lf 1171471) (lf 100344827939109294114947084) (lf 17114783975) (lf 10603724830)) (node (lf 7969822190145161560200) (lf 9003002017000365523092) (lf 3408153) (lf 1008919573745631310)) (node (lf 1400975) (lf 16980353229) (lf 3490139) (lf 101166076067876)) (node (lf 69823350956091) (lf 15638249700) (lf 1597552) (lf 69823350956091)))) (node (node (node (lf 2483101701) (lf 1663171) (lf 7584194637) (lf 116558433779736)) (node (lf 1319049) (lf 100948774286038799349235726) (lf 141304224719085) (lf 116560312827956)) (node (lf 10551960982613777399830) (lf 6510288981) (lf 3309867) (lf 129751499767816)) (node (lf 64324987297813) (lf 9445746397716005126304) (lf 3178869) (lf 1153025970560024632))) (node (node (lf 1006706695) (lf 13893181639) (lf 62129856946281) (lf 123151745286172)) (node (lf 117110136283283) (lf 62127843418185) (lf 9445881521099197104318) (lf 13422362688)) (node (lf 1351843) (lf 679963) (lf 3178821) (lf 129751902421006)) (node (lf 11437512784544570589206) (lf 7315726437) (lf 3539327) (lf 17181868148))) (node (node (lf 13624254603) (lf 5302231115) (lf 139104664461525) (lf 15033171996)) (node (lf 10671546515) (lf 1728707) (lf 3211529) (lf 927851481917931592)) (node (lf 57727112241161) (lf 6510321693) (lf 3244369) (lf 17181081620)) (node (lf 11585104751532957843482) (lf 15369543845) (lf 1335360) (lf 11585104751532957843482))) (node (node (lf 1171595) (lf 130306155323589) (lf 8389615675) (lf 116558836432926)) (node (lf 3959676955) (lf 778263) (lf 3391773) (lf 138552693194836)) (node (lf 1958031) (lf 1040479) (lf 3440993) (lf 17181212708)) (node (lf 4228341791) (lf 1925227) (lf 837753097467166744) (lf 4228341791))))) (node (node (node (node (lf 1138821) (lf 17114325179) (lf 16040960235) (lf 10200875032)) (node (lf 13892706443) (lf 130305886822541) (lf 17114816755) (lf 112155286831144)) (node (lf 12550627467) (lf 1777863) (lf 3408159) (lf 139653010145376)) (node (lf 92487031319405306755432466) (lf 1826975) (lf 3162467) (lf 129753781469226))) (node (node (lf 4630814725) (lf 97926681115943859833552900) (lf 138554371817700) (lf 86865713807388)) (node (lf 10403094675) (lf 8781650092566125297806) (lf 1139548161054703836) (lf 12482773050)) (node (lf 8191210140627843072142) (lf 5973286937) (lf 3408183) (lf 140748226920460)) (node (lf 134702322573461) (lf 1990885) (lf 3375485) (lf 129755526299716))) (node (node (lf 40134926082057) (lf 44535120437257) (lf 1990771) (lf 13422362652)) (node (lf 954846693886673028) (lf 14027448525) (lf 141304291885280) (lf 113257214492736)) (node (lf 98967120789636) (lf 2056413) (lf 3408201) (lf 90169885884436)) (node (lf 4362543145) (lf 7852564549) (lf 10603487262) (lf 4362543145))) (node (node (lf 5167489035) (lf 8634004080183119200394) (lf 1135041812513849524) (lf 16912449564)) (node (lf 10330573028832560988180) (lf 102762089264516544363790356) (lf 3244301) (lf 927853680941187148)) (node (lf 15772115115) (lf 6241755165) (lf 3490133) (lf 15839002732)) (node (lf 1126004372998078634) (lf 6912794663) (lf 927853686511222860) (lf 1126004372998078634)))) (node (node (node (lf 1204363) (lf 175926223028280) (lf 16846282987) (lf 102264782405656)) (node (lf 1171597) (lf 8707800064226900869260) (lf 2072701) (lf 102266661453876)) (node (lf 10478164980977407000588) (lf 2023635) (lf 3178789) (lf 1310803)) (node (lf 1089970077883973778) (lf 1585320401457348688) (lf 3309929) (lf 129754318340146))) (node (node (lf 10000375941) (lf 117111478853765) (lf 1957999) (lf 98960341893148)) (node (lf 29139004497941) (lf 44535523156041) (lf 14093884496544365527102) (lf 116560715481146)) (node (lf 15100813471) (lf 15101272265) (lf 3350935) (lf 101164465455116)) (node (lf 134702322458773) (lf 1892547) (lf 3539325) (lf 17181573200))) (node (node (lf 10268778629) (lf 99135754527527676485877768) (lf 2007157) (lf 13690830876)) (node (lf 1237015) (lf 123709085556937) (lf 3195139) (lf 917568)) (node (lf 1026919682161262724) (lf 1663131) (lf 3391821) (lf 9002839851673342902292)) (node (lf 35737953542169) (lf 15638241477) (lf 1335336) (lf 35737953542169))) (node (node (lf 13758472331) (lf 59928820162573) (lf 8523800679) (lf 837756396404949022)) (node (lf 7969714099905612644488) (lf 8117540287063797563540) (lf 3326223) (lf 9298167931624653324364)) (node (lf 7315218445) (lf 16980386013) (lf 3359067) (lf 1062963872007028816)) (node (lf 1564735) (lf 62129453998121) (lf 14228676692) (lf 1564735)))) (node (node (node (lf 7158066364012550996100) (lf 565315) (lf 9224444023324234301610) (lf 109961363914776)) (node (lf 1155209) (lf 44535523139599) (lf 14020088513050675347548) (lf 109963242962996)) (node (lf 1279072873654419468) (lf 2023575) (lf 3309863) (lf 81372987424776)) (node (lf 31339638464533) (lf 9445746397716005191888) (lf 3457393) (lf 129754720993336))) (node (node (lf 13221666949) (lf 8412634141899923931268) (lf 17114718439) (lf 1008908577555300380)) (node (lf 83418980840614172431630340) (lf 62127843434569) (lf 141304358985919) (lf 139650460008506)) (node (lf 319523) (lf 761883) (lf 3506497) (lf 17181016076)) (node (lf 4228276263) (lf 1990851) (lf 3441023) (lf 134156257230956))) (node (node (lf 2885804043) (lf 8560262142083443769480) (lf 139104664576213) (lf 13825064988)) (node (lf 10268893331) (lf 1008921229322191048) (lf 3514795) (lf 8265060189303468556360)) (node (lf 57727112241189) (lf 6510321749) (lf 3408207) (lf 127553281785876)) (node (lf 12416614552) (lf 15906676901) (lf 102265520652346) (lf 12416614552))) (node (node (lf 1215988393071165446) (lf 130305886871749) (lf 139654554599654) (lf 109961766567966)) (node (lf 1269787) (lf 974937) (lf 3424537) (lf 139651802185806)) (node (lf 1958059) (lf 1135030266232471756) (lf 3318163) (lf 114360215797796)) (node (lf 4362592287) (lf 128108541542600) (lf 16913031292) (lf 4362592287)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 8389501005) (lf 123155503644696)) (node (lf 1712265) (lf 100949364644900102929432590) (lf 9445872513900345131228) (lf 123157382692916)) (node (lf 88521357582479) (lf 5973385289) (lf 3162419) (lf 17180983304)) (node (lf 11363716797751741530132) (lf 9445746397715736690848) (lf 3252619) (lf 114361960628286))) (node (node (lf 2617319431) (lf 13490512007) (lf 62129856946257) (lf 524316)) (node (lf 117108257235077) (lf 62128917192781) (lf 9445881518900173848766) (lf 927853678659469376)) (node (lf 1368227) (lf 1007691) (lf 3195205) (lf 17181032462)) (node (lf 1515577) (lf 7047258181) (lf 10939990040) (lf 1153035866567475262))) (node (node (lf 13624270987) (lf 13893214411) (lf 139104664461493) (lf 1135030259721961500)) (node (lf 10671546503) (lf 1990867) (lf 3293449) (lf 116561655005256)) (node (lf 57727112224777) (lf 6241820749) (lf 3375445) (lf 12349341752)) (node (lf 105015911211163) (lf 9003074085041038983332) (lf 1597504) (lf 105015911211163))) (node (node (lf 10671480967) (lf 114912724033677) (lf 8523833451) (lf 123155906297886)) (node (lf 10671579283) (lf 974919) (lf 3440925) (lf 139652204838996)) (node (lf 16040419471) (lf 778271) (lf 3473761) (lf 129753513033766)) (node (lf 8523341883) (lf 7449976939) (lf 900803493189877784) (lf 8523341883))))) (node (node (node (node (lf 1204357) (lf 140200551866527) (lf 16846266603) (lf 98966247473176)) (node (lf 10671480967) (lf 130306960629901) (lf 17114816747) (lf 113254932676648)) (node (lf 837756402512576650) (lf 2023641) (lf 3440927) (lf 16912449648)) (node (lf 102816485367955) (lf 1843297) (lf 3195235) (lf 17181261866))) (node (node (lf 10000343173) (lf 117111747322053) (lf 130307833233612) (lf 10603446300)) (node (lf 12013707411) (lf 8781650092566125265038) (lf 1153060609204256988) (lf 109963645616186)) (node (lf 8191210140077751713934) (lf 15101272277) (lf 3359035) (lf 90169349013516)) (node (lf 101716973625493) (lf 1876163) (lf 3391869) (lf 17181474884))) (node (node (lf 9740205152082650513412) (lf 57729259970569) (lf 7852679219) (lf 927853678659469340)) (node (lf 954862087250813074) (lf 123709085573321) (lf 17249059040) (lf 13825065024)) (node (lf 125356406513826) (lf 1810587) (lf 3424585) (lf 91269397528596)) (node (lf 4362543129) (lf 6778560549) (lf 10940039198) (lf 4362543129))) (node (node (lf 1946263557) (lf 1679437) (lf 1103514964915290292) (lf 17046683676)) (node (lf 10330573028832560988168) (lf 102762974726248130400632852) (lf 3162383) (lf 116561923440716)) (node (lf 1053944578863022218) (lf 8389369885) (lf 3359063) (lf 2097312)) (node (lf 1126004372998078618) (lf 16040927463) (lf 13691805772) (lf 1126004372998078618)))) (node (node (node (lf 1597579) (lf 21475369022) (lf 16040943819) (lf 918817891968090136)) (node (lf 14026924169) (lf 8707854109071898132620) (lf 1711436586065756268) (lf 954862082686713908)) (node (lf 1279072873654468628) (lf 1728663) (lf 3162407) (lf 2097235)) (node (lf 8929061900174174208146) (lf 1585320401457315920) (lf 3342697) (lf 17181327410))) (node (node (lf 11074117765) (lf 125908377247941) (lf 69826572574799) (lf 12080021532)) (node (lf 46731190542357) (lf 53331750412365) (lf 14093884494345342271550) (lf 123157785346106)) (node (lf 15100813465) (lf 15101272217) (lf 3375425) (lf 114358605185036)) (node (lf 1098979476296319124) (lf 1990891) (lf 3359103) (lf 129757942218856))) (node (node (lf 13490135177) (lf 8560262142083443769540) (lf 64329148440629) (lf 1135019264605519900)) (node (lf 2080579607) (lf 14027432137) (lf 3227907) (lf 16912449600)) (node (lf 10847144904496058220550) (lf 2056347) (lf 3457357) (lf 1153022669609173012)) (node (lf 1515700) (lf 15638241445) (lf 1597480) (lf 1515700))) (node (node (lf 13758472325) (lf 100344827939109294114947140) (lf 1040503) (lf 102265185058846)) (node (lf 7969822190145161576596) (lf 9003002018649834406036) (lf 3178773) (lf 139651667968076)) (node (lf 7315169293) (lf 14832804045) (lf 3391835) (lf 140751448309840)) (node (lf 4362592315) (lf 13282160193960349040680) (lf 15033720928) (lf 4362592315)))) (node (node (node (lf 1089541) (lf 1614019) (lf 68727060930637) (lf 112160387203096)) (node (lf 1319053) (lf 61028331806735) (lf 1711436585663037532) (lf 112162266251316)) (node (lf 1302559) (lf 9076798002143725928598) (lf 3326247) (lf 101164197019656)) (node (lf 64325255864357) (lf 8302034753247350751392) (lf 3482023) (lf 134152767569976))) (node (node (lf 13221798021) (lf 1630279) (lf 17114718415) (lf 12482723868)) (node (lf 99516071190675) (lf 62128917192783) (lf 9445881521099734106334) (lf 927851479636181056)) (node (lf 352291) (lf 680011) (lf 3522881) (lf 1153035863212032012)) (node (lf 11437512784544570687510) (lf 8929278100447367282850) (lf 3473791) (lf 17181802604))) (node (node (lf 10403029131) (lf 8560262142083443753096) (lf 139104664576181) (lf 14227767324)) (node (lf 10671562903) (lf 696403) (lf 3547567) (lf 918844282663174216)) (node (lf 31338833174537) (lf 6510321741) (lf 3457359) (lf 129752305074196)) (node (lf 1531963) (lf 16443547845) (lf 12483584058) (lf 1531963))) (node (node (lf 1216014781350232070) (lf 112713566560397) (lf 2056315) (lf 112160789856286)) (node (lf 2080612379) (lf 729111) (lf 3522841) (lf 123159530176596)) (node (lf 1368207) (lf 794719) (lf 3375457) (lf 129753378816036)) (node (lf 8523358271) (lf 15638249672) (lf 17046986878) (lf 8523358271)))) (node (node (node (lf 2483134469) (lf 46734412161093) (lf 139104127639757) (lf 10201464856)) (node (lf 1712289) (lf 131405532717199) (lf 1153060609606975724) (lf 12080513076)) (node (lf 8191075032088930599054) (lf 5973385241) (lf 3309875) (lf 81373255860236)) (node (lf 101716973740197) (lf 106994141370981130044981282) (lf 3449251) (lf 134153170223166))) (node (node (lf 2617368583) (lf 13893165191) (lf 62129856913489) (lf 918844280247222300)) (node (lf 117110136316053) (lf 62128917192777) (lf 9408965512754617893054) (lf 13690830912)) (node (lf 1400995) (lf 1007643) (lf 3227973) (lf 828750302298963988)) (node (lf 4362543157) (lf 7047258149) (lf 13087473688) (lf 4362543157))) (node (node (lf 13624500363) (lf 15772262603) (lf 139104664330421) (lf 1144037459110920220)) (node (lf 1253401) (lf 1728659) (lf 3326217) (lf 1008916275210747976)) (node (lf 57728185999369) (lf 8389369941) (lf 3391829) (lf 12751994942)) (node (lf 138001528610987) (lf 7449944167) (lf 918844288233209928) (lf 138001528610987))) (node (node (lf 1302671) (lf 121510062301325) (lf 8523833403) (lf 10604118046)) (node (lf 10671579275) (lf 974871) (lf 3490077) (lf 15033303136)) (node (lf 1466419) (lf 1843423) (lf 3490145) (lf 17181229094)) (node (lf 69823216705567) (lf 7449960523) (lf 1008889885857382424) (lf 69823216705567))))))
set_option maxRecDepth 524288 in
private def p14433 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x48a25cc383097112f61c184bc918f0cb446342dd88e20b723f9c13f0fe51f2e1c287ca824f0e1409343ab87560fca25bc473096d066e0cc819b0ee503be07780f10172012207fc38501fd231e1bf836b059a0e5a44dc3770392226a462c3671099208e07b88228aa316042a848c381ee043a248c47906ce1242406c383091220322a2c545049515fe1bb857e80f301e403e80149183035c3e4438b86ee0e2a45fc37d019e046a45ec361015e213241ec13b1079151e2cf85468a73160c42685018a72140245dc0d70252013c07648b981ee016a2d7c5b106f616bc25548b788fe0dec0fe88b6901f203c17b82f50f9d22de23784aa916b11fc0fe88309167035c1c2834700fe047a177c32b05dd0b9616b82e491630e141b6832f02560e62457c0af102522b61b08894849b08e412648ab825e0fe2454c1f51149229e059810e89a700042ba84d2914b0d6c07b887786fa21da177c45f05dd228e0fc820c80b70df4100805a8acb16042b245538b62154a3fdc37f02561fea450c33f0666043a44fc193021d227607284f50a650bae16c82ea8ff30b643fc45958b2e165244dc0d110e122660e2820c90ff0c7c43f42ef85b20dc4177489781ae0e14094811f01e203bc03c80b700912256057810e900b0df4402481785b20bba401c1f1019e0834401881691272064298489183fe1f3e1bd87ce90430dec41040bb818202ec00a486d81f221b2447c3710949223627f85810b551f3e3e7811a8ec70fdc3b1488b9002083a3f1c0ab021d013602787e28093013402480148a4b06dc0ec85250a5316a429445238b62148a444c433110d159e2d885670601221e2388473076d22160bf81b6904b0cfc41245378a7214da441c5b70aaf165c2ab488188be0dc4250487f815e0392411c37d0402208a43ec1ef04191f261c282070f9121ee260836d07310bbe05f82ee90f30fa41fa486d815a043a41ec3cf028d208e23c886d00b515fe1ad88228a0714bc29a85b10b02140c2bf883d0235150616c854090ef208c06785830236142e29c850a90eb0dac168839690e70d3c250487186b60c8c41180e510df15ec27ac59f09e921b60f288248b4f16a42d3849290d70db424184a090d314bc29a85b10b02140c2bf811b066a0e2a402c8050235219e0fb881f104d200640085ae90cb0e1410187c890c70e143fdc2030ff5112e2438485076d0b7616e8485089521862d885030f89217e1c18489040e12fa42ec2d906de0bba42dc2d905dd0bae11382ea90b3034c40b48578792109242ac2d905d5214e2c0857e90a310143fa484f81a20392426c0f9021d212e27d84f2909303dc06787fd02351f463e880e4908f033c40b484586da1282421c5030b622106297820e907f0f9c1e483f4907b0bdc1c5483b886610d41db480b815e0b5c4054469879611a2284c1810a1203cc2c0852a907311ec248483783021e2a41ac3770f8215dc2d8850300b520ce0e181b6901f0dec1c585770b62140c2d7880e81ff03fc03c811e906306040794813863e0b5c409482f8f8220b6106857f0b0214d2415c5b10b5d20a623c882786f611bc0fb84aa904b0dec23782010955208e191838a904312ac40fc5af0b622076297820c903703ec23d837d01a606040fd81d90a5216a4282811a903316a42d3481786fa07c407d811a8abf15942c085ab092115162af85a90a89205624885590f8115862cf856090270b9c07288118abe16a4279480f82360bfc255480d840a12e2405c2e70ac2167c27e810e896f0f9c25b45598ab2169a404c5810a1113ee2d484fa900f07d43e28805841a200e28188018b6214ba3ffc0f70f8a1ff608785030b6213e23fdc0d70f9110a61bf84288ff30dbc11382ec8a1f011c28785a109b11fde01680708feb0f2421347f3881601640b347f187920fa41f947ef87ae118a2a0c36905dd09de1a8805704ee01c2289c5750a811436289850c850f09e41438350847b08f400a47ed842a0b8c11140a78282029a28ec3c907e513de08281030029138e2d184e28997132c00044cd899a000226bc3d508490a0e10a83c505c6089213ac28304ea0d42253c5a10a39039e07384d709ed127e24f8345094d053609d814c8a27168428744d189a2144a203c40708120d4228cc5a30a311fae10b803707b608d2148c40b084d0a361488343051914fe272842b8b3a14fa0c7c13b006e0f6c0a4414d87b211240c78007029910a61b48327072d0e8e21483a308551fa609b803f029d1f9e2d885028fcb0f4c24e47d7807a0f840a7405f80be0d421fcc37f065a0b4c1cb43f787f20e841fb440f87021f5a12bc7cb024e03fc00a425384ae0c14129440d881e10341a847e3866203c23f0c5a90abd1f7e1b082e5021a1f762b0859f09f91f6e27d85598b5215e226ac4d50ab10bee17f82fb09551f661c0823b04ba0b0c15142c786fe0b1c3ebc23b054d1f5624484ba8fa7120c25247d18a0616c427847cf8956079628485810b7103ce07c81d881d703cc18480ea83c707941a781e28f9b0f7c20084308f97036c07e8126883f107c21083b68f8b0df407b87c48f93040409047c7837e07bc0c081b6833b06040ce45d18ba617441db47c583ea016a3e1c1cf01dd1f061bb831b06aa0e2a3dfc7bf038e070c34947bf8c2606fc303405b81a6046a02bc05700b60d42053c0a70319) (q (ReplayFast.packedGroup 6 0xabc15c85e08bbf179415985de8fb7085c10c804f066209423d1c2ad0f45153e2d187db10d9151611c8365064a087c05782e50a8a15742a9854e8b0f0da41764497863e161a247c48f0666125a4a5c32f046523e647c838c8b0304d42c04945805e25124a4c3cf128f00bc0a44939888e0612479c3cf11d700a40a443a987ea04f61d4842680830fa4020813c8f9b0a5c3e648d388de23aa286c50d0ef121d601e8574905b0f7c1f84779807e15d61f1814e8a870c6c479453f8aea145a1ccc32f073106560ca877880430084110853f00d5137e023854309bd125623d81fb06ce03dc43a850509f614a440c811103b605b424a46e5865e04bc16f46db8892063236bc6db0dae0acc37246d3857a1b4a36ac2b1056a1b52369c2b7057e1b4a36dc2af05721b6a3bac32112711dc6190838e8e5f10bc2cf846f11a5127e1ad882d0715032e19082bf01950f5e1e983d7093d1cae3ba81690e5d1c9e4a387710e5605ac393477182da1dc24a3c7310eee05a43c2494587aa05224a1c1690f0d25061ec814691fb23f41f9477182de1dc23f2c37108b61f9442a493f87aa051a49ec02d019104561b483270731042e0858335022900de019803705d924ee47c838a837304d409c81b892730d641c44937886e052a49ac3d108c500d642a885b006a030a478c345068e07a245cc20111e222e23fcc3290ff124ce016803105d924c644384bc91af235c43f444b8896222625c8889097524be0808122925b033c1bb492b81a20dda494c34b0975249e21784ae8faf040c0c6459f8576096c11c859e8a9f0aec12d87d70a9d249603f812292330dac48c49238d3e10bc34c4921815e0c7c3e8c0f70fa122d645a85290b6622da48fc07f0249247619682d3073922be1b080d1115d246e07b88be92330b441cd4917882e11ec24948138162204a2b6c56d0b55157e2af82e6922b1074249491386120e62488c033121f0f6409d47d1819e1f4445f490d86660e2a485c61b06461bda47ec3cb11f9032e06583889213087c172481386be204a483c1f501a6163c1064377815a0dda482c0f90221039605680e48b5f13d443f40cb8b5e15da063c0cb000e031a481c0af06ed204e06884511025230e1b088c30f8124062b584f891ff0c742a748fd8792127a47dc39f0a75135e20584d6918715e427d88c29027070c40940e389ea038a072c1c301c923e6412857691ef086c1a848f580c6087414548f386aa0e22478c1e5095d1e8e10f87a291df0c5409345b583f603ec2bb87e710e9016e2da805a8ae315c4289822091db12240f348d181f62342001c14907d2000c09e423587a608d2475c0d310f5152e2a5827291d31144059875891cf214c1c548e5891212fa150c23b0541238e429838c91c3096c2b548df860e0c5407648dd847216a246dc2af0b5123660fd80fb10e9235e43785a291ab0c4415444a586961292469c5570b6e12ba468c1ff117d233e0188234919b0dec068846f099e16e425448838532220c25448cb8412122425c48c9867e12aa412c7e71056016e412805a8b270c9c2c944d58202049a206c4d50b550a7e206829f04c922ee11d82a291230984145487184720a6a434c0830549046606780f70231158e2bb87e70231153e10f82e504de153c2b1454586ba087c2a282e490930d34154481586460e3a3b5c21f0ed5202e22f82f288d70f5c11a429d885a01cc11c829c88cb11ac1d284648fbf134c2b847d788760a623eac36710710f6e01b83db027516c624084b88b53096c14c45a386b61f5219ec26f067a124a2d0c0350469167e21782988b3b009c01582ec8b2f02ac178459386d20e522a5c5530a9503be19580ee8b230d6440a437786ee21c22c7c37710d116261be88488b0f0d84405450386ee140a12bc38504ad161616b87de833b06fc0ce458182b61f5a1c7c377071d061609c8184829f04d40a74161826e0582110c2150441088e10a8222844b0854112429b86f20a6a173c2d705cd0e361bb838c89570dec255411986fa0462256c37b095912a61bd84a889630dec258429d86f20a7214cc3790531050e09981428adb16042b644cf8b02133a27fc58109fd00062ce80008adf168c2b744cd8b46133229ec5a30a79153e2cb854e8603167c18045218b3e14822b4c5a90ad115362d4854c8ad716c42b545278b62149a296c52d0b2515d6296858e8a8714b42a144eb8aea13aa26ec57509b90e7e2d0839e8997168426545738b421642273c5a109cd0e7e2c2839e8ae316241cf456f8b0e0e7a1a0c571068115b62b983408ad715b41a045698ade0d02180c5690601133e2b583008003133c000487b88fe03ec448487581a6046e1be811a8fab0c8c1c4c37707110bae194836f05d512be1bd84ae896f0e0c25b42df86fe21d2141c331117508ce1c1887a8347008c141414d834605320a5c3830fa904ee09d814a82a3085c11940a985be02a20a3c13b028d052609d8148828b04ec0a2413d827a05421cdc37f07350e661bf8398872f0dfc1cb439586fe0e52179c2d905e50bb616c82ec85e30b6417842658436099211ac21704690a8e1c082a2873b0dfc1ce4167827e059a152c38105490a861c082a0854f0e0415342a987020aa225fc383097d12ee1c184ba831b05040c6418b8282062a092c3850249047e1c2811e82430e140904123870a) (ReplayFast.packedGroup 6 0xb9203ac00109d201d22aec55d0aa6237219fc22d067e2452173c36105cd235649488d4821b0d84057810c90ef0dec1b082d701f222f423f8900859f0dc41a8429f81ee0a7a047c0d704061352024c0d7025203fc0478048824b01fc092422b81f621da025c22b069a0d1c16787f912e200e4052899b00da012c05d422b869a0d1c167822b00de0a2a29fc3bd13310fbe0808489040e07a20a7c14f0a7e0fba189c209011612fc1a5834f05520c4c093426f828204fc0f5424b84de10ec12549bd8d9e1b242288692896f120425b419b83361d2a3cbc79703261d2a0cdc19b0f2d26ee0df8806914f0d8445348c1825223022d4c35b0ffd12a62a9882b0b520bf617e84a893730af41c649b790322642079c47b01e526d605b820e905320ac41449b388f226b24d8c1cd015a26be23781f7130d232623f89ac85470d6419180b705450bee29782fb0a0620ac17a88c8935b071c43349ab900222da4afc7b70ef623be0b5878690c323bc25f459d90c213e22c7c1f90b1e2102235c59d08d5224603f81268ae308542b8484f92be0bcc42d82850652233a286c269048a08821cec32f07390b0621e82970581050e2868142816b028405a451b80ee13ac28d4331869e049a151c1c710f909460e3884e844f04b448e421985a60cb41ca40fd825e0e62047c08f01fa047a03ec2cb0545013e06c812900fa047a01cc04f06620dbc11387f9059e00e412880b9043201b444841a58e3a091c3d340a7834a029a2b1c0f70ac60e324d4c4fb0af20e324d3c8190dad269609683f892b30cac05e8958934700ec00c804688830eec1f0824908820fc22c0c3bd0b022686110853d0a21259e103810109120e0c4b3405d80ba23ba40bc32b102d1046208816692fb0d9c27d8819118a25f441c499f89f2169446287d512fb02ac4be499d89020db426084a0837711bc0dd4589815a162224ec371090212724cdc0a501850a8e0408909025a0d0c1a382a30626047a4ccc2470441265e059871e932b07dc4458828932707d406980f70235225e44b895181fa254211fc0af0b110226044823e93130d641c649118af220641ac8990921304b44884907863a242214fc359053d15161588544911b223414548d591aa12f2436c0fb10561f9c23f886c8593034c16448f7886e17823ecc1bf04191f3e0df89068bc30814472458f8fce20ac25684af067e178217dc1f90a5e14d42c7882b10a6243417d46b7837e219a1cfc4790925097621b82c482c70e7c229406182c601820bdc7d902f60b0a11fc25d047d129625289890d71129615f86b6859311bc3e7423b859208ea16dc2db11ed0b1604182c504ba0a92147c28d051e0ba4252430b84ba0c2c154499188f61064249498f8a7a162a161c25d05860a824c6c2051111262615f89888d6f0adc35b42e7815e0b9a4c5c05700e1262615986c4930f20844c2c9830419239e15f838e8a2f14b428b48db81562132235c2ed08d6216a3b8c2390ee215dc2a988da816f239c29a40a9816e02a201cc331017a00e23f1c7e310b5260e29884fb11412606281820c92ff117c11e444384660c1c221497d889a08f24bdc1f50ebd25e60e8875c92ef131c3b3423b8476254a4bac141027e078a447c45f111d25ce1e983d110a922361e9842486bf0d9c20e822d111a124a058c35f016125c61678227051521de1ac88768153040c054484385a210a21cfc39f0b3508b61b28069022100e6116859d126600dc01c411b9086046a46ec2ad11b90c2e18583508097089c1948219009609424b7c2d308511056197839684bf097c0b2841492db0d641c547ef85da1fbc42d433d86c60cf24b5c31512ad25a620b865892cf017c1a8415187a6054248ac3631229150622e8457076d104e26884e480bf122402f81e90826099211ec3270a81086610c823c92cb02ac2c344db89c6136a139c41b04e5157e1658428816302c42af41af889a06f40d7450f8b0200f428745a78a620cfc2d3496388ba115c41d48fd88b6216a23ac2c9081d0c5e1d683b508ea0c5a25bc4b711f904ee0d3803302752586193854108d6161a4aec40b02cd24d64ae8934928f0f644a3495f87a20f4c179495d874a0ebc21145078106103a02dc50700b508fe11f82a892b7120425145598ab220e23a6c4650e99017e1c1848900be07a24acc59d01d921ee067887a8b631d7c1c9879c8b3316643b2448f882e123a2ccc7b707261ea22a8c5510b31110e26085b0862f086416d8316830f106c22140d58a3a0f2409e40a9830e0354054495789922032489c2d706ba15a2092c203125d048e0918125068e244a45dc2c911752556092812306120d1c1cb4953810610dc1534917885e0ac4221491185960e5c182830905460d3408f490986ba242236bc363122d039606880e48b2311442c846d58da61b5a0ccc2b70da906560cc819491870f9c28e4029805205122c3c3270b0d06b60d6891085bb120c440418983120b72407c0b311850a7e23c81f9101d01761a8805d053d254609480d701e203fc024455f88a2157a4a7c32706d221524a6c21b04320b2c04182a28513085c10d836b05a20a22127c21704320eb41d3832d05a60fcc1274783859e1f6a231c217076a0e9c19582ed10aa02fc231472b8e561e0a436c1ff0bcb12ac2f0c2ff023507760ee83508bbf120c25142b98bbe))) (q (q (ReplayFast.packedGroup 6 0x1aca00bc1bf0e721e243a581830186005c01680270e5a1c5c028803b00e9060625a8766820f122424084850c72062c0f781810f16041c1048628876b149c29741078902122431c818103de11dc07d81d9020e14aa1d8c0f90aad0eae1df815507c20fc20c9c1d703250e061238380858309a4160419b87c61de428b8430832f00fc14b87790a2a13ac03b4195833606543a281970eb1077e1e5846683bb077c0ee4355807e0eaa160c355048a10ac2ad82c08757014427643a7820223b2111c24704450bee0fc82fa871312244c64381803a16021aec35b0ac50b9618f82e486ab0f042864225878e08920c9c19312410c4e202885686170f143f642f1929a002a040c0811211017e1a1805e851f0dc414742df87020c2a15cc35d11fd0abe19088e6844b009411241a78066069c0a2428b874a0eaa144c7c9062a217a138c4370625093e10484370116235418984b310c10936188884881df04b4168895481b3032400a80d901dd087e0c081fb01f6034c0e185890fa20ccc29240e387620e9c071421b885e22e208bc0d70a8d04361848890821323742aa854d06ca096c1bc821f0aba244c084827081c7109414440cf86c60e7a062c5af0a65018e1f6824c8027071c481400f864621ba005c00b0b96004c09685f1001e176409485e90be60adc1784013801e176400581250b95002e2e18117055e16fc067824f042e002c10d801301ee0ae42f882d105be0dac42188c706320a2c2f680c50bc6018c0578585021a1d0c27e824501c50ae615785bf11521772159c3090339045e15785bf022e093c2e1813101ee085c10d82d106d60a2c2ee80630b3a085c08685ed12ca042a157c24f0dca17c42f487830bc60acc19085c306b60e242bb87e70f8a1772127c00f0bb2179c157824f0be20ae41ab838d0b06142c40e85cb0bba1f142e1424f855e179c00785d90bd204bc43185cb049e0d542fc424f825e093c2f1832f0bce085c1d883a7046617cc2fa88650846105c3b585ec86ab093c2f182010e5e17ca157c5e9001e17642df83550be20ed42e181250b96179c15785a301ee15e427d822c876b179c2f4800f0bb20d542f882af02620bc608085dd0b7e17c42e185a30af613d42bc88190646085c03f8203024e03440e3825106120c5446b80ab0bda0bc40ce844d0bea255c24885f886ab170c2f985bf0bce0ec41d382b1049e178c2a285ed12fa17d421184a886530d6c44a431781561134194419d86e2085c00580130a860bb2026c12901ae0132007c00f0bba17a40ce85ed062e17c41aa85f3056e0e342c185370b9d0eb60f7899a862f093c007419d842e06742f88587129e02ac22683170bea170c194c367118a14042d68838862f25f41b488aa833b0ca418b819d0bea118c2f382af131215e440c86d70be5067610b85c306b60ec41da83ad074e0dc417782ed10aa1744055844d109a13f4290819c862f16fc19482170016004c18b80ab0a720dc42a1c8b110a914e619185f506b225b429c85c2862f0ca410b82ed05e2170c1a98371089a15fc2ac85f4801f17a410b83170ada003c1b885f30be2178c15b83210b6e16fc473857909f6170c1ad854f109a150c2e945b78642085c19585c305da0d6c055853911cd150e055880a801f177418b856d03ae17a42f885f30bda0adc2a185770af220ac27d89c10bf20e0c24085c3117a16fc2db800f0ee3035c10485478252247a125c2b70a8615ec2a385790a9a0d54190823904b6087c12587708b6f178c2f4821706e60b543d185e68adb0c5c2f985e90be2178c2fa82b712221dd218bc5dd0bd20c5c2f9856d0b6d25f610b800b002625f22dbc2170016004c2e185bf0b6e071c068853f0bda25f62c3894f1163117c06145b78b8616fc2fa81c701a221f429f853112fa17b22b6c1d7116221942e185f50bda03e41b082d70aae1b942f3455788f60de412d856c862f17cc2ee85e90bc617e423f89c10b6e155c2cf85e71392172c18b89ad0b7d0c5e1bf8316939327042dc880911a21b942df49c7825a24622e7c87d038a173a3cec2090f39118e1b78462862f035c1978316938b04b442149c38b0e06b44a748b187060db424084c11162003a4e0c1f3095b11fc21784ac9007071c40149bf839a058a4cdc0fb106926660b6849281630c7c0584971815e0942432c36908c51f6e195886485730aac3ed82b892d70dc442a439586d60e52276c3fd09d90b9e096812482c70b9c17283c502c524fe103810112d62242419c0d1030220ca432c0bf05e1207606b812910c916660fb8825038e2072254c4170b310e7e158841708f20e7c21784a90b4915b62b686d6921f035c03f811e90530e7c41485a4873b0b2c1ce4037806e243a457c1c7115d029e22480a68f8f148c3e34939838e212e068853f917a212c43f449d803a14fa16dc45f0939041e40488d8801f003c009810705b50e76097839c847f0d8411f483783de20da292c2f50a4921be4378250919f10142134277806209da296c3cd119d146e28d816089db10f41f1829700ee10c429684ec925304dc02a803b09951fb601187ec9243028449c414f87c2053a015c02b046924560d4893e8b63083429984f504a1095e2d887a080f301e412b4377839a0dda46dc8db10b515762ae8906920307d40e38920908307e4436884089d311fc25642e5815e) (ReplayFast.packedGroup 6 0xd840f9832c8a1f02cc2874521863e25c228bc47d02c5143e0df89ae88a320ac27d88a1104d00b6057831f005909460808203112103be128845101de04bc4a5445184a203bc1b0877108a211dc4c985018cde1a04196867e88a30814228445787461a0433f86770cf2106403482b10e4602643b644518dca04bc4bd83a30d0219dc20e87648717115c0c4425188a20d8424f831b071615dc2c187e70a6e1f141288668893f264c33e44518ee203ba128c1c5042504e60578361117a043c07b866e81df03bc1288607016607443df82e1018e04e4228849f0c411146170848d08a21d3224fc4c10e9d03be128849f0c1a03bc30187c50fce14bc16744bb8f8a26dc28240ef84a2127c306861f0b7a16fc09c820901de188424084c10976258c4ce40ef81f20d8416b807d01de18642ab8616893f094409c82e709790ece039842d07650946057831f04a213d4299849e873302bc18f80d1038e094429f84f30d521a9c3f08906827304e41cc85830a6e1404109450d81661cfa280c1c7097b264c30143998f821874480867c8273140425e846305c20e6442581390c39140610381010a020fba284c36110fe20441724501912205d418a805c89db0d84453810f015e181a275c2f70c0d12f630680130d5d0ece1d9885e80bb12f402e84be89ab081c0a54331897a12ec18a8330896b232c1d9c207062a13520f5c207020207aa1cac437001620ea1bac1f501a6046a196c20f136e14c203dc2d10729004e0688012805b071c2d840278df200b403d83870d920cb433d80270ff61ab41ba86fd03e6035c372807d00fe1b9c378811f0e5e0d1c45586dc86eb00b419687710cf50cb64c986c880f71b2401686f700f60d6c15e838d0aee1f9c3e2867b0b0614dc3b886fd03ee083a166c2050982052c4b1886a80bb1204264402d8df2186c19686c900ba12d416685ed0bd6071c0f7887d076614bc29986fd0a4613d424084c1041200b444483750d3512d6364867b08bb071c40343b383e60834297882b138201f4378437588ba2672196c61b0d92071c37b80e78afe160c29b821280bb1b2437d86f90c36017430d81c7100e19ec07382cd85ce1ab202ec1c70df6201c33d89b30dfa132437b807b0302099c356837500b908a619682cd0451095610282cb086e254c18888e4845309541298311045220ec2f040e786ce2644449821280c7018c02280e70a910cfe15d8760866f027c04b8736821701a408542c3903213ec19f427380d209ca082c325047210bc237833681df01fc077407b8cae0b0c082807b0d921dc40f786fd041e11fc4008826858701ec16186c90a6a0b3e0f7820e85872024167426187660052082c61b00f60604364407b8cae0b0c356406180da0984082807b00c10b0e25a82c3103a19ea190c2b711c614d2161c6e70d920b0c1ad87c50fce15dc1c686f9056e097437842c38dfa0d6c237893b11720c8437c842d085e1b7416186f0896b195c25a861a816f071c05b44b58afe160c29b86c9093f071c10940b783ee0c8c25a8211066602da02ec48902020e1410388cb00ba052a17bc1bf03de127c43e82f705ea1f1c29744b5904e071c40f433791060cdc46644ad83fe12b2031c325008a018a211c327126a25cc21144b3865e04ac06b80ec89231c7c3ab816d0e91057638e877b02ba1ec2243c16d0f0d0036006893c890b0b64499898a882301643f9841109450b3e46c867a801b0034003807081930b64167401180120044064403786560dc41ed803712d50bce1b882f288e7209427c43b5835225020d7c43508e617820bfc1ef10620ed43ec40f383f61f14282852901e605fc40c83670ffe02ac40381af107111de0fa81ef0cdd119e317869d0b5219aa231c1c50741015e02b87f680bb0c3402e444b86e223f2218c0fb03e22602211c94f0b4208f21fac0b3114e1f7448343a7840e0e9a1d0c605038e1a2209ec3a102790fce00c850e87e30f3c1fa43cd879e0fca1e5c00b089610e2085c35b1352042a1e0c2cb10d10e66485831b063e1872174c485090e20ec498421f864e00d20c5c0ad043d060e1e683cb10a9060619181c7027307bc24f4121841204760f787a081d304ac1cc40e5932619aa013c6f7025619ea00bc017004e120407282e108a204e2072c01701ca04843df80e5823a005c01384810912121423b834501d206fc072413988ca1e7c25a87ba81d306f4074820d020e14bc29886ad0cae149c27d881901f207641b3889f0fa904860e880e4823b005c0c0875e820f0cac3f7401783da1224242818b106e060c08381f5091212140c581ed09020d3c1a283c1023a049c3e580d7006a1fbc0e881bf0f1204e405582e9002e08543c9411d837e0f0409081ed023a0d3c448412183da0d3c09080d712f10f060fa83c0830707d40c183c1891219ba0c1c1bf091212140c581ed09020d3c0c1812101ae031c0e884650f2e1e220c1c027091211dc0c183c10b221aba1e0c4890d59060e0df84890256031c0c186330c1602b40e8874a8307031c01384810912114440985fb016611943ac4107869e12240fa830903da22443374027804e1224240810703ea07bc3384107804e041c244848108ee060c35985090f89060e240868081cb1e4425a879880eb22341d140278412009a016c0e505ea20ca013c489090a062c41b84890902)) (q (ReplayFast.packedGroup 6 0x9c05f82ef0656264c2e38681072a0214230885d0ced00d600880271196135425a8471040e1224080826f01ae02a40478087072a002c03c846104621f6a009c00f1182127a007c03506b6003c009802d00ae180c30681f10a06083a02bc035115200d4009800f030219ba01ac00f0c3a117433e40138026131c007803500ae03140078013098e00d403080578022009c16e80570c06188c09c862080af15fc2bb87e70f8a02dc3414035806a004e007801300ae031630189bb0c0d01862bf85770fce03441bb87c50cd5015e06e80568027015c0078131002613243b3401386b606bc10284890022009c1c5888f12ea037400985bf0c3e03dc20f8617057a26a41164057801e04c433e81af040a0044013806100ae26ec34e4061899207d43b440578bde17c4244838305b20dc422f838b111e107c37580690e42015c427403580c21872007c0db018a00d4263800f04a2080c3df81d1019a1e6c0fb862306ee1a8a01ac0db018a00440138035001f003c275860c801f060400780ad0d19031606d80c501ce004401384c705ba0044013845f06e2043430680b70d69039e06280db01ba188c4ca8620818b0314008802708be0dc406d80e7021b07bc1ad820f0a6226d427d831911b5039e0088027006a036c30680dd838e039a062c20900fe0044013803501b61324198811d086610d421b820906b6004401385d70c1a0f2c007857f08c202ac2bc84fb018a12e41a2834f021a216a062c307062a03144484035840e0404244826f04a224fc159803481b7036c357861d038e03740c441b3815a04220c4c1ef0e0a11bc23f882081bb187406d86af03de071c10481d30f21036e30e85ef0be20044013803500c3004401384c70e0a26cc4d8870305ba1a7201ac25101b60374184893f06e2018401a86db074d01861b88101049e0b6422f806112cd05fe097855e82170af40854163855a21c2042c35b010904960f187d703d1047e0c48117872a1782077c1f701de083a084c1ef02fe260c3ec40ff83ee1cba077c52f08a214c2062c34701ea1f8a05dc1f7038e2614062406190ba018405d40c59042083417f82f5113902c6094890e809f035c09480ff070a0404241808f009e0d441308264810b0af41c6857909f6153440c808481130b0c2988212810b123c226841709260cf4450821d0b2d01263fc831705d5003e007857e802704943014011811202140248011002604bc19780b106da0e5c165850f0d3e1a64217858e816302c428780488163012400888230d410046009812f0dca0cbc02482e1018a0db4455839705e20b2c05880d7025e0cbc08f80110f850316009812f01de130c3b340b18cd619dc33f86750cf202cc217855c810b0224024808501ee11cc276408581120b840638013016212341b68109018a04b404287bf03a21432062c049036e19ac06286028213004c02482e70a1e19aa058c0890092004c0dc82e70cd61a043018479016102264c980890366058c009812f0dca0cbc02481170cde19dc33f868108fe0db445583970cea0aac16581090cf1045e00982f1025e1b94197804900fa045c48781ed068e22ac0dd847f0d621aa4355872f0d4d06ee43381bd038a173444b4163802601240778361091a04bc2618163116603f20d9c01301120cbc02487fb0dca04bc33b81b30d020db445583970cfe07dc33a82cb0e5e19e20d9c0130ff61b9433b804908f2209c16185b282c7123437286770cfe130c1cf839d0cf102264c98088827307e407b8479059102260c880490026058c0dc848d06da02140db86030b8a1724337802d027211fc044408580920dec00982d700fa2694042860d0c3211bc30a81f7116e03e423f8821063a08e42d985b9099e14a40d981d8810b021402441b9809206e4337867f065a1a020dcc0ef0986004c1b082d7025a01f4113891907321834310861f0c320ec430b41638092004c17386030b8a17244d984aa823f0cbc06b807f039e254408f404981de012434180ef02c6201a024c21b009202cc00980ef06c20b5c03e86e50dea1bbc0dc86b501f221341fa84f90dc206ec455847b06da1c2a10dc04901de188c0e6819105c2031c0598013025a074439f41bb86f22382024c0ef03721ad407c86a30bee17e4009836105ae04b403e86f506f224e4311832f0dca225c37781bd04b621f429785310ad613ec23d88a10e1602ac1b684b300920e5a0dcc2e7002506de0f981f90cdd00b607b80f90cdd004e016801306360d840fb89b4810b24e4042402d81de004c0fb802d0c3a25dc094849e802703bc38280130d6a03bc0f7882f02c70714345401381de1c1400986230f8203bc2bb87e70f8a2074341401381de004c382408586f60c7c16b88af01a214840e3846f03ee142427884f309ea159c10a83c50a4620ac3f081bb037202140db40c5839a02bc4c3820d05fe0312051c46f117102260b18876810b0f94051401589060dcc04484f7002a021416f418588de086a084c42f0211058e24b84f909fa13ec293882b0ac214c40ed840303b1028e223831f06f60d8416b816308a611f42cd84b1094e0ffc0c280a3068112ae1bd82d701a20c7c237852109e2159c0fb81c70a4606ec1f288af036e111c27987e110560d842878517104d023e045808e88db05cc3c344038806111c18f83610956083423689be865b) (ReplayFast.packedGroup 6 0x82409140e5836a1e3a071c1a50f61037e06286350ece04a431d85ff0242232432f40dd83321b6415d86e2818b031431e86270c02200c31b40db82d21cd2063c1790efd0316059865b06da03f2043c3a3010e1eda059c3a301661eda05ec7b702a21e9a059c0b30c96107433140b38832106c3274087810e1c0420d86ec815b19744b4864881130e941d7842480cf002435f86cd0d761514363400f84b610bc158837b0ad215542d982fd05310036004800d01be003c0338089018e02cc34840a78bbe1edc20888ee8113019c007800d0eb602bc04480b30d390226004868e810b025c3b34067801e003406f8088801f02e4004800d014e1b2c06f800f018e031406f80c701b6037c063800900ce021439886cd08361afa042c0df018e019c00480690d7d019e168828e801f02b406f8009001e009c042899700ce01a424d86bf05a21d4c05e83db107a00a43a882530e2a091435d40bd83aa0652042c0ad012e1d02033c997010a1244033806907b620f401481710ea21d5438a8747048e1602007c00f017a036e04c809708510346396877302d21e02062c32705b20db41bf8499093625cc4a7821f014a09d406240bd847a126c04240a7817a130c00680df00121a4405980c7014e1a3a05ec00d01be130c044c0ad0eb6022406380b38b26027c08a40878832107437440858e8a1d5c0b7871e801b02240428087001a0db400480bd01a2009c040832f115604bc34986cd0d761afc1cb80b308360aec15c82cb04b61b1a068c36d001203440bf88ab0d9a1afc35d86c708360d9403480d78576096c2a5859e81a30c9c16c836d01ee0dfc00486110c1e106c1b28069022213e443686090906121439a8731093625cc21384070206087a066c42708120a8205ec0090179003600480810dca04bc34986cf0d7e033403489bd08ca1b24399800d11d1021e04080090ce61fec04340cd89860452062c407084d03063fe8118817f080416440bd8dca184a05dc6d110461b3a05cc0090d2502de00486a4814f02bc3ad408f856a0412044c0090d95021e00480850d2622d4352408580121b42040c0090c2501ee36684170d7d018e1c581af06e6107c3e9896300c61502026c04d03560a0a03cc36106ca1b9a009c34d0025018e245825e80c30074160405f877a088a027c43f0f99012e0ad8440806b12240f5401786c20b92009c34900bd004614b819a801f0f6c4e1400980220024013400b84120052004c0170012003c1b4832705b2271404089a5025a002c119801301ae0bbc4ac87c3015602e402780350e121ac445a869e806b00d402581090d461a6434a80ff0d2d012e35486ab0d4e1cbc35a403583de07dc35a40178012004c007836901d21dc426140138012003c09681d308c61d72004c00f064e004c004801705de00d4025817f025e08cc03c89bb1246028a025c2ef001e0da4193867f02fe04bc4558679046619d407f8078802f0024009800f002e25fc04280ab009611743ff83650c2d012e30180bb0d05005e3df8807001e0c9c0ce85c70c06012c33586830366005c260866f0fca0e22004c01300c60184007836901fa130c455812f064e01ec07b8087102e02fc230845912c211ac07588df01da00240de80cd022e11dc4024087801e0da401a8423010e10a415584a880f7003c097817f08ad018e0098993018a19dc30181c7011100d601a86768027003c3728013001e0c9c047800f00c625fc055899301de1a0a031c0791326012e30189b10cd5004e00786e50096030406283670026183425d86028027117423b80130cdd012e00780e3064e01ec26182050912012c12e80bd018202dc15a806280971fe417580a712ea012c0f340c58d02117431040c18cfe117430f4063897a003c193807b0986097405e81c7064a034403188070cd102f633c845d0c3102de30a845d0ce902a60f284ac811f130403d408588be253c4bf80c106da130416d82190469015e0948771098a1d9a01ac9bb0d2d00b612d8162802711ec07c8367038e083429785310a4e13ec40c81db13322412007c0130022009c00780350dfe1c241ad802d0cfe0a7c17d81f90e0e0bbc3ec869e806b00b4009803500f207dc02b899308de0d6c33587d90a5e14d44158853124e12bc1c682af0cf210b415585070ce901e634189bb0d4500d60168013001e004401382ef006a2654030c9930d0100d64c98682805b003c00984c702521d9a009c013001e00b435886ff0022009c17b869f05de1c1c3b880f30cfd00b60098011004e003c01682ef006a015c07289bb05ee19ba016c013006a11dc030802d06ea0d6c28040618d5e19f43818367097500d63b8800e802b0ba44444013806a004c0478011004e021401a8013001e0dc419580150896216c176821708aa06bc10284890152018403c83b6815311540d782050912174403cc1650249005602b80b9017a02ac233806106b601e421b87ff0b9600540858676810b00d40098085011f19fc043c9bb0d3d02160088027001e0cac009803500ae02141b78957010e11c40834085811e26ec34080850ced023e35080850d2d021e2648205029610dc0558013006a015c233807986b626ec0df86790642084a030c9bb0b8d015e34e89bb0cf900d6460800e8027003c008802705de13240098035040a255c0a58057132619fa02bc4710022)))) (q (q (ReplayFast.packedGroup 6 0x1dfc3db801100ca1c72008c15302b61dec3d8801f0f721d9c04f80910f5a0d5439e40038f021e540b58772800300040088003019a1c7400f87b10042056c063402180020044001801f0f62033438e802b04ce251439a8053003205e43bf803d004209ec3d6824900d6136c02340218056099c00080110006033438e801f0f6205e4014877e803f0f9c1e64003800200443bd800302f21dfc0aa88c30f61000e3bd80030e3a00843c3809501b5000e3bd80110056000c3bf801f0f5a00843c380db007a006c13382850f4e0f1c12284df0441007e3bd801100560a0439a80211285004601580010f6e007c3d88011004a1cd2008c03f00221dec13381790efe00bc3d6804b0b1614f424e8030805f099c13e802987021e9a00fc7b70002007c39a8001004b05d4243402182ea000200fc7b712921dec008c17511dd000e0bc800180061ec40008011019a00ac1338945031e1cd43d381a500a60082001c0010022033438e83d50f7200ac1338949107a1cd40a4818f00a6006401987a70eb6085400f8787026e1004001877f07c600f4012851110ea055c3cc8915033e1eec3c783c50125009609b82150a3214f42668161034602840eb87bb029a1e3a001c01100020f54001401f802200041ea8149000a252439a80cd0e3a00ac133817302e2135c4ae873d0efe0dcc24184a107ee2454120879902ae01c2008c0010f7200ac3bd80110f6200a43bf801f0e7a05cc3c381690e6a0a0414280250f5a1e9c289843f048616341d5401f8ef600443d880290efe055400087b90056099c3bc851109c614f4012873500a6007c0354025877e099c14082850f5a1e9c01280ac80531ee400887b10ef60efc000802b04ce05c43c381690e6a0a0414287ad0f4e009412182210a7615cc02740118ef600043dc802b04ce00443bf80290f0e05a439a8281050a1eb43d3802f007f025438e402f878e00940a9803d048a26842ba4029805600043bd80110efe1ee4133840b02e6215c39e803f00521cd4029801f00d6139427084d109ce1de403b8153052e021c38e402980560dcc000877f0e221c4c13c87f303ba120c3d0828703c20392008c3c90f72099c0bb88790e7a09040b8878702d2015439a8281050a1eb43d38297004a0f1c110853b09ce0044020871c802300ec03b40018f7200ac3db800100521e1c0b6801080531edc1fe8267005e23cc01488eb02e2063c3d883b907b21dfc3d383df02e61eec09a82150e7a00fc02c81590f32069c0cf809d0eb5016621d814e805f1edc3bd816f0023025439a40018f721edc1fe802b04ce1c7400880010f0e04dc0b68735005e25243d883bb07be063c3d381a500b200742b8815f128e05143cc87bb033e111c3c740018e3a1edc1fe802b04ce05c43bf80010f620eec21d815b00b2018439a801902e60232000c1710efe00f409a802b04ce25241e7883d0e6a05240c7801900661e9c3ad821502e61cf4028806b09ca134421580010ef2068c05081570f761e3c0d0879880231c743dc87b707fa00ac133877b078605bc0b587350f0e02cc3bf815300221ec421d805900c309f40b980ed0f5900463dc83e302a61edc0b5878702de1cd400d83c307fa00ac0b9873d02861de428880610f4e09f43d6843d0021018629e81910f6e05bc39a83c302660ff4133821500c208942b787ad05c2113c222827f0f76029c23440b38f6e1dec0b581710f0d016638e80590f4d02763c780938346111c47d408d8e7a01443bc841300d501c600c80511346136c0354059834a12744c780e280570194015404f809e02ca015c0ef0e3a00ac4a2873501d21eb407f80c50063063c3d3402b81de1dec015873500b200c43d8405981d21eb4015873501de014c04e87a707a6037a018c3c901a900ae07487ad0e3a1dec00d80ef011a1cf401d8093048200ac3d8815d04a6011c01883d309b201c4467857300b21ee4027878680571cf43d680ef005621443dc840f052e191c15e8652812703a43d6871d0056024c31f82bd0c8503fe3f587a704d6091431f40ef8f6e03bc39a80e90f5a09b432640f381221d9a077c7b70132023404a87ad0e7a1c7407789490f6209240c787a704a609a431f40ef8e3a1dec0b5878700b205d403887b9006201843d340ed80221cf2071c43b105903860bc87b881bf1dec06ac16905221e1a066c3d511d5031610e80d504a502f63f8877e816705dc39e40ad8486088204ec24304d600861de802080a7014c02880de8127092412287b10a5a1e9a015c02b01321eb404a808d0166192438887130cb20aec15886410ca222ec1a1834b069a098c04987f504ee094a049c0b30f6e128c056406581361d9a015c0e90166192439a87ad04da1edc13587a707a600ac32c82b10ca2233c066402b8e6a02cc32480650056021e04e87ac805709b413587b700561e9a032c71d0166190439a8649018a075c32c82bb0f5a0b54149808700ca106c3db80bd084e0fec049873d00760a4428d8786817b0f5c1e480e2816702cc04d809d012a045448e87ad0e6a02f432640b381c208641b680b281c30314059836d0906128407e84a307a20a443c380e10ef605a439a809701320e6a070c13d0e3a24543f581ad07e21e643ad87b101c206942fe40e9813e1d9a06fc46d0e7902f6136826b0179031606280df025a1d9a073c12d00fe) (q (ReplayFast.packedGroup 6 0x92015c2e701e1009601a8025017203c40728064804b02e424682e7127d007e045801e80270024009865b001612343b88601054624fc05c401380260b9c05c40138ee20024300800b00fa195403b81ef038e00fc15a879d05a200b4326400b8012004c06186650016196a009c00900ee009405c86650202093c1c38207007e0abc2bb8553057e040424483830caa08e4009837300560d4412c829907660a6a015c30f061a049c14e805c8027195401f848907061934009824b0192195a012c077007e0abc010c5830a6e0b3a005c99d06da130400580f2803f09c41278437049900761b28568803300240468601038e03da001c1cf01b20e0c2408019003a01540688003012a01bc03680eb01ba02fc0528286803b00640e887bf0eb9006604b80d9039e0154068400786da03ca002c007004a1cec00f80050e4e05c43be81750f661ddc398805102a6065c00e4005803a03a438d82ab000a007c39880250e76063c3d2828d04d60914342800900e10016002800781d21c6a002c0250e76007c39880510076006400387af079e00843c2817102ea063c41e81490efa1ecc3d28005006604d40ab83e3042a1d5c3ca83b5033e1ed43c683c50142111c3ef84d307f6147c0c981668043001c3d783cf00561df40ab879502761d5c01082e100861ed417180ee808706a40584021800e1ebc1e7802b0efa055c3ca813b0eae04dc00f87310032009439d803b00a2063c41e83b50f4a06440cf87b5042a1e3405084cb09de14ec05a80450615001e02180250e760fac0ad80fb0efa05c40038784803b00843d44007831e0ed40d387a50f6a1d5c171801d01421e340cf800681df063c3d240e981361d92072c48906da130442280f307a20392071c63d0d9619cc4078692811b0c8c300406b811a199a02fc8f9066a017a029c06b01f2014a035c06b0c4903060df863c80eb009c32b402f840a25d401785e1035e10cc08f80c102ea078a017c02f025e20341c98391040a25d407485e1086612240ba809703d203bc1a68074805f178447b820512ea255c03180e302ea026c04f809711e21f4c42883d507a6094c01740f38982256a077c0f303a603fa065c0ef0d1102de09f81650195015605b805481ff1e5407f816d0f0103fe07f87288047008c23b81fb0ce5008e23b86a4803b0854011801d125214ea07fc79502da1cb207dc7af0e36057c3ca40ab81aa18b2003c145028e001c05540f783ee084429785351056214c486882680b70c9402d400b87a2002a06fc3571371016e069805a81b707bc06d40bd884202f2060c1410892037a05fc0c30181016e02d833b067202fa02dc37b08de0c0402d407780ee1aea079c3a108c603ca05dc63d017619ca079c1c90c2503c631e804d0d9503be004862a81c300240e68600819703842f04085810a1afa05bc009016d018e06580628017032c00540ed819608a2074c0cb0599005606580148183032c06040e581960e22071c0cb12c50386065888681bf032c1db40dd86060c3c078402f805e1caa061c0c30bb5036e4d5889881b31a4c06ac0090c5d033631b88b70ccd032e2e180090bb902ce05988a2818f070c49640c586b210c2027c207009d030e00485c0817b0dc422d8183045e0f7205cc0bd0d4902de0e5862a81630a2c0ef40ab874a0632054c2a9011f0c4425f408187da1d8a02bc0090d8d0136040881d009a02da000c4c900010136040877100ae02041ad83870012131c36686d108fe02c445a846f03fa1a4c06586bb009a02a202bc081070e015a040c0ab011e1efc49580808157023c05c40a9868e21ca047c009011e02a412883150c2602ac2418101040607a40ba84be81570e1c00484c705ba009c057889b0d1102a604780810012074c352857f0af213ec1ad80f90152043c01380ab08be0bcc0c781b0811f074c1c3808109921e640e483a0809f0a2402783ee807b0d9c047402f805e00f201bc2ef006d030606c80c2813b002404e40b383f202ca05ec0090c6d02ce29782fb0fce20ac19a83330bc902b642c8626806b050409f80350ba902a607c8328814f0d8c2ab409d838a18aa049c205126d024607b80c0811f11ec07c856a811b11fc35b40858012193203bc0090c8901ae07d863080cb199400486ce80c3234c313405f866602fa02cc419105101560e0868880a703dc336404f82fa24ba025c9a5011e1aea023c0a911a101060fa80d30832083c08d83350b4d00b643e89a70a6100a604786448023020c1658010803710340164011854e0a941828343072d0006079871d0002002439e80e90f5a00443d8824900361ee414b843f0081006e0bc81750efe1e1c0ad801a802303a43d6873d008e1ee414b80110792000400480290d8a1b0c15e84a50d7a02f400080090d0e1c74008815302ae1dec3cc818f122a04ec3d387bb05d61d6c17186c0808f00441f3883f080a0c4c428817b096e10e2020c6b9081e1b1200dc24907c200ec00887e907e6145439a894509ba1dec00d8046803b007402f403f8d9a0024330403d8daa1b7c37482ad0de500c636580090cb500be36980dc80530f241628475075100460148171002100a64af80290f0e1edc00880e108761ec44a4816d0e6900ae1f483cc8053000400486cc804b02443b24021813e1d9200fc0970ec90046008800100121a22008c0850e6a) (ReplayFast.packedGroup 5 0xc400080b9000618f4002808d002e189c01f8019003e195415b8021071d0066001863d000a0064333401780060014300863d0023000440180b8800b000c31e8001006202e4002807500220eb43134011800618f400080b90ee2199c06d80ca800b18f400080b905de02ac03582ef015618f400080b9018207bc105852f0ee21f9c0564003806200140088003007d00460048001017200c402685b50ce50016004800100620134339861300462292001c0c301be1f04157808500ea00e403b4001800200fc01280050006005c00486d100221afc16282d10d8e10bc3d54011802e0d94004802b0ce6000401f8025000a000c36880690836009c261836d002204bc1c98613005e1b1c12d89170aa209ca017c083058e0a9c03b823700b500461fc807701ae00443634027866e1dbc04c8724804b005c00480f10ce61b2c002800100be1b42002c003002e002400286bf007e0aac15882bb0d8e141c03b40058006000400b8009007e00ac33980090da20b140c286c68007000400b8009085a1b4401580a30ce5000600b800901860004072825500ca00fc3638419000a0e8c04486e50c26000c15a8077118e06bc04d851d01d9000e16881af0ec2026c38c80cb0a3a01140768076800300fc00b800901e219cc36582050912034c01286bf04ba1b1c00182b70992021c0004003802e002424482050d9603c4339803f01a6009435f80c300c6000c34980c70c2500961ad8009057a037c1ae85790afa01cc2a6859504e6061c12c825b085a02a43634003802e002407880c300c6038c03a80370656000c05e8175016d005e31e80170c4e00940138667007e18f40fc85990c0200b41a9836d00b21992016c6e50c9a04bc19788ab072e01dc165872f0ca9009e31e8627004a030c0728665008200fa00bc009002e009c33340198012006432d402785ce002432d881d0031005e17380090cb6007c0278655007e0adc460860104a2205418a8583005e14dc00b40258012196c0128667040a009c049803f0caa07d415b8769013e1ef2013c009004a199c10284890cb6009c06a81bf01a607d43e7820d100a0bd429780f50a4622140f3402780120094333865b099207d400485c100c600fc32680df0b0614dc44c80ca804b002432d809d0165005e06a80e10425002e009863d0016004c367802501f2004c01683670066009c16b8043007e184c057807d0d8e019c1bc836b05a226442d285ab007a13fc2b28259022623d400b404380ee00b4095803f0102032a019c03300261afc01f8033001600ee20b803587460012019c9c5005b004c078400b805a123400580f0805b130407340258026))) (q (q (ReplayFast.packedGroup 4 0x340078627068e08240968924801f00240028003001a189c4d28012801b002400680110c01003601f8003065e0014372812f010a08cc01d8064800b000c00080b9000a0db401f800d0012199c0f9800f005a1802007c00101720034004866708fe00fc001800506da003c00b89c10b7220244238627134a00a2007c00d000202e40048667000601f4030400d807e000c002836d070e000405c863d0da203e4006837b08fe003c3098019002e01f433981ff117e21ec282850b05f216ec274842d058a0f0404282590039006623f8047009619ca007c36d0dca04bc177808500f2105403a82cb05ae003c00bc0570ca900162618019010a005c00280650c7a000405c80030e1e00fc07c80a700fa1b1a00cc017138e000a00bc0bb000b00240028627000202e400488410ccd001600180090cce019403e8655007e130c06789c70109000e00080b9002e00240f7800311160332001c0170012000c31387710009000e0018065000202e400b8031013a031200bc005000202e4001806508f600c41ac863d01e219cc029801711b2206c24a88350a0a1f9c349844d00ea13ec40c8577102e0444249898906de09b40424017800203c401140058062000c03280010172001407886730c26008c11540058006019401880010172002415186008007) (ReplayFast.packedGroup 3 0x6c03b400f8186000c002800f000f267400384c107a20052007c003000a006400b8009001e04bc309800b0ce600040328013002200fc004863d06ce0df400080b901f20ad403b804900ea0b5c45680af09f2024414a803c803310dc16583c1054e0d2c0474013800202e4032847b001218f407c835f010900460118256801f00240018005000202e431e80f90886019401f800f05a20b2c04280170e1a029a007c0050006110c0028065001a00fc03b833f010a097400b82b50ec1003600080b9001218f407c8005000608ec4b788c7002e01d401f808505ae029a005c00b041204b403f82d312a9002600280030012)) (q (ReplayFast.packedGroup 2 0xc246800d0c261b9403d8034801b002431e80010172001400381ed0006002c339891b047e1f9c00840078012000c002800b0ce618f400080b90186001c0328367001e01cc0068613023202443f380af0023267c03a400d800a000c01f800f0106005c03980010186001c03280b90dca04bc042800d0dae) (ReplayFast.packedGroup 1 0x24002800703da000c00586730c7a000405c800d0d9e0db424084c101fa184c11f818b00ea2204349400d8012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14433 : (runProg 6 (evenMask 217) (s14433,get4 s14433 0) p14433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h72 h78 h87 h88 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u96 := (R u88 (R u87 (R u72 Z1235 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 Z1237 72) 87) 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14433 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u27 Z1591 27),(R u49 Z2694 49),(R (R (R Z4918 u60 60) u78 78) u124 124)⟩,⟨(R u72 Z335 72),Z1985,(R u109 Z3134 109),(R (R Z5310 u60 60) u124 124)⟩,⟨(R u109 Z660 109),(R u43 Z2225 43),Z3458,(R Z5864 u120 120)⟩,⟨(R u27 Z1255 27),(R u109 (R u107 Z2419 107) 109),Z3763,(R (R Z7588 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z42 1),Z1754,Z2777,(R (R Z5054 u60 60) u124 124)⟩,⟨(R u1 Z414 1),Z2043,(R Z3207 u94 94),(R (R Z5650 u60 60) u124 124)⟩,⟨Z773,(R u43 Z2247 43),Z3566,(R (R (R Z6923 u16 16) u30 30) u94 94)⟩,⟨Z1337,(R u113 Z2506 113),Z3866,(R (R (R Z7775 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u65 Z117 65),Z1837,Z2852,(R Z5160 u78 78)⟩,⟨Z505,(R Z2072 u8 8),Z3293,(R Z5768 u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2312 45),Z3639,(R (R (R Z7179 u16 16) u30 30) u94 94)⟩,⟨(R u27 Z1415 27),(R u49 Z2528 49),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u27 Z1415 27)⟩⟩,⟨⟨Z244,(R u109 Z1925 109),Z2992,(R (R (R (R Z5187 u60 60) u78 78) u120 120) u124 124)⟩,⟨Z579,Z2155,Z3372,(R (R Z5815 u60 60) u124 124)⟩,⟨(R Z1068 u23 23),(R u45 Z2336 45),Z3710,(R (R (R Z7364 u16 16) u30 30) u94 94)⟩,⟨Z1509,(R u49 Z2579 49),Z4596,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u87 Z1618 87),(R u113 Z2713 113),(R Z5002 u96 96)⟩,⟨(R u87 Z345 87),Z1990,(R u109 Z3147 109),(R (R (R (R Z5379 u60 60) u84 84) u96 96) u124 124)⟩,⟨Z676,(R u107 Z2230 107),Z3465,(R (R (R Z5870 u60 60) u120 120) u124 124)⟩,⟨Z1287,(R Z2457 u16 16),Z3773,(R (R Z7688 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z64 65),Z1769,(R (R Z2784 u86 86) u120 120),(R Z5071 u78 78)⟩,⟨Z455,Z2048,(R Z3232 u64 64),(R (R Z5729 u60 60) u124 124)⟩,⟨(R u72 Z808 72),(R u107 Z2270 107),Z3591,Z6961⟩,⟨Z1348,(R u113 Z2511 113),Z3875,(R (R Z7783 u30 30) u94 94)⟩⟩,⟨⟨(R u72 Z172 72),Z1856,(R u113 Z2928 113),(R Z5167 u78 78)⟩,⟨(R Z510 u78 78),(R u72 Z2082 72),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z5776 u60 60) u96 96) u124 124)⟩,⟨(R (R Z932 u84 84) u86 86),(R u109 Z2322 109),Z3660,(R (R Z7218 u30 30) u94 94)⟩,⟨(R u27 Z1421 27),(R u113 Z2549 113),(R (R Z4243 u60 60) u124 124),(R u27 Z1421 27)⟩⟩,⟨⟨(R u22 Z267 22),Z1955,Z2997,(R (R (R Z5205 u60 60) u84 84) u124 124)⟩,⟨Z603,Z2201,Z3385,(R Z5828 u120 120)⟩,⟨(R u22 Z1101 22),(R u109 Z2356 109),Z3719,(R (R Z7376 u16 16) u64 64)⟩,⟨(R Z1516 u94 94),(R u113 Z2605 113),(R (R Z4664 u60 60) u124 124),(R Z1516 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1650 u16 16) u24 24) u64 64),(R u113 Z2725 113),(R (R Z5017 u96 96) u120 120)⟩,⟨(R u88 (R u72 Z387 72) 88),Z1995,(R (R Z3181 u30 30) u64 64),(R Z5612 u96 96)⟩,⟨(R (R Z695 u16 16) u30 30),(R u107 Z2238 107),Z3500,(R (R (R Z6598 u30 30) u64 64) u94 94)⟩,⟨Z1307,Z2477,Z3818,(R (R Z7733 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z68 65),Z1777,(R Z2810 u23 23),(R (R Z5138 u78 78) u96 96)⟩,⟨Z475,Z2052,Z3237,(R (R (R Z5747 u60 60) u120 120) u124 124)⟩,⟨(R (R Z826 u78 78) u96 96),(R u107 Z2277 107),Z3615,(R (R Z7005 u30 30) u94 94)⟩,⟨(R Z1359 u94 94),(R u113 Z2516 113),Z3881,(R (R (R Z7790 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u1 Z195 1),Z1885,Z2965,(R Z5173 u78 78)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u72 Z2090 72),Z3322,(R (R (R Z5787 u60 60) u96 96) u124 124)⟩,⟨(R (R Z986 u84 84) u91 91),(R u109 Z2328 109),Z3677,(R (R Z7258 u30 30) u94 94)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),(R u113 Z2553 113),(R (R Z4458 u60 60) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z1965,(R u107 Z3037 107),Z5266⟩,⟨Z616,Z2205,Z3432,(R (R Z5840 u60 60) u124 124)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R u109 Z2361 109),Z3737,(R (R Z7414 u30 30) u94 94)⟩,⟨Z1575,Z2651,(R (R Z4700 u60 60) u124 124),Z1575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 (R u65 Z1720 65) 113),(R u22 Z2749 22),(R (R Z5039 u60 60) u124 124)⟩,⟨(R u88 (R u72 Z395 72) 88),Z2017,Z3186,(R (R Z5635 u60 60) u124 124)⟩,⟨(R Z746 u16 16),Z2242,Z3519,(R (R Z6850 u30 30) u94 94)⟩,⟨Z1323,Z2484,Z3831,(R (R (R Z7740 u30 30) u64 64) u94 94)⟩⟩,⟨⟨Z87,(R u43 Z1789 43),(R Z2834 u120 120),(R Z5146 u78 78)⟩,⟨Z489,Z2060,Z3260,(R (R Z5757 u96 96) u120 120)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2307 45),Z3620,(R (R Z7128 u30 30) u94 94)⟩,⟨(R u27 Z1384 27),Z2522,Z3885,(R (R (R Z7795 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u65 Z226 65),Z1890,Z2982,(R (R Z5183 u78 78) u120 120)⟩,⟨(R u107 Z547 107),(R u109 (R u107 Z2129 107) 109),Z3351,Z5797⟩,⟨Z998,(R u45 Z2332 45),Z3686,(R (R Z7263 u30 30) u94 94)⟩,⟨(R Z1489 u30 30),(R u113 Z2557 113),(R (R Z4544 u60 60) u124 124),(R Z1489 u30 30)⟩⟩,⟨⟨(R u72 Z328 72),Z1979,(R u45 Z3108 45),(R (R Z5295 u60 60) u124 124)⟩,⟨(R u45 Z628 45),(R u43 Z2217 43),Z3451,(R (R (R Z5857 u60 60) u120 120) u124 124)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R u45 (R u43 Z2393 43) 45),Z3759,(R (R Z7459 u30 30) u94 94)⟩,⟨Z1582,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z4728 u60 60) u124 124),Z1582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u87 Z1612 87),(R u49 Z2700 49),(R (R Z4934 u60 60) u124 124)⟩,⟨(R u87 (R u72 Z336 72) 87),Z1986,(R u109 Z3141 109),(R (R Z5311 u60 60) u124 124)⟩,⟨(R u109 Z663 109),(R u107 Z2226 107),Z3460,(R (R Z5866 u60 60) u124 124)⟩,⟨(R u27 Z1257 27),(R u109 (R u107 Z2420 107) 109),Z3764,(R (R Z7599 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z44 1),Z1755,(R Z2781 u120 120),(R (R Z5055 u60 60) u124 124)⟩,⟨(R u1 Z423 1),Z2044,(R Z3208 u94 94),(R (R Z5651 u60 60) u124 124)⟩,⟨Z774,(R u43 Z2249 43),Z3572,(R Z6928 u16 16)⟩,⟨Z1342,(R u113 Z2507 113),Z3868,(R (R Z7776 u30 30) u94 94)⟩⟩,⟨⟨Z141,Z1849,(R (R Z2864 u24 24) u64 64),(R (R Z5161 u78 78) u120 120)⟩,⟨(R Z506 u78 78),Z2076,(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z5769 u96 96)⟩,⟨Z907,(R u109 Z2315 109),Z3641,(R Z7182 u16 16)⟩,⟨(R u27 Z1416 27),(R u49 Z2529 49),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u27 Z1416 27)⟩⟩,⟨⟨Z247,(R u109 Z1930 109),(R Z2994 u124 124),(R (R Z5188 u78 78) u120 120)⟩,⟨(R Z587 u16 16),Z2175,Z3373,Z5818⟩,⟨(R u87 Z1082 87),(R u45 Z2337 45),Z3712,(R (R (R Z7365 u16 16) u30 30) u94 94)⟩,⟨(R Z1513 u94 94),(R u49 Z2588 49),(R (R Z4612 u60 60) u124 124),(R Z1513 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1647 u24 24) u30 30) u64 64),(R u113 Z2714 113),Z5006⟩,⟨(R u87 Z346 87),Z1991,(R u109 Z3151 109),(R (R (R Z5416 u60 60) u84 84) u124 124)⟩,⟨(R (R Z692 u16 16) u30 30),(R u107 Z2232 107),Z3467,(R (R Z5872 u60 60) u124 124)⟩,⟨(R Z1302 u91 91),(R (R Z2458 u16 16) u64 64),Z3794,(R (R Z7697 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z65 65),Z1770,(R (R Z2786 u86 86) u120 120),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124)⟩,⟨Z459,Z2049,(R Z3234 u64 64),(R (R Z5735 u60 60) u124 124)⟩,⟨Z810,(R u107 Z2272 107),Z3595,(R (R Z6962 u30 30) u94 94)⟩,⟨Z1349,(R u113 Z2512 113),Z3878,(R (R Z7784 u30 30) u94 94)⟩⟩,⟨⟨(R u72 Z174 72),Z1858,Z2942,(R (R Z5168 u78 78) u120 120)⟩,⟨(R Z511 u78 78),(R u72 Z2084 72),Z3317,(R (R (R Z5780 u60 60) u96 96) u124 124)⟩,⟨(R Z933 u84 84),(R u109 Z2325 109),Z3671,(R (R Z7248 u30 30) u94 94)⟩,⟨Z1424,(R u113 Z2550 113),(R (R Z4244 u60 60) u124 124),Z1424⟩⟩,⟨⟨(R Z269 u8 8),Z1956,(R Z2998 u124 124),(R (R Z5244 u60 60) u124 124)⟩,⟨Z612,Z2202,Z3388,(R (R Z5829 u60 60) u124 124)⟩,⟨(R u22 Z1102 22),(R u109 Z2357 109),Z3722,(R Z7379 u16 16)⟩,⟨Z1518,Z2628,(R (R Z4682 u60 60) u124 124),Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R u113 Z2726 113),(R (R (R Z5018 u60 60) u96 96) u124 124)⟩,⟨(R u88 (R u72 Z389 72) 88),Z1996,(R (R Z3182 u30 30) u64 64),(R (R (R Z5614 u60 60) u96 96) u124 124)⟩,⟨(R Z696 u30 30),(R u107 Z2239 107),Z3501,(R (R (R Z6600 u30 30) u64 64) u94 94)⟩,⟨Z1317,Z2481,Z3825,(R (R Z7734 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z69 65),Z1778,(R u87 Z2828 87),(R Z5142 u78 78)⟩,⟨Z478,Z2054,Z3238,(R (R Z5750 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2300 45),Z3616,(R (R Z7007 u30 30) u94 94)⟩,⟨(R u27 Z1363 27),(R u113 Z2517 113),Z3882,(R (R Z7791 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z200 1),Z1886,(R Z2968 u60 60),(R (R Z5174 u78 78) u120 120)⟩,⟨(R u43 (R u27 Z531 27) 43),(R u72 Z2093 72),Z3325,Z5789⟩,⟨Z992,Z2329,Z3680,(R (R Z7259 u30 30) u94 94)⟩,⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),(R u113 Z2554 113),(R (R Z4460 u60 60) u124 124),(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124)⟩⟩,⟨⟨Z300,Z1967,(R u107 Z3042 107),(R (R (R Z5274 u60 60) u96 96) u124 124)⟩,⟨Z617,Z2206,Z3433,(R Z5843 u120 120)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R u109 Z2363 109),Z3739,(R (R Z7444 u30 30) u94 94)⟩,⟨Z1576,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z4712 u60 60) u120 120) u124 124),Z1576⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 (R u65 Z1723 65) 113),(R u22 Z2750 22),(R (R Z5044 u60 60) u124 124)⟩,⟨(R u88 (R u72 Z396 72) 88),Z2018,Z3195,(R (R Z5640 u60 60) u124 124)⟩,⟨(R Z747 u16 16),(R u43 Z2243 43),Z3524,(R (R Z6852 u30 30) u94 94)⟩,⟨Z1327,Z2485,Z3842,(R Z7747 u64 64)⟩⟩,⟨⟨(R u1 Z89 1),(R u107 Z1815 107),Z2841,(R (R Z5152 u78 78) u96 96)⟩,⟨Z495,Z2061,Z3261,(R (R (R Z5758 u60 60) u96 96) u124 124)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2308 45),Z3632,(R (R Z7141 u30 30) u94 94)⟩,⟨(R u27 Z1385 27),(R u49 Z2523 49),Z3886,(R (R (R Z7796 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u65 Z227 65),(R u45 Z1892 45),Z2989,(R (R (R Z5184 u60 60) u78 78) u124 124)⟩,⟨(R u107 Z551 107),(R u109 (R u107 Z2139 107) 109),Z3352,(R Z5798 u120 120)⟩,⟨Z999,(R u45 Z2333 45),Z3691,(R (R (R Z7264 u30 30) u64 64) u94 94)⟩,⟨(R Z1490 u30 30),(R u113 Z2558 113),(R (R (R Z4578 u60 60) u96 96) u124 124),(R Z1490 u30 30)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z1981,(R u45 Z3115 45),(R (R Z5300 u60 60) u124 124)⟩,⟨(R u45 Z634 45),(R u43 Z2221 43),Z3452,(R (R Z5860 u60 60) u124 124)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R u45 (R u43 Z2394 43) 45),Z3760,(R (R (R Z7460 u30 30) u64 64) u94 94)⟩,⟨(R u27 Z1584 27),Z2681,(R Z4910 u78 78),(R u27 Z1584 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u87 Z1613 87),(R u113 Z2708 113),(R (R (R Z4949 u60 60) u84 84) u124 124)⟩,⟨(R u87 Z342 87),Z1988,(R u109 Z3143 109),(R (R Z5374 u84 84) u96 96)⟩,⟨(R u109 Z664 109),(R u107 Z2228 107),Z3462,(R (R Z5867 u60 60) u124 124)⟩,⟨Z1279,(R u109 (R u107 Z2421 107) 109),Z3765,(R (R Z7601 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z45 1),Z1756,(R (R Z2782 u86 86) u120 120),(R (R Z5063 u78 78) u96 96)⟩,⟨(R u65 Z437 65),Z2046,(R Z3209 u94 94),(R (R (R Z5714 u60 60) u96 96) u124 124)⟩,⟨Z775,(R u43 Z2251 43),Z3574,(R (R Z6931 u16 16) u64 64)⟩,⟨Z1343,(R u113 Z2508 113),Z3873,(R (R Z7778 u30 30) u94 94)⟩⟩,⟨⟨Z161,Z1850,Z2893,(R (R (R Z5162 u60 60) u78 78) u124 124)⟩,⟨(R Z507 u78 78),(R u72 Z2079 72),(R (R Z3313 u96 96) u124 124),(R (R Z5770 u96 96) u120 120)⟩,⟨(R (R Z930 u84 84) u86 86),(R u109 Z2316 109),Z3653,(R (R Z7193 u30 30) u94 94)⟩,⟨(R u27 Z1418 27),(R u49 Z2530 49),(R (R Z4241 u60 60) u124 124),(R u27 Z1418 27)⟩⟩,⟨⟨(R u22 Z257 22),Z1939,(R Z2995 u124 124),(R (R (R Z5190 u60 60) u78 78) u124 124)⟩,⟨(R Z588 u16 16),Z2177,Z3375,(R Z5819 u120 120)⟩,⟨(R u87 Z1083 87),(R u45 Z2338 45),Z3713,(R (R (R Z7366 u16 16) u30 30) u94 94)⟩,⟨(R Z1514 u94 94),(R u49 Z2591 49),Z4624,(R Z1514 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2718 113),(R (R Z5009 u60 60) u124 124)⟩,⟨(R u88 (R u72 Z382 72) 88),Z1992,Z3158,(R (R Z5605 u60 60) u124 124)⟩,⟨(R Z693 u16 16),(R u107 Z2233 107),Z3488,(R (R (R Z6257 u16 16) u30 30) u94 94)⟩,⟨(R Z1304 u91 91),(R (R Z2459 u16 16) u64 64),Z3799,(R (R Z7701 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z66 65),Z1772,Z2787,(R (R Z5117 u78 78) u96 96)⟩,⟨Z471,Z2050,(R Z3235 u64 64),(R (R Z5740 u60 60) u124 124)⟩,⟨(R u72 Z812 72),(R u107 Z2273 107),Z3613,(R (R Z6992 u30 30) u94 94)⟩,⟨Z1353,(R u113 Z2513 113),Z3879,(R (R (R Z7786 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u72 Z178 72),Z1862,Z2946,(R (R (R Z5169 u60 60) u78 78) u124 124)⟩,⟨Z512,Z2086,Z3319,(R (R (R (R Z5783 u60 60) u96 96) u120 120) u124 124)⟩,⟨(R Z934 u86 86),(R u109 Z2326 109),Z3672,Z7255⟩,⟨Z1425,(R u113 Z2551 113),(R (R (R Z4302 u60 60) u84 84) u124 124),Z1425⟩⟩,⟨⟨(R u72 Z277 72),Z1959,(R u43 Z3016 43),(R Z5258 u96 96)⟩,⟨Z613,Z2203,Z3390,Z5830⟩,⟨(R u22 Z1105 22),(R u109 Z2358 109),Z3733,(R Z7384 u16 16)⟩,⟨Z1572,Z2647,(R (R Z4684 u60 60) u124 124),Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u49 (R u1 Z1688 1) 49),Z2731,(R (R Z5026 u60 60) u124 124)⟩,⟨(R u88 (R u72 Z391 72) 88),Z2000,(R Z3183 u30 30),(R (R Z5622 u60 60) u124 124)⟩,⟨(R (R Z697 u16 16) u30 30),(R u107 Z2240 107),Z3505,(R (R Z6755 u30 30) u94 94)⟩,⟨Z1321,Z2482,Z3829,(R (R Z7737 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z70 65),Z1780,(R u87 Z2831 87),(R Z5143 u78 78)⟩,⟨Z483,Z2055,Z3241,(R (R Z5751 u60 60) u124 124)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2301 45),Z3618,(R (R (R Z7008 u30 30) u64 64) u94 94)⟩,⟨(R u27 Z1371 27),(R u113 Z2518 113),Z3883,(R (R Z7792 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z206 1),Z1888,Z2978,(R (R (R Z5175 u60 60) u78 78) u124 124)⟩,⟨(R u107 Z542 107),(R Z2096 u120 120),Z3337,Z5791⟩,⟨Z993,(R u45 Z2330 45),Z3682,(R (R Z7260 u30 30) u94 94)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R u113 Z2555 113),(R Z4514 u96 96),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z1975,(R (R Z3047 u91 91) u124 124),(R (R Z5282 u60 60) u124 124)⟩,⟨Z618,(R u43 Z2213 43),Z3434,(R (R Z5851 u60 60) u124 124)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z2381 u78 78),Z3756,(R (R Z7455 u30 30) u94 94)⟩,⟨(R u27 Z1578 27),(R (R Z2677 u84 84) u120 120),(R (R Z4724 u60 60) u124 124),(R u27 Z1578 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1731,(R u22 Z2754 22),(R (R Z5048 u60 60) u124 124)⟩,⟨(R u88 (R u72 Z398 72) 88),Z2021,Z3205,(R (R Z5644 u60 60) u124 124)⟩,⟨Z755,(R u43 Z2244 43),Z3553,(R (R (R Z6855 u30 30) u64 64) u94 94)⟩,⟨(R Z1330 u30 30),Z2486,Z3854,(R (R Z7770 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z91 1),(R u107 Z1819 107),Z2843,(R (R (R (R Z5154 u60 60) u78 78) u96 96) u124 124)⟩,⟨Z500,Z2063,Z3262,(R Z5761 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2309 45),Z3633,(R (R (R Z7144 u30 30) u64 64) u94 94)⟩,⟨Z1413,(R u49 Z2525 49),(R (R Z4110 u60 60) u124 124),(R Z7807 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R u109 Z1918 109),Z2990,(R Z5185 u78 78)⟩,⟨(R u107 Z556 107),(R u109 (R u107 Z2140 107) 109),Z3357,(R (R Z5804 u60 60) u124 124)⟩,⟨Z1005,(R u45 Z2334 45),Z3707,(R (R (R Z7353 u16 16) u30 30) u94 94)⟩,⟨Z1506,Z2574,(R (R (R Z4580 u60 60) u96 96) u124 124),Z1506⟩⟩,⟨⟨(R u72 Z331 72),Z1982,(R u45 Z3119 45),(R (R Z5304 u60 60) u124 124)⟩,⟨(R u109 Z657 109),(R u43 Z2222 43),Z3454,(R (R Z5861 u60 60) u124 124)⟩,⟨(R u87 Z1190 87),(R u45 (R u43 Z2395 43) 45),Z3761,(R (R Z7535 u30 30) u94 94)⟩,⟨(R u27 Z1585 27),(R u49 Z2682 49),(R Z4912 u78 78),(R u27 Z1585 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1614,(R u113 Z2712 113),(R (R Z4988 u60 60) u124 124)⟩,⟨(R u87 Z343 87),Z1989,(R u109 Z3145 109),(R (R Z5375 u84 84) u96 96)⟩,⟨(R Z665 u78 78),(R u107 Z2229 107),Z3463,(R (R (R Z5869 u60 60) u120 120) u124 124)⟩,⟨Z1286,Z2435,Z3767,(R (R (R Z7604 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u65 Z63 65),Z1768,(R (R Z2783 u86 86) u120 120),(R (R (R Z5070 u60 60) u78 78) u124 124)⟩,⟨(R u65 Z440 65),Z2047,(R Z3210 u94 94),(R (R Z5722 u60 60) u124 124)⟩,⟨Z776,(R u107 Z2269 107),Z3589,(R (R Z6937 u30 30) u94 94)⟩,⟨Z1347,(R u113 Z2509 113),Z3874,(R (R (R Z7781 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R Z164 u8 8),Z1853,(R u49 Z2902 49),(R Z5165 u78 78)⟩,⟨(R Z508 u78 78),Z2080,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z5771 u60 60) u96 96) u124 124)⟩,⟨(R (R Z931 u84 84) u86 86),(R u109 Z2317 109),Z3654,(R (R Z7206 u30 30) u94 94)⟩,⟨(R u27 Z1419 27),(R u49 Z2532 49),(R (R Z4242 u60 60) u124 124),(R u27 Z1419 27)⟩⟩,⟨⟨(R u22 Z264 22),Z1943,(R Z2996 u124 124),(R (R (R Z5191 u60 60) u78 78) u124 124)⟩,⟨(R Z590 u16 16),Z2178,Z3382,(R (R Z5825 u60 60) u124 124)⟩,⟨(R Z1093 u86 86),(R u45 Z2339 45),Z3716,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94)⟩,⟨(R Z1515 u94 94),(R u113 Z2602 113),(R (R Z4640 u60 60) u124 124),(R Z1515 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R u113 Z2719 113),(R Z5013 u96 96)⟩,⟨(R u72 Z386 72),Z1993,(R (R Z3180 u30 30) u64 64),(R Z5611 u96 96)⟩,⟨(R (R Z694 u16 16) u30 30),(R u107 Z2234 107),Z3498,(R (R (R Z6597 u30 30) u64 64) u94 94)⟩,⟨Z1305,(R (R Z2460 u16 16) u64 64),Z3800,(R (R (R Z7704 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u65 Z67 65),Z1774,Z2795,(R (R (R Z5124 u60 60) u78 78) u124 124)⟩,⟨Z472,Z2051,(R Z3236 u64 64),(R (R Z5744 u60 60) u124 124)⟩,⟨(R u72 Z821 72),(R u107 Z2275 107),Z3614,(R (R Z7003 u30 30) u94 94)⟩,⟨(R Z1356 u94 94),(R u113 Z2515 113),Z3880,(R (R Z7787 u30 30) u94 94)⟩⟩,⟨⟨(R u72 Z185 72),Z1884,Z2956,(R Z5170 u78 78)⟩,⟨(R u43 Z519 43),(R u72 Z2088 72),Z3321,(R (R (R Z5786 u60 60) u96 96) u124 124)⟩,⟨(R Z959 u23 23),(R u109 Z2327 109),Z3675,(R Z7256 u64 64)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),(R u113 Z2552 113),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R u72 Z286 72),Z1964,(R u43 (R u27 Z3018 27) 43),(R (R Z5265 u60 60) u124 124)⟩,⟨Z614,Z2204,Z3412,(R (R Z5836 u60 60) u124 124)⟩,⟨(R u22 Z1114 22),(R u109 Z2360 109),Z3735,(R (R Z7387 u16 16) u64 64)⟩,⟨(R u27 Z1573 27),(R Z2650 u60 60),(R (R Z4698 u60 60) u124 124),(R u27 Z1573 27)⟩⟩⟩,⟨⟨⟨Z35,(R u113 (R u65 Z1714 65) 113),Z2748,(R (R Z5033 u60 60) u124 124)⟩,⟨(R u88 (R u72 Z393 72) 88),Z2006,(R (R Z3184 u30 30) u64 64),(R (R Z5629 u60 60) u124 124)⟩,⟨Z724,(R u107 Z2241 107),Z3506,(R (R Z6839 u30 30) u94 94)⟩,⟨Z1322,Z2483,Z3830,(R (R Z7739 u30 30) u94 94)⟩⟩,⟨⟨(R u65 Z71 65),Z1784,(R u87 Z2833 87),(R (R (R Z5145 u60 60) u78 78) u124 124)⟩,⟨Z488,Z2057,Z3258,(R Z5754 u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2306 45),Z3619,(R Z7026 u64 64)⟩,⟨(R u27 Z1383 27),(R u113 Z2521 113),Z3884,(R (R (R Z7793 u30 30) u64 64) u94 94)⟩⟩,⟨⟨(R u65 Z225 65),Z1889,Z2979,(R (R (R Z5180 u60 60) u78 78) u124 124)⟩,⟨(R u107 Z545 107),(R u45 (R u43 Z2103 43) 45),Z3339,(R Z5792 u120 120)⟩,⟨Z997,(R u45 Z2331 45),Z3684,(R (R Z7261 u30 30) u94 94)⟩,⟨Z1466,(R u113 Z2556 113),(R (R Z4542 u60 60) u124 124),Z1466⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z1976,Z3105,(R (R Z5289 u60 60) u124 124)⟩,⟨(R u45 Z622 45),(R u43 Z2214 43),Z3439,(R (R Z5854 u60 60) u124 124)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R u45 (R u43 Z2383 43) 45),Z3758,(R (R Z7457 u30 30) u94 94)⟩,⟨(R u27 Z1579 27),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z4726 u60 60) u124 124),(R u27 Z1579 27)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1742,Z2768,(R (R (R Z5051 u60 60) u120 120) u124 124)⟩,⟨(R u88 (R u72 Z399 72) 88),Z2038,(R Z3206 u94 94),(R (R (R Z5647 u60 60) u120 120) u124 124)⟩,⟨Z772,(R u43 Z2246 43),Z3560,(R (R Z6908 u30 30) u94 94)⟩,⟨Z1335,(R u49 Z2505 49),Z3861,(R (R Z7774 u30 30) u94 94)⟩⟩,⟨⟨(R u1 Z100 1),(R u107 Z1828 107),Z2846,(R Z5157 u78 78)⟩,⟨Z501,Z2066,Z3263,(R (R (R Z5765 u60 60) u96 96) u124 124)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2311 45),Z3635,(R Z7178 u16 16)⟩,⟨(R u27 Z1414 27),(R u49 Z2526 49),(R (R Z4112 u60 60) u124 124),(R u27 Z1414 27)⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z1924 109),Z2991,(R Z5186 u78 78)⟩,⟨Z565,(R u109 (R u107 Z2141 107) 109),Z3359,(R Z5807 u120 120)⟩,⟨Z1009,(R u45 Z2335 45),Z3708,(R (R (R Z7362 u16 16) u30 30) u94 94)⟩,⟨Z1507,(R u49 Z2576 49),Z4592,Z1507⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z1984,(R u45 Z3121 45),(R (R (R Z5307 u60 60) u120 120) u124 124)⟩,⟨(R u109 Z659 109),(R u43 Z2224 43),Z3456,(R (R (R Z5863 u60 60) u120 120) u124 124)⟩,⟨Z1254,(R u109 (R u107 Z2409 107) 109),Z3762,(R (R (R Z7538 u30 30) u64 64) u94 94)⟩,⟨Z1588,(R u49 Z2693 49),(R Z4916 u78 78),Z1588⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14433 ok14433)
