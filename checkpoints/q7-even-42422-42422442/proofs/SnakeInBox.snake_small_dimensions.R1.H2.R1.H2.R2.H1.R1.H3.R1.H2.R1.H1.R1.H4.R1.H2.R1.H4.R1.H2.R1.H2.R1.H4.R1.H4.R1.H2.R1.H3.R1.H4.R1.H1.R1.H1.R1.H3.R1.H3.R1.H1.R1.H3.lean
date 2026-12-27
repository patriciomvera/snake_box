import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38384 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 9002812826777043746830) (lf 57349)) (node (lf 88859811120685952419553314) (lf 7526983229984559317008) (lf 8781713136357328388164) (lf 88859811120685952419553314)) (node (lf 565315) (lf 9371729708147047514152) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 950373879711924232) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110510650499207) (lf 3449251) (lf 8707610890496253411364) (lf 110510650499207)) (node (lf 11611234469) (lf 918813496874467344) (lf 11611234469) (lf 11611234469)) (node (lf 5302231115) (lf 9371846803936382615596) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 1098979471933464632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842263877932630150) (lf 13087522846) (lf 8560136018197622521894) (lf 7600842263877932630150)) (node (lf 4094107699) (lf 105563317338136) (lf 4094107699) (lf 4094107699)) (node (lf 5436416017) (lf 8265006136212335362102) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 7674611221371986198536) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 7010609525898806263864) (lf 119309428007049)) (node (lf 35737953443865) (lf 7822203200455068467230) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 8265069192104676802624) (lf 5973385289) (lf 5973385289)) (node (lf 17249059008) (lf 765703198936973324) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 1335443) (lf 3375437) (lf 1153035863346249742) (lf 1335443)) (node (lf 31338833174537) (lf 756683910557270032) (lf 9003083094431732973676) (lf 31338833174537)) (node (lf 125908377247941) (lf 139649252048936) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 122609505796108) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399558) (lf 3473791) (lf 9002812838871671652388) (lf 7379454317793767399558)) (node (lf 61026049810447) (lf 6420178589958019465240) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 109962840309806) (lf 114912724082885) (lf 114912724082885)) (node (lf 15772246187) (lf 1098994320709419076) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026940559) (lf 13087604776) (lf 1153019372550635562) (lf 14026940559)) (node (lf 4093943829) (lf 7527172385566955733016) (lf 4093943829) (lf 4093943829)) (node (lf 1008921229187940496) (lf 100063880609846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 7231970428395444469768) (lf 8121147447) (lf 8121147447))) (node (node (lf 14765211796) (lf 109964250021960) (lf 8560226100085774745656) (lf 14765211796)) (node (lf 68723839311917) (lf 113260301500446) (lf 68723839311917) (lf 68723839311917)) (node (lf 778333) (lf 918844283468480584) (lf 778333) (lf 778333)) (node (lf 3178761) (lf 140748897206284) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 9002776801278559600660) (lf 13221568645)) (node (lf 15637749925) (lf 7527091316375616405520) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 918826691014000680) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 950360687451242532) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797105876965343236) (lf 927848735286345744) (lf 1153024869706203172) (lf 9887797105876965343236)) (node (lf 105015105904807) (lf 7379454317788934766616) (lf 105015105904807) (lf 105015105904807)) (node (lf 100948774286038799349235726) (lf 900815591307804718) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927759) (lf 738665108095467528) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268876933) (lf 1008913530592428078) (lf 9002866885365735079978) (lf 10268876933)) (node (lf 105015777091735) (lf 8265096191712208519192) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704738771093) (lf 139651399532616) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523849851) (lf 9002947931467330224136) (lf 8523849851) (lf 8523849851))) (node (node (lf 6509813785) (lf 116559172304980) (lf 7674728343549600366652) (lf 6509813785)) (node (lf 11732696719620923899950) (lf 7822320294045380313118) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1728667) (lf 9371873843126332932172) (lf 1728667) (lf 1728667)) (node (lf 3375385) (lf 1062952873400696844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1153024868632461332) (lf 13356032135)) (node (lf 1053937981860438178) (lf 7379562399781945344016) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 128107132035271) (lf 100067101294636) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 1062965521945559082) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 878307490654584856) (lf 6789167522324991524902) (lf 87420906365067)) (node (lf 11611218065) (lf 95667712540696) (lf 11611218065) (lf 11611218065)) (node (lf 1712209) (lf 1008901982364893230) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 8707529810309797806088) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282224791) (lf 14228414548) (lf 9002839868166017318962) (lf 12282224791)) (node (lf 4362543159) (lf 7822176178857304195102) (lf 4362543159) (lf 4362543159)) (node (lf 1827033) (lf 139653010145376) (lf 1827033) (lf 1827033)) (node (lf 14093884496544365527102) (lf 828743699054886924) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1400995) (lf 83572547584016) (lf 1153052359107919932) (lf 1400995)) (node (lf 35738356260921) (lf 954849990743326750) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810645) (lf 1008922872817385556) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 1099009158747635724) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1153022669206519822) (lf 1106053)) (node (lf 100617059377319) (lf 711647914015047696) (lf 1153055658179723332) (lf 100617059377319)) (node (lf 1613893) (lf 7822239234749645635624) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 140751649439752) (lf 876647) (lf 876647))) (node (node (lf 84122371432581) (lf 3187075) (lf 6789167521225479897124) (lf 84122371432581)) (node (lf 130304812884139) (lf 927820696129224720) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893197963) (lf 927836089292013612) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 950367286131720252) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 900827138461597726) (lf 9002866883166711824422) (lf 1187857)) (node (lf 4094058533) (lf 116558433779736) (lf 4094058533) (lf 4094058533)) (node (lf 114912858316945) (lf 8265042165009354391606) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389599349) (lf 1153014972222357512) (lf 8389599349) (lf 8389599349))) (node (node (lf 7969822186296669536392) (lf 105564056027200) (lf 8781496956978144444472) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 7084369466302363254814) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120967257) (lf 8265096213702441074752) (lf 8120967257) (lf 8120967257)) (node (lf 17248813248) (lf 1062940778772611084) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 872488965) (lf 3359055) (lf 8781713106670514438158) (lf 872488965)) (node (lf 57728185999397) (lf 7527046280379342618640) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 864783495485456424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 17181696012) (lf 1597603) (lf 1597603))) (node (node (lf 2885787659) (lf 878285499884830736) (lf 8560118002699601379364) (lf 2885787659)) (node (lf 61027123585039) (lf 7379409281792660979736) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306155323589) (lf 123156980039726) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1062972121565462608) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422724115) (lf 819749701120606252) (lf 8707691958588081111082) (lf 3422724115)) (node (lf 11363716799950965997588) (lf 900803496679899160) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 8781496930589865377800) (lf 17114783975) (lf 17114783975))) (node (node (lf 14765490324) (lf 954875282128011340) (lf 8781695115361749106744) (lf 14765490324)) (node (lf 1564735) (lf 10604216350) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 927851482723237960) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 140749434142732) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8707664924895688933396) (lf 1105927)) (node (lf 12416524425) (lf 819734305072136208) (lf 12416524425) (lf 12416524425)) (node (lf 57729259986953) (lf 8265096200508301541416) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 140752454975524) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483268) (lf 107212048367632) (lf 1153025969217847332) (lf 9887797121270329483268)) (node (lf 131403384971407) (lf 756688308335345688) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858300559) (lf 918829989548884014) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 882780298318807048) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954846693886673028) (lf 900827140072210486) (lf 1153035865225297962) (lf 954846693886673028)) (node (lf 105015642841255) (lf 1008889887468552216) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 13691191372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654823035114) (lf 9003056017858387312648) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 4362280977) (lf 123158389555296) (lf 1153029269363392572) (lf 4362280977)) (node (lf 140200686117039) (lf 9371846796239801221150) (lf 140200686117039) (lf 140200686117039)) (node (lf 9224371956932425629850) (lf 1008918475039309900) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522841) (lf 1044939574134423564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 9003056024455457079316) (lf 22541666230281)) (node (lf 1417261) (lf 864770301345923088) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 105564659515436) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 140752455024682) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 927848735823216664) (lf 6789203551122010554406) (lf 96216999387271)) (node (lf 95669055717520) (lf 783709906099617816) (lf 95669055717520) (lf 95669055717520)) (node (lf 53331750412361) (lf 105565330604086) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317522370664) (lf 8560027915313891016712) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 31337759301641) (lf 1335416) (lf 8781496953679609561138) (lf 31337759301641)) (node (lf 35737953558569) (lf 9371702681051725103134) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 7527172407557188288576) (lf 1728711) (lf 1728711)) (node (lf 141304358985919) (lf 747687700647411724) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 6778363941) (lf 7600743184681767469072) (lf 9003056047545201262654) (lf 6778363941)) (node (lf 1441187619047702584) (lf 9371954882630858309662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1040479) (lf 1144030862041350228) (lf 1040479) (lf 1040479)) (node (lf 3195179) (lf 6125057700878335901710) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8781496933888400261134) (lf 1597573)) (node (lf 8486322024707362447522) (lf 6715371526736136437776) (lf 1153049061915164752) (lf 8486322024707362447522)) (node (lf 97926090784102505085681668) (lf 9371765736944066543656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 116009885581324) (lf 1990885) (lf 1990885))) (node (node (lf 92919001391241) (lf 3416479) (lf 8560054952304818077732) (lf 92919001391241)) (node (lf 130304812884133) (lf 1008885489422041104) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 94566322470956) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 140751649865788) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973577) (lf 954870333990141982) (lf 1153035864956862502) (lf 1140973577)) (node (lf 7852154917) (lf 139648178307096) (lf 7852154917) (lf 7852154917)) (node (lf 123709085556937) (lf 918834387863830582) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443654372) (lf 7010591485112017682440) (lf 16443654372) (lf 16443654372))) (node (node (lf 1302683) (lf 918844288233209928) (lf 8707718987882426777656) (lf 1302683)) (node (lf 105565532897448) (lf 7822239229252087496734) (lf 105565532897448) (lf 105565532897448)) (node (lf 8120901657) (lf 1008911877701107776) (lf 8120901657) (lf 8120901657)) (node (lf 3219847) (lf 828755793682972684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1153052356020912142) (lf 1409392645)) (node (lf 101716168335525) (lf 9371720687753653223440) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 7822320299542938452008) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 950350790772703252) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 819734301515366416) (lf 1153022670682914852) (lf 13624270987)) (node (lf 11745452175) (lf 8264852997332330070040) (lf 11745452175) (lf 11745452175)) (node (lf 990906280989769924) (lf 7600923345159537033262) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307497500845) (lf 1099005866588143720) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013756563) (lf 918841537910636588) (lf 7231970447087142141994) (lf 12013756563)) (node (lf 34638441930791) (lf 918817894920978456) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327403610181) (lf 12885917760) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077753) (lf 1153025967338799112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014032031887) (lf 112163273244748) (lf 1153051259327840312) (lf 105014032031887)) (node (lf 35738356146207) (lf 7600923336363444011038) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827037) (lf 9371900862525073948744) (lf 1827037) (lf 1827037)) (node (lf 3244301) (lf 1044936275599491084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 8707691946493453205524) (lf 9597689991)) (node (lf 25841543503883) (lf 109960827043856) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729259970569) (lf 1008898683561574440) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 140751649685542) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863553039) (lf 734173610880778264) (lf 1153035864822644772) (lf 43433863553039)) (node (lf 131404458745999) (lf 94568200896536) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 8265069182209072152622) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452463) (lf 1098953083653816328) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691241495) (lf 100066497888310) (lf 9003074050948594499626) (lf 3691241495)) (node (lf 105015642742935) (lf 1143997876692516888) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 13825409102) (lf 729159) (lf 729159)) (node (lf 14020088513050675216444) (lf 1153051256106614792) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1297071879068254224) (lf 139648916504696) (lf 1153035866433257532) (lf 1297071879068254224)) (node (lf 140200551833759) (lf 918821193455861790) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 1144026463994871884) (lf 8389402717) (lf 8389402717)) (node (lf 3178789) (lf 1062963868517138444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 1153055654958497812) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 7600959357463881646096) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035209) (lf 116559775957036) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032777) (lf 1062965522482430002) (lf 8121032777) (lf 8121032777))) (node (node (lf 113811198713999) (lf 107212585238552) (lf 6936804525309719674918) (lf 113811198713999)) (node (lf 3691405331) (lf 7084369463003828371480) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412305) (lf 116560447045686) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 6272640657369000624136) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825410057) (lf 17046986878) (lf 1153025970157371442) (lf 3825410057)) (node (lf 66524279136297) (lf 7600833264370896437278) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023647) (lf 900825486912454720) (lf 2023647) (lf 2023647)) (node (lf 140204310388927) (lf 846766893925957644) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 125905424130181) (lf 9371630615761105649680) (lf 1153055657777070142) (lf 125905424130181)) (node (lf 12953575609) (lf 94569274638376) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 1144037459111149664) (lf 2089183) (lf 2089183)) (node (lf 3506477) (lf 9002749776382260445198) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 9002866869972572291086) (lf 1597575)) (node (lf 1384489) (lf 7527028265980833103888) (lf 8781713156148537688168) (lf 1384489)) (node (lf 117111747322053) (lf 116559507521576) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 116011227922444) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6789203550022498926628) (lf 6198790635083801870468)) (node (lf 25841409253391) (lf 1143993478646005776) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 7822239238048180518958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1098994320306765886) (lf 16846282987) (lf 16846282987))) (node (node (lf 5435957261) (lf 89620801880094) (lf 1153052357631524902) (lf 5435957261)) (node (lf 7852236857) (lf 8265006119719660945432) (lf 7852236857) (lf 7852236857)) (node (lf 1008921229322191048) (lf 954863184614424630) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443539668) (lf 8707691939896383438856) (lf 16443539668) (lf 16443539668))) (node (node (lf 10671579275) (lf 1008916278633300040) (lf 8560172056890246201400) (lf 10671579275)) (node (lf 105565532782744) (lf 9371765731446508404766) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272265) (lf 1144019866925105216) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 1044928579017981964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 9002749779680795328532) (lf 4630683653)) (node (lf 11342766217) (lf 783705508321542160) (lf 11342766217) (lf 11342766217)) (node (lf 13490512007) (lf 9371846801737359360040) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1044951121959649300) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740152582155) (lf 864780748316999696) (lf 8560136017098110894116) (lf 24740152582155)) (node (lf 16040452263) (lf 6420223625954293252120) (lf 16040452263) (lf 16040452263)) (node (lf 1062970472298815684) (lf 9371810776238875213870) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307833036972) (lf 1099009165123027054) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 5704458261) (lf 11678277678) (lf 8781496949281563050026) (lf 5704458261)) (node (lf 105015777091763) (lf 8265069170114444247064) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 116561655005256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643491687329514818043960) (lf 1153029265873731592) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 999903581552427150) (lf 113262784872526) (lf 8560145037491505184828) (lf 999903581552427150)) (node (lf 69823216672815) (lf 864777998195752990) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810587) (lf 1144024264971583560) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 855787287454646284) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 7231970434992514236436) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 123154966773776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877768) (lf 1144006672785571880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 950363986388828202) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370651179753903570950) (lf 819744752580083736) (lf 8781713118765142343716) (lf 81605370651179753903570950)) (node (lf 12953444521) (lf 774702706844860440) (lf 12953444521) (lf 12953444521)) (node (lf 8191291231262545068174) (lf 954858786567913518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1076488969238724782) (lf 8707502788712033533960) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12282175639) (lf 13423108168) (lf 6936804531906789441586) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 92369580261406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 14228095060) (lf 581655) (lf 581655)) (node (lf 69827243663423) (lf 846754799297871884) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 319523) (lf 6198790635077291409424) (lf 1153049060572987452) (lf 319523)) (node (lf 1144019871287656606) (lf 927828392710619166) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305045) (lf 9371954909019137376334) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 140753058463756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 7010510435711887654948) (lf 79791760605869320014209030)) (node (lf 59927477723173) (lf 900799098633388048) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262138234951729288) (lf 139649520484396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751456828358694338600) (lf 950367285863284792) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113810124955783) (lf 774708756708950046) (lf 9002839861568947552294) (lf 113810124955783)) (node (lf 133053122240674) (lf 8264961083723387158552) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510223437) (lf 139650191573046) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 8707610875103090622472) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 918839888039215168) (lf 9003074055346641010738) (lf 101715094462613)) (node (lf 8120705081) (lf 9371720695450234617886) (lf 8120705081) (lf 8120705081)) (node (lf 2023575) (lf 8265060184905422045248) (lf 2023575) (lf 2023575)) (node (lf 9445881518900173848766) (lf 1044925280483049484) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026913085091496068) (lf 6715326490739862650896) (lf 8707908145663846449220) (lf 1026913085091496068)) (node (lf 141300197728441) (lf 7822203205952626606120) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345474257) (lf 950352988990685192) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359031) (lf 6789167509130851991566) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 8560117990604973473806) (lf 90117)) (node (lf 88859811084653856798556166) (lf 7600770206279531741200) (lf 9003074065242245660740) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 100066832859176) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 1062924286098563080) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 92919001325703) (lf 3473785) (lf 8781397866791225835556) (lf 92919001325703)) (node (lf 12684992683) (lf 918813497142902800) (lf 12684992683) (lf 12684992683)) (node (lf 13893214411) (lf 7600977387255553949740) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1098994319904112696) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842271574581174410) (lf 864780749256523806) (lf 8707709970787567370278) (lf 7600842271574581174410)) (node (lf 3825623077) (lf 109961363914776) (lf 3825623077) (lf 3825623077)) (node (lf 6510223377) (lf 864791192066850870) (lf 6510223377) (lf 6510223377)) (node (lf 66528306159701) (lf 8560054936911655288840) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 828746454143238280) (lf 1008913531800387648) (lf 7231970454783723536440) (lf 828746454143238280)) (node (lf 66524816023593) (lf 783713204634501150) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901717) (lf 927847084408291392) (lf 8120901717) (lf 8120901717)) (node (lf 141304291655872) (lf 828753594659684364) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597587) (lf 3391821) (lf 8781695092272004923406) (lf 1597587)) (node (lf 57728185999399) (lf 9371702673355143708688) (lf 1153052362329145452) (lf 57728185999399)) (node (lf 117111747289221) (lf 7379562412976084877352) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 129756532932620) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399556) (lf 3506559) (lf 1153019372147982372) (lf 7379454317793767399556)) (node (lf 34637770711055) (lf 6715326495137909162008) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323595) (lf 112161863598126) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 140751649931332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14026940553) (lf 900827139132686376) (lf 6936804527508742930474) (lf 14026940553)) (node (lf 7852236837) (lf 7822320290746845429784) (lf 7852236837) (lf 7852236837)) (node (lf 696403) (lf 1144014369366966326) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 7674692286165279014920) (lf 8523800631) (lf 8523800631))) (node (node (lf 120958896783508) (lf 1144024267454660680) (lf 9002947957855609290808) (lf 120958896783508)) (node (lf 8389107757) (lf 116558836432926) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 9371864833728054919240) (lf 761939) (lf 761939)) (node (lf 3211529) (lf 828760191729549324) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 1153014973027663892) (lf 11074183301)) (node (lf 101716168319113) (lf 7600878292670588829712) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 918826691282436136) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 950373881590972452) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 954870333050617872) (lf 8560145024297365651492) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 7600815246673852039192) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 7600977388355065577518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 765686706262343688) (lf 8523735119) (lf 8523735119))) (node (node (lf 14295441557) (lf 12215148598) (lf 9002893906963499352106) (lf 14295441557)) (node (lf 135802505339063) (lf 954846691940007960) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 113263388508236) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615731) (lf 1153035862943596552) (lf 8389615731) (lf 8389615731))) (node (node (lf 4362330129) (lf 116561319788628) (lf 8560172059089269456956) (lf 4362330129)) (node (lf 106115691372703) (lf 8265042151815214858270) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056395) (lf 954875279242330188) (lf 2056395) (lf 2056395)) (node (lf 3408153) (lf 1071960072789655564) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 1153025968144105492) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 7527136352371890192400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 7600878308063751618604) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1071972721200316458) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 900809545872900120) (lf 6936741474914936373286) (lf 96216999387275)) (node (lf 12953428113) (lf 7084333434206809341976) (lf 12953428113) (lf 12953428113)) (node (lf 44535523156041) (lf 9371954891426951331886) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944145) (lf 1153002877594271752) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282159239) (lf 14228676692) (lf 1153022671622438962) (lf 12282159239)) (node (lf 3825655849) (lf 8264898036627138740254) (lf 3825655849) (lf 3825655849)) (node (lf 1777863) (lf 1015928) (lf 1777863) (lf 1777863)) (node (lf 14093884494345342271550) (lf 846758097832804364) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1466531) (lf 7084234350616960499728) (lf 1153055657642852412) (lf 1466531)) (node (lf 4362592317) (lf 9371900839435329765406) (lf 4362592317) (lf 4362592317)) (node (lf 1810637) (lf 1008922873085821012) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 140753461166092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7231970431693979353102) (lf 1138821)) (node (lf 127005875314855) (lf 711647914283483152) (lf 8707908152260916215888) (lf 127005875314855)) (node (lf 46734412161093) (lf 8264961092519480180776) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 140752454746120) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3219847) (lf 6936741473815424745508) (lf 92918464454789)) (node (lf 12684992677) (lf 927820696397660176) (lf 12684992677) (lf 12684992677)) (node (lf 8634004080183119200394) (lf 927836089560449068) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 1044951124644003900) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 918823944785068062) (lf 1153025969352065062) (lf 9346855575561)) (node (lf 4094058517) (lf 123155503644696) (lf 4094058517) (lf 4094058517)) (node (lf 123709085573321) (lf 900819989085880374) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131093) (lf 7674647250169005228040) (lf 8121131093) (lf 8121131093))) (node (node (lf 972878684850667656) (lf 107215269625920) (lf 9002857885863061717048) (lf 972878684850667656)) (node (lf 106115288719513) (lf 7379517371482252951582) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 954868682172563520) (lf 6510288921) (lf 6510288921)) (node (lf 3162371) (lf 1098969576328445964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 9003074035555431710734) (lf 1409359877)) (node (lf 57727112224777) (lf 7600833256674315042832) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 864783495753891880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 950352989393338382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 734173610343907344) (lf 8707691955289546227748) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 7526983234382605828120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960662733) (lf 11677925422) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 1071972723750453328) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403094675) (lf 878301994438541356) (lf 9002839863767970807850) (lf 10403094675)) (node (lf 1499191) (lf 9371846792941266337816) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 116561118134336) (lf 1990867) (lf 1990867)) (node (lf 17114783927) (lf 1153024867827154952) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 954875284275494988) (lf 9003056044246666379320) (lf 1302559)) (node (lf 35738356211759) (lf 139648580960286) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007699) (lf 8265096218100487585864) (lf 1007699) (lf 1007699)) (node (lf 3326217) (lf 846777889042399244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9002812830075578630164) (lf 1006706695)) (node (lf 15637881001) (lf 819734305340571664) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874309) (lf 954855488033030184) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 950352991003951142) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 107212048400400) (lf 1153029267752779812) (lf 1171471)) (node (lf 105015105872015) (lf 756688308603781144) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 918829989817319470) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 936823494652559368) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 954870335600754742) (lf 8707908131370195288106) (lf 1237015)) (node (lf 105015642841239) (lf 1008889887736987672) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 13691224140) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329366077) (lf 1153049057083326472) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509764625) (lf 1144037461594194016) (lf 8560226102284798001212) (lf 6509764625)) (node (lf 140200686117023) (lf 7600977379558972555294) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 9371954907919625748556) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 1062953972912341004) (lf 3211553) (lf 3211553)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 1153049057888632852) (lf 40133852274697)) (node (lf 33538124898341) (lf 864770301614358544) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 950360688390766642) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 954870333587488792) (lf 6936777503711955402790) (lf 113809185431687)) (node (lf 105564794618000) (lf 783709906368053272) (lf 105564794618000) (lf 105564794618000)) (node (lf 5436465225) (lf 109963377180726) (lf 5436465225) (lf 5436465225)) (node (lf 202317522370640) (lf 8707601867903835865096) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1677893641) (lf 1597560) (lf 9002857882564526833714) (lf 1677893641)) (node (lf 35737953558553) (lf 6715389548831227346974) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 7822320312737077985344) (lf 2023635) (lf 2023635)) (node (lf 141304358953151) (lf 765702099425329164) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274378863047984037892) (lf 8264825971336519286800) (lf 1153049060707205182) (lf 88255274378863047984037892)) (node (lf 106115691421881) (lf 86869741076510) (lf 106115691421881) (lf 106115691421881)) (node (lf 778271) (lf 1144030862041382996) (lf 778271) (lf 778271)) (node (lf 3244331) (lf 6936714440123032567822) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 9002857862773317533710) (lf 1138823)) (node (lf 8486285992611741450374) (lf 92368640737296) (lf 1153051260938453072) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 105564391079976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 116010422517772) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3441021) (lf 8707628904894762926116) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 1008885489690476560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 1144008871808794668) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 140752455172156) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 1153049059096592422) (lf 44531361898505)) (node (lf 7852154901) (lf 7379562404179991855128) (lf 7852154901) (lf 7852154901)) (node (lf 114912724066449) (lf 9371864823832450269238) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443654356) (lf 7231952413996934955016) (lf 16443654356) (lf 16443654356))) (node (node (lf 1269907) (lf 927851487487967304) (lf 9002866893062316474424) (lf 1269907)) (node (lf 105565532897432) (lf 8264961087021922041886) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272277) (lf 1008911877969543232) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 846770192460890124) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 6567779561946705330196) (lf 2483134469)) (node (lf 92919941079177) (lf 95667175669776) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302198343) (lf 8265042157312772997160) (lf 5302198343) (lf 5302198343)) (node (lf 7047258181) (lf 950352989795991572) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 10939924496) (lf 7010609514903689986084) (lf 11476885643)) (node (lf 16040452267) (lf 711652312061558808) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027697860) (lf 8265006131814288850990) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307833233612) (lf 1099008065611399276) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1220629) (lf 107213927448620) (lf 7674692304856976687146) (lf 1220629)) (node (lf 34638307680295) (lf 918817895189413912) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 139650862661696) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164312) (lf 7674728314962298044424) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 999886538786652302) (lf 112163273277516) (lf 1153052358839484472) (lf 999886538786652302)) (node (lf 69823350956079) (lf 7822284265248361283614) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810643) (lf 1008916275747618888) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 1062950674377408524) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 9002839851673342902292) (lf 10134560903)) (node (lf 58827026571307) (lf 112159850332176) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729796874249) (lf 1008898683830009896) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 950357389318963242) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 878288798956634136) (lf 8707908128071660404772) (lf 43432789794827)) (node (lf 11745468585) (lf 7527046284777389129752) (lf 11745468585) (lf 11745468585)) (node (lf 131405532717199) (lf 927837188803641390) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 140746615259144) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893331) (lf 107214598537270) (lf 1153051258388316202) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 1143997876692549656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 13825441870) (lf 974937) (lf 974937)) (node (lf 14020088513050138345532) (lf 1153055654153191432) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1297089471254298640) (lf 139651063988344) (lf 8707908141265799938108) (lf 1297089471254298640)) (node (lf 140200551768223) (lf 918821193724297246) (lf 140200551768223) (lf 140200551768223)) (node (lf 6241820749) (lf 954876378753957966) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 140751447654412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 6272640672762163413028) (lf 79791760533807327459983364)) (node (lf 59927477723179) (lf 7822320286348798918672) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769540) (lf 123156845821996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121032745) (lf 1098994319501459506) (lf 8121032745) (lf 8121032745))) (node (node (lf 96217938911371) (lf 89620399226904) (lf 7010591501604692099110) (lf 96217938911371)) (node (lf 7717969971) (lf 7379517368183718068248) (lf 7717969971) (lf 7717969971)) (node (lf 5436465169) (lf 123157516910646) (lf 5436465169) (lf 5436465169)) (node (lf 111830139851395719213236274) (lf 6936723444023752441864) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5972893705) (lf 17047249022) (lf 1153029268692303922) (lf 5972893705)) (node (lf 66524279136281) (lf 7822194193255813709854) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 9371846814931498893376) (lf 1826967) (lf 1826967)) (node (lf 9445881521099734106334) (lf 855774093314916364) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 774711505958748292) (lf 6198817656675055681552) (lf 8560226106682844512324) (lf 774711505958748292)) (node (lf 141300197744825) (lf 774711502937882664) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 139646433460344) (lf 1826975) (lf 1826975)) (node (lf 3457327) (lf 1153011674090078222) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1153025967741452302) (lf 1204363)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 9003074085033454960744) (lf 31338833174565)) (node (lf 125907840344261) (lf 123156577386536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 122608297689100) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 6936777502612443775012) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 1143993478646038544) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 8264961095818015064110) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 950373883738456132) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 107212987924510) (lf 1153055656166457382) (lf 5435957257)) (node (lf 3825508373) (lf 864774699392434200) (lf 3825508373) (lf 3825508373)) (node (lf 941365585509941392) (lf 954863184882860086) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543))) (node (node (lf 12684845205) (lf 1008916280780783688) (lf 8707746009480191049784) (lf 12684845205)) (node (lf 1548349) (lf 105563719991326) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 7600977402648716738632) (lf 15101272217) (lf 15101272217)) (node (lf 3482023) (lf 1062942977795899404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 1153011674492731412) (lf 4630814725)) (node (lf 15637749927) (lf 100065222246416) (lf 15637749927) (lf 15637749927)) (node (lf 15503843527) (lf 7600977385056530694184) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 1062965520469164052) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 878307490117713936) (lf 8707709969688055742500) (lf 42332338626571)) (node (lf 12819226767) (lf 6715371531134182948888) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 7600959373956556062766) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 140753863868499) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876947) (lf 11677491246) (lf 9002857878166480322602) (lf 10268876947)) (node (lf 101717107957927) (lf 927825094175735832) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 123158724870216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543862660726840) (lf 8560226073697495678984) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8191210140077751713934) (lf 113262784905294) (lf 8707718990081450033212) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 9371810767442782191646) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 1144024264971616328) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 882808885621522444) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 8560136008302017871892) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 9664659472) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485861384) (lf 6715398563727063498796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 950367284923760682) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370723237347941498886) (lf 10939990040) (lf 9003074047650059616292) (lf 81605370723237347941498886)) (node (lf 11745435793) (lf 774702707113295896) (lf 11745435793) (lf 11745435793)) (node (lf 8781650092566125297806) (lf 954858786836348974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696787118) (lf 6272559592575707807752) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10671546515) (lf 13423370312) (lf 7010591508201761865778) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 7084306415907579953182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 139652204838996) (lf 974871) (lf 974871)) (node (lf 69826975227967) (lf 1062927584632881164) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 352291) (lf 6346364587667236257808) (lf 8781713131959281877052) (lf 352291)) (node (lf 1144019871287591070) (lf 927828392979054622) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305037) (lf 113258020143182) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 1071986461069115404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014209028) (lf 3375481) (lf 7231871364596804927524) (lf 79791760605869320014209028)) (node (lf 59926403915789) (lf 9371846788543219826704) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 7527172396562072010796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 1044951124375568440) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198828687) (lf 878296495940796446) (lf 1153022670817132582) (lf 113811198828687)) (node (lf 1089971177395601554) (lf 819738703118647320) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750395921) (lf 7379562420672666271798) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1153012773199069192) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 918841539252813888) (lf 1153051258925187122) (lf 101715094446217)) (node (lf 3825541145) (lf 95668115193886) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002143725928598) (lf 918839885153534016) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9408965512754617893054) (lf 1062939679260966924) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026915284114751620) (lf 86871082516496) (lf 8781695121958818873412) (lf 1026915284114751620)) (node (lf 17248559293) (lf 8264925063722461151272) (lf 17248559293) (lf 17248559293)) (node (lf 141302345441489) (lf 950357387037261832) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 6936741461720796839950) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 8707691943194918322190) (lf 90119)) (node (lf 88859811120682653817520134) (lf 7822131135164449013776) (lf 1153051260133146692) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7084369471799921393704) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909264) (lf 1062924286098661384) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 110511187370119) (lf 3506553) (lf 1153012775078117412) (lf 110511187370119)) (node (lf 15906218155) (lf 9371864802941729341456) (lf 15906218155) (lf 15906218155)) (node (lf 15772262603) (lf 918828890037256236) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 140751649833016) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7600842271574581174406) (lf 878307491057238046) (lf 8781496947082539794470) (lf 7600842271574581174406)) (node (lf 3825623061) (lf 112160387203096) (lf 3825623061) (lf 3825623061)) (node (lf 114912858317001) (lf 864791192335286326) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131123) (lf 8707628889501600137224) (lf 8121131123) (lf 8121131123))) (node (node (lf 972861642219094152) (lf 105564055994432) (lf 8560136028093227171896) (lf 972861642219094152)) (node (lf 66524816023577) (lf 783713204902936606) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385241) (lf 927847084676726848) (lf 5973385241) (lf 5973385241)) (node (lf 141304291655872) (lf 846767993437601804) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 9003056021156922195982) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 6715389541134645952528) (lf 1153055660864077932) (lf 57727112241161)) (node (lf 125907840311429) (lf 7527136365566029725736) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 134154579509260) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3539327) (lf 6936804524210208047140) (lf 1138699)) (node (lf 61027123585063) (lf 86871619387416) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871749) (lf 113261375242286) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1044951125986181200) (lf 1941613) (lf 1941613))) (node (node (lf 114358941237384) (lf 107213659013160) (lf 7231952432688632627242) (lf 114358941237384)) (node (lf 7852236821) (lf 8265042148516679974936) (lf 7852236821) (lf 7852236821)) (node (lf 942163) (lf 109964048269376) (lf 942163) (lf 942163)) (node (lf 17114783987) (lf 8560136001704948105224) (lf 17114783987) (lf 17114783987))) (node (node (lf 14765490330) (lf 1144024269602144328) (lf 1153035866164822072) (lf 14765490330)) (node (lf 12953559213) (lf 123155906297886) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 7822347338732888768584) (lf 761931) (lf 761931)) (node (lf 3227913) (lf 846774590507466764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 6789203541226405904404) (lf 13221666949)) (node (lf 128105521160357) (lf 7822239221555506102288) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 9371864816135868874792) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1098994318561935396) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270329483274) (lf 1008895936393117712) (lf 8707718976887310499876) (lf 9887797121270329483274)) (node (lf 105015105904783) (lf 7822176175558769311768) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929432590) (lf 7822338317239982850094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735087) (lf 828737101985054728) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108257235077) (lf 13087719478) (lf 1153029268155433002) (lf 117108257235077)) (node (lf 101717107859607) (lf 954846692208443416) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 116561923440716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816755) (lf 8707908112678497615880) (lf 17114816755) (lf 17114816755))) (node (node (lf 6509813777) (lf 1144030866671910996) (lf 8707746011679214305340) (lf 6509813777)) (node (lf 140200686117047) (lf 900806794946347038) (lf 140200686117047) (lf 140200686117047)) (node (lf 1663131) (lf 954875279510765644) (lf 1663131) (lf 1663131)) (node (lf 3473689) (lf 1098981670956531724) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3309929) (lf 9002947938064399990804) (lf 1122313)) (node (lf 1053936882281627786) (lf 7600923328666862616592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 819749698234925100) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1098994318964588586) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 900827138058944536) (lf 8707628905994274553894) (lf 113809185431691)) (node (lf 12953395345) (lf 7527055291976643887128) (lf 12953395345) (lf 12953395345)) (node (lf 53331750412365) (lf 95665834098734) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315726417) (lf 6936714436824497684488) (lf 7315726417) (lf 7315726417))) (node (node (lf 1253401) (lf 15033720928) (lf 7010609522600271380530) (lf 1253401)) (node (lf 3825655833) (lf 756691606870229022) (lf 3825655833) (lf 3825655833)) (node (lf 2023641) (lf 17046683768) (lf 2023641) (lf 2023641)) (node (lf 141304358985975) (lf 1098959680723648524) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1351717) (lf 7379382255796850196496) (lf 8707746012778725933118) (lf 1351717)) (node (lf 4362592313) (lf 1008893186003435550) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 9371954912317672259668) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 140753863868428) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8560136005003482988558) (lf 1204357)) (node (lf 127005875298439) (lf 9371657637358869921808) (lf 8781695128555888640080) (lf 127005875298439)) (node (lf 55531042054213) (lf 819747499211669544) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 116008409006092) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 3375485) (lf 7010528450110397169700) (lf 92919001325701)) (node (lf 15906218149) (lf 954842293893496848) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 9371873825534146887724) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1062965523153518652) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973581) (lf 918841536971112478) (lf 1153029267886997542) (lf 1140973581)) (node (lf 7852236851) (lf 10201530392) (lf 7852236851) (lf 7852236851)) (node (lf 114912858284177) (lf 900819989354315830) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389566549) (lf 1153019370268934152) (lf 8389566549) (lf 8389566549))) (node (node (lf 972878684850651272) (lf 1144019869408149568) (lf 1153024871048380472) (lf 972878684850651272)) (node (lf 101717107875993) (lf 7527091324072197799966) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901705) (lf 954868682440998976) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 140748628738060) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 1153051256509267982) (lf 2483101701)) (node (lf 57728185999369) (lf 774698308798349328) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 7527172394363048755240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1098994317085540366) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 878288798419763216) (lf 8781478931584518651940) (lf 10403045515)) (node (lf 11745452199) (lf 7600770210677578252312) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629957) (lf 11677958190) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 140751650029648) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 11544059948) (lf 1153022671085568042) (lf 12013707411)) (node (lf 34638441930803) (lf 7600977376260437671960) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728659) (lf 123158187999296) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 8560145008904202862600) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112407) (lf 1008918477656555596) (lf 1153049060304551992) (lf 4228112407)) (node (lf 35738356211743) (lf 7379562407478526738462) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 954873080219074632) (lf 1007691) (lf 1007691)) (node (lf 3178765) (lf 855785088431357964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 1153019371074240532) (lf 2617319431)) (node (lf 15637749897) (lf 9371765723749927010320) (lf 15637749897) (lf 15637749897)) (node (lf 44535120437257) (lf 954855488301465640) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 950367284655325222) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 1144003925214478352) (lf 8560226089090658467876) (lf 25840603766799)) (node (lf 131404458746023) (lf 9371702677753190219800) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858267791) (lf 9371864819434403758126) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 1044909887320064008) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 100066497855542) (lf 9003056036550084984874) (lf 2080579607)) (node (lf 135802505322675) (lf 9371954879332323426328) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002017000365523092) (lf 139651667968076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050675347548) (lf 8781713103371979554824) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6510092313) (lf 10939760760) (lf 8707800054874742849596) (lf 6510092313)) (node (lf 105015642808479) (lf 7822338308443889827870) (lf 105015642808479) (lf 105015642808479)) (node (lf 6510321749) (lf 112158508515404) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 1062957271447273484) (lf 3244321) (lf 3244321)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 9003074038853966594068) (lf 40134926016521)) (node (lf 24741897609229) (lf 9371810759746200797200) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668971721) (lf 112161729380396) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 950367285460631602) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 1008913529116033048) (lf 7010564480006927826982) (lf 96217938927759)) (node (lf 105564794585232) (lf 9371729699350954491928) (lf 105564794585232) (lf 105564794585232)) (node (lf 44535523123217) (lf 112162400469046) (lf 44535523123217) (lf 44535523123217)) (node (lf 202317522337872) (lf 9002749773083725561864) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 3825410069) (lf 1335420) (lf 1153024870645727282) (lf 3825410069)) (node (lf 66524816023607) (lf 94568603549726) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 8265042170506912530496) (lf 1728663) (lf 1728663)) (node (lf 141304358887615) (lf 801730896981164044) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95119098552453) (lf 684626316250775568) (lf 9003074061943710777406) (lf 95119098552453)) (node (lf 12953575613) (lf 1144001175227400222) (lf 12953575613) (lf 12953575613)) (node (lf 1843423) (lf 123153624793184) (lf 1843423) (lf 1843423)) (node (lf 3309867) (lf 8560027918612425900046) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1153024868229808142) (lf 1204359)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 1153052360450097232) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 109962437656616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 116010825220108) (lf 1876131) (lf 1876131))) (node (node (lf 110512261177481) (lf 3473789) (lf 8781415881189735350308) (lf 110512261177481)) (node (lf 1433647) (lf 9371954874934276915216) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1144008871808827436) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 950367286265937982) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957193) (lf 89620801847326) (lf 9003074048749571244070) (lf 1140957193)) (node (lf 4094107685) (lf 7527136356769936703512) (lf 4094107685) (lf 4094107685)) (node (lf 123709085556881) (lf 7822347328837284118582) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706416615636) (lf 7674674271766769500168) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269899) (lf 954873083104755784) (lf 1153025970560024632) (lf 1269899)) (node (lf 101717040758936) (lf 819742001653530654) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368585) (lf 9371954901322555981888) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 855777391849848844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 6789140490831622602772) (lf 4630618117)) (node (lf 128104447402149) (lf 8264925050528321617936) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893181639) (lf 900812292504485928) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 950360686377500692) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 9664225296) (lf 7231970443788607258660) (lf 13624500363)) (node (lf 12819226791) (lf 711652312329994264) (lf 12819226791) (lf 12819226791)) (node (lf 1062970472298815690) (lf 864786794020339758) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307833233580) (lf 140753327775852) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46730922074131) (lf 1144008874291871788) (lf 8560136020396645777450) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 9371864807339775852568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 112163608428616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164280) (lf 8560172030501967134728) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 999903581552459926) (lf 1144026468625399884) (lf 1153055657374416952) (lf 999903581552459926)) (node (lf 69823350956063) (lf 8265006123018195828766) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 9371954905720602493000) (lf 1810635) (lf 1810635)) (node (lf 3326221) (lf 1098979471933243404) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 1153022669609173012) (lf 11208302727)) (node (lf 10994466657705893576714) (lf 113259361976336) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99135754527527676485877828) (lf 9371954888128416448552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 950360687853895722) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863667727) (lf 774708756306296856) (lf 9003056033251550101540) (lf 43433863667727)) (node (lf 12953444525) (lf 7600833261072361553944) (lf 12953444525) (lf 12953444525)) (node (lf 131405532684431) (lf 927837189072076846) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 6936615357632695353352) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671562903) (lf 12886237248) (lf 1153052357899960362) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 6420223629252828135454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 123159530176596) (lf 729111) (lf 729111)) (node (lf 14020088509751603462204) (lf 738668406630367244) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1297089473536049168) (lf 139651063988348) (lf 8781695117560772362300) (lf 1297089473536049168)) (node (lf 864796144030826654) (lf 9371864810638310735902) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8389369941) (lf 954876379022393422) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 1062977062656868364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 6789149506826970382372) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 8265042144118633463824) (lf 59926403964941) (lf 59926403964941)) (node (lf 7969930299079227113608) (lf 11543707692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047028777) (lf 140751649783858) (lf 7047028777) (lf 7047028777))) (node (node (lf 113810124955787) (lf 107212585271320) (lf 8560118003799113007142) (lf 113810124955787)) (node (lf 133602945163411) (lf 7527091320773662916632) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750395977) (lf 12214796342) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 7674593206973476683784) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252196339615170568) (lf 900825489529700416) (lf 8707800049377184710706) (lf 84628054252196339615170568)) (node (lf 4362543145) (lf 774706005379743774) (lf 4362543145) (lf 4362543145)) (node (lf 2023623) (lf 7600977398250670227520) (lf 2023623) (lf 2023623)) (node (lf 9445881521099733975230) (lf 882795691481792524) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026915284316102818) (lf 6346391609265000529936) (lf 8707800059272789360708) (lf 1026915284316102818)) (node (lf 17248559295) (lf 95668786282536) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 116007603634184) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 6936723447322287325198) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1153029266276384782) (lf 1335435)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 1153051262549065832) (lf 22542605918217)) (node (lf 125908377215173) (lf 11275272232) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 116011630624780) (lf 1892515) (lf 1892515))) (node (node (lf 7379454313395251101828) (lf 3408255) (lf 8707664933691781955620) (lf 7379454313395251101828)) (node (lf 34637770743823) (lf 6198817661073102192664) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 819750798014988334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1044951125180874820) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 1144003926154002462) (lf 6936777505910978658346) (lf 9731956873)) (node (lf 7852204069) (lf 864774699660869656) (lf 7852204069) (lf 7852204069)) (node (lf 1008921229322190992) (lf 1008906380142968886) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147507) (lf 1153022668803866632) (lf 8121147507) (lf 8121147507))) (node (node (lf 14832607381) (lf 109964249989192) (lf 9002893914660080746552) (lf 14832607381)) (node (lf 4362575917) (lf 109961766567966) (lf 4362575917) (lf 4362575917)) (node (lf 14564270233) (lf 8265060189303468556360) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 1071950177184858124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 6789167512429386874900) (lf 10000343173)) (node (lf 12416524453) (lf 7084369458605781860368) (lf 12416524453) (lf 12416524453)) (node (lf 13893165191) (lf 7822338313941447966760) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 950352990869733412) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217707533) (lf 900827137522073616) (lf 8781496945983028166692) (lf 42334217707533)) (node (lf 16040583343) (lf 92369177608216) (lf 16040583343) (lf 16040583343)) (node (lf 61028331806735) (lf 8265042160611307880494) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307430383788) (lf 140753864646772) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117108257235091) (lf 13087653934) (lf 1153024870108856362) (lf 117108257235091)) (node (lf 101717107957911) (lf 927825094444171288) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 13422755912) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496542763149099064) (lf 8707800026287440527368) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2080579601) (lf 1008922877850550356) (lf 9002866895261339729980) (lf 2080579601)) (node (lf 69823216607263) (lf 7527172388865490616350) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728715) (lf 8265069198701746569292) (lf 1728715) (lf 1728715)) (node (lf 3260687) (lf 936852081955274764) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 8707709960891962720276) (lf 13355835527)) (node (lf 129204361715851) (lf 9664692240) (lf 129204361715851) (lf 129204361715851)) (node (lf 128106595147973) (lf 95669054717996) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 950373881993625642) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723245044590043146) (lf 13087473688) (lf 1153051257985663012) (lf 81605370723245044590043146)) (node (lf 12953444497) (lf 9371720692151699734552) (lf 12953444497) (lf 12953444497)) (node (lf 8781650092566125265038) (lf 9371900848231422787630) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712428351662) (lf 6936642379230459625480) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282159251) (lf 13691805772) (lf 8707691962986127622194) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 7379454321087469649950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 15033368672) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884496544902529118) (lf 1098956382188716044) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 6420151563962208682000) (lf 9003074060844199149628) (lf 1351843)) (node (lf 1144019320927797406) (lf 8265096195010743402526) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1843421) (lf 1144027563506466894) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 1099008059235991564) (lf 3211559) (lf 3211559)))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 7674593222366639472676) (lf 84122371432583)) (node (lf 59927477723149) (lf 7600977371862391160848) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262142083443753096) (lf 900814491527741484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 1062950674377629752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6420178585566483398790) (lf 878301993499017246) (lf 7010609516003201613862) (lf 6420178585566483398790)) (node (lf 133052920774802) (lf 819738703387082776) (lf 133052920774802) (lf 133052920774802)) (node (lf 5436448785) (lf 7527136373262611120182) (lf 5436448785) (lf 5436448785)) (node (lf 16846315699) (lf 6789167505832317108232) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307280490633) (lf 954868685058244672) (lf 1153052358436831282) (lf 119307280490633)) (node (lf 8120639529) (lf 7379481342685233922078) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 918839885421969472) (lf 1777753) (lf 1777753)) (node (lf 141304358772929) (lf 1071946878649925644) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 30239724216359) (lf 7084261372214724771856) (lf 9003056050843736145988) (lf 30239724216359)) (node (lf 17248559289) (lf 783718702192640040) (lf 17248559289) (lf 17248559289)) (node (lf 9445746397716005191888) (lf 950360685572194312) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522871) (lf 9002776797980024717326) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 9002839848374808018958) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8264852992934283558928) (lf 1153052359644790852) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 7379517376979811090472) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1098953083654496264) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3539321) (lf 6567806592340562624548) (lf 110512261111943)) (node (lf 130303739125925) (lf 8265069165716397735952) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 9371864818334892130348) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 140752455139384) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7600842271574514024582) (lf 900809546275553310) (lf 1153024869840420902) (lf 7600842271574514024582)) (node (lf 7852204083) (lf 113259898847256) (lf 7852204083) (lf 7852204083)) (node (lf 123709085573325) (lf 7527172402059630149686) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727597867093) (lf 9002776794681489833992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878684850667668) (lf 107215269593152) (lf 8707709980683172020280) (lf 972878684850667668)) (node (lf 66524279021593) (lf 100066161770526) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288969) (lf 9371873836529263165504) (lf 6510288969) (lf 6510288969)) (node (lf 141304291655872) (lf 1044926379994693644) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1089541) (lf 3490125) (lf 1153049057485979662) (lf 1089541)) (node (lf 31338833158153) (lf 94567664025616) (lf 1153055660998295662) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 17181597708) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 734170311808974864) (lf 7010591500505180471332) (lf 1006739467)) (node (lf 61026049777679) (lf 7084261376612771282968) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 116559910174766) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501035) (lf 1062965524495695952) (lf 8389501035) (lf 8389501035))) (node (node (lf 1204243) (lf 783720904101576748) (lf 8560118005998136262698) (lf 1204243)) (node (lf 7852040213) (lf 900803496411463704) (lf 7852040213) (lf 7852040213)) (node (lf 1745107) (lf 112163071557696) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 8707709954294892953608) (lf 16577880247) (lf 16577880247))) (node (node (lf 120958896783508) (lf 927853686511222860) (lf 8707908139066776682552) (lf 120958896783508)) (node (lf 12886450348) (lf 10604183582) (lf 12886450348) (lf 12886450348)) (node (lf 1007709) (lf 8265069196502723313736) (lf 1007709) (lf 1007709)) (node (lf 3260681) (lf 1062947375842476044) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 6936777493816350752788) (lf 13221798021)) (node (lf 128104447385737) (lf 8264961079325340647440) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 927833890537193512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 140751649669156) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797121270128132100) (lf 1008913528579162128) (lf 9002866882067200196644) (lf 9887797121270128132100)) (node (lf 131404458746027) (lf 8264898033328603856920) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967755) (lf 8265060175009817395246) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449731119) (lf 846751500762972168) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295408773) (lf 864791194952532022) (lf 8707800044979138199594) (lf 14295408773)) (node (lf 135802102669479) (lf 9371900836136794882072) (lf 135802102669479) (lf 135802102669479)) (node (lf 8117540287063797563540) (lf 123158993305676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816747) (lf 8781695088973470040072) (lf 17114816747) (lf 17114816747))) (node (node (lf 6510092319) (lf 123158389522528) (lf 8781532987974186729532) (lf 6510092319)) (node (lf 106115691307167) (lf 900806795214782494) (lf 106115691307167) (lf 106115691307167)) (node (lf 2056347) (lf 1008918474770874444) (lf 2056347) (lf 2056347)) (node (lf 3490073) (lf 140750105313292) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293831) (lf 3342697) (lf 1153035863748902932) (lf 22541129293831)) (node (lf 1053937981793255562) (lf 8265006115321614434320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 128107132035269) (lf 9371765739143089799212) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 140751649718314) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 918841536568459288) (lf 1153014974235623462) (lf 87420906365063)) (node (lf 105564794618024) (lf 8264925054926368129048) (lf 105564794618024) (lf 105564794618024)) (node (lf 5436465229) (lf 1144009971320455214) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 7231862342004387381256) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1677910025) (lf 15033983072) (lf 8707709977384637136946) (lf 1677910025)) (node (lf 8120639543) (lf 756691607138664478) (lf 8120639543) (lf 8120639543)) (node (lf 1777815) (lf 17046683772) (lf 1777815) (lf 1777815)) (node (lf 141304358985967) (lf 140747420631052) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3020234789) (lf 7526956208386795044880) (lf 1153035866567475262) (lf 3020234789)) (node (lf 4362575929) (lf 1008893186271871006) (lf 4362575929) (lf 4362575929)) (node (lf 778319) (lf 116556555026516) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 9002677718788222386190) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 8707709957593427836942) (lf 1335429)) (node (lf 6715398561535624495238) (lf 6420223621556246741008) (lf 9003056057440805912656) (lf 6715398561535624495238)) (node (lf 46734143692805) (lf 819747499480105000) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925349) (lf 116009617113100) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3391869) (lf 7674611236765148987428) (lf 110511187370117)) (node (lf 15906349229) (lf 954842294161932304) (lf 15906349229) (lf 15906349229)) (node (lf 42336231399437) (lf 954857687056285740) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1062972120223285308) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898509) (lf 954852741804097566) (lf 8707800042780114944038) (lf 44531361898509)) (node (lf 3422855189) (lf 10201563160) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573265) (lf 918834387595395126) (lf 123709085573265) (lf 123709085573265)) (node (lf 134706416615636) (lf 6936804508817045258248) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269787) (lf 918844286085726280) (lf 8560145035292481929272) (lf 1269787)) (node (lf 106115288604825) (lf 7600878300367170224158) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 9371900858127027437632) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 801734195516096524) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 9003083042754686468110) (lf 4630585349)) (node (lf 11342766245) (lf 774698309066784784) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 7600959370658021179432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 140751649488910) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 819734300642795536) (lf 9002839860469435924516) (lf 11476787339)) (node (lf 12819226795) (lf 7822131139562495524888) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898132676) (lf 139649654702126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1071984262045827155) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013723795) (lf 13087637548) (lf 7010609518202224869418) (lf 12013723795)) (node (lf 31339772796967) (lf 8265060162915189489688) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 12885884992) (lf 1744981) (lf 1744981)) (node (lf 1144050111280365750) (lf 8707718961494147710984) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 4228112399) (lf 1008918479804039244) (lf 9003074058645175894072) (lf 4228112399)) (node (lf 69823350956087) (lf 7527136360068471586846) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 954873080487510088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 882806686598234124) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 6936804515414115024916) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 105562780467216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 9371900844932887904296) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 950373881725190182) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 1144021517400522768) (lf 8707800041680603316260) (lf 43432789811215)) (node (lf 131403384938639) (lf 6715389545532692463640) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 7822347324439237607470) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 1062924286097981448) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691192343) (lf 107214598504502) (lf 1153049059365027882) (lf 3691192343)) (node (lf 100617327796375) (lf 83571206193176) (lf 100617327796375) (lf 100617327796375)) (node (lf 778329) (lf 116562057658446) (lf 778329) (lf 778329)) (node (lf 14020088513050675347516) (lf 9003074032256896827400) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6510092305) (lf 13087244408) (lf 8781587031169715273788) (lf 6510092305)) (node (lf 140200551833775) (lf 8265060166213724373022) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321741) (lf 1144026463994839116) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 140750642249740) (lf 3277089) (lf 3277089)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 1153051256911921172) (lf 40134926082057)) (node (lf 59926403964965) (lf 7527172381168909221904) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013001) (lf 113261241024556) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 1044951123972915250) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 89620399194136) (lf 1153019372282200102) (lf 113810124972175)) (node (lf 105564660367504) (lf 100065759117336) (lf 105564660367504) (lf 105564660367504)) (node (lf 6510223439) (lf 113261912113206) (lf 6510223439) (lf 6510223439)) (node (lf 202317388120144) (lf 1153011673687425032) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 31337759285257) (lf 1597564) (lf 9002866889763781591090) (lf 31337759285257)) (node (lf 31339772715033) (lf 7527046288075924013086) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 900825486644019264) (lf 1827015) (lf 1827015)) (node (lf 140204578824383) (lf 828752495148040204) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125905692598437) (lf 684626316519211024) (lf 1153052359242137662) (lf 125905692598437)) (node (lf 141300197744829) (lf 1144001175227432990) (lf 141300197744829) (lf 141300197744829)) (node (lf 1827023) (lf 1144037459111116896) (lf 1827023) (lf 1827023)) (node (lf 3391789) (lf 8707601871202370748430) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 8560145012202737745934) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7379454313390888255504) (lf 1153055658985029712) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 112161460944936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 116011093688332) (lf 1925351) (lf 1925351))) (node (node (lf 110512261243017) (lf 3506557) (lf 1153014974101405732) (lf 110512261243017)) (node (lf 34637770743847) (lf 79173159682064) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 100067235512366) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1062972120357503038) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 107212987891742) (lf 1153051258119880742) (lf 44531361882121)) (node (lf 4094107669) (lf 7822284261949826400280) (lf 4094107669) (lf 4094107669)) (node (lf 123709085524113) (lf 927841587118587958) (lf 123709085524113) (lf 123709085524113)) (node (lf 134706416615636) (lf 8560117987306438590472) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671579283) (lf 954873085252239432) (lf 7674728341350577111096) (lf 10671579283)) (node (lf 864792845495894168) (lf 819742001921966110) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368537) (lf 105561438748736) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 936842186350477324) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 6936714443421567451156) (lf 2483200005)) (node (lf 12416524455) (lf 783705508053106704) (lf 12416524455) (lf 12416524455)) (node (lf 15503794375) (lf 900812292772921384) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 950367283447365652) (lf 7315693637) (lf 7315693637))) (node (node (lf 909820593553129611) (lf 13087408144) (lf 7674692301558441803812) (lf 909820593553129611)) (node (lf 11745419407) (lf 9371657641756916432920) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097464516) (lf 864786794288775214) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 140753327874156) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5704425491) (lf 1144021519279570988) (lf 8707709972986590625834) (lf 5704425491)) (node (lf 93696104730989123407757334) (lf 7822347312344609701912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 113263120072776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543863466033208) (lf 8707745983091911983112) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999903581552459918) (lf 954876383787122766) (lf 7231979464182001549372) (lf 999903581552459918)) (node (lf 34638307647519) (lf 864777997927317534) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056413) (lf 109959485259848) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 140749836845068) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7010609506107596963860) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 116557896908816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 92367299215400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 950362886877184042) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 878296495538143256) (lf 1153049058962374692) (lf 81604190059559036492267526)) (node (lf 11745468561) (lf 7822194189957278826520) (lf 11745468561) (lf 11745468561)) (node (lf 8781650092566125297862) (lf 8265096203806836424750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983726) (lf 7674485120582419595272) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893319) (lf 13087801408) (lf 1153055656434892842) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 6715371534432717832222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 14228062292) (lf 974919) (lf 974919)) (node (lf 2089087) (lf 765690004797243404) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 5829855753602429288464) (lf 9003056046445689634876) (lf 303139)) (node (lf 1144019871287656622) (lf 7822347315643144585246) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8389369933) (lf 9371900865823608832078) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 1099005860212703244) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869319544422404) (lf 3391859) (lf 6936723459416915230756) (lf 79791760605869319544422404)) (node (lf 33538124849165) (lf 900799098364952592) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 11543740460) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 140752455090226) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938911367) (lf 1144021517937393688) (lf 8707691956389057855526) (lf 96217938911367)) (node (lf 100067571941522) (lf 7600878297068635340824) (lf 100067571941522) (lf 100067571941522)) (node (lf 5436448841) (lf 12214829110) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 8560036922513145774088) (lf 16846332147) (lf 16846332147))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 9003056040948131495986) (lf 84122774184073)) (node (lf 4362543129) (lf 774706005648179230) (lf 4362543129) (lf 4362543129)) (node (lf 1630359) (lf 7822338327135587500096) (lf 1630359) (lf 1630359)) (node (lf 9445881521099197104318) (lf 936838887815544844) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412490009117514285188) (lf 6420178585559972954128) (lf 1153035866970128452) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 7084333443002902364200) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 950340894362599432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522869) (lf 1153012773601722382) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597579) (lf 3490121) (lf 9002947934765865107470) (lf 1597579)) (node (lf 57727112241189) (lf 8264898028930557345808) (lf 1153055660595642472) (lf 57727112241189)) (node (lf 117111478853765) (lf 11275305000) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 116012436029452) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 3441023) (lf 8781451909986754379812) (lf 7379454317793297612932)) (node (lf 61027123585067) (lf 6346391613663047041048) (lf 61027123585067) (lf 61027123585067)) (node (lf 100344827939109294114897932) (lf 105564793733166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 1062965523690389572) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059465) (lf 11275624488) (lf 8707664936990316838954) (lf 114908697059465)) (node (lf 7852204053) (lf 9371810764144247308312) (lf 7852204053) (lf 7852204053)) (node (lf 1008921229322158224) (lf 1008906380411404342) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 7010609499510527197192) (lf 8523817079) (lf 8523817079))) (node (node (lf 12617728148) (lf 109962102538312) (lf 1153029269094957112) (lf 12617728148)) (node (lf 8389140541) (lf 112160789856286) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627771322520) (lf 918844283200045128) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3547567) (lf 1098971775351734284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 7231889370199221420052) (lf 11074084997)) (node (lf 11342749833) (lf 7379517363785671557136) (lf 11342749833) (lf 11342749833)) (node (lf 8486430125394151096454) (lf 8265060171711282511912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 950357388916310052) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 918841536031588368) (lf 9002857874867945439268) (lf 9887652990688889487364)) (node (lf 16040452239) (lf 7084306412609045069848) (lf 16040452239) (lf 16040452239)) (node (lf 100949364644900102929465414) (lf 900815591039369262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 140753864745076) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 1008901984982138926) (lf 8707718980185845383210) (lf 14295408787)) (node (lf 105015777091751) (lf 9371873814539030609944) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 13422788680) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 8781587002582412951560) (lf 2056315) (lf 2056315))) (node (node (lf 4362330137) (lf 116561319755860) (lf 1153025970828460092) (lf 4362330137)) (node (lf 11732417495893667069982) (lf 7600959365160463040542) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2056403) (lf 927853681746493516) (lf 2056403) (lf 2056403)) (node (lf 3293455) (lf 1044938474622779404) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 9002857866071852417044) (lf 11208417415)) (node (lf 783720904639398026) (lf 139647641436176) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 110514274869385) (lf 783720901215895596) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1044951123436044330) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723245044590043142) (lf 864780748853870616) (lf 1153055656032239652) (lf 81605370723245044590043142)) (node (lf 12953428137) (lf 6715398552731947221016) (lf 12953428137) (lf 12953428137)) (node (lf 8781650092016033906830) (lf 1008901982096457774) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976937) (lf 7674512142180183867400) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546503) (lf 13826023502) (lf 8781478939281100046386) (lf 10671546503)) (node (lf 1515577) (lf 7600815249972386922526) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 15033401440) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902398014) (lf 140747017928716) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368227) (lf 6715299469142098378768) (lf 1153051259596275772) (lf 1368227)) (node (lf 1581121) (lf 954849990474891294) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1144027563506499662) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 140753326931980) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 8560036937906308562980) (lf 92918464454791)) (node (lf 11068532865973856010252) (lf 8265060158517142978576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 900814491796176940) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 1062965522885083192) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7600770206283894702214) (lf 10940039198) (lf 7231970444888118886438) (lf 7600770206283894702214)) (node (lf 1089971177395601554) (lf 9371765728147973521432) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223433) (lf 7822284278442500816950) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 6936741458422261956616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007061) (lf 954870336271843392) (lf 1153055656971763762) (lf 119309428007061)) (node (lf 8120639513) (lf 7527055295275178770462) (lf 8120639513) (lf 8120639513)) (node (lf 6510288981) (lf 7822347334334842257472) (lf 6510288981) (lf 6510288981)) (node (lf 17249059040) (lf 140748494503948) (lf 17249059040) (lf 17249059040))) (node (node (lf 88858040197222780681601030) (lf 7379409277394614468624) (lf 1153049061109858372) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 783718702461075496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714764496) (lf 950363984107126792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277119) (lf 1153014972625010702) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p38384 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a990c155030d4c7e42a885711094c7644d8802a63705643958356a6331d043a846bd8bda1af298bc199036907ae01d81ea8fb716542f085468cdb01d43ed88890f4119ae336866b0af54c5634e86d6a6271cac3ba52b583be19b495a52df83be0e441a3857b0cda4b7a93ac61f0c4649d2988c8850f8f215c3e352b78c9e4ada987c665261b190433f530b84d21ad2984c6490d694c1e08680c0a60b190c33f53038c321c42980c61f0e214bfe32486baa5fb02cc2e452fb855e1a5c13052bb83c64aea97cc3e5035e074294ac69725294bde30f86b4a5eb1904979c665047619fa978c3fb074d4bbe0f183490cca08ec15a8210a533078c94c52ed8d220a4a975c68f054202ac12b52e9856e199411d929ea5cf03f402c857aa5cb04b417bc1e305ed4b8e055829904ad4b862ec8548a5bf018410952dd82924b6e2f081a4a5af02bc96b52d984960bb240ac84b10294b5e1588262a5ab4a6c3e852d3816e4b462da81a4a59f078c30882faa59b192438852cb8c861c42964c24b0d054b1e32d8678a58b0fc415d82eca58710e401252c18152031a95fc4010a66105217fc1e305fd4af60f186170c3e085c17fc01505fd4aee009801b042e186417f4edf8c863b7a95cc5950af54ade2a18718a56b018410a5259808a4962959c6910d691ebe44587aea563226c43d52af8fd61e5493e478b8f16001a3c8c7910f5e02fa951c65f25451e3e3c78006a55b193435a52ab8d3e1722914c4010c7614cc20b47c983ba48a23cfc79f0f914aa62e184b483f3077432381f8a54f07740fc52a58cca19fa217c403085d4a8e3b686d6a543197c34047e78fce2224407529f80b6084a94ec65103eb07740fa529b91121f6a94cc12d1dad217e0ee80470ca607e23efc65f0cfd1e563ca87de8f33182c3cc885e8f9f21a43e744d5880a017426a8667087d4a1e35992858d261a542e44f01833a1722106c62b004a083431580250e5a058c1ad41fb83ba194437c81fb001a0bea76fc6f90e211e360ee92848d1707743c6868b1e2a3c049438edea52f1f743f4c88b0fd13b2e11781dd055a4a5c0fb860d0c1e3b2a94bc0090016084c30b8262a52b0ab4130528f83ba002c0fd528d83ba07ea941cf0b0f5949fe0ee927e9e83100c023865308553cf61fa876d0f0d3cee20180470ca610b2799c1dd0c8e07d2785c8890fcd3c063c681dd25053b2e109801304c512e62b3835a896712e42da84b28f1b0774146828b05023cf47918ecb1e023cec3c68f330806194c0fc823d04823c549468edf1e163d04216928f25253d062a183191e814a4e2019293085d3c2e09683011e154a4e01285e32523121c25a528f802a10e40a4859d08f54a3678a83171e451ece42587b2a503165479fc5e10a913bd63d8881390f2204a3c6cecb006a0a3479e849705023c0405482691dea1e349404ef59e7a3b2c054868d03b63bd279dc0a90d1a076c1348027008e3ccc24b80c70f5a1e3477ac7e704b13b5e37c82fc8d1708f40ee928b1e664a340fa80431dbe3b2c013800d001610040ee860f0c2218b4323864d0ca23cec79e8f41092e14cc20b880f10261e343ca87db10b21ec43458f010de302a413a80c68d17098c14a82b305620ab479f8ed71dea1a2c32c804f03b2182c10386f106560bec785528d847a07ce0ee81f2a5170774023865303ed1f5643c87d4a5131a8405a8264a50f0c1418f8f0b1e824a1632886f905fa00340fd5283808607cc0fd823d0c22194478a8f41060e3c2c09682fca5031eb4063527f85ee0be4006861103f51af62ec85930bfd1ae635c860f0d7949f60ed804f0532080a082c5c50961040e0818013020949ee37c8714a4e749ec28084f724e549ee93d927309ce29c293dc4fd09e6366a93cc38306da0e1455d527783c649d60c982fc951b2a343868a96a4e349c490f527394fa13ac5374c7d809a196c1014bf397e619d463e5271a44a1b7c913526f83c64954012812d034149b633e82410c820a4a935c5610abe02b440ec0b10b911e76057869704cd1e6e43f8881100d1a1e3438b5d0ce62f122acc883110a1e6c3ce881d0f8e11642ac8174a4d3220c933c873103949962f685990a2e17fa931caa90ce22aca5b2c0e724b91a1e33a867116c91a16343860d0d0949862f685270b2615ea92fc5ed0a0e120c26c525d832206ca922c5ef2489386e34e86d89c33386470d857aa4b70bfc30f826688fb0664012447788fa158c23b52598806150c327842e8d37077432981fa8d331a6c34c85c8a4af1bd438852558326065401252538b3a062a928c84f249f224441b524d833202da925c1dd03be093a924c5f10af61d942e448318f3a20c2923c5ef086a120c28284d8a48b10d426e5243886a17b428584d8a48317b428885db0bf948fe1c78b648dbb1bf417e46db8d3a099a0c6c6dd0c2e1b6a0c1c18d0ace060a91ec0b304c948ee321867ca473100427f84f9082548de2c883730e6d48d637186e123a548ce0a19231830a061c0488390a45748ac9188be503862a42918c1c7039e2822915cbb71b22071453445a18b422edc6c881c1163516869158be5037e2d222a7c5230a9e168429c522f832206d2916d22d06ee0d94681522d96360d8457d522b839a071c5595229808607ea7bac12d05f53b9e0eb81ea9d933b9c019802d1d913b9e7ba80291dcd) (ReplayFast.packedGroup 6 0x105620084148823100420844178802105a29dc5230a7513062f384c08a73148c29c45358a4614d22fbc5e50bed1d7e2f4875e8ec317a43b0475d8bd21d72262c5e7098912fe2f384be8987179c26147f7901a1fda421c8571085207e42b881e800f21e400347a590f21e92422c88b10891e3e445878e9023222c40847d391161f4a412c87310491576440855c9093220443f47f591021fd2379c8910de5208e44888228fdf22443f745af913616ba400c80110cd205e40088168f7f212c3df47a990961ea23ffc8690ffd182e444860a8f1722243c547b791121eda379c8770de5182e42c860a908f2174305484590b6182a2d7c8490b5d1576422855c9087211c2ae479390861572003c793000d507e32d820583b208129bac5e526e95076130861f04be006c17e45458b2a177c2a2541b832250660aa81b48ec717a43b152378e4248da9b5c5ed26d54f4e2ce93d2a62f17cc98b47db8a4e1f6a914c03924514bae0ed92eaa5af078496b529f83be4a7a5b2c5f316c949762f9925c8f3b07843ce4ed783c63b5a36ec1e30db91b6e0f086da884f100c213442d880610b237fc52b0dfd48f60f0923c83ef07740fb421583be085210bc1df042d097e0f0825e8c0717b430145ff8bda17fa2fec5ed0bf9084e0ef82128423077c108420f83be083a2a6c5270a99151e29385468a97149c2a5448b880e122a214c403085110ae201842a89b317bc26c46058bda181221fc405087d099e0f0826684c30784130426583c20992131c1e104c5136e2f784da89af17bc26b44dd8bde137226fc5ef09bd1dee2f8877a8ee717c43b947778be21dda17ec1e305f90bee0f182fa85f3078c17c4f7583c63dd20dcc5f3037106ce2f981b2836b17cc0da47758be21dd23bcc5f10ef14fae2cc93eaa5d3077c974528983c24a22765c2811d9549062cc9240a82f009499a8153030950562ee86018bda16643004105820a502aa09c041096150461cd81a4a81f06440b083cd037717cc0dd522f8be648ba21bc4370af55036099940b8bc60682a04c0150291501e24184b4836f17cc0db5405a70e1cda9ffc5f127fd4d361e8934ca807186433f54018ba21d0438f93daa7ff05841e8922ea7fb17840a381a0a7f7156c0ba53f98af2061a9fbc5ef086a15ea9fac31f064e429209ec187031604f49c753478be64d1a9f5c5ed27d54fce44b882790ae209a9f8c83d112d4cae9958822a7df191c34053eda65a115241bc8370ab622443e1817481cf03840738024a7d7176c28885fea7d311dc23a86430cc619fa9f3c57708f54f6e2c493daa7cb1c8439b53e386aa1d429f0c5ed0f0218029efc5db27bb141c25753db911e1d429ecc87d0e654f5e3cd83e8a7ab13fc376531da63a0fa240dc88110354f4e0aa80930309226644d85e911321d7a9afc5f3086a14349af53d186e24f3e390873aa62717cc1e893128a6f148c29b53cd8bda18029e5c40b23fd4f262198458a78f1bbc9e2c87f110221ba9e1c40b08a91e5e003884b0f2d4f061168eeea77f060c9dec18502b20e429ddc475277315dc0c247c5a4ce1f129dbc73b0d8643b68768882907b215c41e53b58bda166c30053b380ba0402414c89b10514ec62f4871f27614d0e0f09342a75b0ee49d653b18d8a1bb43b18555a67e21aa19bc5550aa60cda2a2c5270a894ebe33b858d00da10cc2768458a1db1bb4438c87310e141e68769109062241e29d6c1fd066d1fce45088730fe5223e39b835586aa223a9d5d33110094ea69c98736a74f19c422c53a58aee15d41ab53a3890617229cac5d527294e86988873686ab224443e435386a615e41aa53958e821c7c29185830e0e4e529b6d36d0e654e7e0a181590b2e061a9cec5230e0e14e29cdc43d01394e662678102a69b16e42d8934ca72f024c92953958a7220dc41e889110ae21f444e88970e661d7436f874ca727493c43e5391a4aa06829c7c08900fa00929c6c71f264d4a062939280a7171d0499c53898bba06442f981550b3648bc30083ef03494cee3848750a563178499d47f98e6e4ac43fc534ba696060a9c3d33f10f54e162198841913621042ae53838be24d841e585790ee93cfe2938f3e901720344055381873604cc0d1537f914220be439882ea6fb1c2439b537b8ce248729bcc58d0ce21cea9a8c5e9077a4d429bbc191269d4dd62c384ff0bed4dce3328680a6e349540d2536f81e600929b6c55708b14b8629392e0a6d7176c28a85fea6d3047c0c553678646428a3fdc8810ff54d963549224a63b4c7444c53638be20f2c3ba85c703694d862f883cb245d1d163a387450c554d7e07784d8a6bb10c42bd45498a4e15222a2c4190a894d6e2f18509090612c29acc6410d6911fe23f84b6a6af149c2a2485590ae2152051c15f087215ea050c0a10012028a9aac65f26a7190434046cd8d9a1b4431553518d8a1d829a7c5f307864d360b081b4a69701f40449254a69306440d24b6582be2d929a3c19901c206ca3fec80d0ff94d161cf9318a64b4c9441b53438d2e098a9a0c84d267f226c44c533d8bd21c8c1d7875ea677050c0d153398bd21c8c1dd875ea66f1c8c1d79326a66b050409d8024a66710d423d53319122223a41cc8390ea22204449532f88b64cb641b932b91222062994c88110714c9e2f4874126321d7c447932591222272991c8371122)) (q (ReplayFast.packedGroup 6 0xee45d55575969a2fa40de8a94aae7002c00d8148aae32c34ab6c1c1174d55ae67c871f2ae11ce6ab68b0888931624ab544478a46111c41a883f249e21043cf887d02ea112439c557199e633c4ab7c70b2a89543621993ec8f830114217454fa70e1cea223c5230a9e14ec22381750f821e7c42088872a19111e2238451108221ec39c556d83822e8a9a0c763268217daab5c5830b222d02331c5d30a71118623684610af5198633186610af555a62e68538aacf4e4c29c556596ea070456c553f8a0a12c29b3d53f2aca4d9c8b65565861a0c44860553fa1be54fc8f155638e46226644c85f6aac32be45c981bd148d557e5d28b0b037a2962aaec71f0e422932aa2c5cd2915550eaa29542aab704b40a455598b06555e38585d32915551e2c185d32a8d14de2058536aaab4fc498c5541951e55045a25553837a2a0aaa8c1bd1499553e38494058e8250143af55478e42551aaa6c7372a974c7c2fb55498e3e1c8457f55478e16522aaa2d545156607145a45545839606f45f2554393da28240e08a90aa8306f45f0553f861245faa9ec1bd17bd54ee2f181a4914b358c5868d570baa1614a3b8d650bd233d40a78523249e1c8c3c98431109e20d499f9539032222942da85dd0bc635746a4875d0bee139435f84e109ae3542a9ccd5728ee20d499f8d6519ea4e2c5d348a59ac62c346ab85850baa1c34a3b9329112650443a847fd8ffa2292a9bc5cd0bed54d62c195338e0e1754a4555318e121c7c1c78b09246e21ec99f875f07720b64653552f9ab6160c38385d529161c8467c552d9abe4fac6a5552b8e161c2468d55298e161c245a25527a79a0fac2b381b4aa4b1124a7955238b8e16dc0d0552190fa4cc43a8839b0345547e04b838d02b2494a20fc41f028e1f6aa88d51108e5226644c884caa3b1c1c39b551b8016026a2d7c581289d123e24785aeaa331b143b155178d8a1bb2a8ac0af0049544e267851ea55b1a5c9565511808210baa87c4070b915236384948caa1b111439c550b881212c2a84c5790375541e38f8736aa0b0f243ba5503859e1b62a80c2b90db153fe1c386730e7953f60048214a9f7205c3ec54f98b3653aaa7bc6cf0d9618aaa7ac64b085553ce39083670e7153c60cc80f5036553be338858d0e3e17a424084330d8612fc416882f29a222842d5875ca9db10fc2bd54eb8bba4f32a74c8930e99513629a944d093d539e29a94e5a7261ccaa68c8491036157439d845902960d7ca6854e3821a1302a70c8431109537e2ae889ea9bb0c747bf54db8e12478a91dc643260648eaa6cc487096d535e37b8710a9ab055c04e54d386ce1cdaa68c0650315533e21a84d6a99b05640c554cb810653260ab8184a98f19cc1be873ca98b212440d93aca8f71aa4a3d8498a9870b2470d54c18126060aa5fc5650af20612a5ec5c5096952ee327842ca97310cc97d54b78b9a15fc27a840b286152d60758024a967011421654b18bc64d6c24194af885a192c25a40f7837603ce07980f7004952b62f19448a95701b433b936ca95302440c154a782aa4d1c5b29334a94b1c8ca1f54a38ca610baa50c15524b9527e2d981a2a93b15e40c5549b905e214aa4cc1550315525e0ab9416a92b1a4435b549388121c049ab54918aea137aa47c3d1036952361bf8736a65f102c2e9932f0a6d522e9d48538a9134fc43a65487897e4dfc3ae548581f24972a41c5dd034952069278538a8ff15e40da547d8bba16642ff547b8b5a1d32a3cc045034151de2ea8139284951d60b0872b07a20d5aa39c5c3096d51c639583d10ef551be3a094678e3e519aa36c58b027250aaa35c6c50ec151a63a0875ca8cf1b0c3ae4485890a18aa444c593111151963a094638e3e1d72a30c52308f611dc21884090f26493c29a545f807a026a22dc45b0d334cb429a44d38d32134c24553cf86e64f3aa2ec43509b1516e0208428a8b319c49b654578bba49920aec16302b951569288534a8a7178c9c85451837206dc2bc85c70ef5513e205853709325136412883aa89713149bf8760a86350c429b53ed8ba6102c9f68536a89306440d05447897e1b9c418c83110e94cae22a932b093104ae09581b2a88b17749c853a788664e9aa21c15b0049510638f943f8e821d7aa1ec6a90dd550ee2b3925ca873193c215543781960492a1ad3930a691c6624184d68e271c643088712a86717742ff542b8b9a1c2ca155431a49e213c2fb542f8c6a3b9aa16c5cd0e0e50ae2fb92510a7150a60c894278bc20682a12c70d0a71211e34c86d88f2f1e5c42354238e561dd2a10c64508554fd636f84bea7b708241ad53ada75a1cca34dc0470d354eb62ab8454a6a319c439e52fb890212fa978c04508554b8e36283b90ec54a5635284b4a52708241a9526d8d8612fa92dc74126a148ce00387b098fb1f5c3d980c8913700f402085469123058c445c0570af522262ec85fc82bb0574012488189ce1aa424c84bf1052208243fc045252521e69368684827b165c09e48778b2e48ca439c5d127b515662c7855890d31c8c9d6486783c6496a42ec32527e907ae31f81ea814717cc051485b83be4a5242cc1e125f5215e0ec92e290970a3c978480d844a31f20ffc1d903fd080e0ec8202840f0764103420183b2080212bc1db04ad09560ed825484b3076c12c425b83b6096a209c4010825) (q (ReplayFast.packedGroup 6 0x65c073447da4aa4b6a073c0e701d3065c0dc81b702be11f2071c0e301d20092045c1950326022c03f8024833f067c2dc81a88f3f159c2bb84788e7310f407584d8866b229439c870b0fee04e4a96838f088e11242e68539249e21f419a8389246e112438585cd027214e441f879f06be070492787f902ea019443e8b87245e159c2bb946d0e7a1384337845308f633aa3fcc14b029e48bc5c347f7aa5a1ce4452838f088e11241c4835f0b9a1c2c57787210e6e21f4442924f10aa14d42fb840909f213bc2818b05160e4d6c4f04715954a07144f0433587e60ea439c88a5071e111c22487f707120d7ca0083352a922c44aa78b0e866b0e243fb84472a5a22941c784490e720fac1f9940107520f2c19a8aee8bcb187c38a43358e160d7c3908aa52a8a1c842e6870b0a4617941af8151038a27843fc833506160c3cab688411d761734385835f27ca221442a95a1218209148ec55a1881219bc2228b03012a11dc27085f6aadb1c84385956c8ff31c8438587f8aadb21ec39b54018e1604e438990708e7354b41c787f72802568439c5401aa5a0e3c39c87f7114a3564384952d07f20d7c1cd9401032256946ad48a5914a355a0cbc19702b606d2452d52d0fee0e3c6b1870d0e262c3409c956d032222940cf55a7861a0cd2a96c4472a5a3572ad2d385034154b6223952d1aa9568ea7d8412aa5b111c1c48cf30e42568c09c844706be54b46af55a3871e111c58555a18322067aacfc73706aa1d52acdc191034556663d48864ab2f133c28e55918902130aac3c5c30eed510e0af9442a4db13dc240843324d94fd627b848127ea513aab7c0ed036d33d62ed8cf4aa731ae491255278a1e180aa92c5830b1a2c8a9b1c77d26c5375e16f86b899bb375c3638cdca9c30f1c07681b8a6c74e149e685650ace4d8aa3fd4e10e754ea62cc851708f54e162dc85b7079651fc1e58774a6a3179c9c24d4f8b32145c3024cf58a2a180a421c0fb036d111e1c787f7088e33d46a788429d774ea429a4d4fa6a217741af8d4f0b06148c390870b2a4a549c55285eb02a21cdc43d887d267e2104927938b16221df4301860116063aec2198507160d549e39081392a6954965d4950d961e53ce0de8a5c9a9f17741af92651a9e549275dc5d528ee14d4581840b1609353e27085150a1e160c6a78d4b1a7e2c3c6a98671027254326a7c7210baa1c2c2c195350e6e04e443e8b03160a208c998840b28f5210e2238cf50e421fdc9a885dd071e549c932871317462c2469c8d590bd605442c886710e1253cc43d8885267e4e2c6ad877d0c063aec28788430866353aa93c7f726a22e8c1c795a1161133d667a8d56aa4b180c1fc81a899eb0e3c1c487f726a21c4c586858519ea54943868d62aa4b2c3409c907099eb1df4a9244478712111c67a5525aa72358a223c7f726a20e242238cf0a89b17740d053518bba06440d183f92a4d33be2e9840b2899111e38585830bba0e3c1c4835f170e17ac6778afd027205340de8a4b24ca343422386710aae348c3be860309c214549f68d1099df1c2c2c185dd071e0e241af8aef28ee493c0de887d147649949a88cea914b0fe483847f7914a56441c487f7170e0e241c787f719e6070457747f7871e1fdcac8813306be33bca928d5503822c22a92c38f2b0e0d7cac94cef889233bc5d14e078396282a677c7212b2655bc5f348a5ab221fdc4528713071204cc1af85dd0efa180c30093cd09c215f4acb8e070a2a143c67787212a4a54d45d155258e421c242f581512b263aec39b887b1a724e146a74cef99d633c4676959919dd381e3fb9597114a1df41c785dd279a15f430095910e2650241c4813328be54945c3870906be1c845ce8aa5174627ec0a7844700d6381aa92c5dd114a1df430087f72b2e4f342be838902660d7ca92959b2b3e56860de8a56ab3f1c840a685eb0e12111c0de8a50ab3706f451d5525871e0e2457785eb02a20e3ca0485dd114a1df4300945f0fee565c38493cd0afa1c4c0998f530e421c245848b030a46175429c8835249e210443e9524ab2f22943be838f0bba4f342be86012b221fdc1c4813306be565c5d48b0f2b3656760de8a4aab37566c0de8a8eab371c840a685eb0e16111c0de8a78ab2f22943be838f0bba4f342be860309c21804ac887f7071204cc1af85150a1e566c587959717a62f1c5f0959917b5566e68d8d0d1a22345caccc6712a19565e0a685eb02661c8469f8d590e16111aacac1070a1e03f2ac9c7212a694e0e9c185b726915646452956b87fa4e0c2db956aab1f0b2412f558d8faa1ec2ac5d52d0e4233caab5c3f7269154c63908cf0aa5f351c3578c72aa5b54d46aa47f78266358c6ab85d5071e2c342c2870d0a724ca4449883f0fee1c4c1af82df18ea0e8c19483f71f8a09ec3aa48a5871e0e24a968d631aca1d04452552daad617d41c4838f02660d7ca978d590b06348c67b8d67161e053c38585e92916111c2e9952d1a7d348e390871f1a4554be099838906be54c4a9755898ace4f32a98c35f02661c7ca9a83892a6233c2ab5c389071e04cc1af84492ad61c84ac4952f2a6654c63a09530ab131124ab587211ab255bc6af5587961e07046af540980125022ac2c0432b0719449465581aafa55fe64b83bd170d55f6abb83bb16f555ee36291eeaaf319c49d85577876e) (ReplayFast.packedGroup 6 0x48929bdc6a908164dec4df569188064812b47c40b0d5e3f32b45cf9b21255a262ed93ccacff100c31286130b2e59ee3889356aa0b186c31086d5003e06ac00c80ff0c2619f4b3d54df8e921722474c6130c421ad435986a50806101c30d83a50bc6067c0d284b10b8e59fc28a93eb0a0e23a43be93cd0aca5412474c01f0356006407f86130c3619f409984030c421b54a6f88e92bae5a24b3dc9cf13aa26ec4d088cb0ce259eab44c6130c3619f42f596932d2225ccb4796892d1619c44df5693932e26949ca899cad2316042c689bead1f186c31086d512e6007c0d5801901fe17acb47967b13724e544db568f91924e5446154df8c36188436a86130cfa17ac0a681bd1196233c46488bd11821b0c2c8871f0ce251bc2198eaf29bd5a363839488acff188430986b30bc61ad41d282e3033e04cc20188f72bae59fc4b3568b8e1a5222b44c74112dd5a1e2018407096d5a1604b9674ad0703c436b84d6ad03144c258567f8806101c0e288c31192160ca1584e109f212c445f567da08a414c1819038acf31b5c26f5677847e07da47bd679118e06f447648e98c36188436a801f0356006407f86130cfa23dc454967711d259ee36180cf204559e60e081c511515416a828772acef23c433888e4abab173caea5675880610142ce8478a11f1e7c9294f97a11e3e5ab39c1e5212609e47cd56718be214a420296698e5659a2b37d66f09ca13d44c9566f934e13a44c855d78b2e575ab36c403080a024c2ce8474acd717842a3566982b215ea8c4c1c111e145a60b0835aa2bf0a1435b509fa13e457c85683092311457e18183012179427e84f915f062a45a2b33c9b5134a102c4e2566581ca122426c4693abd61acc3498772a7eb4fb441a882927e9598e2bf85f6a9131754a448538a87b13f4a1e56618bb2151ab2fc54308591d3e3a785a70ea9597635586eaa85b1624a16558f815e563a64ac3bb18c1322e6458c94ac6f07144f14c8b8d86322aac0c1c5144d2d7e3618b5eaaef17c42f995812c6e55dc67c565b8cca08bc32381f70012084ab2ccd931772070458e5657885a12c2351c6a30c5520360ec880cacab015404c56538c2e098a74bc1cd153938662b785710ae6158474b8e189cd339a41368e28aca31994108564f8c8e091cb26c03f03ed592e03a96498f521f5ab23c6170d6d3a5e13d8e96ac8b4a0c97556439766102c5d65641815258fe3468256ac7b1b0c66a563b8cd20842b1cc05b041d58de2f89581195d58d601e809cac670154109563180aa083ab17c665042558b6085804b00e158ae1da83af170d58a6ac680beac4f1ecc05f562587762e6ab11c1af01ad58860269612ac3f19a4109561d853a02ac12b561b809a0812b0cc68f04ad585e02782a72c2558560b88070ac27197410155818be217ccac05611809e196c101560fac1e2d8c54e81cb13e5583eb0781c1038a2762b07cac7037a287ab06c669253d582e18b831b217d5826861831d23d1581e01a84131dea0302b02c02d1dcd580e030805b09b1580634b828525ad540e3488669099e540aaffc0331dcd57f62348f40abf701d4afcc8170f5557de1e3956eabeb166c9b555f38d921d82af8c43309d213024d4c9ab13520092af7c59b030d56ae2bc87730eea19a41668351042d541631095ab2a0a1b526cdc4f91b3557b627384eb1b39366e27784ff1b3557ae34886b2a49b03d492655e988d61914020842c99df160467755e78b0e13a42fb55e58ba217daaf1c161078606e2451c58d0ce253122a8c8a1114620bc42a84bf0aa217daaf0c597011205140c255df8286509aaeec0410c8a11ac21555db8ce619c46194abb86fa0d9c1bf8abaa7cb1c7c9f255d98566098aaebc1430a8d3bde77b90a920fe08847744ef7abae086c1138ef6abaf3c5c10e90f4aba321c442950879a3207f466c4f8f989630f46048c4906ce57525f9cbf10ce62fca04fc03d013d3db67b69087223a09dc7c7508784d609b47d24f6da10e426c1388f6ca11f423c85b826d1f79423e138826b1eed3e5e8998f9704ee423a849d0932ba23e4c1378f70aba309d4ae850939f8242ec13691369f373e6c138827721253e6e7cd826b1ef557562c484f92a99574eae995d5227e09c47e555d584e609f47ca55d3a37644bc13a8fb89337271c338899aaabf3f1c136913c8e2b557c38a81cb038227eaae8c27b2115573e19a8394ab9b0c4483855cb8566447aaa5d54b0e75447e34e8260811b02340418024a13b08fc0f94fa7a23e4274137826d1f4d427684e82751ed9447e88f908704f63e3aae4c1c5174d411682295c921420c7c81955c9863a0c6c8255045a2c241141939098ab8f19340fa55c58bb2164c9e655c3961a1c2458755c18a0613e44f355bf8ea60e6c9a447458eee1de43948744ab7b173c2fb55bb8c2a56e63138710ab6f184c3128710ab6b0f2c07355b38b9e13e42fb55b18b9e13d42fb55af81f203d401255ad8086011c2a355ab8c36188436c55a98c1e1b62ad2c2170e5219a43bd55a18bc24d5aa96c5d72a5955b62d684beaa9306e42e2857709bd54b63a086a90b26176435e84e1090251bc44e882326621264a49874ca6df065ca14922f032206dc0a3815f26dd51b6388864f0a8d50063a093e58e6e4e1c3ae48a5891200923fcc6170cf906a62f0814703511fde2f0934881cf)))) (q (q (ReplayFast.packedGroup 6 0x1deab64c4470b2e50e4b4d54978ace525ab63cfe506223ea2b62d19f2362125c7db56c38abe15b40c353f98aca4fe2b60c6150c3a1f04b6053bd8b3a024c9de94c0ad8319fc3cf4f319e6247ac11590c8ad7f065424480b6ad7b078c0ef8358ad7715ac29582fd06b14ee62b193b8ad73024c4909674ad6f11ec23a96b58c8a10bab59c59d030a061c04b839088bf117c8fc56b18326078c17d862524a94ede2ce8447028611a40c2445f8b3a111c0a1845f03092a1e27e84f909ce2a1a34cc71f276d01ee34c845480f301e4000807a8e6b1cd42a9873cad5f13dc338932ead5b1c7c2eb8709073e4c9ab55c71f0d861d8c9bf9590ad4b174c2c196a4a7031c1c9c056a98e16160c876c67321da531ab53d6a31a723564384839f2d215a8e1bc85830ba61c2cb5196a58ce2102ca1ad4350e795a8e38585d30b060de469f86a9073e567c3908ceaabc3111cb4d95e1287102460ac8091071a062ab46c5832d194f6e1e7872b02b20e349ed56a19232246c012569f82ae02140c24ebb8b1a174c205870b1d755a7652881c317395a6e0a18f3eab1306dc0dc85b92b11179630785e49353175c2c485f7109e4cc4383942d026626a2b4cc50d28b95a5e395872505f55a4635496910e9d4e062c1959f270254d2b4ac5990a1617fab49c5d7081647caaabc5910272555ab48c4f7112a21c435496838ce21bbab3dcab5038627bab33d3f10a69598e2b185feacc3152490c870108121cf49348454acbf297c1d78a3aac4b05841e6922eac171b0c27386eaabef276c0e18a9eabdb143c2ff85630ace13642e281b2abb3174c29b55d78ce619c456055abab56070c0e389eaab572ac40e789d6a8031c7ca0054ff8b2253faa15c58928554cbe2c0932ea7db16049f6515f8d2e457aabfc3af2c4955f627795eca5c71c8c971556f863e582a9e7d57f0eae55f2379c591279d149629286f2aa4f1774a9355638b9a598aa92c64f2cbd4cf63a0933caa0b197c986548f80be56aaa3bc69d2bb14936244924ca13b00fc84e53df8b2254929eec161291d4f2e2c2947683d7075c0f5485b850a216a42cc28510b14ae637d861f0c321b6437e877aa44317a49ca52198b265982452c38b02b257ba3b0c6c32ada1d823afc71f0ebd10f626e84db087a2292906d37509fe214c901c8710ddd47e629392b8a3e71c1c75d502f89d210cc25f44d38b9202c4269488f8e3e223c98c502980ae117c21f48818902175c440501f82aa062c9a3938e9d5f100c31286130bc259ea4e9c1912add26e60c895f6936f26dc4dc8319064642aa4dcd18723ba0c7485d445b85c626d422d4933926224cc35689b2936f46bc86d831523b9248630d86130cfd1d5638587091385116e4b5875503060194a5494c10806111c4b7896312ba256c4908709136e26e427b840b0cee116a4e2c19b212526ee0488680936b188430986b513211d564da896f0266100c22383a312c626dc4dc870d0a724ca444987550d4a1abc4c8895c937317342ea89c92bea1774a7c89b324ca1df48f948398e1a20e24dbc57f0b0616044e38473133920e641c8538936b0b8c49749a98bae1d544d3c39b033d24c635486ab126126462f19686929319f44cd921a91871c3446148cf8afe558a460c89d0dab4cc43a644478bc2575a0b3c6250c261c444a4816711d2188430d85dd1322269c22386a90c021df436a89a9119223044678709244126a63be801f0356006407f89b50e1226e44e980cf135126d681581af07ea47b24d3c01f02ce06ac00c894901fe100c90086210c36273c46589c3137606f406788f529f21df44ea86d50d861c2c81749919292059c4c888cb136606f49f588f52a0a1df4a7c49918bba007c0b381ab0032252407f86210c3626dc384899127d618044d388bf0efa033c4da86d50d8640ba4dbc5dd11d2100c20384b7136126a63619028932317740b3894911d2100c2038709096e007c0d5801901fe146c93989a7117e033c80f494991d22644309861b129219f42019201088e273c4d089c30ce2102c38591fc9327100c20393de932317744ae8403080e4f72223c403240223a43548447133a26fc205870d2405111e3848446929316642859432888f184c30d867d0d52175c24684032402059c47485eb244a486c901877d0ce219ccb3388bd2d26248c3a081bd0266111c3a688e52bde22340ac933f271625220b3c8e913521df430d8621134a1b549e5861308e619f42f59691132626c44c889b5134e19c438f858d09d61b0c219946f1d5e483444f85fb103653442ae93c902ce239a4c9c61b0c421b54309867d08061aa44c995b7240226fc4cb89c5136e19c48fc52018b2617649ab51f98d8648624c9c6250c2614bc3878992934b101c31084050c36143cb4184d893271aa4309861b0cfa100c31086d51326102c8fc92010ce2274c36189b8932726744d289930e0e48863619220ad2311cc8fd89b323e6270a9e5c403080e176c28a84aea3f7100c31286130b261764b3d44738806101430d86130b32145c2398475012a19fa8f9c9d5139e100c310861b0c2619f44d084f7081619c48f9850f13761b5436191fa9353100c312861b0c26571467a8d4f0e1e19f44d489cf138626cc4d0937b8ce24f2a4d4c0110046007c00c937b136226a44c886710e0e487a9bdc6a92d224dec4cb899d0e0e) (ReplayFast.packedGroup 6 0x5e548cc5797885201140cf579582da05c4b57579380da3d2abc8c60f0c2e19fabc7c043254d5e362388684af17010cba057898c1e18443a45781825a0bf2bb5c71f0ebe19cc2a7550d831e5434a2753a18b224e84bad5767841e084402f866aaec7313c91d9200aa1b5434ae283fb0bc2123417282e305ba06a435c819f034a06540f9825f18ee1ab47cd89c4ad57033cb55575f88d2226c215575b8b2205340ba5757816a099ab9fc43923f15cee94485c8a04b47a40d79024ae13576c90f568b8d2e099224fc3a50d71126e24d85a5093d3b86770975aa89f063c6af5421877633c2803c673186140162e381a49baf480c44a4c4f88ce50820c7c709031d112632987c8831f5d5c0c784490e26375c2ee8c4f0efa18043429709243e19c433995d705c606f450b4c4f8bae04cc354900506be5a2c3898dd7091a5d9c80394570d724f7c342944f189e486ab45c5eb0e3e1d049ca973f0b222c22803c2e32ecd40163898dd70d5204cc8029225235e1df42f59006a00b12343898dd702661ae4b45877d20095a2e2ee8601236a0b8c34280a1243e3d4c0b895d6a00b123435c86a90bae4012627d68d0ce6313a802c2d505c64014bb35007a00e4e5458483871831375e3548133066a1c4c6eb9225235e1df435485d7200e0b648025007aece515c9ef90069baf12346eb539d8b064e72803d007289f1aa42eb85ad1ab6350427b944ea00f1aa42eb968d0e9a36c45a38897112605c440f884926d940162f5939511820ef46534449831e5d5c09985d7200a11246aa8b0b18364e749c994fea00b0b94baf418faeae4014ae283fd031d132651181bd1599123e26485c8831f5714354973b07f6401c0c7920110be26da0c7d0070bc2051cae2877d2e760fecb9b93010d52063cb6b82d504ce0a4a0c7c48d24b2175c2f5968b0e8206943a6818f111a5d8c24750078bc2051cae2877d2ed61aa42eb81ab091a1ae473e92010c9610acb4a83f505aa040c80397812f15401e8c981af200d5d8e1be837f15791a5632586950d655ceebb1976b2b8a1df42f086a90bae1234bc48dd72f1a06ac8f682d9035e40ac08196952e755e263be9788af1b0ea44609766af170dfc588568ba60256140d2819504ca5a2c63c5789a602123473e82df05b25614130968b18ba2b4463c86c50b220dfca005781918254b41de8ca4aed7123435485e1028e5714a2b978705ca0fecb9d94570d0a4c04b9b82e3034a0654132968b17e22fcc1be91a6ae7748047a089b6a00b5d7c802835f2eae0b94171813318365cec63950058d52123480297812ed65e246eb9224af135d5c2468e7d0d524014bc0975f05c6561494c90dd060645eabc0d1b11cfa46d2802d75f200a0b94bb5536d8b1a19c427b936ca00b5d7cbab86a9091a5e042ca82e5200a46bcbc3c2e30d714016354848d24b239f41fa9005024204749f457818d5212341729780af0b190433e97838c2e1acabc0d5db0d0a46ac73e91a6ae131a1490f848d0d725c245f9577f80860522b45c6af2d151bde37b8748a603183c980577d819e130273ed75d2599123e8cd8e7d091e3ecabbdca5f077628eabbcc051013123063a088c0aeef19c458157758e1246baa11c77d078a508abb9c7210e3e3042bb8c74118415dbe8d390ab04563c62770c16d02e23b82802d191035e4012bb6c28d0d715dae1bf837d158d54e61d287092a715da6bae9730aecf2c44bb2c1bd14bd5d8e1fd95c4869b0d341a5857a91832304a2057618ac21722bafc1ab0e295d76308861f0d655d6e828816b1e315d5e24697250d721aa4ba7906f033e1aa4bab975987ee46c2babc709060a0c6c912917b0f1a4372baac3f9033d5d4e1d197518b1a567aba7c3fb033d5d36395974baa461deaba4c5830b1a36aaba3c1e706fa42ba2a8c48109ca1b242a88762ae8b07cc9b357438d2e0982ba0c64d25195cfeb6f8736ae770e8cb9d9738a96b0394a5a573d8e125ce4568573b83ce224c3fa8328ae731abc1d1874eae6f1944953573585fa4d9ab99cd61077a32a2aa7c71f2a9d5c0e9409702ae631924387572f8e1246d2b96c5e10b915cae0de8a92ae530e8c639555786fe555ab93c5e128db51b479f5725874a067ab8dc5890b9e5c6aa83c8492a0d5c8e09c870b0cc512e62b284b8ae430714b9056d5adaa452ab90c1c113bd5c7e0e281cb15455c76a5393d2ae371c2ca2a571981de4972b8bc3cb01de06dab8ad51f27795c4e3a088988f83192c3e05711ae0a54d2b32c4352cc9534e39094d2ae1f015404e545589ea102ca2a85f6ae1b136c26f84350a415c2e0f390baae131abc91257078286067ab82c133033d5c0e7a0854cae031384b5b56ff8b2e5a6ab7ec70b0a710206040847aadf7050cb6496f991360612b7bc39f0e125b9c1aa8734adeb1c1cb5256f38ce219cc50b4cf9875a33e2b15d62b17554cee1cf933aa7570fa49d5874eade31b1cac888310dd55bbe27e86c72b2220c4a1e55918d8e5642b76c009001603f2999c5990a164ccab75d3c70e755ba609f814700495b9e38496e58d521d3ab71c71f0bae1d0438486a92dc31cccb6fc3550e995b760de8bacadb71c243858d8cadb32ee458e81bd14d55b5e0ca81a4adab44a43989150ada71014294857aada31ab437556cf96022e6c0de8a4ea86b160ca1a56cd8c82591ab65c2b9056a)) (q (ReplayFast.packedGroup 6 0x5f92bfdc5830ba614d29e3d3c70e7910de3968436aff3531c33993c6afef1c1c9d657f5881619c49d657f38c96109a9d6c58d27595fc61bc919283df07bc52c550d8b3a050c20f969f2a195fbea638c1aaa1b111c201950c83df07bcbf256f58e42567a0f7d7d903de04cc0a18de31aaa357c2e985830a724ca44499231873e5b9a0f7d7d9031e1234b7a859d0126530486493bd2e2a48c46f1871303db1e240a9907105ee45fc185830f23c6437c1d3824503de07b4217879eadeb063cbec848d2fda0de46aa8d3b2dea357abf6c5e10b2e5784b648159113606a40c197eb874e0b841c857e987360fa2bf3c38d2951543692a95dea2e30564b7d50c9888e17842cb81432d3659fc327950c8f9b01e43d287cca0c745c4831830f2191378e384870b1bc55f960c78d2ca9cf160ca7357d9831e5f6498157e38f2a1ec29f6c43327d94f0e27b93c28bfb166428585fca75b14d441d924f24ce21f49d657d9afb23cfc58757d9afae070cbec57e18ce61cd2becd7d91e7e515c4f057df876a5102becd7d71e7e1aa458195c30ce25f64beec39f0e9d599eb33874eafb7571458b57d989ee375abebcf3f16015f5633886f2afa71aa43568a2eafa3183436c57cf8b264b82be6c599086a142c23a52c3880a4b0abe5ca1d0e0e2882be4c71f26f914de2e986710a6e4fb4927855710fa4de2be3c13324315f162ee93e0aa23004c005801d2ae65112999c50b086a1664a889332af87092c1cc57c18f5e1e8aa49c84910361cf4a4984549e7f06fc79f57bf88163562bdec72b079e1deabddc6712ded5ee63849738af6f10ccb3057b58e561dca79fcf3f1a615b3e204870124013cfe0d596cf0d523cfabb1c50f0d793cfe79f837f28ae511e69596f51a493cfe2c8837f091a1774a2b85931e7e1af428784e12f6a0e6c0d497631a4a34a433884810866511c8d386c707320b6c64f57b58e121d3c44988490e7a5ece3388d249e7f39f49ab8f3f2f630114a7a57ad827220e2bd5c7812b895e963a08d32af071c841b68736ae7f19c4b7556e38c8219f259cc4e716715b06406804d0cd95abe3838750ac131e243ba55958a1a4912a10c67109ee1bb2a0bc4e701aa56429e2c6db2eae06542e453918e6a4f143735303831e34b4745c1bf1615356e30693028fb716543ed9281083a3abc38886270dea107ca13819524aa31fe0ae973e9863462c19090ae8cf706fc6c9418f831e4e44a7c83fd2dc617742cd85ff09c253e43be85ed0356123433d97ad0276050c0a092e50e2630c49329695282e05dc042846308e2322c1fd83f51d16356cb6b82d5004a03fc0c681dd136e31fcbd2909e9ab71c4c6ad5417891a53e433d859b2f5a30c40c581432d820fec0a0859b0316055c2ee81672dae505a745d595034a17042bd4c318bd653e43be97ad028604cc33d96e3284205041fd85dd0b364b94b6b8c310bda05dc342813b1d155656bae872f272b1834bc14e8b99161c4c9ca81dd254e0094306861100ae1cbc2bd8e8b1d620c6473d5421a9f21df433d97ad028605041fd86852dc64b9409985dd0b36062c0ab96d7284217ac6188713272950860ee92a70c26505a9cad39522ee475c18490d49ab707ccbd54c7f8e16508233dd6e329f21df4bd696090cf60b7c04b8065026612349bd87130d720fd411f824d18fd322e30d86250e5e5b4a63fc9b71ab61ab435496af18fd19eeb0496e32f5a4b940a0848d26f617742cd94f90efa06ac0c595952d2a5ec433d82df1915537e3128621080e537a645c713251a0b640c6848d0d7226dc84f86ad0d52322abd8c1570282492cb3a9370ab2b166c0c5815702821774aca96ab26e25ebe30a861d0cf95aae309861b0cf95656925859b0316055c0a094f90efa17742ff82e505b2565428d560987f653e2244c40709124cd26adcd391ab619c4b0454219ab65aac354870923d9356ea108d5aaf5b5d3ca7c57a58dbe4092b71c8a502760e2c9cf871302b2166c0c585dd29f212341fd96e307ea5e5402a97a50d724274bd5c9b72f531aa4bd3c6ad18ed5e960ef96d705aa4cd430d8212af4706542e081592d7a5b4c4489334adc7166ca7c88a5027605641c596e3031556560d2819524aa5654b3c56e387ea08e4bca56798c36101431084072cf14e563858d390b1a5b8a618c6710ce630c461b939518715b8e6ac96e31ab55e8630a861d0cfd5826b04918eaf3f160ca455391a722357abcec0bd1fb95e6e0ac835aaa730a1435c53918d524e442eb9539091a1c24389819f02665e6c16f8d550b064e749278c1b10fa531abcdc6b92e524772bccc05101f954e69c8871307f6357c24686a92a715e561ad83530e4e0bf29c8c18f2e0e063c1fb84470b2e5a6c32785e12cfe050c0c181870082055c9c8550d883e5a7c9c8c5e12721513e0a185e12cfe4e46388862727214dee0a18447071e060c04b80412d91063e0c7950d289e4dec58756f1837a5bca9bdd37b29e5528e02394a2ad572a3c6f596ab1ba94deea2b82e50d0a0b7417185dd091a1ae4bcc97972f36180ca9384e1034a065412f979507e2356463b937b0d5a574c6608da9035e5bc2bcac6852d8a0e1c6269795186d5e6e246945705ca0b8cbcc97970d721a141fe8d592f2a30dc63f8673070e1ab48d35799891a1ae434283f707f60dfc8d691b10d5a2fcabcac6710816) (q (ReplayFast.packedGroup 6 0x160c2ea8671086650d439a840f081a21ec43e88831052493c9989267273a5cfc3a7933b279204dc26084bf0d4e1d0c02580d30d821e5abfdc58d0ce25dde219852328fd5c2633886ab0e6a4fa61aa874ea737168c2cd845f06f2070c35e85d909c24e6c9f595f50a0e4d742c68671028659842198a54a737070c20e8a530bb20f7c93294472d920e440d4929185c20e9a2d1c45f073e1c241bc81bf038610741ef83930b461c4c8c583a7160a4facc0382e113c127a68f9844328fd168e0df841d160a1af427085d90b260de40df81c30bd64fac28a850713be27944f4872102a21634338843325c251fc44985ab0b464cea3edd3d70e69130e049847688bf130c395839f0e120de40df81c7038617c420e83df03561e243ed845f0e263af48f191b5074e2c2c0ac838d252a16749fb857b087229642f180930a26049416b828f2522041a94ac6852e11117e20e84c30fb61cac1cf870906f2071c2f8852714e205642cb857b252a4e7c0a1844708be60141c6818508464e6a94ac59702b2024494a85450832024c28993e8a52b165c2ef95db0e6a21f4c0293310906142494a874e94e306fc0e38b0a8fb7071c6a344c3b0061c4c3ed85db27d60e7c384837903865ddc2cd95f50bfe1384283980907625fec9d58803100a201c414933110925cfc39a86710dbe29c406a84c2b013070c51981590e561c241bc81c30be20f3c9ed86852de61cd48f48eb110f621f40d7857b10524cc452a84312e7e1302bbbc7db27d60e7c3848379037e6024bfd880710925ddc39a5809b0061c4c3ed93eb0e120de40df81c307be601c57082db13c1601e1cc95d70d0a46aac01c7db0e561af42c985150a0e600c0ac9261300b5bfc0a184471ab640a40c25803837e070c4f047db838610743ed9805073e1c241bc81bf03862c142cd97fb100e212439a97ff0ce2024453747db8fb61c4c0e1841d30066016a2b8a52b00706fc5828709194660062cd83cf27b61a140e18a531a6a177433885ff02424092bffc6730ce230b23edc1bf038617c420e85930bb21f6c8b88b04aff70ec41f447db8d7a145c3ed89e6aff30544a3f56638bb6141cb318718afeb141c2ff57d98a2e1af2be3c421240131fe20f8c7f2dd15cfe2d685a526755a9e2e8954d8b125532876c58d0bd62a3c5258a8b0a461c840a890ecad4b1bb441884c4ad47092c342569da88a055c93047db82861f6ab48c86f0dd9132e265857aa997175c3a985ad0931524e20497c6a9030eb49d552e18ce2163442494930aae4de220ec1c7083933ee27b941083df20ac0999480831f5f640f7859b19f6050c22385dd0bfe4b843808409083a13840c794cb033e0e6c6988d252dce228c44954cb8b36050c24684470bba17fc970864f2ebe100c20f859b030a055cb4e4cfb883a33ec0c78d2a943b0df4bf0441d86f207bcbec859b031e287420e94cb02864b840cf870107360e9c17081c326ba5a4452e54cb883a33ec69c86712dee35629b6c58d2e7d107650e97d903de166c2ee936d083e111c0a192e12cfe1074a65969d8e22522e3139444a6db07bc2ee926519f64db2539c39f2755287653997d9031e12341c88a1d2d4e511e22396c9028601040c14a1d831e29cc1c897d903de166c2ee85ff24ca2874223814308d2060a9b6c1c314ad29ce1bc848d03de1774bec859b02b24db4b7d8cfb0386511c0488a8f2f7629caa23d36d2fb207bc2cd85dd091a0564b7d8cfb1ab25bdc803c671200d4f1e9989230a6db0de4bec81ef0b3617742ff8159276e547c9328a1d99f6070c50e8a8f0ce65bda9aec1ab2d3940061dd8ce899f733ecbec81ef29f2063c3c04c238ce619c46114da988165fea67dcda9200207bcbec852f0b3617742ff84e10bda063cb6d936d26ba50449e3851706ce33ea9e3c36714794d761af852f2db6174c2c181590e564d729b6c18f0a5e07bcbec8da92db640042cd85dd0bfe138452785172822511c6b84da98e1636a2876c43328fd36a61bc8da92d4643b43548da9200207bc2e985830bba499451d8721073e567a876d7d903de166c2ee85ff1b52400452e85172d4536a6385872b03de5f640ac90010ba6160c2cd85dd0bda36a435490ed06be061c0c581332f4614e4994889326d943b6bec81ef0b3617742ff84e1282240046d486a90b0643b49e38c15012229429e3d7d903de166c2ee85ff09c2160c8008da90d5243b4932951f142543b633993c69b5314bc389859b0bfe1384a0890ed14f2143c0488da90d0a30dc33996a90d8e048466083cf204943b69328a5ca00314bc0c781c32db6400487681c3031e0d9c67454118ba65fd29c0c3671a09400687681c30a5e1c4ca0886a90212174c2c1852f03de1774bec859b031e06ac67494470e425a54a4593812b3e34a4099819503260c2c067969f01fe0bdc80054118386063c69850ed838607bcbec85d30b0614bc2cd85dd0bda063c0ac872b2db643b41af935d830e062c09980652f4614e441d924f2652499c43e889326ba1aa49b6d4110e9d4d761be936d1856547c6b850ed831e14bc0f797d903865b6c2cd85dd0bfe138487686a90b0614bca23951f2ff2304a876c52f2db61cac0ac85830b3617fc27085ed2d4a35c4a8f96951856361487694c7019e120436386bf10f632dcbde88290b7e4d7426057fd8ce630520f7c1ef0386) (ReplayFast.packedGroup 6 0xd7c1c5934b09c217dca15954d109e04cc39093312e4a067c5388c60a6970e3c1c5934b02824b9417183f707fa5d126d2c70903da26a498184210ba216249dd8da50bee21444248d390b460b9460c4da588b613848648141296213fc2778da4a193178ca0581832192171404486152cad4eee38484210ba20d7c1c58d3909fe54c29a5c38f0716178ca05819f0b8a064c1fc84b105ee41c48bf885f061e437a864d34b281527a63909710935307b498189e90b3a024c864967f13524eeca609397026605042bb970128554eee384835f07164eec3908ceca77716742e885892a6a47ccaa68133081213849dd49a9acfe13e435489a8acff5c54b3f8d44ae2b024c2ce87090ba21624a609397028215dc0ac96b709c217dc428884929a633c2b3fc70907160d7c67887212ba927a60f693032cfe14bc389971513d25d1c69a57ab826652a2ba3c7090ba2162427f85f72856214409988492952168c60b49e98e1217441af838b071e34d467697770a4617442c485eb19da305c39081510cee27a2b8ac7090ba21624a2a971505c61c246359739112e20f420e8133030652a40448c1503e65d1ab8ac35f071633ac384872129a6556443e813326625c94b9c8c6aacff07b498197152cfe511c6a2567facfe3512b8ac70903da17442c493032e2a511c27c85f7109e4cc4b9c82e318e15c5638485d106be0e2cb3f8d3909ea54c6a98954cacff0fdcb8354c5913e304e424873283db4c0c0f694c502661c242c480d32cfe50b420e924f10fa534c67497152a3e2874609571589fe3492b3fc4212b73034c69554c5a60607b421085e30e1217442c480d32816067c2e2839b1a56542c442889729a65314b8a8ce8aa17215441e85f70a6a1384a8554c58e1217442c4874f1a4a1a9427f93750ce212dc4288409298910862f184472dfe59fc22f84212b7107b698180d303da04cc0a197aaaf6f13e42778d748b470df42d157ab9a5650b427c8d26a77b1aac91241ed8e124c0c06997ab1a565efcbdb871301264ef4a6081ed2d655efeb8a97b79a4e1c242e8858928aa3492bd5c4472dfe165c86494392bc2511c0d481592fd55dde390954ca64b5104992841ca6074c0cbbb8b0aa827178c2e2941324a95ddebd593030b120b8c172870915a25ddc9f4c3a30d564fa2b94c5c503494c0ebd5859103821c2498187132e5204cc17182e518e60e8c355874f112e224c41e8849083a531c62457298e120dfc0cf83f707f646d2b84c6230d694c0e0e097ab2606351c17197090a8a144c20c9301261212cab84c37f0e125ca4b8457ad90be12dab84cc732e1234ea522c3a314895eae0698b0101a65cfe0e08d2cae7b1754bd65303ae7e4c0c2c485d709f217dc427933103820b8cb9e5777957a1c24a63573f81a62c040e09302a5871dfc1ff4081a5860202b49d4bd2a7514de27b8536aa3b160ca8e56098e0e33eaa3dc5d728f553262c696929baf375c3a754b9a5c221baa57c7072f05513e35f9662a86b34fcbdf8d4a951f2a3c53c840b15055036a5784b0a7c3145435e4cd599aa033c51c539d8c2600929cdc72b079e58229aec3b1192d4cb62418509096947a615c82e6a1db04cca9a4a7187362916355874e9163016c07e487789325b3c3a6474389c652e220ec5d52739034e20e80d3038e357a2d1c6770e69034e1bc839f01a60ed498e97de81a7071c0698d61083b034c1ef841d0bb622c43a185a3035606fcb3d47438b46034c1ef841d0bb622c41ef97ab27d64f7c3a181c3037e27c220ec5a301a610741ef85dd10ee22c62cd93e090ef070c0df89e68b4721dc2d1887707be034c20e81bf115e2cca43bc3df01a621dc3c08cf48e870de43a1487787be034c43b88af8f0253e243bc3df01a65eac1bc841d28ae4f7c0df8b350e870ed4aa746c18e420db4a3f46a78e0e1754219858d0d4e1cd41af8187031604cc032939d265a1162353c5d50b1a21f4441924f24ce4e749e4813300ca0612206c7070baa1cd4a1a887d0812493c258939d0b8a5032069c1c7081a034c6af445fabbe165c0a18447032a064c2118025271e5322206c0d306f206fc0e1841d07be103438985dd08be2a0c54789ef27d6160c385859b14f217fc2708507151619c4219873521da21ec43e888302b220a49279267279201940c58185071a04cc34285390b4a0bb426083cf035e47a222fc41d038606fc0698379081a1c4c22f85a3837e57d458744bf89d61bb222fc1c3037e17749328379081a17ac5998dc51b42166c29185830ce217fc2878dbf0866117c68887212ff1117e1bc81c3037e10346e2870b0bba4994599859b0bfe143c6df84e10122310cb5486c73002332a206c6bd0b261764270845f150627bc9f58507028629e42068a8a88bf1af427085d90b264dac932850f166636846df8143081b163433897b681a7034c0e381c314b20de41cf845f01a610341ef87090f121c4c8da83912522478a206c0d3038e070c52c841d0386071c0df80d3081a0f7c22f8a7110ee111cb7f81570842108ca27440d87be26b453f8b2f2a1a050cbf640d388be0de40e1841d0bd6168c2cd939b081a4fac2ed95f526ba17fc2c6867109c2141c069872102a2295cbbb8a54881b0de40e185dd0bfe294c2f594570a1e33b439081511a8a34d4bfd8d4281a70e7c3848379148a290c45888af147e))))) (q (q (q (ReplayFast.packedGroup 6 0x5712c16c38b273d60aea0d959b07d64c82155c1fd055560a605380c2a06b40d418990aeb04f06440db54ed8cd653b2c12c3df06f248b2c11c69f04c141c683891b50636437ac10c5270a561c5ac0fc3b32a3160761ef814cb0371cac3bd55ed81de57b42da85b909b215dc0d9581987164e5ac0bc155037160563218d5b0d05602e19f980a817710043ee87e310221e3c3d48413017601d2c09c61f05f96046014862f092e603e2288412b01b02ac12a580b859608c4107405980b201742bd817f0725602617b82f9002a186410b5807821229842808d6cb00b413c829832320694c9e0e48c6890731c3441c8553264d1a863508262aa8b0d9caa258038e165512c00c18b00aa08e410957578efa0ffaba4c5d10b121c7ca2088991182227c3728c1282c7058c1ab562b802e007407e55cfab9e0e4aac8c4e72b2133e667c962aaad315fcab4569f8b125d2234ac4a50d2957662c095d8a57b1674b4f52bb8d425d5a160c34905824aec95e8266a9a31634a6854ef89ce53baa55c58d295511f60d4847caa8b160caa257fba19212c2a48d4910ef1334e3868d56819f033c0668cd2aff308ec17657ef8a5a0522bf6c70d14895fae3a683190ea51d8e3a087528ec31d8c2ab8760887710ec26c57e786de21a2bf2c019003e101407e84d8adfb1624b7e4af186fe0d9c57857e1a33e11448d654618ce25182b32c50d2cc95f7e1de9440afaf1c04b7f96daaf7f1abc24e550f8a52543a1c1c3832fc137563858dd4af6749542e44a6189fe140c5305777a12e437413a8f7eaeab174498c489191220272ba3c6bf2cb95d1638594d2adfb1734b7e537d86f24df2b8ac13f028e0574bca53a38bde4e8a2a3c4230a8d5c468c691b104e644b2b80c0d5151515d62ba8062abf757ec20956e39022218aa2cc06b28b15b863838732a99f120c28294ceada31cac1e2877889e32a0c2788dbead4b19cc6075393a7261cd2b4dc70b2ac64c7c2d1567f8ce24832a72d4e50a7159862e281a0acaf1c2c67d55d58d0a46b22a8c5cf0aa156e60f390b0aacf16242e6870b2ace2872ac5c70b2ba954960a18182a93b1594a4e53d18ce64f422aec4f724da1b0c2408433105a521c2d5855ca4975ebc92555118c9610baa73c37f06fa2afaa58c00d0c220bf2a15d457285551860328458a8730db41c28af8a8571454a9d85c528194f560229524a6bb0eb49ae53bb8ce24f52940c547287215228b8c04303e535d628494b099f30ed467c4c2baba21bb239bc18f164117aeb74928089eb19cc376444380865cda0f6c6bf2da10536069814d03da2c7427a8d8d0e6e35c422195f522e235f2221c0d303da1cdc6b8867118563414390815109ea36342f58d930b9a5b6c221473781a607b46158d0509ea36340a68b1d1aea49942e596db0e6d35d60a680d303da2c742ce809318563414390815109ea36342c185eb1b261e242e687132db64e04aa691b509c20e441259460985707b406984f51b1a053458e8d752bea35f42e98c2b1ae245c6b6d8cfa9aeb053406981ed163a13d46c68d930b9a1e246158d710ce213fc38996db2856487c09997e70d0930ae0ac8d8d0b06024c2ce951f272e0614615835f2db604cc33995670e6913d60a680d303da2c7427a85f52bea1a9e0c78d7c89eb053406981ed163a364c2cb89891316178422f969b2a1a5bec6be87011ae2511c0ac85cf09ea0d7cbbb8d0483db1a9c0f68d748887160c291873329ce21ec442884110aa110c2fb4d75829a034c58041edabea07b2353c14d01a617ac0f691712a222c546bb859b0a461c1c2c194571ad219c43538cfd02a21c84399887b108210cc6ba850f28651a9e338859b02b250cc2cd84e10a1e1a9c6ba47378126145c2c185230b3617ac0a8872128c21cdc33793baaa63191433f53a9943a21f499896e68e6f024c39b873306be19bc9cb85772751115e21984e308ad45c60f6814d01a61af42c985d909c2145c2879511162a35a46ba86710b1a10cc8b88cfd06ce050cb3051718d7a145c2ec859322e154460f694c18bea063a9ddd4e710f61024420843108e94a562738d808e7b192c3249356881b1c24a69414d81a606ac0a681c1081a364c94a837f0e794196275843301aa4c0a39ed3eb1ae219c49b585931b1a14544c5859102ca1c4cb6d951102721cf443e8885249e1f1c29d817508120194037844d26b60494615906505b64d2ea048106a6071b1cb5247c582ea1f149e4529581a610340e08d9302ca5f5c6be4421adc6190430b440d88424a540f6851527d6176c069837f2f66103294ac1ed08424dac2c995b8a193192c35a4da58e821c7cb704a71a49e4f2a210c1ed01a6059421049a98b220dcc390947e88435f5c69341eda60607b44d48a7108421c4c6d290c929824e5c172813302b2562c1b3837d1815432698181ed14e226a421087131b4a1c24ba48d55219204cc20e924f10fa0b94bf750c988421c4ca54819f07f64a526d2c70906be0e2c1c7934b2b16144c0999755252929c606981ed2fca351a4d4c0d31a5a07b698181ed13521084389870914e21674049851326960b8c17294c1272e04ec2bb815708ea11ec20d97a10cfe21fc30bc6170d6929c60f689a9260610843898da514e2116c9dd942b0266060c09190c8a777116c27090c9028252c427f84ef1a6d29c638485d10b12) (ReplayFast.packedGroup 6 0x13842ee85f5028a146cc5898551a5e210429d814312e914eea7c877d2866138469785f5108210c429d8975b14a504469348a38d0a092c1268182908335a40c78bac8a77166c2ee94f90efa50cc2708d2f0862111cb7d969d0812067c0ac93bf074e0b4c1ea94bf0d7e349433888a32d2111fe2eb8581081614d441d9329033e2094449839b29950516a7c877d028a34ba21fc59b12e910c638096ff112105162cd94f90efa50cc283843f0bba25f421f84e10be221040ac872b2ce20514176838d0316061c041823902765e8c99a96bb090e4e920a2d3db184634a439593db079e49a41af98a72ce25f5c27085f10e6a21f4441924f10e21bbc37686a50d7e5ef42df85c32a4659a40a284b7026610c4204847f0a76295a23fc47f1a4949a60ac835b0316061c65bc0552c6911fe43d88831052499c43893af08aa1bbc5ad84090d4a11fcbbe4947a4d24eba420d7d7128e34145358d711b0a19c4219884113122ee4c538cb6928f251c6744d6b82aa06ca4c4c0d1260525f62cd85830b1a25dc6b58975888e050cb4e8423288a06124a3cd25316e293c6948191086621045cd443f802e078c30a861d03ba189c4ba898513125ebc388843f0b1a19c4beb8eb12dfe45dc86a966912fa0c3c4a385d50e425392c5bd4d310fa493c0d081330286107469548418bce1c840a894d310f620a442085a92ef962d60c78b9ab0ab17c40c8941b02aa06cc07a876b01f25b4cc2a58b3a8ae166c0a1969d033e4a449df4bb1829a2ec45d78bb9175a120421986a90bae595c2c6867117664cac2048446b163003c4ba898512f25b24b2b897cb15f1c24a0858ad81a627e2c55c141034162a65ad8c29031e3092c53c3d3283562966bb818f17654e962f885c924921da436e93a49b871c346e14dc5a76e1c24385818f1b895b6e4fe818f14c552fea5f974a903b1d54b6d40ff81fe02b440e58a38b926286058810098fb09ec63e9872a6bb4d745c383ab16f53bd677a80c6b13f1144b03589d829a3072b34c5f12cd1626e0c8890512064952c4cc67514ed625e6c5840b1add62560ab888a9b3f5ffc60e86751b3d5a762ee94330b36050cb7f972711365b246ad86f50a0e5a72056c0ad032203fac49c4972c0d185e3068616b1230454546ca8d0e16295ac47c46300ae10fab4ec5dd0b36111c7579727113640a4313969ca88b055ca2256db937e1c344e74cdb8e121c2c66d53b797522e9c3838ba291235b6c697414582b24edc9cf814330a205141c688910309623614b8333192d622ec44925d07a962260ac815507a9123e0d8848eb10f0de438487da94e329c443e51cfa39e621691a91cb0dbe47328e7d1cf23aa1b948ed5883a7e21072c40c36f00d205d280fd18d2182086c883412b82aa062c80f811d025560168f1873123b130c6113822120ed2176c02885d186142661919098b0ff0c348b0587db0fa0c1c18e909ab0fb42941889158b0f70904799587986fa46b2b71c02b0c62114429984152dc619e2c3ac17b30e94b56016961b25aa3b9a85fc23d217d61de145909cb0eb00f4124811d2ef14b7ebb3834525bd61ce31c827b2bfd61c636184f30e8250f4435986f90524cfc97d85570eb960fe38f983eb0db17749a457f58bb65fd2c0bc23b2c5d51ae2b293cca767197c36b860f0cfd46561f683fb07ee46529a6c74128d54c5e98985c727b913362cd81610bda1cac1e893dd269a605c98b85c10bfe15ec26693b2b0d7018410954338b3650cac34c0852669619e0b0922e810b055c0429252b0cb477c860826f22795426a84877ab0c7226c94052afa55e215a168c76d05a20632161c2c30cca4a7a351c5290a5616f42df86a2b0c31914216561d8d1a5872bfbc491089a104a95ac59b0c091ade13486b688c31184342516b82b2167421b50bf851607d2850c0a904b31a3412c405fa56a085402f857aa0970fc41765047851e0bba502ca0113fe282c502840b2fed40ce009800b01390c960bd819e86430c94190904706460c248254325a0660c9485f831321350c961858325214140ce8199037061a40e2823c321208e0c4482f4321864e0c84187916aa127004c00580989f37424c7cd827d04e63daab24c02f2c9201d2c2fc0ab25d6036c3df87ecb0bb080c0028256abe70e949a44843878e210a9bfd37f2be5616e28a942b2a76067c2e28045096150ae9f0942ab0b304ccab4585781f6503aaf6c50f2bd9615699a81a0a9ab061ca6a8182b0a75bfc223864f028617842cb81832ebe1af2c28c5972a1a117caf0584f828650a2c26c33905ed58de5318a01038e29faafbd5f7039206fc4fa55abab560c6c1879162ab574154181904c954f56ac55396371631612e79584512391310600a801b020130f66218c41187a4884622584982825c92b24d64903d5552e2c4954ab08f217c953864708f14ea638493a8b08b02bc13358438e125a9aafcd5f90825610600f801d002611f2c1fc5890ce24dd498f8732b07b05549b0539d83ba4e74953583b807e07e2b7cc0af04bd05162cb81452df160e637c82f8b06f012c014810b00e960d6319880d082620443ee42c5815e0b14133416982d211628c5c69f04c945868c590a122d60c548b0518bb06a42fc181918ab06b0c0418490aeaf67060c0c581410ada15cc0ab97b2b06717cc0c8950eb06305040cf582f8efa)) (q (ReplayFast.packedGroup 6 0xd342e48059090e04021a6ceb30dbe3ae2127c1a1028217c4a8782ed0da20bac0d2828b0276093c0c5808304721f6c395835b06b25aec1a682fd0c32623a3edc5f10fb6622c08084870b920de474147dba8364d74bf8424f82ae05640bb98892b4a093a368d7af049609340c597b3090e525a360d14d1fae435490d80a90cc718e40198ee72b1a031a231c1430e260a54c53846305de1a143438269034a0a2c4258283276e14ee7eb90d52436453401984c18d1a02a4063849da506095a231c2d3074e06920bcc14102f205dc925949688ab127421881ef08c6115224ec3790145118e2ee8143034206445cf445588aa10c40f7814529f21df42cd8b9f1a8a629c26682ed19da126439090ec88ab07bc6a5443181a6028a1c1c185030e127417683910342548c2e097bd2cd21b44c4741ef814653e43be81ef0286166c24684470bba50ccb7f864f2ebe06140ac815530a60d7c38085f5031e198c9df819f07360e9c169935d0fb60fa44029331246219c45e341efa9f217d40c7848d028a028ca1984e10efa166c2ee81ef0a160e0c2eb871308620bb434298a70da61c243438a0508aa0de48d5817b1e9204547eb44558e120de41cf988723560ea4ba6839088631c4c270843108c6126424e815902a66224360845505ee4d741b684c1047a1c248b7830f218d13063849192893b061412481868933055499082490309118e389848d09c217c4099846308aa506c0aa985524ba0ea43b4848f0c2a188c35984990e0e1aa47594499932a19c41cf988688ab1b041b6845488c704ec2f881590e560e34b5e818b2f46020c11c848906b24e9429582fc88ab1c849db9535073e2e0435483ab275510c638985d7091a1384c5393db0d821aa41b68721086204cca9a93b717820e7cba8443185a61ae43699775049210c49dc84df0b8a0e9c0d144318da60aeca5f4383a86607bc28594f90bea063c2cd85dd070661542184383933e595c4e041efa9f217d40c7848d028a028c3be85dd2866146c22a81ef06560db439084632d6635640998383276e3754a0d98a724ba0ea466d80cb2b2220cc0c8880b2fd20692231c0a303de1c841b683ad2866028c0a285f5031e07bc2708a570e12175c354836d08c62f5c240849888c7506c1d48a728707174cbcf41ef8146051422a848d2866146c2fa818f03de295c1c184631722547c5b0839f2751118e0c898a724ba4f7464c80cb2dde34521c1cbe127fe346a0f7c59b29f21df4051814508aa1234a19851b0bea063c2c185d3093a1c2c1c18191314e49749ee8c9d0196345cb5981ef2b210e0e385858309c217c45cb872b2a3e0bb45b383cf2d520e0c35f887d0ef6493c2df85390af604cc231449d814650cc270849c88c7118c9dc449d8e0e1aa41bc9231073e0eb444b889527561c6c41e88710752107437581330d7e5d2a22ad4330bea063c270815502b21154c568b8f17222e5c24085830ba61aa4383837924620e7c44688972b3e20a4413855729c6127222ac36d02aa50cc2fa818f09c2115452b8be117ae1aa42eb84810e1212661cf853b27524eac5b98b6107560b4c5c044558e420db40aa818f17520eb62e9858309810516051943309c253e43be859b0bea048409195f528ae143ca50814502960564c5983ad029a1154360836d0e421262360cb91171662bc5cb4499829a12645f08bc10d524db224cc14d0b06174c24c8bc709831aa438395352b3e04cc4d344999b8a504222acbbd17962f345c6858d0ce210cc2f385230d810eb62cd94f90efa62cc2ee943309c2028c09195f528ae143c09094a1028a35240ac83ad06be060c09983611a16346469086a910810eb60ac8157075a04cc0a084550d52355c4208bc51a160e7c386948088ab273c6ed8db7139a379c5f5848108664954aec81a5073613021d6c19f073620fc6ed8db71bce2fac69084810b02102c21985d3075a0fa44018805100e20a4411881b0e86126436f8454907f35446ab8481107e2e9c41484810bae1aa4a0b8d3d19561604205843305b64cac33a8c1c907f175c35488210932102c69e4145abc206140c5813306be05146a4883f1bb636dc6f384330b02174c9fa95d8907f34f435488411aad130641a883f1052202c26081af07d121062eb95d90b5e4ca42d68893073e1d4a0a2c14d028a2f4c5de8bcd0e1219c49c9841c828b0514218cbc72cae2f820a2c6a9278e21b437786eb0ce21a1c5df82db0d8e2df2051d43309c253e43be80a3024257d4a2b850f29422ec469740a3a86653e43be859b0bba17d40a293eb0a16028c33184311a5d198e95e859b1d5e107ca459726886317d42cd94f9286617743be814527d6142c05184310e26198c0c788412d6605545cd48418be20564395951f030a0bb4bc68463314e15ecc5486731d61198e0a294f90efa4fac69340a3886204cc0a180a31a5e198c6be8d770ce6160c20e8c25249e547c43e94d319f9198e0c78663177236340c893dd1a0a4e04aa34663949e34a4c5a8155314e497464f80cb2ddd14eeb9c80bd27e65efa051c1430e2610c427080a30a7634ba051c5f10322506c0aa98a724ba1dac3b482ed012e062c1258eb10146628a29dc143026662942c1853b031e198c5dc883b0d52480a29dc5831afa175420e94e5249e1c8443e8cfd298e547c61241458b3653e43be84312866) (q (ReplayFast.packedGroup 6 0x55b4a3152338e161c84aa24c9187165332627c045189d20c621984e30d8e508441892fa8ec34cfc41486c309e61d825bbd233017d2dce15f82ea96e3139c35487410ec61b0c56dd86f111928be0c78a2c8dab31ac36a8adb27d617d404b85dd28ae5a545b88a2d145228c45178a2b031e2dcc4fa4b7198da17d45b8938d30e232449c4818f16ed4e3604b85f519264e240c78b7896e317d46449389031e2dc256dc9a70dab1b546354a0587a6274a36ac6d5271a281256bc5830e0e5bd2502c8d511ae4fac5698c690bba515cb4a89db15aa2b6c354987115ba2b6483493ff159e0db439083ad15ae0e7c38493ab140a0baa9c6c6d50b3217742ff84e12d2a515c9f59327145e28a4be98a2b271a28c43a086c330de21acb05538d98d257dc51785d72fa64ffc5168a25070a1644390839f27031c24acf506981a62a7a36acc6b27d631b436a85dd2d2a31dc63a936318f217746378b738e821aa42eb946f113a4cc4adf46d58b324fac8348b7716de1774a7585d72d2a2dd4354877d16e22de4a96946f0e822dcc44e87070da941a69f5938120d2515c0de8a28a0d34fac9c085f528ae063c83453818bea2b4c0c78ad8a6e7549c36c536f8d225f44a4a536dab5a560a995d0f520060a64893407b8b02102c271843300f543a615896f8a0eb43e483a831121d1480e2ea9202a647055c0c553218bde15ea981c14f2fcd4afe1dc8c5ca4d3029c330524b8c321cb417e8356a4935eac5f84663805e198a901c5810a7145de6188ef2a2df144c25a514d8b8e06d28a0c2cd2c75442619f963aa1db00f40a450d5808a10a2863c3c726dd41e61089639041e186c00480e88d0718643414f3588163cd2834c1bd1459411e9918174a05717743015019837e2b62809d5c506693ff60df8b749fe30a64027927d1fcf035c3df87e29fc30ae4b0f4fd782de00ac03b4f9f83b602ac025878a9f17165c9ab4f5d88a200bc35698349e0f00e495f4eed809a196c11282049da308ec9b94ec9902e1eac03b4eb9849205ec1cc4eb1807e59da6eac04129e9371601484930cc535de249811714dd345e1fb824b208d345633c959900ed334e0c8944c993b5b2421448b1856e22c264cc63f082a53ec0f54c41833e548c1fc8774984b517c0d047438e8657625e6d3dd0b8e51c25e5d4430af513b61c5872b06b5131621984ed09892efe364944a905f16242748bbf2be220a4417884d114217dc2d3875e977f162438f85ad0b4a226219bc7fb066d2ec62f081430b2e60aa5c7d3352d6520d6383871f28091d0e41a88290e852e36ac3949097171764b4a4b7d8bb6141c2584a73807e060a2a8c3b30aa128161d4936e9383571438991b4934f53e404b8780933f05e4b7f499587ea44f24bec5e32be525d6a4b818a9147178c0c894a70341210622f950d2d9120fe267818c904f178cb9484b68fb72d641de8c2088cb15ec232818a8dbb283c5fd81c503962d54a0d8ab88da330841de83b916b24ddc60146c183c6077c1a946638c66603a330c115017d14ee32e868f05366172266d29b1e1649f4304885688c715bc2b185770ad2198412684650d01115627b84e7197510fe0178ec88863478489e829b220d0e0e1e980fb0ef6170c2e384df0aee06ea0f7c5d50e0e4e320a2c157290902b6385837f2f3d028e2798698812f07bc02c8145014653e43be85dd2866166c1c1839f015a10c4a0d98a7099a0ea4176809727561aa46a4409782aa0d7c1b0818b129a025cc2a851a886301642188ba6815b10c402c8145087e02b452d443f9956629c5d340ad82f250cc28380a307060e7c0f781450bba0a5405681a51f8a06440868103202502b6a7c81ef0b3605e40a2877d28660a5417582ed04d2141c28885dd10960a0c145843f021a0454056902b1e9e436c0818c410492133417b91af060645e221fcf9f087e3d7408882991da208e47c5443f9c4a0a542f88103283605543b6876b1fc215ec14d805d29da3e2a056c219091a17c40868115087e198c7768e451fe2020c08180ad0202506c24387690b9110fe05280a91e0e3ff404181008863028c02c81450386296a1c1c0591ac507be38096ff00b203fe6698d6280b310c422a8059032205e4b7f93b701fd05e6a1985110b361c4cadb8143087e189cb9340ff8b36028c21894f9286617743be814508aa144428380590322093c0c985c70b8217c40f7819b074e0e0c451828b02ae056407f82f708c605e486a830f22ed118e7b290691fce043433889fe83df067c0a081ef0d0a5aac368424f873e2ea20f7d1d702f319c45ce40598b3653e4a1985dd0efa028c0a2843108aa144428381ef0342050409d81430e2601642df85c30eca1da436e941b276e093c0bc434d873a0e7c5bb424f852a1c4c0d2884b074e0a0c25b826905a60a2cc3086870a7505e6a0d81a10286050417582ed020609a410c81a50516212c1419687096e02dc216986102f218543609249266a01841ae935d23da0d3488440598b3653e4a1985dd0efa051422a85070342050c38980a3086214440f78463034a0e6c02c93b7283613341d4952b06da1c841f4880710924de4384870b1b5d01660d081410be2543c17686d105d60694141884b0516086413486c1049e0e3411b92e500b2506c081935d20f247b41a6d0192282196c34692ae80b317c43b6876b3116) (ReplayFast.packedGroup 6 0x97c0cc81b692031c246e148e98c72581246ecfd3242609ec86848b781ae20be3db87ac905b0584bca47558c22500a397c3b326990e0e369838289d30f4c36980fb171a0e0c3b2950889cb26f44e44091831e26ba02cc059012213a427281670efd1396274809100b225ac4af877d12ce13944b384ef0b1225bc2e885f710a221244b7931b081a2512274c05912d605344ab8059038622da048c4e9012201644b3895729f2526a274c09112ae071c02c44e583822372048c05902ce25ac048895b0ce2257c27596ab28be0162048c091026625ac4af84030c4a184ca0a896709de25bc388942d2896258a048c09112ce016420186250c26070447488dd13225c94223893312c61c3c91292050a6641ba048c16700b325ac02c88dd0b2202444b3890103221774c19873f09ca255c1c284e927ba25bc8fd894512c61c84a9985d50e0e5474099952089d3240404893db12cd1396480809112ce17740c885f30a5241e202cc901012225ac4b380590bba186c0aa85f30b365b4c312872f0bfe06440aa85f30b365b4c00f8019036a06cc1e683430202047ca4c445b905a227c9c440919202024427284e928360fc422d44e9a5b613964b5895f09ca23744ad9377128a1c841b984e912de1744338954a89cb25ac4af88dd0eaa25bc2e8941112c606449bb89450e420dccaa6979f09ca04cca05895c8eab25ac3aa87010806512a048c957292224044ab896b0b12257c20181550322111ca0d925d12c60ea406585cd0122256caf3882f10a225cc42493dd12de52bc4a24091920225ac2ce8c8b0122252a645d3b91915265ea228996920b522c482549b837e237299bc5d5073e4cdaa4bc0bd1fa152460e688dc8aa713942e785530aae17dca4d92faa9170734469475d8d861c8c3ae53c98cea4f22a42c403080e14542ed84b0a903070448b49bd8e0e26f2a38c3cb2831517e90893f30a31248e338867312455156475870711e9511638389a0a6371894011838b078a0bf498d53f58396244a9d2c4e50e0e5a9a9b0c2452f1d41e69b194de9357159c9b081910be614a42f094de91530734454494ba7ea16242018447012641e4b3a866f06f226ac42888490e6a1cec3858721129526aeade9563135522a60e788a891db4e944764c8b803e00642f9815528364974a228c8aa8971654ad0544587a60402857c707215d02462ce80912d7126a60a789a8a87f43747ef826d22a550860e688f0a82f073447a48e181da528245dc8e1117550462ca8eaea80b1c1c4bf53d9a432561490050af8ea24cc49ec48e183962382822c57f28a940d68579045060e0c4481a53f58806101c2f19680a7e723a44c84f9bace63e6a96dc15525b542668b093f3213261f29f9d161063261f2780c19b1e014b6e00f801925b54cde3869336a7cf0da41f453db8c4218943a485dd30654f1e0e78a56a773058400f80192c4a040492e53a58392231a9cbc403080e178c25753938b0a0e7cb9e50afa08a59f4182830f215d4da6123983aa5b7506c92e83c7020141e6270966d2cdd361e7b78f9104de3eca65ccd870d8e32e2827c37d06fe2b32823c28b253932f615b929e995f4a149ac4ca7a4a616749f348818866102c4404ca3892e3f1a64bc2811d6124be1219736919f1ae434886b50c1a192c9ad86d887df0f0c1e38c97194624bc2e883ef078e0f2c1d48cbd15c22ec45198caf194e140c3a088ce997b328c1f783c71979328e65183c719513b763919712997b072c5194cbb851a61ea655c5832e8932962c086712dc1328e1e183c707960ea464b8caf0e4632b4655943f113e21246518ca106ce4de2651d3eb19461aa42eb88c10e0e329c35e952d0a1632924a0c581208e57623ccd0d503411156386956887df0f0c1e38c97078e32ac49783ef075216441b9954f078e0f2c65743ef878e2b841e38cab079632bc1e18c9707de1d0465643ef87e21c843cc8583075211541f785cd11311e661e38bb1194d0fce1f994f887df05541e3925d08b61e6449f94a729525c941f747998b364da4a1944e383b219743cc445582aa4e5c1e38cc508aa32ec49f8941197a334427188a3198d32ee6628155272e0f1c27f84ef197533160aa971888ab13840aa9397078e0f2c35e95f52bde04cc22a8ccd199633249108cc4927b0644a9d43ef878e24f449c83ee927b0f1c49e43ef87de529c1f6819e87df0fbc497c3c719590fbe0c883c707960fbc1d493fd125d0fbe1e3812b1dba0fbc1f581f3209e2ae41b195b8a09f0d9485881e717e93b760c883c707960ea496d892f995e1c8ca1f889d249e2b849e58ca6924f249c82781711db9249e0b6816b1e1d04ae09582dd18b904ae496812b17e20cac14a81fd124e41e41b1892f072a43ca497cbf1124e0d8c1dc8c7926c631dcc1380ef18e631d463785d10e4219cc9d2492797e204ac1d483cb15a231e40a797e70ff6227ca528c76825724bc5f8815529c231740fe812b124e4e4c9d7c92d2e394e96277954aa7271a145f983fd2225249e0aa94e1065658e4a50412b97e20d8c0aa94e118ba07f419593970d0a2fcc095859b0b2e1c4c49391ad21ea1dfc1e59078924f078c0ef81dd2726249a095c15529c22fc4195818b030e0224b1892e503e604ac30a8627124e1c449c9c1fd06c641d2095c1550256061a9c6c6c330dd4e2621984eb0d86)))) (q (q (ReplayFast.packedGroup 6 0x527a168d5b91caa0b44b0595bc85a30b4472e8df9064638ac089804b005a1a6422085312c9655b2298c53105a256e472a824b2a611a66adc8e552d4614c2191c2d11cba14c46fc802d25d2392c10e804d2ada1f5c3d48323021201c403a816b088211347198e5b008a55ba191cdf90a624ba4725821d064600b4ab687d1253657d4adc92d91ca90b46adc8e550a62092c1688df9005a16fc2b5869902424ba49628e4b1cb20874ab687d1253657d417683fd0eea1b4436e4699ab72395434c83fd1ccd1a666fc85312b72395412586a305da1a64aa246a39bf238ac29895b91caa092c8f4810905ae384405386a3043a392cb28833b1ca60c44ad246a39bf200b48f482692c5255b234ccdf9043a392cadc8e550a62092c16885bf0ad60bb4b6587871ccd14c672f85312be637e2298cdf9005a08acab687d70f521ecc16891e904d256e472a85311cba1a6473186a300ea012c0268e2b1c9608dc16746a388823844351848d0186029c71581212a251a8e6fc84511cb6110429390d52b791a66adc8e551bf200b4115956d0fae1ea42988e5d0fa24a6c34c86a30dbe398234cc5311cba01d4025804d1c56392c73381212bea08dc1fe82ec8a63114c03a804b009a38ac7258237059e1b8c73142d19bf200b48f495b91caa1a64298821904960b4c17082372ada397c72587d7009a1ea41688e5d08a6539470842d19cce00b4ab687d70f52149c2968a031cc20b442288e5b1c220454038816502d6322c71942d18b8216fc2de85b300ea1b7c0888e631c56133c16889670205280e70886a3022a01d2351c5270882114472d84a92fe51a662d9855f07fa4f32298cdf92b7217042df85bd0a4e15a42b5856d2b460bb4b0684e12a8a08ac10e8e5f1c96077c33292e92d960ae415a8685261e1a8c71581b309be39642338643022206bc72d8e6514ae28245068a030a621a62aa2c02d0b8215b4ab687d10fae4a6c3d495f51c5606cc025811113e6551450a556da3d209a4ab6560d9bf200b48f482692a625834ab6d56d1dcd583672e85bd0ad21f443eb929b0f5257d471584d90096044c50d84eb00e957d614a82bf056e398cb108e4aabe7045470855a39c2204246fc95a30242145c28a8e2b014e57cc11586851cbd57ce01691e904d2149cb1387d71dce07ac31684271cb5568e2d9855f0bfd54c66fc85690abe08ac10e8e5f1c961a143329530a3d315a42af83232bea47a410c95a31bf208ac10e8e5f1c961a1433282ef0a2e54c6a988474ab4747a410c95f506460bbc2d9855f024617fa8f4d5b91caa47a401680371bf2582c71951e9864657ccadc8e550a4e47a417782491bf2624470851e9ac5a0424adc8e550646399cafa960d1cbe47a4af9863d18d22fc47738249046e0b6c3eb8df91c9631743d4804d25aa01d419583ab08a6396472e81212b4638ac1538e62ac5b57d4708855f04f639849b586b8ac1b16cc125868524ca0bba294c5290a5a077c02a80250b8216f404c811d016d582e293852d2bef05ec87651e98cb619647258e63046e47a2afac3230f12399aa57c451295d0c8eaf995b91caa0fdc1918e56abe739942938712abe31c343848c8eabcf1a4436c55e182e25262adfc731183956f62e085b3034130d62288c34ab4b569473255b98a560c6c1818e332f02394aad2c6433041568e15e83f50eda0f5aaccc5c10b660692ac3c52b0a5a0bf2ab7c5bd0a4e16cca068428aadb18b431e98211cc907fe02782a303fd55a62af9760aa97178c25a55478f5e0302aa2c1bf00e154ce25e952dac2e1f8c3df80daaa433d042219356a9131614a44550f892e3a6a36bc60d0c1e1b5aa85c4951d3d5426293972ca9f7006400f80fca9db178ca065161a2c213f427c8a74a2c329bc2818d9ca07340e47e791f7092a48126bbc44d1aed13462f7856909a2172282fd1a523a20c6490b5039a072484c2498fdea073124424b8fd2a06f02bc07e485d90ba40e4ab79037063a417a84cd09930fa458284cd87f21314bb636b931525d940e642e956f062a0c6481c54e780ee140403852978d1e0a6cb10929704ad5396014811700e9370e11c8dc285970d24165980899ab335406697009b531c1c6d454e387de506aa6fc4510829531e63b86a9145152fe150985e993f4d7464f54af805e60d2a4dc7412e9147ce2ea91f2a0f300ec83c5499805258b203dc5d300f5326601d8c9889db0564276542b8c6e5fda956c5db285541162e79044882f18fc20b4287850e4ab2884c2cd221152463489358a91b0a3c35c42f986720be221fc065087d3c1e31d8f06a9171bd496553db880e4f6aa2fd67900b126964d28058925f00fc49746a1816a1a824c9c99300b151662c69458a89715fca85420d8d8208322aec5e90ab91f162c787c4a88b16ecbd153c58d3a4f12a08c58329c914de2c1853681a30344b7751f38b0647caa01c591291916be2e985aea7b75f9402c53b986f2539a800c3b52001105e01d8416a69b05bc03b531b8bc6178421752db81523bd283cc63f2b4607aa6e1c0551fc114fe096853f191701140a442cf859e58324f5c6391dcd26f64de958d30e526f60198495021e030a4b9c1311dad25be187831321bd151e2ef85468a3f146cb44851e92cf17cc2e4856d0369257eae089eb09fa2cba4abc19705f9252e0fa81f30c1e002c1324945adf2) (q (ReplayFast.packedGroup 6 0x13e476e4c558396302c62a8c3f18a61b14971855528793aaeab58b5786be0b8c16f8f3d16ae27cc7558a9d247e1c848298b630a06610c5b350539e7a0b7c7558a9d20370ff4a7c4f3d85be0e541fe94f91e7a3f4e0e28c1a9e7b0b7c1718a129d5705941ca4ea79d563a9c55c81bd141d3aaeb0794150d0a1a1c8f54ea7ac1e57147538a2313b2295c2c8883514413a9eb0781bd019a2b3480d957b273240aa752c68523d6406cb7980cd0d0d3a6e04481829d2b170c3b784de9c9f1e043014e438bbe536270fc19127f9169e2d393e4811b0e3c04681829c030554c284dffa8d215543734d6d8baa1d041c28c9f8e3e1c1c9f1951c954f0c0c18390de8f0f2a9c3c38c9f039606f45da4c9f954e07243c34c7ba47a5cea4dec27b13792ef69ae8c9f19d20edc5cd43b187622ef484682751ee52ef613d826f1f290ec67e590c504da44fa1b4c3b124f20da21c0cd8704ea09ec844436987020da457d40f782c20f3407b4abfa4024bc4be74787954e1e1c0e681bf140d1e1e53381c113f90b261648051099e047c3c349998c6e00d42094787815e04021d8c3b1157e49e456443b1876230141b98c2887630dac93c8c0c81c715ecb6983b10f0e038c4cc80452b7926662e085b31ada0682071c11d024216cc2de852d030a062c022956f133211ec25a8bbd01c6389a5dec5c10b6637fa3c3c3b10af616cc090811d0b8216f429396d3177a123425a9601005631ecade80452ade110423d8d6d02ca062c3c38dff851e06923c3d2e9023a042429680e31c1202a401487871beb551c3d147878f0e01e2071c24b07fa0b9cbd080e29adb149cbf74c7b851a3cec945824108f52f0e31a822b1dcd2ef61d8857b0b66048408e85c128f2266629396b72add263e026821d00e918c6347829b04ad0ec608e8121021215ec2de85b32da611d42588bc307623a6c700898f05ba0b9417189991d4a114463d8631177a3a9a63dd601005631f494f8e4f044a31ec5f88eab04da52543268e4298fb1834b234c7b844a0a6c73349998242047423a82e50d09263e08e81210af60ec47008e9b2da62f0c2de85b3096211d42ff8999131e1144752811d024238049748e4f1d3600d42de85b3096211d40848c7b1d5635b475386850432090463e8e429adb4ba47279601005635a4721828d2d9a398a6b4c0a9043a09b494b4c7b8212197c7318e43043a31f47538641292a0b843404999824215ecb698bc30b7a16cc25886310b8216cca4681a487635b4c2bd8bc3024216f42d984b1023a11d42ff85c10a5a31ec4cc8d6909ee04842de85b3096213fcabe8d791b7a03c426b80ef198e2f3c1d88e951e7a3a8a6b4c493089a04842de85b30962047427f957d1af236f407884d701de331c5e783b11bfe3cf47044c7bada615ec5e181210b7a16cc258811d08ea170463d8d691d4531ee08e849318f638242e085b31ad30fec0d24c7b889a34d25e1c1210b7a16cc258811d08ea17fc2e0852d1c3e37d470e844d13320b8c35c8e2309222ef663d86ab1b4126664c784f9133235b4abe8da701de52d45e181bf31562c924c7cd691b3a263c0e681c716422ef4a5381849d3317c42f7818c9ccf00a4b604e658bbe501a731c64704821a02730c647048219fa72fcfd3022a3d0a148c64d05221f2272ec85d2f02426272dd13d052e441a72cc7090e1a312a72bd0b1060a428a4b3c9671de5395673e94da9ca701ac78b4e5186fe04e438590529c971df49da4e3d8c8a190c9ab4e338b1215fc6f34e2d8a06292a715c00d013938460ac981892cf259c8804df98b2651b268cc59728d93456384870d1a31322e02181f894075fec35c4967845641da0ddc16101da06ea430c507280d18c6318950f1d4d1e1e7288e47043a3822351c32b072d1a6671681af1d31198611891088c63124ca8542cd8cd20b3410b452b8f661982294d28301851126b1387ec861b0a54176430b8ada157c0c542d183160522015c2d11c7a14ac296802b0516395c185823d1caa0bf41808e52861714ac29682fd05a238f4015828b1cae394c1688e3d06160c3471984431cc9081633286470cfd00ae1688e3d08924a742948df905a238f422495851c6600ac10c822f047a09047258e551cbe013432d86311cb611449a687a125360814195832f03f6394a318c2d10d3638f2224c52905a238f473286990d460864117823d0482392c72a8e5f0c621cc42248e5f0cb637e40268e5b005e114433c886110ca4a6c3d4820506ca01da351c2d122e238f234cc2d11c7a17042d986991caa1a8c72f8647217e069a351ce3305a238f434c8e55047a4a2c72d85330a5215b42af81850ad2157c294866f08f237e472d84510a4e05ac59146998a5237e4719802b05a238f4293856d0abe0d7c0b781890d32086411782411c96397c026865b0c621cc4b718e5b1e76110468a46998a5237e40b782d11c7a16fc2de85270ad215ac9458e5b0a662b14110822d1c96397cb2d92e905725b2c73184df168e1b0c59b452985a238f484e82d11c7a08fc29484431cca1a6472a828b0632395a294c2d11c7a17042d986a31c661a6472a82d11c7a00fc11f85271d62593c94586511cbe396c73285330e62312c1118e4b2d8614a234cc2d11c7a42741688e3d0d3217042d986a38516069a34cc03f0a4e14b40bd81488a630104a8843238b82) (ReplayFast.packedGroup 6 0x1cac1e8916887070f4c1c1819700b203a21c1c3d3070603ec2bc81b8a0e315942b39070a29b1e243bc5071a29a1dd2369c61920e11b3636980590d9944fea7b8102a1a745648788333230142fe09184b2a0e3187c36c4ddf89d6377a817c6c7205d417e27c86eaa0af53c407c8024a09f16dca354bcd8a02116c40d859100d64e9a4c4c433131113561e881610e5617c428893dd179a06e42e085c709aa4c4c2fd857a9c7b1b143754d518ce64ec26a1c6a910ed3376667818d2445333e66e86c30d8a333a641d70d0a3930ee52b81c51745304e28095789377024c4dd4bf389be01622d5c0a11e390c5682f91d1234a0c5418b90d10886419a2d4c5ab0b512d5e0e48a5690432d5c62b474d8e9a208485c827d1ef1208613c827b1f7d1d367ea90d304ee474a2d4c5a9290d05a60b486bd0a1e13849f097d917e61d0441087090e3e320c1728d4306fa30ec2eb84810e9a30bc449858d0ce2304a61dc71f2ffe30ec3618dfe9a875f649f082e5190605a45f988210e121af428784e11aa25ffc9c886c31a85354638487410bb2164c2eb84810e9a224c42492e1143a30ba641cbf3104205a4bec93e10d7a143c17286a90e3e1c24bff8c8306fa30ec616858d1826116a641c6a90d561c243a0873510f64cfca3382e319052fce0b48bf30d524f84c178d4c97e738f46a897d927c217645df8e7d0d7a60bcae2859305ca0ff409183fb05c6354c648904f2156469c8c38fb304ee2fca71ec1691aa25f649f085d9177e39f435e982f0b260b946a98e3d214e048c17190572ede41c2853c3fd2b8941c671e8709188a30e4bb98bf10bae5d4a82bc6ab0d52321a71ec37d06ce30426a8d82f1ac92efe2ec8593247638f455f48778e821c8c0a883bb2672227444f93310ff61d343a997eb2b4d20860b486bd09c24f8441084811a9103561de80d5177d208635e850f1aa1120636187410bae1aa4240986f1042223443b416982d2358a6efc58f00de4f22673d0571bbe1b1c67350578d8a58f20b4d7d90bb2164c9f0982f0d7a138428781689aa756b4a9097372e05157630a95bb157d05a66b38d3f1aa6352c38f858d0ce2116ca7784330aba206c9708169161d39f62c98e7d0e7a2afa82ac05d0ad2172426898a08643078c0ee8320a0a7087c878503d9e56430411591d8a00b3f1c8ef827522793f4e1d1970a9e7b09d478c4edd9e36089487c4d87a7720ddc1ba8ac887030e048948d8704da42aa76dd3b924592a9e553916321460c748bf46838c221a0a755c38f29512a9e55390b1062246d237fc5b50b7202da26bc405080e135c02c42f58c4e1c9c01282f50dfd0d6eb998ba481d303cc074420982b24a4c104979506b604b49fc4ea79d4e05ac0b68efc9d4f3b6c0b8903c9d4b097cb7c80b3036539663e486112f01395e130825f0c1e4a3a729d36d26ad38fead58e57207531561838e3e987b41c460dcc1b063a0c7c81d4c1ba0aa0c9c8584c19807e07ca60bc4810b5d3056029926098030c245f84bf58cca58cc5fa44ed878a13b25fec06b16b92fe623393d497eb0564929868482c70d4c334816296d31cac0b08b6906b516fe2df981a96d32f3416781b88333140c377410180a2040c08081992832424a5b0c66b2c652d5e3388c36959b505428d458b94ae488451143c396d22d9c9108b6086130b8c16f8a1305be0b8c18483f50786162c5668b5705be0f0c5ac4acd959a53e454e9415183a1a1c3428b5d01420dfc7294acd837a53e455e4ab9ab8a53e40a443c386120f0c1f6986c87870b8c16f83c31426306c0e58abc87870f0c16f8c1e87872ec418483cb07860fd41d4858b05be307455c87091822526c6054a19831e30723edc5c50b725eb2368c50309f228620b1c21104261cac0b1430997f20fec17182df06120a3442f86d1033e209c221813310be1f6c5664b579fa6284a3edc5f50efa480460e8c3d031e2d6236ec0432f02184495346d197f20c241fd8197283606440cf804325b90c2616f82e305aa162c5fc8309183a2fd450986d10dba1f6c5ac877d1fa51b4660186d106ce1c843be8c1f16ae306a184cbf907f6162c16a82e305be2ff45ff8c1d1802065c36e82f718060d9c853830922b5300616f82e314260b7c16a8c1d0eae1dfc2fa8bf516b2063c0de8c17157a4faca198c1509c255e25ffd18121662ffc18e831b237a4a6482b4bfd97fa30043be8c2098032b340cb82f721321c4c60d8a1303962ec455e4bffa30242cc181916497fb1b74610877d15992fe62c583a507fd2ae63898e59236a0d9c60e46dd832e05840dc882d24964a7a2c5c3fd0b1657141fb835f05aa0b7ca7c95cf0dba2ae46108c1f18321c3460e85830d8a500255ccab917fa30045ff8bf9027248823edc7db17e91b76a1185b720091b4660183b91841162e2c583f107fa0b5417182df0dba1b441ca941b15992d5e2819842959b306c50981c516b11b461c5960f269e1b442e393128b170b8c16f858b07162b349bb960e959b0b7c17182d507fa0fc42c5838b26ee57141af8c1d159a5b44a1187130b6e47c4300860319b64e647524acd9d4e3072264c4c916d1162e1f883fd05be2d5c2c58395283216e49da458b87e22d5ca0d8b5707e20ff416a82e305be25f4c138eab0dba162c566895f0d8a479cacb91ee8b1731545088a1f14422864511858b0ba2))) (q (ReplayFast.packedGroup 6 0x272e0c691e113961b1466849cb9bb21b1c67142cdaa8a26e45b29377032203bcb8b982728be552428682cd1396372c23e97972a324722aa4c0ef2e3215dc26c85b5269155165da954523a2552453f81191f8d552627e8a58aa8b4e0c0c8884326ee358416691bf28f232a2166c3ef0d8a478426790150366057c1669107053244f4ae5828107e2407c1844bfd843a441a5dac51d23a22a1c5da47378e6e2c9a54ecbfd155201b454e4bfd80d22ff2a98c1bd14d10da61b49521872e46326f7cdcb031e37baa8ccde5081636d2a87c18f14fd4e664f6818f13cd49d61c28e55872646326cecae5031e2ba26a3c26d1f8d328e0c78a8493ff370c8834693a4ea17221adc35b0d2653e45d2469386b653e4651435b86b627fc6a386931749353e37786730611351e4ff835b0d26328e6a3818f1ab9286635c867b23bd1a4ea0a94eb0aca4e64a9091df0d725e143498ca305be193450c4ca38d725e1416f9544976b29fc28e8dbd09e647425bfca7f0a42367428091d093ff27fc5bf8bb517ce54648ef8e550b412ed66a795c52f2e47245cf8bb51946477a5dad5c52ed24edc8f14b7f96fe27fc0a681bf2aaa16825bfc9ff16fe543c5da4b7f93fe543c6bc818f1b2127fe3c395c516fe4bb4a0a953113fe072455a8ab3155e582455449ff9412282c52b960913fd54c650081c915554bb60df81c325b34b644f64b7f8f0e57145bf94152f2e55225bfc4612b8a5054bcb91c9031e625a230cb15037a298a1adc35b2a621184ae28d4f2a1e55b4a938b7f25da55be97b8be2a5db4bb45d44b7f97aa2dfc5e88bd303de3512ab6c14d037e55566a795c52f2e47245938b3108162d0aa87cd4f2b8a5e5caaa91c9029a543aab5d1df2fe64722aaacd4f2b8a5e5c8e48d6f1af6102c6c55549aa1e4722a63c5d70ec54e565d786a917714bb65b88ba096ff3534aa48b9e88c30d6ca9895c50bba5054bcb8603279a47242b2856716fe477c35c93952eda54e4bc2826908c23f1c860913d0152286410c82d303d60f6c97687d1237e4784785829f2c3128668ec80a10d0e40f450c4b7f8bba4f342b385652b8a5054bcb91c90c06531c65184619a9a118416983db237e55245d783b316fd55261da8d2688c33a4474984612a8b367c8ec553186b654c49cccd4f02d20b8c17286b92732477aa98c35b2a42477c35c82df2eda0c24a0a9785014240f2a90d5c5282a5e5c8e49521298f531c63b8a8f29de1ab4a97c1bd17a5531e35486ab15a6531c0de8b6eaa43571416f941527335e5c34291c923b2328c6cf435b86b64e64bc38714a7330d6c8ef867b05c64e648f652aba5764aaa9ccd57505aa32a436291e11f8e046408691d12732405280fd18d2182407c1138dc31e5554663548bcea3db2a4c3548a7e8cf754bcbd38dc886b71e1c1ad867b05ae1ae233dd1df0cf654bc8f6835aa8b31aa46bc51ed85ae1e1a1adc3db06b646fa33dcb4b0cf62f9a88ad15122f247b4c469114a5ef51645f647498c224bda34fc69f0e9142be38f8741215d527ea4f89e0aa2734bc0a68b9aaa23365c0a68bb8aa1f590c5d7550b8e82160456c871f0ce242ba64fc7411a56327c69755079f5642941369122a9ef3eac852827b230d48fe39e923ea6db1d0496e4cd18d86334260ccc1903e6010c0c14f8b8b2e1a6c9b68f8aa9df1aac3568b32a9bf4fc46d454db8e1a5346a948b4ea96b42ec1819166a27342f47e1826d22713466a8388928a93165c68c8548a95312d40928487271d527e58185e9160d526e1de8d50a90f1aa46a248618bb60a3c4304cb18d8a1b0c6584485af8e1212434c16506fe48b23fdc89f0ff621a2a3cc3b919e5251e3a08d648903139c24045a3928e168a2f4c501271116a638f86c30bd210cc2d445e98e3e17a4338845b08665342a35c3c7108603ecaa4545997de2f54b048bc8a8974da479554458d5235ea9bfd37f2b214e1e38f9519270e4f42a15c05901de517a949d293147550661d58ca8a80f1c1c9eb47718be6101420380592da603bc26f877103714ff628092e0a7f32bcc2058af4a7cf13ac9c4c67127114f962c1870723cd1e6e9e8879b27cd4f8e2759682a7af0db49eb9782a75b13cc33889889baf1c1c3388501275a102425786a51bad4f66c0f83b326394e2636186ed10d620a499f938896e3175c5b852d5843a4b52989c17b262510f626b843c9b0f0f7c6c34b6987a22da21b4c3df06d14ec61fe8788a74f18cca6f49bd814e26f25e1c1212b2d20d62c18834933300b45e143cd892e26620ddc3cd03754e46017942a80b7016cc05535d857e04849cc40bb805202ea9a7c6c12e2911962ce8464a69b1404a2c53398b9a512a56bc5d515ad123e2f7848e9e7f059479f531382fa51128f8d1f11ac13fc60558ff0a5bb1614b9e40ad827202b296cc0d313ad4a7e33988209a331be468c5293875628ca947c69b27b14a1e5ec843317892fce202840717e54a16ae28a568aa75b3cb7244bf8d8e12fa2a8c6c90aa6154293cc5270e7a4a1a925c4d900b1417e354905ea47f4a1435a523d86ee2aca91dc6c30e8532fe2058cbea3e30ecc65451eb82ae01f40c547198a0e1c628f4c57b0cd661aa288c5db052612dc25a85111e75479eaaa8538a34b19047684ded8e1a37b28b4c6ad0d5637328b1c5db10c145362bc914ca2b7098c00581f6a2b3) (q (ReplayFast.packedGroup 6 0x187454891df21820514136953922790d46087843a828b3f1c09a861d1522477c10b90c10c7e00d422080950bea2c6424991d108e211bc8ec9539227a2ce48f08351202a051422492ea86a33a44749805106a20864114821f231a441c65e82b7041e0d1433543518d1e3a4474981eb0fa24a6c785853b04ae441c14a829f047232f4b1c91bf06a219aa59ccbc31b864054883821f099a1f440f54b19806a3bd42094a91a18200d4220879d079a09ec40b87b50192031c05480a7227a4054548811923a12a4623882c923b229be36f91e08c3b1874bb6861d1e563f1c01a81350882477c24b83cd102e1ed43d589cb04d209d489e8ecb220e29bc8ec8225306e405436f958f23c129be323824103ee28d6021819e93970454064461d9e563f1c01a81350882430431f89cb23be085c50c91d1082214ae10b861d23b2266429587d68c3b085c04a85f50c82457c89e861d017e1ec43ea9605043a4bd4883461d8212042c28e9015099e4ba430e4a19822e124cb0349cba1823cac01a8497079a09ec83c8817207a08743da910724d24ba480a49ad823e0272123c65f048e4fba42cc00529c920be27c88588f1716d4b944463864a028221dc44b087504d609a8fc7012a17d446291d11b3620bc3c5850323be216410b811d033e5db401e90c129ea472431f960708964764126864126aa118c26e48c5824614823c5c1351f8e24fc04a84950a06216408e9015014e57748e4863709fe581a21dc4930c66581a177c62f092e627a09acf2b1f8e02542fa843b026a476417791d10a420484084819f202a012c3c597b123911e2ebb68f2b08a23cac86084e92c92104613486b885df3f1c21d8217026a4764795878b09260bbc20891c88f17045c01480c10dc61ec48f087d5102637148e48f410c964304a4a82691331085e05480a7042e44f209acf2b005202542fa864122be3b4489e91070152013409a91d10a42146409081090976405414c80db0f721ebc934826904da31f473190c0826b025427c8f2b022e19047689107009a457c89e80a903b600a406087b10f5a204c3d2813523925fcc208c1a929e904d67958401089a10443c5841300ea01cc09a863b09d241848f1828d2b0910ee7958fc7012a17d48ef88c5021210ec8e88519024212ec0cf9015135a272c24b91c91e825e5c92c92f1027e1844b9a49cba3b2029c795804b0052025406087b10f5a204c3d287b70cc603648e481c11e8240f4a4c49ad812a3cac4628121202a17d428c84bb135a125c62791c8935b029c795804b021200a404a80c10f621eb43d287b701b20704a4c82190d0910ee8ef843b127f1b948ec443b812a366c27091df127e09a413d8275218244f473190e9251210ea49fc495012a2314084802901921ec43ea8813272247247a0864521823b4431c8bfd2bfd23162fa852123a2045c24a885989fe29ba417c4950926477c6ea91c88f9b043480a479d892a125c8e8873788d2472230ed1e11ad2441a274cf2b218240f410e86411da2441a0ffc33103fd131e198941e89330cec9b343ad86f248f21adc73715510d561aa933a85df1254249956a859b45c40cf4217ac0240520e9c4cf298506ee2c193d6828b40540868fc681f303b41e9958881eb09a4177409586b60644a41835b059a03d45da80f9028a2ed450283ad23a206440dd805903a60da404a971d042e04747958a1902e20b84a9043ad8c3a077c0f08623127e1b6421840958356528404a4369aafa369c27b8dbc842f2ce459741d3a52a35e207cc35b032203d45da80f9037706ec9ee89ca828b085c4e540f981ea2ed409080f5176a0d6c28c82cd0356528407c8095888204241b48219012a3cac0a281711ca905163e681d281f30b3469640f586b6064407a971901de15dc96884d906b603d40778191036e5c640b082cd0356051407c821785ae28620a2c50d202a15e42bb810909763a4c74a948f0ee6441c263804f2a125e5c50c91c904d23f1c01a80a7017e20bc06c40f5875a615c0a291d10f3a0eb416684e901ea0bb4a8f895f042e12640e48385152a1c7c9ec479d96fe13dc8b043ad81ea0b340a291d109d20eb407c45eb89ee29fa274cd79086b13f45334145859a051469683ad81f6528458581c914b1051607a82cd032203e40b081450366085cacb91e10d8a36545a681c91529051616680f501f21484a8f82ec81f30f5c8df91f11ac251e465940f5828a0b3407a91d112be4c5c07c8d79039229fa07cd1d112be13f45339275152103d60a2819109d20b3498b821701f210d407a95970bd635e207cd827245e565c8a640f5859a06442748145042e4c5c290843501ea565c2f580f9075917ae8f0821706d21264a1c918d049608dc8ec84310dbe1e748ef4499952207245a443ad9302260c6808d911b262c6439083730b2251642eb959f075a1c042f58d88886b148421a8191202a06cc74a948f220e0a6489e885923be3f1c08691ec842f32cc51a81c915cd0516166819109d205140aa94f10932506c1e88217118a474224cc9ad135e2dfc99a859d09320bb2462c4fd09ee231c4628b8f22c1085e0aa94f128360f440a281912562528427482cd1d221484acb859d27ee1c6c394821719a2326c6634cd1a94210c40f098450c420bb499a8498993732cc66f8c9b19c2335c1b683ac859b55144dc82cd2706) (ReplayFast.packedGroup 6 0x20fc17683cb0201031e8ef803b23b2031c0d8c6e523a1031e01d91d9018e441c32d8095068e3f1c01480a5091a06c480a80a7021603043d88795101a49f414a913d03a70a0488f41b1868e02548ef803b23b23f1c01480a5091a3a4474982bf26ba20fc237913d0de21ec43ca8813101a198c14b91c9237e128425381b10ede1722063c34723be00ec8ec8fc7014a08bc1678ecb202a44f4055810b05de2162052c03b23b20d1c86080a5207a087c4ff40a5812a0d1c8ef8fc7006609ec24698730fae1ecc59c80c7227a029415986da81fb019415c8669045e084c94580492392612c331802f102e1eac03a810905d100ee8ef8347012a197c7e384670076398c12383470432191c5fe913d0cbe398c2208095091a00a437887b110260f3442c403b88ce086404a8431220e3f1c8ef848d218209ec10e8f2b007644f4149868d01522ce43d68f0b10ae58fc80a8295023a0ba201dc431220e119c860821d1e5602541a38fc70066477c13d901f0432197c24682b31c3603f480a9247009e029c34080c70c8a1ec401d91c881fb0acc70d8483262a047402881d3015e0bb407e93850969119e04a83470862441c7e3865f23be2e3c86086470482398c5fe913d08ce091e795824708d612ca233c095091a013401484670f621bc25fec28105661a748ad44678882204c3d283cd29ca472423391d0971f02541a38fc70cbe477c246827b006661cc3eb87b316720324063913d014e0acc70d9015099e39948e884b3022e57a4795403b80762ff249fc02d2c0a1f5c3d48498893b092c60082ec8933013408d961488630d1c32f8095057208ec10980130cfe183c32386d90906580c36d850905260ba21a3c095091a478424c834715223cac24e91d9171e441c1128fc7042e00a449f90152c0210c4a57962123921f7425487af23a2045c060493f8052042c49f4b8f893a476424c834715223cac1468095091a08bc9458fc72392612c10b86332c0e04240859015056e0ba224ec49919760d1e24c90c1068e127480a96012abd1276860849d23b22e3c883821f0932478404a848d2c2e1f743d78fc7042e00cc9834b8fa1820d1caaf90c1171e126404a82ad2686313e059953a8f9b476404a848d1e5640f408587cd08a6612c25491d0893b0d1c8608c4f2abd0d1e8608095091a12748ec8635193644f41a39107043e3f1c659cb392b1a57fa1a3c49916fe3cac8f0868f171e0254246823917e208a48c68fc7042e2ce43d68f0b25d6095c80a8295053e0d1cb1c4b7f812a12344cc8b7f0fad326e860849d23b218d424c91e12c02405442d9107043e585c3ee87d32bfe3f1a24ed0c10932478404a848d189e44f43478c9b08623f1c10b849d1671326e8f08095091a4ba480a92eb0fda2dfe3d98b7e989f12648608b8f0d2e4d625fec81303ae100420b80070a5e049c09b95f720c12e3e24c91e1012a123413482851f8e44f410b868f16721ec43d687d51e16095c9758431053e40548df92e923b218d44cc95ff1e560864114811d258a463224cc49904d247845fe91df30f62e3a5fec49923be43045dac27b1f8d12668f091df09322e3e36f91d896ff3f1c59cc033258112668ef849928963f1c8f08095091a00a459c824105023cca59cd13d0152031c3d68f0b25d658fc80a92e9086112668f091df09323cac12686e12f1a47424e5c24d0cca0ab4b1949ad849a5e3224cd0c10c7247840168fc7135a441c9748499202a44f4b229268935b00b404a848d043a58143eb87b313951266860802d25d208ec1568665202a594493487b10faa61cc113867f231a190c24c498f84d2524249fd6172fc6030242cc85f239107ce13481f2905f01444d6424788e2091a3e6c029014e37d4c1b479d805a58a44cc461d813a01443e645318c6e624a295d5d12b650d1e19f91be828b0d1c2bd41358a0620ba04ac14523921874325852b0f3a05148e4861d0c963f1c860893f028a472429595dd23b204d423491d10c3a14c42f080410806025431a8fc70066085c42c87b10faa3b9c10f910703be01549b84859817e13ec063452b828a4724295861d051a1a6a295c1452392187429581348cd700a43d987a910b202fa295d0c11f8e3cac014864b0882263c335811723a214ac233863523b1263e860893f84da457c89e466b9f8e085c8608029017e1ec43d687d50f4a3c2c4cc91d90cd64054974898f220d19ae8af913d1f8e60dc97582190fbe478230ec145239204d48ef861d08d2577449f91d08c3b477c09a814523923f1c30e866b14df09a434d466b828a47247e381350c3a3cac04a85f514de474423391d90cd605148e48653008e3f1c0148135088249a43d887a5306e08649534a6f828a47247e381350c3a194c0238f2b0052110408b849501921ec43d292a7043208bca72804d220d1876860827b1e5600a404a85f50c3a474423391d913321f5c3d992690cd740545e18a6e8c3b430413d86391e5600a408b84950dc203248f087b10faa3b9c10c903d0c8a1f7a0a2c1450c3a19ac8ef8a918c9a1e761468eb08cd7051430e813508823f1c3ce866b23a211c48ec8a9104d24272548c637012a17d458c86df014e47845e190148cd719ac13482751d62593c89e860f23b24b5c80a8351814e0d42335c63716321b8405480a723c244f480a846f8502563a0a2cfc7026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c443855d1c3e1e6c07348879a1a1c841cd81a102663444bea888710160fa41d58cac9a233684aac8dae9a1b343468896571a35377e9a18b0e90630de42ee83df2452515c0a68bd3178e13dcb2b8be10b265d8c9708bdb10de20c45c282d72f4e4f8a575d5ed140a2ca459e883115d535ce599818f156923ce6b985db1bbe164c9b5930703224fac35e97f5034213840a388f32687072452e48f391e62ca44f78b3d070619c44c48aeaa60f377c2c9936b2451377e1ef8d73074e0e6c6ef93ff27d64f7c58781c914ba145494a879b87520b8467b879b183d377e1ef83a706f24fac98381bf03924edc5e38a0b0ce21cd4441886105c2499c5ed8ddf16cd4c1e55a981d2cf535ce1ef878099ff33fc6b952f1907a36a2954c3bb06ce553a67fcda92652224cbd2924a8d4f1a9c5dc4c9f829a54445d68bb3175e1d049544869963e0ea4c33886906e6327c69385d31a5521a6434888f19fd2c5e58f8b1690731d0441c52e7a72636b21aac7410e3e0d549be52d183de5ab46a252c586f2223c58452c196522d1475d8b32a553537c92552758bae3512914d2a924e93cf62c187070baa479a58fc71f2452510258bcb1f163a07bc58b4ec59e7a3b12957c1bf17d53cf679e8efca3e347c44f652a9839259ea94ac5dd245e159c2ff5275941606fc4f7524b8baa5aba923ca69176e06f458d523d8bba50ec2ff5229913e2124a0151eda3da47c60e481c3156547b64f691e1837e28228ecc1bf0b6b28346b68a0a89bb137426d85630b6a17fa8e8d1d100d201b459351d194ee01bc4f651cba732275a447c5d50e0e160c4474d9b89f2298a657c697050a0ab41a386b4868b32bc6cd4145868a05128e4c48d0181470685e8feb0542422a8bbcffb04da3faa89ed13d1d8d45ae01793a68f231e443d1515b8bc6280a8a6c5f10ede4f12791c12f05ed366e8e58f2308a247021b4cd9b06d144f677f826d1dc9441e7c28fbf1d8e52bc7dd50b7a26a09b485c5061807e4a9a1ecc19107b110162028407249540f6009951a831315b40c45033801e00840a4501fa1723efc1369134a02b42cc897826d1f711f9e3f383cc868f1834307834704253f8601f8055048e45ac04e45758af215d2474c8e9009a592a7e3d6170fc61ea4af0488b80a6222a10bc04d042d3cce409922892cf259c7ac81111d8d3c1e11091869deb11a48194ce38d42063498a958f19c53b462db92a89d2b16dca394e938b7252f2748c2d505b20b32732c5e32659395632392a09bb33bfc6eacf271b4f09d47634d95adae1b6a6c9d1031b23086c8c34d89889a4582680d123230e09bc8524ce38cce136266fc4ab25cd335e280916099a333448bb90f099a3334410e8c3121493346772821b1e1d119e30684669797178cb4947378e6e2f2c8c2821b217132be65791c308a63c8265dc0a9163132be225844d1e492f2e5e5873697fb2ff464dd0b91dca08b48524bfd97fa089c1148f2498034ee46c3837b16352ff68c2822b1e1d2f2e111821f2149259e08681151da91f363e68966971f1c4484c4b7faa121c5a59cd00f1eb209ec7f54acd84f63ee24ffc20f0422004cb29485bb0461dca42cd8230eed1f363e6821f044a3b923e6d0b91e4a08748804737a20241dc11490f08d03473485b827b1f790bbe053810b05dd19a6a6b95088cc304a4003461d8cbe4c5229dcf411cca3cea274c26904c1133e566902a895717cc5e54499a8864972237cc27038a2d6a233d40904250d1e0098262859f204c7834247807e5952062c0c500060322122d5c51e76209a0d8c2450361085e014807483635e3c0cf40fd8bba53e40cf81a52b8a064c0a440c7a9f2505405040a59e1614ea04ac6590cba440201dc34700760294548828d0c9a3cacc3d91d9012a086411281f7220e00247f04095868e00ec052828d30f647645488f2b012a12347e38217005203f4883804d018e12a48e8811708a60304be08074818f0254246803b014a0a345488f2b30f647647e382172392612c31981152c0d02961a3803b012a43040528219018e3cac6e19107043e54148ec40c7a1821a44032821d207a13a4883865f25d2491ca8040a5a18200ec1a38095091a029479580c7227a3f1c019826d16721ec43ea8ee703d618d48e491d9049a11ac9aa40c780760d1c14282b32e8502968608347007602542468065005a0294883804d018e47440d8913d1f8e09b459c8b7f0f6247643d286410cbe53942208499259246320d8c03b068e0a14b0090151f8e52443e640c780ca430401d8095091a12a48e48fc70c7e031c89e826d16725634b0240c7807602547e384ab068e3a4474982852c020acc9a19015016632bc3e640a5a18201941a3803b012a0ae433495e709060294b0182130476476442d913d1a8e2dfa052c03b068e19a415c95e7012a540c2828fc7202a46943e6403ba3be00ec8ec81b1068e0b3c7958dc3220e029401f80c7043202548ef8fc7091a048c0808247202a44f4053829904ea58fc3f687b30de2031401a87370c390b3e0638219014a02541a391df007647647e3848d005208941169107231a0b3c7658661202a44f48df82750de24a0cb0e40c7814a0d1c8ef803b23b23f1c0638f2b1b86441c32d81b11b86441c11f812302024054123913d08631a3413a92ae848f0a0415982e88203048c15f84cf26ba) (ReplayFast.packedGroup 6 0x25c5874d1b9a3605ca41bc139279620dc0564ccb968e2f8c79f8de8991f502c2e29413001e53b2612c159071a061a60ad36d17bd015e5ce8b9f1d762e8a029c05300ae49820adc1a102b643b2364c71f06f24b046ac871f182a555c2d386c91b7d3056aab8cca977306445dc801918492ee60c88c25207a002400b80510931169e2c8871f015a1c2c2d349e393c62eba082c5d5083a14d409984090209267e4cf985296b700f4aad4adb991e2b623a9c37f16b516be2ea87410b06492c857888d0ce24cfca338d368a8f4fac2ed85930a8e5f3c90c8df92fea026c6ad90290dea30522d6cd8f0e822b6a0b9c5d72bb216bc99485ad11261d4a064cbb907f603240b98781134e2bc49ff95129aff36646c68d711b0a48ec6be4adb9b1e351456d8d7e93c72eb45db96091765128e25189e28d4f1a9c6cb4adb8d862b6c6d74bb987f603240b98dd7134e0dfc5804a6b94d606f45dc4dd787f603240b98a69134e1e045788b1b27fe06f41444c8fa5ba323a6c1cab7031e2cd268cd56f031e353265ad36d0902295a5adc36715f92bc6578922c91b330a40a68b5a8f97542c36a474f8b365332251c37f14d10a261bf8bb683ab620c3a740c98946515c61a809707f617740b985ed0192164c75793e12a2606445b28a0527fe387c93c8393074e15745df80e70eda0b84141828b041e0a2446c81d51b2d0a2678b91a91f62449c8548d6921e90756a22976f185103262519457021230d404b83fb0bba05cc2fa88910e2632d40d5819127fe0e4c78d81d50f961ebc68c8799074e4674134802f1f6a02fc0648497015246bc144912a9a33042424683a71f6a09a40624cb582e60feca8984a28ed3362c6b78cb51b061da46bd44a387f605cc2518a4e99e31c842ea80ac89470fec0b98d3119e230d49ff8191012e0fec2ee81730bda0e4c6ab8593094649e49c286a91a4d128e678817307f630d404b93ff07260e9c6ab85931d5e128c69787091a31355e44887131a333c6c08a8fb49a1f06f466f4cf182e60fec527817307f630d404b8b01037a2e6a65cd28904ca12dc30794b28ff3183c3fc4cb1996232e2625ca6d189629aa676d36d176521de2eb887698971d046254cdfadb629a2230c461175d21864308d329993149c91f4c4b94ae4b744f14c3587f61e02611d7a525b92186800886096cf28840de8b6697131c246388d1914892b7e280867100d615649bc48d985c2308a074c19701d12186abf8b889097154c41548078baa375a2a9c6a92662154c430476b8e0e35123b4c6c711011d9e598981d15551bce0df8ba68cd32c340698aa489bb28bc52d44a18d521aac5b780d3190910363778593297105ce26e83df0736212c0c881730f02269c9ee8a05304a0e4c070936b0a2a4f84a05857d252a48f4389813325ca0e9c1d482e105160fa4b1c8805100e41d49278849081a1754a12440d99e210348438c4a81c30f7c4d3819127ba609450285dd0736068409980e109421aa43348aef16122b5c58646698d52175c334870d24d519a66788d570e121644b7a44a19a8a3524ac98cec81c306442ee83df074e06844d38393304a57b402c8b6528ae17b41cd85270b26387c35e9279177e157427096e901ce03841d482e105060a2cbb383e9100a201c99884a10d522184b738f19234e5dbc61a44a190922c142508d9f0de64cac66444a19a1e4b846834173909606442ee84dd07be1e044d393dd304a0e4c0d081730e26128458494db1e364d2c7da44a18266072452b8a5b2b2628ea0b9c84b03220f7c3c093dd134e60942ee83a702e606843b3805927d60e4c2f686bd028e128c90084a12a121da4917814b0cd223643b589de91b32c3458195c3160e1634740476b95f6236457b8af307064eb456f466989ba212c1ef8781134e06449ee9825074e05cc2ee876700b2128c1c981c92705128e35e81910bba06849f585ed2b764f543b586b1094619a23b5c1910bba06840a383830b26149c2f68e431d2a510c24c9055245e1dac66f53838d7a4fac0c893dd0bda480425095090ed248bc0a58a3b14b6294452a87090b223a0639086710bce10cc740947e82e713740b983df10961e044d3819127ba60941c9839b27062c14354939314ae277c56b89eca7271374354948d270b3c6408a8fb2a7070e6c0e48a57151a294c935d26b279505ce1ef84dd10961e044d3819127ba60941c985dd0bda164c93c8173160a1aa478c8fb3269704544f041738736072452985d70d523c640b98a3b26aa296a935d3f12dc9218641193312995212e1ef89a70bba13741ef9383270a4dac28a93e1024a0e9c425886105ae3a4c76881a124d64d2a9c2d45707be4e14931814d1619498e55583ad1566498cb7b5385a8ae0f7c1cd83a7037e2e7c9c28bc527520b845ae538586ee5eec5d35383a6fa4bb69768aa4a0d341a456c537d839247868f08a2f81a627ea514ca29145e27d21ebc16107ad4dc634391aaa6ab1c24b7a47678906141cbfa96631c9e1d9cab453078d8613ccb2e4daf8d52531a68dc13308fd20e62ea883889bb13741ef89a68f3706fc5e844dd8f36358a078c0f10a1e1372688c5912e4534363858b4686830d041c94aeb837e2e7a479d4570bea2ccc5758d72906313f435694968f370f7c3c085dd11e60e6c1bc8b0f0b2220c40c893ff1bbe515caf68a0500b2)) (q (ReplayFast.packedGroup 6 0x49041e98459161e2c3402995c52a522b44262ca45112a0fb443897470ef111669b180532b8a1c4c0de93b7174e0dfc8da901301422a747a943d38bb6014c301850724820f4c586949f16210f4e2ed80530296180c28394eb0afa57141d29241037a0f4c1cd845917da30545f5445988b22eac1cd85af06fe2e2222ccbdb17de2f345e343d380a6052c0add4eb0ace06441f681b48297056c527815b13c2052c0ad84dc8297014ca75859320560f4c26a815b0e262a340a543d382b60f4c02995c50736295c0df85b514110f4e029815b29d6164c52b857d0322176c1cd93430baa2a3452f81a10266479a144ca7914ee07bc53d415b82b62c040ad828903862a940299241205653ac0c884d50a0e159c2be8593036a497458183a907a6032c1cd845915ee2cec59e9407166d11661cd845915d21b1c2628833101660941f44459a75a2b82144c15b00a649041cd82890a8e11640e185db15662ad45568507090622244038aae8a8f014c92084f308b2070c55b9389156511660e18aa88513056c2ed8053073640aca7581910a0e159c2c981b507520a2459d8b3d167e07bc59b428987360ea40c8828907d206841bc8133169e2d4441c8b4285130ea440187611621056e0e4815b08b201ac280809f037a2edc5d982890ce204e438585590e691216ae78af12369116602992412db9056e02994eb0b2611640e4815b00d61c4c4488f5282b7014c0e492411a49052e1c998252369032667c8860813f014cae2408b86fe1b0c2d3405380a60fec0458c35012e2c02029c08b07f6014c04f81ab2a25027e0648053013e048c35e409f87f6022c0a5809f00a6515c0b285dd0192278c08e815a813f059406480530a2a4f84a2b9485013e1fd2029c08b07f617d402984850356343a242c0530296059404585dd07f603241cd848514c627f45dc969514ca32d453685ad0a8d1216029814b011617741fd80c900ca0e6c2428593186a16b41448bb7175e4e54b7387090b22175c27e88971126567c3e392e10ab62eb40ba81330d7a11a4b3545ad8bba164c064889b0a5e014c0a5816501160fec03285ed03224ffc5dc86bd24f22bc41c983a70882334c23482690266480438095bb070616b4354919b30ee0bb48558219193116b60b28af11af6323c67e44858296022c1fd80c900ca12142d68289176e179c5d945ad82ca01949ff8af11a5e179c69544858296014c0b2808b0bba0fec064839b090a2ee4727969509c2308c2d647258baa49d22a3c3fb02961e04029808b0bea29a452b8cdf27fe33c451e448599da2eea029c165011617741fd80c900ca17b43c085470f86164c44d8eaf27d6026c00b80530e361d9439587290e4a2bc4b9395310266066c9d095090e0212123e1c14b02ca022c1fd80c900ca1f0c5348a570946179a3e1c1bd0a8f03240b284590296022c1fd8065176e27f414487090bce2ecc9f58bad0a0219c439a85590266151a2f3c5910baa20da2a9c50f23e9052e2a9808b0bba0fec06480651afa179ca2b8d7109ee1f0c2c9976311361af49408d85023e04cc6cb95110ce20dfc92e814b0f891f0e6be94571ae23634b2b8d968bcf022c1fd85531afa05942ee80c900ca17d46cb87810d4e4ffc5dc8d050b320dcc39085ff08d2555c6c6966b240204cc3808c8e8aa7022c1fd80c90aa6515c9f08515290a1fd401e8d7528ae17747278d711b1a365ca888d85086619c429193ff0bce26a468245538192059422c808b07f629aa22cc5dd27d62ee2045c08b07f6269c22c866888ff2d0ca6d8d1a88b30fec4d38dd6875b23cc5a743298d5205ce09c817282b706440ad925c8117246c0df81650652515c2ee80c900ca0e6c6fc83ad0116164cbb193e10d7a618c2708133173e175c354855310321f0c23f8bc5250e2f64425858f08b21b1c34382db170511fe2c8870927f6567a045c32928ae022c0648165013f502404f83fb2521022e064832928ae243c6fc81bf12364edc0b283ad07f6022c5e28bd117be1aa427b847e811717740d094570e264edc0b2890b1ca2143c02c808b2f1a0e649b84e51a8ae516c9db871302ca394412483989ca33ed48d1919d092639446a2490f82ca0fec194945701921454a4287f528124a4404f490b9216241cb04890e9baf0ca4a2b85dd019206445b28dd6991f053c2c88c8e923706fc0b28329019237e41d694570bba01945f58bc70ce2246c5e9965709ee2f842c9976330c62f6c09987c50ab2156c9bc491b97d6515c5e386711236019428a93e10fea4edc099803d0e6a35d42ac84eb17b537e60b2832916ca03240c894570bba0fec6ebc3a703420b8404f4c8f82ea4c44a69484b97b24a1c5e8884b25f51fd6a058c8f0b8a0024a764329986a025c19487f525b20ca49be4daf9ae62d3a3fac329186a025c0e492ec865330d404b85dd01922ee4220859927d617fc234832913c230d406485dd012e2ee4220859927d617fc234832900ca0e6c3fa8a5b27d64ffc52986a90bae025cc1292310e12164444b959f0f8e156c0ba813319a51fd661a80c90bba025c5dc84410b324fac2ff846914ba0ca61fd85dd074e09a404b93ff304a0e4c06485ed073607246d78b05161a1aa40c892310e124ea4449889527561fd443883a9287a065c0da86bf0af21dec39f81a1026600f4b4683290292326493c919a9b5f) (q (ReplayFast.packedGroup 6 0x3f72070c08b017a014c04f80570296505481584e1305e4d8ca7c849b01c203e40de94ef165233bc5a240f9837a54a2070d3b717c22f1c3568cee8117014c04f83a500ae052c35c982f0e264d8ca7c808b01c224040de81d481c3052c02994f9013e015c9b194eb0aca40ac04584e1305e4edc262407b8ce201ea04fc05329f2052c1cd809f0652515c81584e101f203846c58d971af62c6c6b7944502e503860a5805700a653e404f832901c203e422b902b09c2515c1cd811f0ece2c9c354847e823f027c029832901c203e40a5805729f2115c81584e10736515c3cd81bf0d522f140b98bde81f3038404f832928ae052c2fa80f90d4e05344f140f981c2014c04f83290e2653e406993b706f246d4948839881c3014c04f83292a4e515c2ee80570296064407c81a102660eb421087690296027c194945700a6549c02b80f9032217740d08133075a1084029902b29d6159c92e811f00ae052c07044219b6e376c6e68de719ca1b1c3a143ad80a6027c02b94f9262e1c4c242805329f2027c02b931707261c4c1bc972f06f2014ca7c809f0652015c0a583ad00a6015c07c93170322515c2ee814b110d0ca602994f90652108492383290842014ca7c91ec88430ca402994f9029617d4210845908c25b640c789e288b3014ca7c814b2452034c9be92628843014ca0a43298bba014ca7c8057029653ac8159317282a2ee42af856720e20e4c28d925d091e1cfc267922d0652355c5344329832250542ee879929f22ee419484211a921164973432986522a5a267c05700a64c5ca7c83930e26133c242c8910909133e389805306f25cbc02994f91bbd116622c840b16ad11663898f13233a01ac5464457a55e0eb2194c1c9169d0a267518eb5092e389a0adcf391da6125c7a8408baa5e2cca02bc0530736052c02b808b2b8a549ca2b902b09c253e40ad8d4d16a237cc6f483291b71056e144815b1a8a379c5b88dd2851353e45988b4f16e22cea0adc15b26da04e46ed923b1b6d056e9b68dcc81170e6c029815b00ae2a6454b94f913da4db494240578116015a076c139182d022e02995c50e2653ac2b383a5282a53e40ad814b0bea0e6c0769527093e0a2404584570e124ef463c44579b76595c6e842899a8a063cbd49225276e538466e408bab8a1c4c0458725111e3cf4383922502da53bc3e5408b8e3e31dc04595570e160756a77922481172ccc0458dbe81db2a3452b8a5f0e3e03b42e981d5111e3cf498c816d112e4bc44f241d5aaae27ba076ca8326da279a02bc0532b8a03b402994f902b6052c2fa80571a9a332c0c78a0d28ae4bda02bc0ed00a653e40ad814b0bea0e6c38f81d528ae053464f837900ad07568e58a5723b2312a076c1910bba014ca75856703660a240d0813301da549c2cc814b0b261e641cd871308ae35340ea8d9906f211620eac18d0e1248249138fe5199e125c0ea44599bd614dc6dd44578322177402994eb0ace0a240d081332a4e06d41d485990b2653e40a5839b08ae2c5c6bf44578322014ca758567051206d41d4859302960e6c968819100a653ac2b381b301da549c2cc859329f2052c364428980a653ac2b38191036a0ea42cc814b0bba164c3cc815b0736295c3898a8d24120a24547840b03de35321e9c16b08ad056e02995c500a653e4267845907a6052c1cd83a5128e352456d84d51686056ca9e44d5817a1abc02985dd0c061384a0a84d502b606f45e293b719dd056e029815a89ab536c6778b26899f11641e9849b80a653e40a58dcd00a62d3c6f385dd282a0e9409c86031b6e31dcaec84e1081602f441d882522d2126a22cc05329f21354267810900a617d422c8b471bd61774a0a818f0e1236c43898be300d62ee47a9445989aa133c1e9805309ba1c1c1d2845918f113765a994152aae0dfc09c8dbb0ab601ac4a044d58e3e133c1e980530bea0e6c26e94eb074a063c2b384d50a8e2234449933f109251041d4922f28062aba2a3c5d70e821d8c3a886af2be1135602994eb0ace042426a954089bb133c2fa818f099e174c38f83d300a60e6c26e8741111e1c1c9f28751111a225c99f883d288236a41d4941529d6159c0b6922f1551137602994eb0ace1354aab8ab489ab4ddc91787530752465222cc14b00a602f422c44cf899e052c0de8b04899f052c6a6814b1a8a014c1cd84cf0bba53ac301855f0ace1354555936d17a51356917925d0752123c39f875f113a4cc49258d4a899f04240a58053099d11663578fe51fbe179497f43d380a653e402995c507a6052c22c8d7b1b16014ca0a8d6f08162c6c03585dd021206f45db819117721e6479c445987a6014c22c941516265f6c0a58b152c122c7222cc0532b8a0f4c22c80530736505426a8d9919fe363a26ac3d308b23cfc0a5839b09aa36344348bb289ab1c7c1e9955708b3052c69343d387a607240a5810900a647c4210cb310bba53ac0c885930b321e643898b43164e102ca6d920887a7072458880532b8a0e6c96285dd00a65714300814b06f22d4c38f92c08297014c2ed93b500a633d42ed80532482052c1d286032b8a141c38983d3151a11644f689e513de276c338842088b3014c1cd8a5d14b657145468a5708b20dfc96e89c10e7e508cae744218d56487c210922488b3295c2d78a5e87a7176c029814b0c061384a758565074a) (ReplayFast.packedGroup 6 0xcde0fe92e307720eb419b889e8b0b16141b889ec8a9f153ca32476390c232a2155c3b90d8a0aaa2dfc4ed010a1674b0f85bf0ec526262328684923719cc8c747f58b06246c3fa8a4a9237160c1b8883512351fd633987f4928f28dc53b8a890b6a4192357c6c509fa1aba48dc3ad147124068048ff704363fca419c3712b251fd638f8707298a51023e5c103264a1f2c6a88b848f9733540c68685253e339c81147c39bde2fa22e7c5cf0b9a35122adcb3116862c9c33a8f34883f296c0c78a5287e7543c5034395946e1f2c54c43898286107c48040a3874a028c1ca838926ee1f0c1c78c1c872b0fcc05183950ab625f49bb83a50f8606449bb835f071e2ec4a388c5318863134691958a871308641c4455b8ab60fce05183f31065156e1d280a312fa0e542ad87f490670e9405187f5a6ee1f0e3fb95ce8ab706449bb835f071e506c5d8947107521c94bb987091f1e20d461043f387e6506a1cac21901460e269bb839507e2506a051c0a30f860b8c1c5898882eb2f9c0c78dc881470b8c3fa90a70f861fd4051883307122d9c3e187f5014620cc2c8835f14ba01a40de8be1276e04e450e887d110a493c3e38d1102ea2f4c2ad93eb15be2f1a419c38907162b2c4f786730bea35cc9f58b2901421a14036891a8147251c3fa87c307120d7c419982f0d7a164c2c889e3014606f45ac40a389c216440de8bab0ce61c7c05196eb17421aa42838b9e93c717d44fd8a5f031e1c24a008a530d865fd452a4833928e1f0c1c489e3174627ec4198b5893c7278c0de8a1293c706f452b8a8d14e253fa4a3c7c307162a943fa85f50f860e241c5818f128e164c2d1c9e1157a2c1438493eb2fea2c0c2d18b06928f1fd42fa818f0f860e241c583a5023f2c2455e811f160a28749f5887d033e2c0c92781332405201e3fe8803100d1ff64f787fd16951fd63e1838b0e291f0e3fa89470f86278c0b495711ab9278e3e187f513132c3452d8823837a2e9a3e1c2e3128e1fd441187c3305e2bbc5c3959d06be16440de977b2a9e29323e1c8230fea1f0c4fc971f17251f0e3fa87c31047251c4c489e313fa2ea4c17872128061c2443d933f0d7a1384390835f13f62eaca378ba11716141c5ce882329262b7a411d23710fa4cc4411947b173d27f6c1794f313d31644954976493c71fd45528947305e17d43fa818f161e27765828b1127d64aa42c68b029353072cad98a0093131fd438a49478fea573a4a0c1bd1729246e1fe8f4a921f17749f594152d2a2f443be8bd930e22fb2485c1bd172d1fd61d297070fe9240695e925491e7071454647f5a03623cc17187f491e70e941af8d5f1aba33cc4f48d548feb1fd4444d5c914b51fd61c7835f111228ec6018cf70ba2140c3fa4895838a2ea2444c3a5033e04cc9198c3a910f56ec190487790ee0e241c78af890ef2b1c1c58c0a8cef086433b486983962c32430c3b91ac1212eaa687210fe920e638f95348f8b360c5a8458593e227bc3e289de8a73161429c483797ca281c5f38bdd106701a42ac482596922ac40c78b2e90170594aa181bd2a1d0bfe108820f0c320bfa403d72b17cd200e0e08e068ffb071455a47c593ba1f144eb47fb956e07144f847f58b1254ac33985f7263e1cd23f9c71f28051f6e38f87410e0e5b7ca8e47cba6060ee43fe94a48f8b05443fd938a8f875c84ab04767969e1d9c598479b93f2063c52047999732063c6894769994628323b3c6a910ed1d96a7d945e8ec705642f8872b23d213b233bc6772ff91d8600a8e2a8ebf1c846524753941227e450589f306e254723a8d6a51a411d0e339837123591cfe1fa918c8d9301b49e446c78d8a4d02155c2ab25c51abe3548dfe8d4f140c6cd43c7a6ea13fc33a8c2a81d30f1c07445e7807e4e722dad6f3313116be27c84ef165916b6c02918c8b4f31bc63694cf18d515be273938c8ab30dfc2f34235846a0812163c2c72299151e10c8c008a6f113450c45118b024f0a26ed82515e113560848cd6899f00a493444c580a61e2224dc0532ead091e1198246891f014c956448580a6067a1c6c5d91cf9052e0a5851084130e34104447f97ea5942230c27525b51166280898885eb189417a44578ade4152210c2251ccd0f5e14687da81e703ec02c80f2875b0ee49c3412b85c60b9409542ab8fe60aaa194c57931121dd207cc1c701f107560e78a7a82e73e8413d909681ff49741eb982681f3073455240edab022db2070c6ab2419027e2f193a3108d022e1e8941a80f7073455a4057a23e3a942bc885a80a7015c0a58053013e0e94c1787130d7201ec63b95f1244a1aa4636407b813e0e940a586b900ae60bc389805301c201ec357922526c660bc2fa93b7031e03fa03dc0e10116027c02b982f00a65054a7c80ed02e603e459e8b29168a01ec5a740f980a6015c04f83a5305e1c4c0a586b90116038407680f922d248920b9d52714b903e6029809f282a40ac2fa8057305e4d8c270808b01c2063c5f08a0b178e2faca93867102724fb45ed40edb05e53e454694d1305e1ab4a93902b09c2505407c8db71bce03b46ed40f9a6c660bca6093b681c3027c1d2814b00ae014c070982f0d721c4cc178901277903860a58d4a8117027c1d2814b0d72014c02b982f0e264d8ca7c808b017a038435780f9037a489408fc70d2a522d0a07cc713276e)))) (q (q (ReplayFast.packedGroup 6 0x151442487011439059e4f888cd30d103361d2819f026654ec2e385bb0b82178c04180a305aa4ddc39583c506121dec16f86730d7e058c9e285bf0dba4a6414985450d4a1ba44368875249e1f1c20e8a57018e072c1c380692eb62f72063caaf038a2d02041c3a503f217749a48083019a031c4a08a48818f020c06680c71216292a063c1f9019a020c06381790e820b540b34179aaa22e620b3c5910b0a0e1c18440c781461df4a0a830905be0e1c33995d4810703341d281f90bba5b5c05180c71a42254c4a88afd3092166c1c4933502861c4ca9580850106303c3a8868506fa46aa063c0a303f203341d285dd2dae031c4a78b95129a2becc24859b29f250cc1c4836f12ea050c0428083105e1c4c6858c0d0d0a345433a83f52049031e0fc80cd01460bdc06385f5074a05e43cc82c73092614c1ca922102660e240b388fc872b35140c78b90871357bc0ab855a858f2a8c0c78af482f307e406682f7018e0e942ee96d727d605e416a83dd06120b7c3398685279e3f2408a810d1e5a5e6480b417983f2033417b80c715fe05e416340c7812e1df457d941506120b7c0638af30ce61a14bc942f78bea29244ef879b0b36025ca1993eb0a0e29342708a3f0b52290a066c1f90bba0e949a480cc81a32cd457680d1167d033617b80cd071206f45d44389819a297217bc0cd074a07e42ee96d701460bdc4e689cf169e61242cd9433072a25d427098531b9a01946f3836f010a055c0418db72bde315c33a8133265d0dbe99a855a85ef03340fc80a305ee2ad41ca8bd330a62f841b78bc7276e33ea1b7c09707110bde06681f90bea063c6a580cd072a2c3a0a7c0691e2e052e0de8686819b0dbc066882306de03341d2819f026616443909403110a1f1c0a78308819b07e40a583d70bea03343e282f70ece2aca1b8d7052bb10bde0a581f90bea0334582818f154903360fc836f02960f5c1d285dd2dae028cc24859b30a60dc417b85ab02761c4c6b283a52f2e1c94c2480a310ba07742e7802512ea020c02a8c1d05aa03322e7c9b11a86245a2d5d5ef02ae25ac2ad42f78bba5a54042805905ee156ea26888724a903362ad8cd9019a2f7a2adc3630d0a1c3487c91ab233a07f465f8d9e86e3052c0fc80a330a60f5c2fa83890b56173c0998713061208641b8855a8b9f028c0fc814b07ae61241c4859b29aa086418445abb0a617d468c43898146614cc2483a50bba5b5cb4a808500b216ac1c482f782764cd417b871303ba42621c4c0a330a6166cc24944d2d864954add82d5071116ae2d58971266916aea2692552d620774add90348ab71a1441c8d45031e1c249b843d781460e9404b982f0efa505418482df018e5e5c342874323a2156a0a5c1f906de052c1ca8b0d091a4fac1eb82d501460f749e782df061202841b885ce87af2d444ee8ab6872b0e940cf81430e260b1a1c4c5ed01460f749e782df06125d9c52a42c7874a54ec05182df07ae21720a5c3a52a76171c2e285c10bba028cc1782d50efa126c81594eb0a0e15943b982c702960a34af38d5b10b90dbe0fc85f507120e548e5836f0bea1da452d874106e6164416a8585a79e5dac184436f8efa5054184836f05be1a1405185ab235a5bcc53b439585aa07e42fa809707121da4a1984e10146614c52b93cf061252943fa88a1150228dc43886a91c790e2616a81f9014616141c4875327d60f749e782df06121a141b7891b07291d4e54c89e914190e261d281f92a76171c2e293eb01461774c1782d50efa126c81594eb06120b7c06385070aca0dbc3428773228236540a595e71ab62a341c4458585aa07e41d2819f026620cc52f872301464fac9e782df061252942c2889f0b3650cc4cf88492fea138452b87530f96251a419c097305e27b452b883306111da63b48a988d8f1c3409c9488829f053cc4045cb8a061b1a2d5c0a306120b7c1b7806f0b550fbe0e28be0866f43ec77d8227210907e60fc85e1074a4d242e5431581464b0a0fcc1f9074a028c42582d505be0c243bf83ff07520f741f7831510d21c4c55d91b5151a54ac0e583371a190c5618a8d5c90d321a452d484b874a028c42583ff0796172a425c1f9074a067c38980a307ea172c0cb8149008621722e7cfad022a3c422e5c1f90e2913c647993b687133b748d541f985be07e218acd5f1ac227e441a8d5483f361241d280a305aa0c241c4877f07fe0f744be8bb129420554389885d03ba217c14692a7033e4d2430981330276172c82b851d062a40e46a281f91432372c6e488391b8d07e638984f103f235221c4c30905aa0e940518a63071260f42e78d5d14320edc3898de323260fd48da45cfb07a028c1d28a6307120c24c2488891482173c38981f990ba1c241be885f050207e4425919d22563ed48d58119015210ea531c3a5014654ec0cf83d702861c4c42e4a5586e2464c87981fd19b529166f18ded1bc10e26b7f9447256256ecadb83889483225452e4a1986fa0d8c68e4a0b9ace29746b18cad182634fa4fed2ab04cd217684c92e510b9020e041932293f333cc1b38d5c93ef0e1c1b78a488b0b16144ef49e399c237c43bf86730d8a46b49d991b2876f2e9465483b719e5218610d8eee85570df4be440cd819a0aaa2a7d0d7235a089c7a543b98d8a545c2aa9468875b28244fb871f070e164433986c50a9d) (q (ReplayFast.packedGroup 6 0xeb663b84810d862204638437b8ba25c4a1a6cc7106f60d321cacb6508f90d3663883a5072a164c2ec86d52b8a1af4270834d0a2a5fd44fa89db1456034c1bf8c6925c21df422d8a30869b1b54220839518ee014c2fa8a2902d21ae45df8c69029a19c4250834d23a50e5602997070daa0e54c17932715a10dee2ec837a872b0e5463b85930ce214041d68a9f15ba1c7c1dc8c5d2f8a235c46a90c6875b01ac3388441072a042463b85d92b8a1e041d686b9177e0ef46438b790d522ee47a243bd98ee11042ae85931d5e140433883950bb21d0438f83b918ba431c5b7870906fe175c35493fd29d10eb62c997f500b257143c08671072a121409983ad179a116449a8b79218e31721d6cc8d0e3e0dfc56f43958b2617d40698c69031e60bc36a83a5072a5fd40de8add0bd22b521d2c0532e0d0e560de8ad2871317741bdc05326910dbe2ee805330b50c564678e6486131e1484b42f7b0ca0bdc86e8273212d0bde135827922a50b8e0a1959a85bf1cb430c978106b10b567698f7f04563f62163ce691c9107e60fc8f5504fa3fba0fcc27904ee3d6a0cccf6b1f2208a47cc41799d4e3b84139892682eb185c32089ba82cf572cc11981a82c71a6c729414f85660ac45f9411fa1be489413d8fe480db0b8c03640d189ce15bc361886b0dcd033e02c850d09ad0336201935b00b1031e26a81350bd629d2051d62b29f644fa041c6751b6d01b60419377014601b45d440a3819a028c063808305aa034403680cf26ee17d40b381bd1b5d033606380a301060b54068806d019e03340de8b0e819f17d454b8a391536063c1de8a8327d6282a036c0a30106031c06882d526ee01b4067816505be0c2408f8163121e0dec34280a1029d058e0419377018e028c16a80d100da033c1848591070e2eac38f86730e7621ec99f94650d8a2dea08fc3ad1419033e03680a30106031c06882d526ee033c18481671566275c55b8aab154219cc38f86ae819f020c9bb80cd154901b603681bd018e033c2fa841e81a30f1424d40cf818e0c2416f806d01464fac0de816501421a1406791d10b6a0dec78b40cf82ca02843428673070e3c5c0378a5080db020c06382d50bea4ddc0b182df0612047c0b380cf0d0a0d6c050867500da3d2c3be83f50f8a3cb41de8d9c819f17742fa94150b325a543be85ff01a213843a080cf031e526c57240cf95d2033c59d8b31077a4dfa0b3c3a5018e1774b6b808301460b549bb88a502b253e404b874f02760fd43b286c1266a0154bca411f85be0e94063848d019a2c342d18593023d03361d280c72a76064c9f582df0106028c0664163874a031c2ee96d70106028c16a85ed0bea4ddc16f81632396614c45281590b3653e43a78a8d0e2604ec1fa97990d322d84bca416385be028c0638083074a4faca9d819313c20336c24815929f21d3cb8783f52f29031e06680c701064ddc5f28a090a06550c9bb8be5074a60b45ef9563109e493cc169377033e4edcc2c40cd819a031c6ae40cd838a296c063c08326ee031c0668a4102e90336063808326ee058c29080cd0efe0c2416f86730d0a484426a813507e5033606381630a42028c18482df0ce61a140b380a1019a0e1c8d08f1700de45820b3c685010614849bb9849193a60b427687132e1e059c6f1920f23fa36247a441678e2604d4278920e82c7031c04183a501464ddc0b1831506120ea438a937702b21674c1681870e4a04cc0b387c31bc64884a4388c082cf19cc2c481670a065794a1688531a8a21c4354819882cf559c52b4163818e020c1d280a305aa4ddc2f8872b078a1b0418482df0b7e0334b9281630bc21654b6b8eaf18fd058e0b181cb101620da0b1c59114ae1c1ca7f888510aa0fcc0e089a8819b020c0639377104a257c2c495e510a621c46a786a913ce071455540c7814603340bc80c7019a020c051937706120b7c342816302ca0e1c050814f14b9058e0518083018e4ddc0b1939f0ff9058e1d280a301060f14a9d85c70e561dec35f83090ce6067c16f82d502c61b742e085e30b764f1414986a50dd221d442a886d249e4a640668685018e04cc2e296d726ee5a7c0b3984909da53b445884e103f20b1cab183ee858f378c8128be683f32a4cb7e8a56818f033405180c702f31dfc18482df0ce61a14c3c40c781064ddc17b83a5033e04cc0518083078a54ec2e3872b0ef61afc184867305be0b540b186dd0b82178c2dd93c505261a94374886d249e1074437884910ea207c42a9299019a1b042e296d7018e4e7c0a392770c4a0bd495c934f02ba580c8f484e10afa579458540c781064ddcb4f8a57018e6124a7684e12bca378ca558daa819b020c05182d526ee03340bc876506120b7c0fc87fd070e200c4f141f9874a178cb6b953b0b7607e40c982c682f30e940cf953b0106028c9bb872b02f21c520b3cb4b13de2d142819536819b0e94a9d85bb0bc65b5c04182d526ee03343b281f902ce0bde0b2871483f3067c2a284192b76209c63f87272599059e0518083074a178cb6b819f019a0b549bb876506120c541d4816705be04cca9d81f92442031c1d2953b0326178cb6b82c7814661240ac859d010a062c38985e724de42620fcc67303f237940e28be283f304cc2ea870728221c6c0bc87fb169905e60ac859d2626062a0b3c13302ce4884a208a57113e) (ReplayFast.packedGroup 6 0x33c076805901464e5c28286ab12d61744b3f895a814701b431086130d6a033c07684030c4a008c314893103da0f1c20284d70d9a028cac7876d07fa0fec174814f2ba608bc11f824122b211dc17d813522ea451cc46910e878f148403686210c261ad400880cf126207b4201861b07ea0fec0a781f71cc23ac43cf9685245e061a0f6c6250c261c3c40e922481c3100c4df89b1078e2322067c0cf13aa270c2e689cf00da03b402c86210c261dfc35a81ed01c2232c281956310a621c41eb93970a0a268440e983e81c3188430986b500b2100c06689331366481427c840b01c2484a0f6c6210c261ad402c8403132224cc4d99205017a40e420588cb01c314344d040cf93861734719806d01da188430986b5019e232c07080bd132226ca067c9cf019a24cc4d9967f2b6613e44d08853019e21c40f640e1938601b431086130d6a273c07680590022008c00f80191196140cab1885310e20f5c9cb8505134219c407081c5307a5a821ebc06d0c42184c35a86250e1e24cc7ef8fdd0dde0ff43988fb2878f02f4b4743a5874a02421d6c1c911c90e961d2814d12090e968c489168123271c048891286f707dc0a7434d8b0e56c2149c0590806101c2f1953e81c3072c47588e511ea1754070418791ee22b49fa88d2829f188400f80ad029e098a0a8c0590806101c5be412b9a5634942058d26820b06bc7f840ad85263e6c037c06f01da31a40e780ac81db061c63c80ed00de60f405681cb15a102b60568a2681db03b4056c187015a17840828143088e3e2c201812b1d562fc4496845f18f2111c20181432a1a61441d694470af20ea4620412b815a04140378c69038e0e9c1bd410595a204ac05681871c3e04146348c7902a224b4ada41518322061c02c9717126d041605683df074e1fda056c0ad18d2041403781cd15a1041603780ad18d2071c63b8c710e1a05445b6859d00de07340e3810502aa1dc49d7415198d631dc638870d00de41140568c6d02a201bc63481c716d905460c883a72a7504160c3806f126e24d456e8b7911465c746439045190102b60c38c79015a31c463b81051c220e2c0378c7518d613fcb4d924928590416638806f0afe31840828c6d2b66214442483a4820b31dc63880ad00de17441a68c6102a215fc291810509c2142428985f718de31ac42693510e4231d2082cc7718e23184082924f10fa0e966558c74820b178c638870d00de15fc0828c74869b60f45b640ad98ee02b4568937702570d3403740ad98e2318403785d102560e9439080ad15a10e96ab2806e86f71fdc0d488fb11f221020d1c1a91081061e0d18c75074a31dc3a0806f030e0e6c1bd871f06ff0dfc3848872874b01bc1bd834d83822db20d1c06f06f6072c5134187830e31c41a68c69308217843ab819116ca26e40d1942b125a5ba21bdcad1069a31a40c38c7100de2ec41d2834d18d2061c638982d06f63254513834d18d2061c6388143088e3aac5f8928b125a0eb60a18eab088e100cb7f85970bc2117ca868841288e618c0d483f907d66054798437b830e31c41a68c6917622db21a6c18718e201bc1ef81cd039e071c1d6834d06f50eb60c38c71075a235c46a8a9f13b60e9c1ca43ad830e31c4223815908060eb447c985113e90eb60c38c710bc20e9c171437b96d62b3c494892b1c0228921a6c06f18ee17443a0933d113a4cc41a6933b15b10d3603785d1030e31c4b7f870126890c562bf85cd06a907be0f783e71069061e63a818718d201bc2bf85cd06aa31da0c3c187069a31aa0c3c37b062a01bc1d6838b02b2547c2ce8e11030e2fc409981c5145a1c7c1be9802875b0dec03781c115a10dee18a937716d90c56630834d00de15fc2e6872318ee1d041bd8a2702562db41dd889909f213bc63685a718de0b7418a437b8e821c8c037857f0b9a140c0e285f706f62db442692bf03224cfc421875d18dd0d361a68bf1075a01bc2e69375109a4cfc63092e305b231721a6c3ad069a01bc2e6937510a621c4428881b09fe15fc33a83d7144a545c1e386c9038a316c35f8c6328d62daa1ebc06f0b9a4dd442888490afe4f4463a43ada6ee2db41a6958100dd03b6076806e874b07145b6434d98ee0d3403785cd26ea213499f83a518ca4b8c9c58c5f13722dd21d2c06f18ee0d342e69375109a4cfc9bb8b7524b60b7462f434d80de17349ba885110921c7c6528c7680df31cc63b8c75069a0f8c099922118e631d41a68c7707c604cc20e924f10fa20ec9338707074a0eb41eb8c690daa01bc280875f269a32946338add0aae166ca308c9087c7121463943a598e61b542c0858d0b1e31c41d28ad8875b0fbc6398389075a0f8c0c78c6c87df31cc36a806f18ee0dbc5188a2d0e3e1d041a68ca510f6212499f845b28c6513c51543e398e61b5463b8b7516de58241a643ad98e60f5c63486d5088201bc63b8053192628b41b78169190a1ae4bcb8c7109ee1aa41d6840b0aa632221ebc3e307ae0f7c63989a720310f8e1eb8b75071231ca1eec19701e6609a1ebc06f18f20f5c1c28c7318ee0d346b683e310690f5e63983df134e2b42037cc7300de31a41c4809720d23ff436a8c77069a034cb048b6f06de07244fa43c580a6520a037cc73012e60bc3be8c710daa31dcaf88ad118ea15641bf806f1382404c5f843bd89da1dfa1dcc21b2201))) (q (ReplayFast.packedGroup 6 0x24204cc37912d102460e388fe80d325c40348942802f005c4b240698e56077c0f183d102c20d7200bc09100a6025c00b801d03ba078cadd809921320e4c04b8069037e0332034c0970c2a4ffc46881c911565f649f08abe802f007403488b91302024404b88df037a025c029801d0c4e0774007861503c6005c481989b27ba0e4c5c74069803a26040348389120501a600e8981001e123c03489788123007404889548133189c30a871720660c82048c965012202641c4801d0146033c45788d0819f245458f8918814706fc05140cd81a623ba051c965003a070c051981d12d1028e4d388a68137014c0d24099803a25941c4891d131a27440a681c3119902464b8801d12aa0ecc1da83af127223fcb12894280d725bcae6903a80d3063c4c24021a3620c0c86e401d8022077403483f703c6188c01083ed001e007430a8627041a01b407681e10d6a3e9c1d88381065a250a034c06d01da024404c801103c6189c31181dd0042003c00e81df0c2a01ac034893901360ff45ff820d12860cb4869409b83c2077c72d91be812301b407683f5012202661d1896c812307740f190c122da0c0c1f8873e80d301ac03680ed03ba003c0ef801705ba0b64459891f03ce42cc83b833312861b041c588db013201a4772406b83c2078c03680ed03ba077c8b2911d21d6426c14b81e712720b6448f405987ea0bda011c60d2b51007e00881e12a29006613b909080230064008806b0806111c8fd801f11da260a00fc06b0806111c00c88a900d6100c2238019002222ea00cc019002201ac02c8403088e3abc8fd85672e320e9200cc625004626d417e95b713220064147828d26cd006603591fb0f120046008806d00d647ec05189b50121004603680ed013601ac20184471d5e165400880a30032234c47293f311ce0d3442793312f710066051801100d63abc2b3806d01da0064427933100d6100c22385f50382061c04d8059019a5c64bdc890c803301ac75785950ace01640e081cb003222f4b8c8908803300442e89374802301ac7578403088e23d42b380590022008c00f80190396232cb8c81c12d41026e03591fb138e100c22388f10136261ca4080a380d626ac757409b80d6100c8fd89c7088e5082035c05901460384a9394f9002200642ee85fd0136184c30d867d019e053c0f6828500d605447a58135139d0a160708059014617742fe89971339054606781ed029e1404035815083db038405194f928aa23c20a8c0cf00b2028c070952729f2004400c85dd0bfa026c02986210c263d0c79585070e961acc7a8414f80b2028c07095271186232a067c05901460384a9394f9002200642ee85fd0136184c30d867d019e18943878403243e3d4c9048451075a22f2070c0e10146184c31081510d65038605180590c420384b5584730a160dec9ed84d725464a52070c0a31326184c02c933312b6028c4c9895d01c225acb04896281c3028c2fa80110046007c00c89cf1366063c1c496a0819f028c02c84030c42184c067898b138601b4076814f0d7626cc070877d1266269446580bd10623f34285840b1341053e05186210c261ad44c940e1819e262c03680a30c42184c35a8993126607b2067c0cf029e038403680ed0d56188430986b503d90386051806d0c42184c35a899305f603b402c877d134a0a1446480e11062142c4ce4285814617d4383818f071224420a7c0cf280a261a067c0cf0146014c30980110c420a4c1e3897b0d6601b40a78284878f028c02c86210c26176c4c985070d6a01b472742938146054406780a30c4a184c387862112f61acc036877d12624892067c48d0146014c30980110c421acc149837b019e01b40a7c14f05b207da1bdc0a300b2101c2859243057e135a149c613091a028c02c8403050a033cbe69333049a2482142c6130c421acc05180530c4a1c3c00f806d01da24c413191dd22a209c47ee40cf930e25fcb0489768147028c142898b130e25fc3838293019e25ea17dc76b13610a161bd82fb0d7e0a4c142896b01a6162402c81cf039a0f1c48688bf198a239a1e3c52b20bd0dee17d86bf050a25ac2c48293136656cc27c885310e213d437693bb124a19bc4d09685282d0bee142896b01462fcc17d837b039e232a1bdc0590022008c00f801901de0534b5042fb97e6135c05187890c260a4c31086b312d6189438780590c360bec077850d0cfa0534938870712210bee051828512d61e2430982930c421acc312870f278e1c1c91286a912b90a4e310861313221ad4352848d050a028c20385e30526207417d89bf139e261c99c88972fb90bee31286130e1e186c33e80a30f12487c7f289230432100c904863304d219c458c90790152437c1409156850b0bec4c880a3138e139431286130e1e1e2417d86210c361ad4142828f052621e44cd921e85f726bc4e384e51392028c067c6250c261c3c31086b30f124d92051c0590146033c066809113720644b8b942a819f028c06789c709ca01b431286130e1e0164310861b05f61ad49cb850512910bee05188c7019e271c272806d01da1894309870f0c4226bc35d979c819f272403686ab01d9028e03680cf014626d449840a3814601b431086130d6a00440f682e507f60dea051c06d0c42184c35a80cf01461dfc4da893103d904d63388996814701b431086130d6a) (q (ReplayFast.packedGroup 6 0x6e08f801b1839047e00d816500da03b400b8157023e00941af838b1812303c1f5858307465fb42ea888f112e224c6088855107a212404b85350e6a21dc204866f0ce2558c60384e10985047e00d801702ae047c03680ed04c231241b38c5307461aac56b42618b3653ac1fe8024823f01b4076811f0036307a0abc01108be053c0d1411f8b120d9c39083a30d5617449c04025802201b419281430282005c012811f24aa54ec35c82dd05ca306405682610c1e187c38b8e5c823f0c940a187130026009403682dd05ca097c60c80ad0e923972012c3250286006c03680ed004a004c0ab91eb0abe15842b2871305ba0b941fd813504be45c44c4838106f656fc08f402580220c9400b9335033a066c0a08143027601b416e814f026a0094243916f2ad2503409197b2864b004474d818300fa067c0a7801728a5074630a9708833309f4855908104423baa0bac27902ea3c6410d8ef882eb089c10e90f6827b04f413c8ecf044e3eca09ecec11ed208847b7401b803605d409e83fd007504f60ba813d0036086403680ed183206640f38c9a82eb06640ba813d003601b4076832503a20ff419683b98cee19d469e432d827a060c00d8e11211e329c289925910b90c9610c82f780da0b320e8c21905aa0cb417d82771dde425c1128caf2109066610c979100da61ec00d82dd01da06641308f9a833301b49ac4175827a006c10c806d01da05d41fe8c190e9a0664138827721223ba48548caf044241fa0bac06d01da3f6413e8277243a571c86b413d80360c9408482dd0036048c08e813d05ee05d40e88a91043201b430b963307f20ee42018f6f080b088c7b444038452087c7c143f987f208a482943f9a0ee088c85243b980da03b41388277077241f47f4907306a21a5c864907a877301b41119743211107461fa81d082eb0bdc036817483a32a4410c816500da03b41ef819907f20ee413b90c320fe3fb4151804f035e029c06b81d10f9e1ef21fcc06d0c2e58ca0ccc2191f7e3de47d8826b043606646578f86877346141dc90b885ef048ca19812300362f2c17b43b18cea19cc6d942f780da03b400d812304c602dc16e8f9b0d42047404983692b96136a05bc0b70d01098e036909c827b006c03680ed027a427417d413d8246006c1ff806d1522039c09e915b0d2e0c8209ec01b0f15039e03686b8816f0bdc13c827d1eed006e16e821900da0fdc1fd8c190036086419b847f0113153c044822904563c72044d3c12161006e1fb8135002204740918017029e02dc008814f217e01b41fb82191832005c1f6808901ce047404983fb05ba03b400d8153027a52ec216811f0c1a183c9db963304c624040d783b0816f178ca5440258022005c2e185c71da23a540908045004a608c05b43f387ee04d21f7c76d0dad0fae68a952b1a410fa61b1837d1a050f8ea3b80ac87af09e413e8f6e80b301b402c80ec87a3192493d43c7a772361c61443a5874a3a1a1daca61300e299a1d9c3b31c823a0c1888e6a87670ecc62a8e4487670c0c18e8e72875b3a1c72483031ced0e96724831d1d7d0c263c2830921be3dfc86590d11dde02a431d853686af0c749048fe51ea6485c8ab863f015214da163c053148904d6036814f058e571c148813505ca178c0d0819100a61c52163c06d0e920b1cb9883fb154e5e0461e42c780da1d240a785df058e0d5ca36806d0d360fec29e8c3c858f053c2ef83fb00da1d24076829103360b1c2a09781154d0b1e39e8cc90d6a1a5c163437b9fb2435c136914e86af177c966854c86ab561c349434d805a08744744337866e0d341108860869b3c7410e90b086430fd41f6806d064203b2199d09504ee3e72190c321065b0cb41358d46865b43041388f7e85f70bec8608f7f04fa437217dc2fb176a477a17dc27905f50c861fa83ed00da03b47d0909704ee265217dc2771fbd0bde86782771fa1038603680e0829f01b40a781ed01d905463558150841b1144210414f80da053c24f83fb041a5d620c3c18705ee457418991ae85ef061c18f830522f1083610692252b0a1e34837830522f5083618f830720de39648bd4187a0da41241839050820b196c082414f829e01b4106941d00da03b41069289093e014c1fd90e92b96061a142c5b10b760682106c14f093e01b407683fb2eee01b407683f707020fec18e831b050a08344b98293a84e1c4a142c06d01da4a6408f420da08209b47b2414f80da03b424f814f07f63e9c1fb838106065dda0f6c6ad0d56352a0a7c3f703da01b4076849f2b9643a41fd928900a6061c036928907da083487495cb050a053c12f82610166183c30f8b7e850b15cc2b883570bde127c029806d01da3864abb82dd1906033c754827b1c41083603683fb251207b47248e3f1c8e3c020f6c06d2b9643a41fd9289093e014c0769823030f0b74b868c83019e23720a8c6ad17a5053e1fb83fb154d04d61488a732e81038672b82d91295033e54380cf09de13cc53f40cf950e29f42818dbc819b44b48d882751f6d028e0088b65268e5ba204cd56324a2115200bc01d002e2552048c5d10b120d52034d6ff14ad005e00b896d0ba20e7c04880991272073c05188b3038e23fc03483ab07d22014404924f10aa4dd44ac81cd11b64f4c099814308aa2582051c3b3263a1cba048c017039e22cc0e688db11c2) (ReplayFast.packedGroup 6 0x9dc85547419f421cfe1398fde8e7b3e441358f6e8e5f139c27a92fd04bd1cb60508055196e229410a41f9a7d6104209ec13d19a1006600c8f98833307e459c417583e607d400692ce827b04f40ba81988e5701b4393c4d7033d169643588751052215481785a526e91c6e1368cb28107175404145b5843216d238bc23d05ed131e11184c681db03b4056470f8baa1f6a37dc3a7051d1a7e37e869e85c7178417146ed84ca01b20f1c1690349055e0f186f902ad16a62a285a88dcf005c43f409f9d32027a36ec54f00d91b5606892c28417082c7f0466b822e19aa1f0d3251e7a0f8441c46cd9e3209cc77e46c99a021b24844827922511b261358273215510f6922876108791b1e73883051c75151e7d483051ecd06262af818889b74c0426d43c78a8e0f1a362c1cf16911b06251837913d91aee3d784ce8d73046406146b582c23c8a17fc34905fd17ce3e895fe886717cc21946b188a2112c78a46af9ab658ca353c5410e251a86a1487128cef19dc4f9469ba1ae41ac193921e8d3358a477342f985f2255a349c33b05fd1a062cb87128cf719ec340831122423ea47868d6921dd1a068ab8fe5223635a47a9467ba2fa0c4491346778bd62852315c1cf151918a6ac38e751c8e0c4475e43b3ab0e0eca1bdc14102e662541bd45ef8df65e02265c5ef099513e627c8b9b154a073431444f980a617acb9f8b0080d701ac85184f922fd18968689217064e419a27cc327209910d60298a5881e703cc1bf43b5886a18941da443589f210d2312c62b0c4a533c353462b9af2533c312462980a62e92313c05316c617ac61346258c4a36042798a668c4b140c2778a648c43014c5e785eb1af113c627882c68c372c4c4f281cf1649185e89391a704ea3ec2309c0f9174917f638096ff058d17de24780f08bd7071c2f5406980d227822f5c0530bd3034c6ae45e78baa4c622efd30104c90e1e0a38527065a0dfc02e83868ba31c04b7f84f08b9f1c04b7f93b68b8714f40d045bfacc212da2d8cfa91ece0c4c7f2409b8b8e16dc04d45afab8203bc2d743e381f6033a134c26907c5074613492b282cf09a40e8416384d2059a037c26902c501b6036806e80af09a402b45ab84d2185a2d4c2691971169e1348ce2868f09a41a345a384d221622c8c26910b51636134964c8b1309a44ff42cd84d20b322c3c2690cf5161613487488b0309a4a4a457184d24a3a2b7c26918f915861348e588abb09a472b455b84d23a922acc26918f5155e13489448aa709a49ac454f84d243a22a6c26914051516134968a8a7b09a48b8453584d24dba295c2691d61148e1348b728a2309a4c3d450b84d24a72282c269231513d6134982289db09a4b7c44e784d21a82272c2692b05136e134930889af09a4bc544d584d25d0a261c2692c9d12ae13495ca894309a4a3b449f84d2563a24cc2692b8d123e1349584890309a43e4447f84d24b5a23ec269251511ce134928888bf09a43c641fb84d207ea22dc26924fd0a36146806e88b309a4946428f851e01ba145c28b00dd0a06140806e85070a0c03741f584d207d20fbc26903ed0b9e13482e685d309a4174425f84d2097a175c26905d50b5e16b806e84cb09a413244378d6201ba1d3c269074d0b86170806e85a70b4c037443382c210da20fc60d0c223dd40ac9801077910764d38788880f43f478f91b723723d748dd43eba30e1cc48e943d3a1260dfa052d29b0149068e1109620802300440d1439580220e521c7c0112b5d03a600880e8871700443a24387802212aa1bfc01109310236008808c81ef004407b437b802225d21b8c0112f650d7e0088c7e865b0044b74415d80220572192c01108f909be00894a684c300449c7417380224cd20b4c01124a9055e008862a81db01b407683fb01e350fcbbb826f02e5035638f874107460dfa068c01b00da03b41b7945702ae034406a8b351b9e19c435c8dd10d5603c46e0952705ca373c3428c45070e0ff48d340f181a20dbc06a8dcf02d235146e8870700da03b435586b907122f540ab867128ae419466682d90d0a1c4c90d40d582d20dbc0688d4502ae006c03680ed01aa1aac392874101e21b1c59840f18e821c7c38396df194903561b78d4b01a3055c1c4816900a6515c1b797970bea01b407686ad09ee034420580f110320354b0486710a2210cc0c786b90aa62f6a06ac05302ae01b407686ad01a203c440c840b09ee05a4a2b836f2f2e006c06a8b5104c2377428786b923e90986205858109ee01b407686ad07a6305a06ac05301e220ac936840b09ee01b407686ad02d2014ca2b836f2f2e035435c85531bb503c6927837081ab05a4029945706de5e5c03680ed0d720e8c8e240d182ae13dc03680ed0d5a0e241b7816900a603446f48bdf0d72379c3a080d51ba6143c1d191cc81ab13dc21980d505ba3362068c157071205a42fa80d1031e2f8a068c67109ee01b407686ad071205a42fa871f031e2f843a08dff01a21afc3628bd701e22e020abc38928ae0dbc0b485f502ae36b46a2818f1781055ea2b836f003601b40768261164236846d186ab02ad09861c49457003601b407686ad04c22aa45e38157179109862fa818f00da03b43569457003636dc5938db902af1d043634025804a208208fd5d7164e19d45644083870e1f6a012c6730105006e00d838f0049))))) (q (q (q (ReplayFast.packedGroup 6 0x609c49e83e2804b007400584e107ea4a5200ec00b09c20b6416e801d0efa1af4012805f09fa1404050808502da4fac2ed85ff0afa166c04181bd164e2cac591811f0e0e17546d2408397822f245548083178905b635e8d450e4a07e45ea816d17a107e60de85dd286617fc2cc8b2082db19cc2c187071b49021600e800b00be140427e84e1010a51f46d040a180da1aac04294330ea502169f585db178e17fc0de859b1651017e00e800b09c20b74036805f0d5a1aac54193eb0bb629e42ff84eb0ac62a2c38c82bf24bd017e012801d0016138402f82d905ba0fd41fe80a1152e0df416e83fd07ea0b6402f800b09c21df40508a9715361c7c35e8a570b0619cc39d888310e21ba435f86c31516598c04240a18d7a295c036816d014219cc38393e90e6902862ee85ff0b32166c34291d10b6a028478b416d86fa17742ff859b097227dc4f640258016138400e86bd0efa0b6416e806d183a00945108a2313e6162cbe58a570d56175446081330e1e0eec0b68a11114a2762012c2d9003a307400584f309fa140401293eb010b0bdc3a44025985e30b45ae97f5037a166c560401d80160b6416e83fd07f60094b07801d0296021411484ff0a02287a0a5c6d1187e13f450f402585ee0094005805f05ba0fd41fe83fb00da052c1de81f90dc21aac11181e706c61b2415990ac83f3085485590c5210207e419882239c5a347a10acd9304ee1d9c3a141f9874642ea0a5c8070d563f4a012c383004904f626d806c810b60c4042402585ba1c52005c13d00da0fec16c82150aa60fe402f82dd07fa104449e800b100e583c1d187368017002c1fd813d00da104449e864905b208542a983f90d4a017c16e83fd0efa07e4be380a1004a052c77b40258992307438f93df004a1bbcb75886f10921cccbe5822315822b146528aca844705b40de83c2804b1a1cb78811e801701b41fd82d9027a08542a983f90d4a017c16e83f507fa002c1eb81670b0a10441ee85e3033e00647cb85550266088c01284a90efa17ec0fc97710e2230749ab968d200d0f5e036813d001f1a5c985400b801e002c004806d07f60b6409e821507f20b740cf832d07ae15522b3ca3503ed1556208893d0e29154e09e82d900da16ac98644058d2e154a201c5ab26a50fe609e838380da0ff416c838307f6067c0a183d700be16141de97311eea42621ebc3fd07f601b41e285852e6249dc84c41f983f201b2111c3f907ae09dc1388769044641ca1ebc73d080610121c1ca910706060a09ec2f702790c2e8c382232205009640393eb00490bde16c81df87f60bda09ec30b03be0ac4159805f05b20b741fa83fd07f601b41eb813d03c2178cc13953b033e583c0598141028602142d442299866285c0e28b5c80c7158c2b38062810b02140f1413d816e1d0c114813d0e990f5e18581df07f60ac415982dd00da02dc3c58c828617077c15982d905ba0fec185856f07ae17ec16c93eb2fea1a1460e82d90efa199416e806d0cea19c4b798c39185e51bc2aa93068ceb01b41fd874c8ccb30dc6238c5727ce31622b7c06d28fa1a148e783d70bb617fc2cd856f04f21aac01290cc8adf1a140a5920a87af1d2460e430b87f601b405b806d00be0ff41fd82d903be04f4159830b0e9904f6bc6813c86170fe41eb8229844608a484086df210508b611182292101077e1fd80ac8373474c793822d230d017e02f83fb055a3a44056415f84e2451a02fc3fb03be017c02a806d0822067ca9d803d02d1017e15b83f502be1994c13805e82bf0fd416c82b702be4bd402fc3fb00be0adc4b382ad05b20b741fa83fd00da06e410ac383033d06e680a8bfd13e606bc047d1770e89017e02f821505b201b41d1802480bf085433781b905b20ff4036859d011e329c847805f095215ba047c1b9011e0ff404281df07f601b420881e38bc6078a10ac1b9061606e415682d907fa0fec03691a5042a060c00c83838c9a010c0fb430ba5ea167415683fb00da085403682d907fa16ac02f42159522006202fc30b03165274648857300bd06e615b82b9055a0b6416e83f507fa0fec03683830f1a16ac208930f27d6598c396814b0ee2057c0dc837d23a23c0c1388ecc837319d460e415fabc606e40af82148ceb13243cc81710cea3d1c3618a1a8f332b0c9f38ac08ceb05c40de8b5f1e8d052e08f8675183a24f40a596f28ceb19cc33a85b5127a06f45e2478d85ba1c5415b83f5304d0e0e16c82dd07fa01b43be85ab0e2a077c1c18b6929f91dfe3bf8f9904fa452a3bfc27304e23f523b8d127230a09c47d8474980da014c3a4877107fa10443a1477180da014c07382fa8ed71de482787768e870f5ca7b4019a03e006413887428ed342247c8827722451d9e7bd821b1f111d263a482d900da104402985dd0ed202b40d282b3032a1d9c13286ad0d565e4462186730e991da62ee874905b201b42088053015a06940ca82650c1e187cbc887110e9a1cc436f87648ebf177402985ed0ebe02b23b3cfdb23b609dc86c4765a1b63f7413b91dc8ec305c4793475f834a1d762e0872e8ea7054435686ab2aa653ba3a7c4e90159146e28d874e8e9301b43a4875184be02cc1e2474fa4e602da3a4c06d08221d023a2cf571eaa09ac7ac474384d63de23a0c053015916b62d6874104fa09c4b6a45718ae201b21ebc3d71f66) (ReplayFast.packedGroup 6 0x4aa08fc5bd0b66149c09e8f3b096e080408f822f1d9600ac09c81ad02c6110c0b3816d1d1239b41808e7882db3b2c015803502a3125c0a841678a4e04f479d816c82c73b2c015822f064604e6145853d208e09d40b1411f8272059c08f416d9c3a05b4a1a416780860804293852d0ada157c1684139823e16f42d98527027a3cec25b823f0a7a0804c3b823f0272110c293813d1e760a040158167081e102c0a8816d1a95054605486f10f5a3c2c12c41398886149c09e8f3b1d124da40ef411f8b66170408f85bd0b66149c09e8f3b096e054410081890ad615b41ac8527027a3cec28882151cf238546fe8e351cf6125c22881391641085610a8365045a08a4709422d860a0cbc71842298a4e04f479d8e6d1bf639bc24b845116410856293813d1e7608541148139060a4fe473642298a4e04f479d8e371c7237dc24b84511a0d0856293813d1e763874706813927f100e6200803922d63e7c4074201ab3208f414585b30b82170a0d6c1ad1d1a09d470b41979c4a09f4759413d827a065c0fcca6f0515065e09e852729461704a9d4167832e3a240b38e16832f15ac2b6835903f208043a58229032e384c10a8e0e845339b47268215865e33da100cea1032e38920fcce15032e39e20efc56b0ada0d647508e791cda393474e874b065e1cc469041ad84e609c47114197806a125c23083cc82db385c3a58e2482cf18dc24b8cba82c7383471283131c25057e3158890827b17042d9813d30ee069209ec13d008615a42af84790482611a09ec5690abe04f423c851102a30a2c191413d8b8216cc08fd877034d021604282710ed1028608f908d04ee028208fd01504e2028680a8f9504d63dca041c2b32629017e89c833304e209ac7be402594ba22546af400b801600941fa83fd07f61b52005c02501060b9402f800b07ea0ff41fd806d0142047cbc884e8823f047c03684d50e99047e036855709ce17c4172801b09aa13a427a825f02c61d0c05985892a76542409d85e5023d04ee0a894ef0382161a08fc7650e6208b460e40a187ea009404182e50036017c00583fb00da028409080ad082216ac28485132bce4c3400c811f28a21a1a08fc11f0382576c1d88c50814302841fa802505ca017c00583fd07f601b405685ab2bce01b405684112a7601b405685ab261a00642c28f970b8e606c0cf86e31eea427a050c02500be0fec03680ad0822059c2418739033e54ec9ad804502d1009601283fb00be0ff40368585027a3972042c73d1f550096036800b00be0fec05684e7010a02843af802509da320a063d0c51f9609dc8dd40a187f601b402f80ad0d3a002c3a7408580da002c1fd805f015a139c05b8085093e169c3be8025018e5174067408580be0fec005806d016e02b43af80250dba007202fc3fd07f601b402f81df047e028409d80850d9a3c3a042c06d07f6002c02f81df047e0fd404280a10276057c7828eff04fa3b0a0afc16d00da08fc11782e504323754036815f0cb60f7c1398f2f06620a5c10087e10ffe0efc0d581af1db2040c2f1848314de0cc414b865b04021f843ff83bf035e3b640d683c10eae1f943ee88110fd2380c702848d1e6e12bc2008633107e3d3434784e30eb21d6c12d80030826113c222879306320c04292415f9df23bcc1398ef082770fec1fe83f500be077c04280a102da08bc11f821900da065c0fc827304e23e24036827104e61234026815f02760a5ca578fcc827704ec10a91e483f3065c1fd83fd014201b40fc8223a30e09d47d541f9814201b41fd805f032e0fd40ef808502da08bc11f8241043207e488182751f0907e60b8848d00da013410a8a6f00da47148db8275052e441a0cbc3fb07fa0fd402f81df010a1234050816d045e01b40cb912321c644bc02684c70fba29bc40886632261065e03680a100be0ff40cb912904fa3e420cbc06d0142017c1fd83f503be0214246816d043207e40cb95d2842b1144331802f1d9107e603680a100be077c11790e504fa3e020cbc06d0cb60cc4b0d87dd062e0c644088a6f0cc640fc247914282db0904036816d0efe44d20b6c06d02da474c13a8fbe82db1dfc036415f94de01b2068c4530d62465a042c08501430fec395408583be08bc11f824100be0fd41fe83fb00da02140bc848f01420344139827d1f2205c476140d181a246040b88f1e81a3034487891851e1e448c14b8f5d14de460a068c1711b4e3bfa050c0a10ec2461a050c06d014203440b88f4e827746440b88f2e81a301b418c80a1a25209c47d94085ae9e077c117823f07ea0ff4036848f008602141a984b9025a324453795a102910216036848f010a077c117805f00160fd497280a10efa161c88a8d5f0e123572050c3f500be01b4005808507f60284ae983890ec633ca050c06d03be010c04280a108b2002c1db93cf047e07741fe83fb2f1217743e2878b0b360dc2050c3f500be01b41fd95d2810b17d40ef82e500be07741fa83fb00da28d40428197304e506c1c785af29de14747e8815f239902162fa81df05ca02149bd8714810b01b41fd819f091e0fd402f8a350bea077c11782e500160ff4042812d25ca052424084b9083d02162fa871502760d4c0a485d103da4452041c77d01a1017e005855d00d90096a9d819504bd007627080cf248a031a005c02507ea002c00e82dd07f6)) (q (ReplayFast.packedGroup 6 0xdfa015c77d005503ce0958231051e01b4114801700a60eb455392cb0c86495c95b982129ae1c4c2238f010a8203cc1288787070e02c492e816109ba46c489690091f6e5b14086819281e704fc0a3806d002e4aec05a80f309f104ae118822925320e9409592992dfe06740cd95872f021bf42e486190c2217bc972806d002e014c12887870d6a06cc058835f0cf904ae141812a8403005c5ad817d06f504ae118929904520e94ac397810bde04ac1268b5b02ee0822095c2312f02094494c8229074a1bf430c86110bde4b94036805304021dd409581ad04e508061189781051e094494c8229074a1bf430c86112b0e17bc09692e5033a066c036805304b2098c13581ad040206ccb1284570af609cc2cf853f08da094c1ab830884e7561c232867c840306b4036805307b61e1c169820084d7014c416979b0f0d098e972805325de0d3c11d922f0402583a12cc2312f0208643aa4253a36a42c48968fb72d8a18f438d42518c321844170867e848b42c464c919e846308a461e8edf045238fa116c05302560e4a114c00b0989088e0a785e30b7d085612580f4841311943414201a4a6060c341978083f7173c2f5889083e302c402e82f483c7004c00a981304c9077e25183770d81071622b81b2835b0d2c79141a9805201c20c9c0c5250642820bac00b04960e420a6c5a1029a2d8c74b88d8826f0cec1188174819b014c3c2806a817704dc066406388a2196c0318678813702ec2f5809a82bb05741ae414987ee062c02983930732589416d878681fb1f8c3df962280df44ec1368fc4804f014c07e400980de177402981a50f160e24b6b848524ca269c2f68009004e06a451a803d008a0b8434281490d0e0ee4c4e414985c20f1c1cc85c71f6246640a4912704ce0d542f29098829342a431f8f1705c2042405480bf0a6e1ec43d691a10faa3c2c09095ff20063bdc975961f235101be02985dd034a064c24289a70292014c03740a1814240520d3cd2d038a2e6a0cbd83103c501be9f085d924ca005c1928013071a164c2ec806f24022afc7a0860f032e02b2037d301032e02b403782e11aa5065e13282d704cd03de0c880f68317050c3894187872e3b6c0424167873a059a08fc1cf039a047a0bcc2b10159031e063817904fa09e47b94179959a42ca042c0852a0d054e0a9837506f20d84606415387d230a41b38c04827b0d542ac41378b6209d4912917b062641ba066d12120860c4c8ab40bb80d229b204dc069141900361c0861701360034762987701763e441398faa817709d413e9122801b026c09b83810176003413a90e1045e07d43068cbd05de3fe2006cf83045e142c29e81f503e63ed47b08611001a0c4c17e8fa28177026c09b802f080218bc1c081d90cb601347ae80bb1dda0cac0668f910d1a094422d813d1f45033604d81371eba0a54026822508a200bc1e688170f5601d4066810900160baa09bc381026e09d413e912503f2448a09bc3811f5e3e440fc8273044502ee3ee88110d5a198a04dc38122523ecc0ed82710152461cc3b81f91d8a466c2288029080218cc04d91af208e123c10c822f20a243dc02681530fba02ec408813722d5054e026865b03b63bb4406832b04a607ec8ae813d85e20bcc3cb409b84e2461c0fc919b0c661c0404d853d03ea07cca5881868137114420081db043208bc87b865b00c619e4385870522d6203c94d860b04a62032031c45110c6219440887a90cc602f410b402b805601b40318571066a14f4242406380c600ac036805307e21dacae28335015a05b415985650e52181470d850f05d1018e07385db00564f342b283f101361dd2015c13d00c6183401582dd0c1e026c9b987728057126c029816d031602b41e4818b00c605b4036802b05d2014c32386510b5a08fc0f8808d02f22c32046cab903260f12015c02b07921854307860d26c601b42cd8e4b256a16dc3b986d926ba0ba426586ff03e2054c55c808c831705b4031864d00a60c8409c4063802e018a0c4d2250e624872031c0632482062c036818900a609120c5c16d00da1d040c4d30b03a21d1c3b9406380c6039c02980ad02db01b4255877907921642031c06301361dca031c06d0a5653ac9b180530bba180c1e28567146a4d740b4822f00c5059e1d18d3082c70e7c587413d8aca53aa09cc00b07fd04ae9ff8786823f047c04889ec823f01a408f941b05c60ea452b81ef14b5047e0e3809114110356445816880d303544f08069025627ea034c11f14760eec034412ba8360ea4034ca5d01aa047c51d84350736529444e93312eaa1c04386806881ab10d40b281cd149e01b406a8a5c823f047c527843514b6024452e411f94ba01b408f8a57305a035621a89e101aa296a08fc43526ee0e6c2bf936d0e1a179c4468893267e212408f812b13f628ccbef8a5a82570ea44f08a5b04120aac509411f8e1a0e6c2f3888d267e510452d402b8ada157c100802b031617042d981a10a4e14b4bbf402b84c600ac2e083c48057047c01585270b7a16cc09e8f3b096e35143c4813d0a4e3cec144411f823e56f2015d5bd0056047e26b828c8057561c100811f1cfe39c4015828b0d8e0c1c2478eb28057047c73885b30b823a34095802b034e080473f8281091e0c1c0cb412b9d1a080473f8527027a3cec74f85bd0b6612dc0d6806d07ce) (q (ReplayFast.packedGroup 6 0x9241fb8087035a24bc42f86111fca16c41cc818105f2152c09e4087803a01041148f671efe0c9c7f283f70492021a020c17b04920fdc1cc401d813e01b40208eb9013e0104124801d00da021e00b83990e26060429397270bc2226ca1382850dea0352020c01d013e0104c3b822901e638fc06792b7010d033e1148e3f00da014c0c58786810f61dc11480f3013e01b40208e3f007a098c1d6801d00b20a3c00b8053033606740c580f71772356c389821905a61104043852f065a09149268e4303be137442380cf0a3a08c4a3a8cb1242903de00b80530f0e5de41e940f3803a25cc37c97810525007604f987700da0074020822901e6092475c839107321a6c03583392836014c1358673245503ce04f828f00da0104c3b80170452014c1d28c3d154e00f4079817d02ee066c0a186292f024b942f786190dfa0804445857b1e02122481481f1090e623c81c81b32c6e13c408c921681e704b401e806d002e014c3c3955b03361784bc092e50bde1ad45dc86fd01ee07148fc401d808261dc02c8229003a03c41268d17026a03d200ec229051e0104c3b824d003a5e34342846b207212cc03682ed057e197c02980f31d720e44982940f0c4a0464b1b401d803a0164147824d00da010411482ed2f1a1a1414a844108d612cc81c80fb029a452207dc053076a033c2f580fb1402140c310414d8152484c8fb87e72c7d007602c828f049a010411480532f1a1a14220846b003a484c90a91f7079a204c8a487eb25d6408202ac055302d01061148109008205340d0809f051e048c170811d05ae484c81681fb244612f4a5f8049009e58bc88b41fb813e0a3c020987705c201b40d0865f260a08a486e9225064e0c748378eb92361027ec3b80590452027a0d0d87700b208a40d0809f813e03c20d0c14d008261dc114828f0246437490e811d242618d481686e32446370c88b821f099a17ca0a6c04100b208a48a9809f87e61bea020d87700b208a408e812303f6010484b8fff229226f437091551b86439c10f821b229e44b4322846b0cbe4b22020c1fb008261dc02c86a5045203c416b8123023a0b840768053013e123424a95dd21a24844756902103424444b1896330c1a10ac2178595012610cc0a641a1843e0a2204fc1fb30ee0164352822901e20b5c091811d04861eb478581a1204238bc37086e52062409caee865f1da23a4c04f41a18d1a0b5c09182e104524bacb0e8857034247bc88c86af00b9068609182291b86442c888805d0dca193c0d09112848761dc02c86a5045203c408480c483f761dc02c86a50246047411480f1021240e40fd8035048660a406180a91ffd090e02c86a5045203c417081090f62204c1e6844104b245242258685229d07ee114987700b21a94078914521964074346803330521eb478592eb10ae481c6e1910c81bf08a47b3831f1f6d01a60348a990e12037a0d6c24320c1068623592a082db08a461e833900d5016602c828282b300cc34c414f84525a5cc268774827b22442f593b681c31c4ca458399302a0e44223815908ba47e202cc05907e60e9a02cc3a7027a038402c84e904be02cc0a785e329b205b49ea81a082db10642f24059874e04f407083f705ba0b640a785e302da60842ef847301660974a6c84b5034201642a193d51dea15cc929957282db183c32794d904c904f61d383ed0a9e12ac2398017045205b42d1877707162e342b282dd0b6e14140a794d9096a106c28f40e187ee03841d98229035a0e940a785e30d3e04f20d6c3f701c208a45534107a526293a066c22904e502d61148fa91efe0c3c7b340a3845209e408a8f0d061e3b8a046c2e105ae01b45fb8009304e2fec0e38b5480b3099437b847325f9009e013806d00a60164240819e80b3002cae287130016014c9b3805300da016407385850bb6041a02cc05300160bec03640278016009c24280430119009e02c802701ce18442ed8053020d016601386490016014c9b340278016009cae285dd00a6566438980590ca9009eae285dd0c02014cbcb8425004d016600595c50c02014c2f68685066a04e405a805880bb017400b83ed0452014c066828f05060a2c16b80f3074a18a461e8aa70336067409682ff035a4b94bc082df0c22187c37e8f0103f60f6cb8c80a316ca4d1c24586e7096507ee00b93ff2f6a027c36984d32d7e049413083c7029a46b2066c3ed074d01761f68391067e0ce41a1839902b208a4b7f80cd01160f3c173828305160a340fd817b033606740bf90df024a19ec3b785f100b903361f6839907220ce411480cd05ce0aec15780bb00d605ec09240cd802e0fb414582d7019a09bc1ed428d845201aa144c65b086109e67bf81151ddd09de77d81150f3909ce1ea8bbd20c509ae02986770c4e073c23742638452391c73a83031d09096601a80a92142125c29440df80d22a6a05dc229093214f405d40dd80161e0a05ac60f0dda02cc05a806d0e5e17241e49788800b037400280de84a71db40c64107a4ee069203dc0532cb217ac03d8be681c749ec4b99426803b1384259801c8163591426740638c66018a02ec0e30ad201742e480b1020d028e2f080a32891094638096ff03f5041e08384d1264108c6029837706f21b12104c299041905362d086730299064e12480f4828f184c5cd413d88e604f2095c19125a6) (ReplayFast.packedGroup 6 0x206bc8847e80f7004c2a782e0808f001c0098fc10242473408e8f271d960a04881847f009a183c03d8007010e00a4084844d00e61e8c4088dc523a609042b34013800e3f0489b80a9015a04848e6811d1e4e004c220844d08a647148e980470ca608d41208e5503ee440c8ed92972d463c1a009c0071f8244dc05480ad023a3c9c0148121239a04240408013238a11dc24982350c8e440c043804d1bea01ca009c0070242020405681dd008e194c3c5819f263612d4a518595002609049534087800e05c40b5918720ba08f4bc74081800e02b40848081238a2f2c7a04081800e3f0489b80a9015a4734249843b2c0e474c0cf863b0482110c8ee407b94de4712035c0070882114421591c480d3001c49e4063af6e34b202cc00705f5014e00587888027001c192813f00260202020c007213100862dc875c803b00748a9827d1f410076138873e802b067c003c059000e008400383f7000e01b45378015091e01041114015800e01b402c85110082003400a81f303ea52c405d4015802a001c036809f045204542888a6f003a086411780cf00c5010609a8006802b001c1fb801504523f94020800700da3edc06f830700d1010600a800704523f947bf83f7063a3eda00ac015000e0164010c3f301d90056003806d0452123c285845f047a151c7db400780b208a402080070df600547f285f700a60a2c0104053803a001c11480151da601047f292b71f9e00bc0c592991f521bec7ef80530222046c72f8f5f05163dfc18180871f6e27acbe187d71fb2205433186df091a2f0c7f14021802a001c11480411fca4adc7e7818b25323ea437d8fdf1c4e38a400e8ed31efe0c0c7db81490d4e5f0c7ec8451069a3e3411b92de802b1bec003804100b208a4010806b01e2005403d92b722ae045406a407b802a00a411480590df601ac0788021008201ec8ab8151241101ee00a800700d608a402c86fb01e24a640c5807b228a432c8b980a9060604548cf879d2f8647fa03dc0150452016437d806b01e2008424b807b079a205c3da8115018901ee114800700b21bec03580f103164a6400a8029004211440a890972242453c18197c322590056114800700b21bec03580f10042010400e8f091c1638247a98eef01524a6495b80330c723c3479c815b002a2c64181871b052a110478e8219302a1a9c7a592df043e09da035c6fb00d6027c145406b8516008400380f30a79008637d8007008208a49128021091e0a2a010c01d04521bec7a8805922a602a40108007022a010491280f121ba4adc10e92050c7e0562010c007008201641148eb7244a445c94c811522f6008482380f121ba0c0c3ce91b101c24872010c229046e08bc0104007874e0a2c0034015851e007402c82291e1200547a8405d899a1eb4267401582b61302003c3a7051e001c020801d00b208a400a805d22ae3d4c7f2806b244a02a408a863902b2086410e83910676446a02ec05300ba01ec350878680f70e9ca91801d04521c4c2f085492852165c05a80a3013606149df82d3065101761d3801d05c2017434093be80bb0e9c02e8006802b0e9c003801d04523bbc81d827902d600544f0805d85c20e6200ac229074e0a3c02c9097003a09e47bf903b006202a405f87ad1e16017414a804121be1c4c2f085492852165c0668c25277d001e1d3828f003a0164114828b187a38fc76b8015000e410c771903b20de3d9c014811501f5001e114828b1c7e30f476b8127002a03dc00e80590636425c7bf8eef03b602a4018816f00f63fcc085804b099e1ec43d2800700e222d410c833701120b5cb17407b81ee0a2c00e822906363bbc7bf8059212e38fc61e80e3011201ec114828b1c7e30f476b812f12e600740c181b509f101ee1148e3f187a60e4195828f059601ea071c64301c503de0208229236a0e9c14580f681f718e40548159017e0cdc04487ad302e3c2c14a963e81ef08a414791b1216218e471f8059225a3edc054801d1e3a038c08a864301120562020c3a7008101a600e8229052214f42b08f0d22f603cc7d44041808201641148069225a0c74145909680d3010400e822900d23c7418e828b1ddd01a614780410e02007411480690516306c553833725ca0cac03d94dd1f6d01ee0548029022a02fc3d887d500f6445cc39908480f7045401480bf0f621e943ca804d2c3606a4303817102b242c2034c28b00821c041148c1b154e4b941a4986700f501767bf964121b9010602083a70515010638083a70082066c03d80f701f606cc034812105c20172034c07b01ee1c0400e822902620e4c116833900d209e418896c7022a3c32098c7012dfe057c2fe40fb82aa0d0207bd22f283605841c9407b80f603da020c3a70e020074114804100d603ec09882e100d209e408a83271ecd04c6380822900d60e441cc816d067a48bc12840fbaa46053c0989427027a224416393ff039e0e441708a8c81ef014c07b407b8e12094403d40f784a21682079c115019d018e7a89205243a3f7c88b818900c50356054802908924282067c1f900b208a41458275228a14448a79811102e1eac2288219045e085c873409f803a01641148f0904ea3d42043ced305aa08749748f8c808300741148eef1dc60c9c7a9401db0ee007402082291f6e3dfc18e831b06063f947b392991f510106020801d0452)))) (q (q (ReplayFast.packedGroup 6 0x3c9c0158fc1007202b48078109008e440c11b918702e252643d387cf296a0b0497c91ba808f001c0098061024a011c8ef80071d1a0b840308f27019a00e40568e8f0e5e0b942fc8784808f001c74682e100c23c9c0668039015a3a3c0848013201e3f04053800523a6021c8dd872f024a020c023408780960a8c0d78fe71019020e00380611e4e00ac00291d30026403c7e080a702121db42fc91db054e017410684210976471422084a70a310186003802b007202b4009900f1f82029c0848123239a018411c82e1220602d425591da80c3001c09191cd005600e40568013201e3f04053810900c2440c05a91db010e02340414087800e00e405681090026403c7e080a70056048c8e68061220602d48ed82b3010e0634046d1df000e00e405682b30056004c807800b0eda0b9c8dd82a30119021e00386670f161362030c0070246001404f402b800e00148e98039217608ac10f8f272206048c04f4005800e00e485d8e8d1d1e0014051860d00563c9c04391030476084410980610186089c8c381450d0a16649d891de8187001c00280a3010e440c11d8013007202b41a3862d1f8242ec80780a702120562043c00700563c9c00280a30c5a183c7e08039217602b410e80870fa613a4aff4087800e004c8078fc1007242ec019802b1e4e087402581090f4601d4a4c844102e25a8c8c34055889a124cafc98368057001c00280392176004c8078fc1014e04240918055239a440c01591db016a021c6c8402b800e004c807800500aa440c0278123239a028c32290bf049a47143168fc1007242ec01980ad0212008c30e84bb00560a8c8dd83ef23bd00ae24980a701b61eec3dc88130f5e48e40618cc700560b9a043c007000a028c32291c51f82048c8e6849300aa440c85f8013201e1afc15384bd19865654b514005800e3f0401c90bb006602b4009900f014e042414a82b3055e476c8dd80cd1e4e048c8e681af097a00143dc87af018212342498086819b001c009900f007202b41569103009e0abc8dd82b323b60a5485d8fc1014e042405dc21d01fa5882051c007007202b4979910301460864170824d04963c9c8c380bb23b6197c1348e1b2cca19f205dc0070026403c7e38fc08147001c009900f25e6440c027803921763f04053810901463c9c09191cd0176086c8c387df23b6197415384bd01b61eec8ef879500165a8c10380930d4502ee00380a31e4e048c8e692f3220600e40568013201e3f040538109016a476c32f92a11c361e2cb4c40a3800e004c80792f32206013c01c90bb1f82029c084821d0fbe476c15396170fc61ea43df949901ae06bc0b881bf2376461c1f88bf680bb013c153952c8073001c01c8647046a01748814039800e035406680bb1f82028c79380290026403c025809b20ba010c01c810923a6033c02e9103045e07dc06c91c501be01d4220806b0a76129c99640df814e1e4206cc029014e11443c89836819f001c06a80cd019e004c80780a31e4e012c01c8fc1014e042432986d7238a1144c1b87a10f6e03648ef81af0eda46ea06ac007019e3f040518f270052004c807804b013641740218039014e042414a82d705b6036c0fb847d0f76191c8e287a523a6114403a40cf800e026c82e8043097602ec06682d705b607ca066c00723b6028c7938fc10026403c08480cd2206017415386530c8e471410691d2819b001c8ed80a31e4e3f04009900f045e3b2c89b91df00160b9c05840bb800e026c82e80430176008c02e9103045e4a9a02ec00701463c9c01c8fc10026403c066828100ba44da066c0070136120482e40bb800e028c793809b20ba010c7e08013201e042416b82db05660ae423e81f7226e440c8e286470412474a051c0070072004c8078fc1014e042409191cd0146440c05a91db019a02ec25d80cf226e035416b82bd098646ec08291d281ab001c06680bb09760424009900f1f82029c01c8123239a028c88180b523b608fc01184ef0b1a2fec0368008819f325c159860d1c35033600381090026403c7e080a70072048c8e680a3220602d48ed82950532074c89b40bb800e004c80780a32206013c01c8fc1014e042406d87bb0f721e543f482030c12196c8e986470986325c12b9136816b013c15395328147001c091823f040a027e6e191ce8137001cb824039800e067c00380391e4e4da4003809b00da00e47938123239a474c37191db1b863ae4185409b800e00e47938123239a08647e08013201e130c23e91d306a2471201cc0070072474c10c8205220608848c380070c8e06c201cc0071f8200a403282190026403c053866f044a06e48818ecb226e026c01c885f238a18cc228809f082a203c7858254813f001c42f91c508020b5c009900f1d9644dc747806d1d1a4b7c349916703b63f04014804b014e0424297809f20ba05fc233978e813f04a45bb4039800e11f4285853d238a477482e8533007204a409b91668137001c1508299053a476c8819109237502263c491de810f57748e240818e0e1754b33407b80a6011e00391de8027001c8ef800700f6011c85d801305623f0409091cd023a3c9c040800b23a60b9c229822b133219ac3eb4081800e01ec02390bb002604747938fc1005204241619103043a020403686850882085c3d087a325361f4c77386072c360cac0ba8153230d) (q (ReplayFast.packedGroup 6 0x40028031000e004c00191cd048248d2000c007000647347e08119000e007c00980051d1a3a3c0158f27007e00048818233048e5c3c65e859d056e082cbb34001800e004c0158f27007e007c7e08003239a00040028281047e44dcbbc80a50f5a0314a19848d029500ae003802b2206001c009828100a244da015c01f25d2001c00192352399007e0038fc10006473400080130d7e001480780a7097a043c02e9103003e3c9c02594bf006d007e0ee803f046600aa001c0070026001400f828100063c9c11f803180c203d2001c061000e004c00f8ecb220601341408001000a03d411e8241230e474c0b88031052a0ac415781a3201e46ec3f18111010e1ea4001807080630124140401f800e44dc003801f1e4e00c40038047003e3c9c347800500c203d47e08029015202fc3d68f0b061a095a028c00700024a5c0548fc0808f001c009801f1e4e0004002823d048208bc8c38095220605c4026829b04061f8c3d4803313c201c403c9525005e110479d91c48067001c018c1151f81007e0038013047e3f04002806101ea00fc000819f0886477400f900f105e61d423883eb1839007e00380a900264bac08687ed0f6600ca000c0070026001410c801f201e00c403080f51f820a04053913725d61fb43d98001239a0434019c0bf018a00d424695fd2389000697587ed0f66029c25e810f017e0004a5f4031800e004c0188033006f0a0489b4033800e004c00f900f00623c9c0588fc08063001c10c800501ea00dc2b386470371007e0038013003e3c9c018864725d2440c1108033230d00de003871680674d8400a4031800e007c79380131f8200a410c800523a606e41129103056e3b2c65e805b0d2644dc30691bb22ce076c34780a92f1e0a7c519825b1276417403386610fd5007e0038219002600147468e8f0066001c7e08013003e0864002806101ea0a0489b80a9239a00fc028809d220618c43f687b300620c2c8e9846b238a00d424986b88063001cc3a905d0062046405f401f800e3f040038219002600147468e8f00c203d414091370152007c019c2b7197a082cb1c401f800e004c10c800500c203d4140913700a200fc04e8469238a11c48e9844122060c2c318892f30ea1fac8ee82cf20b9004e0038013003e0864046401f802600dc019801f000e011c024c00505d500ce003865d0cb2020a00fc007006e00cc00990bb000a01248e992e9093a440c8c3801f0fba1f4c0f589b7063647145fc905c803f001c8c38013015a02bc7e08037003e3c9c002961b06560cbc8b38867025a04540b8818313c10126003806d002602b40578037003e3c9c01990bb000a3a34747863513321f443ec929b1002019433c844108a247140358521094e01240c889fc8093001c0578005206e22c402491032c26507c152832b07aa46ea035c007003e3c9c85d89990fa24a6c00980ad015e00dc002808922c60e24b769037116201ac02491030c1e584c15282c5237502261c4810280cb001c036801f1e4e42ec4cc87d70f52019400980ad015e00140449103071222c2044c0071f820454338821680cb001c0444037800e05e4009401f800e004c00f800700c200cc00990bb000a61d4124819320ba00dc17682b70562440c89b80a52f1a1f44a1791d28067001c00980331e4e01941248007011b02b4030800505620bb2041d1d325d2440a032c007002600cc793801fa30e001c02890bb296a0c6c82e803d025a007c0564033800e473400990bb00ca020c01992e9011a440c8c38cd1127e18f48ee94b506364a6482e408d800e020c8e6801321764ba4881821d013e023489b409f843a01b4016803902ca5f0a046c00505621272041c007239a004c019854f000e42ec00992e9220608740168005226e00e40b891870496020a01cc29b2c421f8c3d4804d29cd00ce00398848027001c80790bb1f8202b4009803300723c9c0238007000a023417582ed2ff2086488196170d761f72046c0070096042c0538295055e0ab48dd80bb220500e64d68033800e02b485d800523a600cc10c821f011a440a019c007007247148e990bb1f8202b400280331e4e042c0258451306e59243d0929b00c2585c88182ad05d500ce00380ad000a00cc11c808d855a01841764033800e00e48e284012176474c7e08033014e075c0029103009e585c3ee87d30f1e50bc09380610326461c4db8ed72969018600380468073001c8e980050072018479384690492118a030c0072176001411580610f421e8c94d87d32c2e266488182370107011c07a4061800e42ec1158fc10216012c01980750882001405380612206585c02e87dd09761f4c3d789992392146a030c007217608ac7e0810b015a001411b82ad141e0aa482591ba8073001c85d9187063641740039187136e4a64a5a4013800e1afc00991ce805710f450d4013800e004c793900f1f82473408784bd0066029c4e59103009e02d4153821b01b6461c3dc87af0056471424980c0805711acb514013800e403c8e684bd1f82043c05386bf0dc6474c0098007201e3f048e6810f000a47142598d770926491453e4013800e473432280130432087495291028027001c80780b525e6440a002c00700c23c9c009900f000a474c7e080392176029c084879d000e00ac0308f27019a0b9c023c00b23bd00ae003801300c2) (ReplayFast.packedGroup 6 0x296a07ed33714ad00961c48a948037297401293ff0316006c08f8a5e8037006c0c54025832600940e289e0804b064c52e81ad148e047c52681930007000c52d401b836a2962001c1a500064ffc0dc80248007069452c81b10006297400d8713020e074c54680fd02ee295c1bc8a3b0e42564c56b984323e604cc24894ad14a506e60e393ff13f5069606981b8804b034c503401b838e006cb1289fa803717d40e180dd039a2784b2f81d300360694aef8a8d0e2600920e9c39f14b9070e0e198a7036107160e68389148d070e0e389fa83730e244fd41b5871206b48f089e08367166400441b1839a2782068c0d12341002e005852280c7002c03141078016041a0a3c00b028d059e00581668297002c0a541ad8016269a0d3c00b034d06ae005841c81ff002c07f40c9801603220d4c00b1961069600583d88343002c448419f80164e6a0cec00b2f49066e00596b281eb002c07a419980160b9a0cbc00b05d5064e0058a3c8317002c5274189801634a20c3c00b1a5d06160058ce88307002c693418180162c020bfc00b1a5905f60058ae282f7002c5cd417980160e5a0bbc00b07a905d60058d3282c7002c69840938126002209bc57f2861025e0058b9b070a2a92045c6710b4a12fa004c00b02ee058c0458137173a025c5818175140a00240bc4175812e2c0c09b81c914a1025e0b18b9d011604dc04b98a7309e528469d8ca11a72032c034857f1a6a56cc42688292b2234dc077817482ef05dc09b8d3f0d560e840008069082105de5ce8163826e071c0458d3b012e04dc0bb81ab037e34ec0b189e482ef070c09b408b8016022c09b817702fa34ea0bbc08b026e075404589a3026e05ec5e4801504de05da0bec9a7165606fc1c48bc882db002c3c2802c82c70dbc1ad408b82fa002c3ab808b0bba393c4d3813702fe141c0c0816d01a6058c5934181826e2ca40df8bc682ff002c04585f5134e0d6c0b18b9c82fb0e24045c137011634f20bdc1c7026d058e0df813780163492045cd3b039e022c08f8a78811734ec0e3813702c6238403481552e3234dc0458cc10aa2368209bc00b1a76071c0e688e30c362aa409b8b23062a2ca20bcc1cd1a75058e0b18bc682db2f14045c08b1739058e48383151782073408f80111551022e0b1808b02da05e46da817b07520ebcc338d0882f72c7c59241798116058c0b6809102ef0734595416db09e506c1d48d3b02da07bc6a0416d812236c2045c1631a6e05b40458d3b19d601a4c27836d0e4234e49d28d3482eb073c528416d82c605b20b7c00b0f1200b20b6cd3b039a2c0a0b1c3891739058624b84510209057e07484970105056e0b181cd073e357a0acc00b1a55054e0058eda804f16dc2e380a28017009c0054007800e0d12095c0070255054600382cc829f001c6ec408f800e023a02fc00700bd053600387cc8297001c0c34085800e0212037c00700dd052600391068033001c00c4145800e0662063c007018d050e003913c827f001c9a4413d800e1c9a09cc007080d02de00380b68023001c0084137800e0e5209ac0070f1504c60038e5c8143001c050412f800e42da096c007238104a60038966824f001c3a64123800e209a08dc007186104660038f968223001c7b6410f800e3e12086c00720ed04160038fbe8207001c8804101800e3f1207ec007237903ee0038fb881ef001c7dd40f3800e402a078c007230503b600391b681d3001c79040e7800e44c2071c0072385038600390fe81bf001c8e340d9800e3ca206ac00723a9033e0038fc2819b001c80840c5800e4412061c007217902fe003908a8177001c7b840b5800e42d2056c007015902c60038ee4815f001c7b140ab800e4162052c0071f49028e00381a4813f001c78f409d800e3c9204ac00723ad023600391848113001c7de4083800e3b1a03dc00720b501e60038ff480db001c779406b800e4032033c0071fd501960038f5880c3001c899405d800e3fea02dc00721c5014600391348093001c7c94047800e448a01fc0071da900ee0038faa806f001c7954025800e478a00dc007237d002e003800b003601b401d83a31abd006e005801b000e01b41d1803a803700dc587801b004a001c01b8b0f05c635642e6857f26ee33dc0c894711ace1c8ca0d83a929c6006c2e58a5c806f070401b4033800e00ca01bc007002e01b401b803f1752002c51a802d08b213940f980e90c8e08f42ae813907961b5c93883192e2100fe01b806d17524ddc67b8069039629744dc8b65195a0b940f68c1f041e079c0fe9080806f001c073893d175100ce6278544803b001c00e90048063001ca9d402d800e00ea015c007032d007e15e8252802718d410f92c68007001cb834001800e000c00091db23be1db4002c00b0f01000e003807b000646ec0028013004e293a009c3df000e00141f2918700260bac17682190496092411b823d23a63c9c88190bb0cb60134016942f0c6a1f4496a929b0756080a009c007000600048ed8295057e0ae4159900f220644dc0d7804f0156004c06b87b90fd26032009c0070002476c0028523201e0bac159913701560ae4881804f052a03d410c80031fe2035c32d87bb23a61e5410a81ff230d000e00380331e4e001c001900f0002476c00982c9020208fc0564013800e3f0408c91cc8007001c0868fc08003))) (q (ReplayFast.packedGroup 6 0x18402684932bf5002e007802900ca002c97482b7000e04840cb400b803e00a403296010092003c07b8025017618fc0eb8401004210fc087804d043a00bc00381050242114432d819700160a54067962102921a3c3ee87e30fca204442287a9100245ac03b80130e3a555a017c021004a02ec087821d009a007c01480652c02012400780f7087e263c067865d0536080c3f187a9005e03d4125803b063a0c6c1818101015e4a64052402f8212048403a844d011100a601a8021001e03dc01280bb003e10fc0018029005e025410c804b001211440828641234a092c087803b02e201c43d0929b2c2e0c74067810106061a4432f8157014900be00780f7003e0084017844108a2100c082402f8006007c016c095001100a6a1b8002803f00840078025087e00040568029003e001c05b9391089a205c3d5803f009e041c0a2804b005a00bc03a404f85624ba40cc8197021e0864084804d00e900fe0009391102e1eac22680ad04f6045c01f814505624ba40cc810d0432085a01fc6370dc20154059821905660662016c0bb015a000414a82ad0566043c059821d0cda588200fc16f003e0094056802d0a2e1d4416d8684805b009406480ac803f003c0128001005202b4010812708a20024041800f004a049c010800100521144004879f015a00b400f82ad0332065c11b851324a6156c09d402f84320662014c0f704f602d2012c04f001e0094014805b000d00960f2804f0d4a009413f87f1107a008401f810f009a076400780f7005e100432680f5032e0864120823d052a041401d8149101a114432d8633091a1f743f187e50d6e20443d488010d1245ac03b8fd70cf221142e987030a7100a627081e5009e1a94012827f0fde21b4010803f021e013400780f7005e0424090806500b60414228822500ea1e8494d96170dd500960278021007e0094014805b84821262014c00f000e00a408a812101f900a63268009005203d411e8197052a000c05e80b900ba038403c81030016580433180c500b6203c3478f0b04b501760cb829501ea0864026805d00d6023400580d52c421f8c3d48fd709ae01ea02ec04d032e0a5407a8219000602f440694af0fc603c43d48fd7013d00a608481210a2603cc035807922be1604106805d05360332012c0210216003c288806d009600a4027864d007e02740048051004a0a640548087011a05c411080710f424a6cb0b81d101a902a60258451044a58443f187a900e205ac04fc4d701550276010810b0006003c2888007009e02562898410810f08f424c406d850e013e01f8021001e00040068511000e00b400f8025009a01b42288161009e0414084812100d6029c0438199052a0abc09c81af01ae14f428587bb00f63ccc04a40878a22003c010803f00020034003802d003e01b42288105009e048403580a7021205840178025009a086411e808d02e237d4038406d804200fc007851100020034003802d003e009402680f701c600a4112806d0212048407980a7010e03b41578199047a03c40b880710f424a6cb0b84ab01bd007e04e80f701c2038c03680090212048428684210dbe03cc15180df003e03b204ec009009e0424090850d013a0f3440b87ab013e01ac03c8225042d027e0538530813b0194082810f1eba1b7c15180cf003e03ea027c1970566013c06786df0209013e0cb82b1052a000c027810b1eba01e2041c517019101b6001819702160ac4079404f8006065c08582b100d5003628880010042003c006812302e205dca77400d801a054201fc22f02a100de05380a900b900860108143027a053a01ac0cb0251008601a8405010600d4b00803f014e027401b80f5033232bc0848295055e01b404f804f035e035c3dd8795004212640a64037806a00dc16d84d4806f00d4b00819a806b0324041800104f602c40608219006e003c0af8035000e0274765806d0212048401f80a70dbe036406382a3013e007c3b6850f02d9031e027800f2c221f8c3df80d701b606bc25d801f0271030600780830002057c01a809d04f602c47658199052a0acc089403584f602c4765806d001e03a401a8241033203d414a82af0562042404f803f009e029c0d788b70181008614a82b12c2200fa007c00f018e0084064c003032e0ac409440c794de02b2059c0cf04f6030a010c021008a0052010c021031610a4016836f00a500862f0800f02aa048409f8015004e028c00b8a6f0b762714059802102d20ab40f184a1055e15d4063877b02ba03220aac6bd02dd003e00784110846192c0aa819308b2050a0c9c00f082210640048423095a12a432586950b5605540c98e630355064e22c811908a60062007c64b03263cec21384a9095a129400781ab801204640a184530a9a1fe400c41a580b609b40874115822a000a0cdc1290005064e0c9802d27d6014a0c9c7c10029062e016945700a505de0d5802c80c3039c226806082ab192c00740338066104208fc6410a261ada089c6df01b203147ae80de80a3014422880e6801b02b411e800c820f044c08b806481fb01ac22880f2804b01b407084510205001e23b80070011006e09a935e8007296c0c58a2f0316000c00d8a5d004a073408f89e101fa01a454240fdb09e295c0aa832b14b60db4aae9593299204cc0cd8008804b006c52e8025075e03f4c2789e1163e) (q (ReplayFast.packedGroup 6 0x1e0e4800a800b001400180130016001c379800b01a62eac00a813307c22e8cae280910019001e009800b000a000c0c3817b02ea0054099922102b2571400340138026007c0c3819d02f605d4001806903061aa42eb87092dbe1fca009c1bd0005003e0018017037e006c00b93ff000605945d38b9f003a006400785dd002613dc2ee800302ca025cb048671081a2e8a00fc1c90005006e00b800303924ffc00f8ba7003a000c0b28017001e178c01f8135002a1af4258801b174610241d0802c803f005c0df8002803b1aa400b93ff00062bac00b93ff00321aac2f186a50062034c0138135002a3a4c00d803b004200340cf8ba101162dea00cc0030392005e0c38009a7fe05ec004818f0306003400a80310006005c35e81bd007d005e2e285dd000606f401f954b096217fc022864b004a06ca004c00327fe0022001c017000606b40064003802e17d400181cf034e006403481828033000c0e781630bea000c0e781a7309e056427d9563109e493c04d8454802f060400b800d0712007200bc1cf0006008a008c00b001307040bd400783820032001c1ad001a002c00b801100062e8c0048007174e005409980392ace2d62004c003001606b400b801117460034019804100562e7cb8d8ba6800706b400681c7002a05040998017002206b40068159006e000c0c1802f296e05cc00c801f00520022001c015026600dc0088159026a06b400685e30056000c014c4e10132058a001c003096200d4204818909de00a2017c015026600340b1809909c2018c0178002800f059c0034037802205640d6800d0066010401594b70305008e00580f8801b35740bf8037007a357c0118cf3001a05fc1cf80d30e122e94c53984f283206ec6aa402380464ffc006c03702fe003401ec1c9161500360068ba5309e3554a0d83a91ac205fc6ae81ef1abd00de0058023974a00362f4817e800307240df81cd00162e942ee836b065605940118015026a04cc000801b173e175c3548037001a163c1279355174d00de35e8ba32b262e9a00dc03f0d7a17fc25a84b1036610dc022802480030f140ca80150046002c47f83a100361aac01e800102d2151401b84990295008e0058ba880130024b5a80228007049400140218042000a020c093000500fe28a800280771424001403985c2000a01bc07f000500d60758002806701f4001402f81ca000a005c00b000500b62c180808053173409b4025888210b2004c47b0011008e23a80088043144c004401f8872002200ec6690301006e1d0800680230044001401380124994001400d8012145c001400b803a4ffc50281910146178400a83c500d2002c077801303ba528c1378121023a5db400682e102f2322c23b800906d21a2c0a980d0801b13b40b3800c802701a400e8a050016006c9ff81910146178400a82e1002607841378179308a187c2f281308027007450293ff00d2002c00d82e10322028c2f08015015a004cbae826f1eea05e4b9880408037104427680ac801706441e28027003a49742bc800b00a61dca005c00b003a06440db8d6b140a028c2f0801500d21db4011801b2bd602b4ab986da801700740c881b724ba15dc09a84df0eda002c00dc01d140a00540ee80430256015c140400b83220f1400e81b7026a49742bb84df0eda136405185e1003601a446286cb0d9e005486a8d6b27fe281400f82e1001602b4ab98266801700249a9815302f2002a00ec01d03220f1407f80a30bc203bc0108713031a03740d081a9244d00764e98191078a01a406e82d7055e104400e4021804200540c881dd04de0f140ad816c804301a401081e1002602b2010c191078a05b400a826f02b5007e20880588033167400440138c2a188c359400f828e03e4745400bafc23c72003c021004a002c003801300ce042c001812500260094017800b0042001c033810b0006003c05a801f00520064228802c8053002c0108007004a004c033810b000600cc16d802f014e012c00f800f087e00d402f8029010a05c401b87a1293201cc08d8441234900de14a804b25361edc0d180d7021a06bc15a80a08053007c0058021000e009400980670216000c0148410806b1904348811f254100ce012802f00160084003801300ce042c05f80a70096007c0cc82190066092c11d8085021a05c414c94990f424a6c3db927d2c2e036c32b80c30976579a019c19904320094017800b0042001c00980670216000c05f80a70096003c05a801f00320824228810d001260dc11b85130a2e14343cf87a1010a494c29a87b702e204b406b8ae7038e05f2017c033003d004e00f8033002500a628996a28027002c00f80250042004c115821d025e4bd40d24013803e004c24684108027002c0108007004a023c085826d001e10fc02580370026011caa387a300ea1104b5180508027042c0b88df52931001e005801f0042003c012960100260a5415b82bf00be001c090800301ea02f410c802904da069407394af2c4204bc3ee824b1022021418e841700de0c0c29783d1022100a610c80b9017e043434796210fba1fa412d4007804a007cb0080130016008400780070232190408b800305b616ac33f4013803e58040058021001e009421f8199032e08640848121000e046411d898f0496017c0428171002602fc01c810c802707a413681a501ce) (ReplayFast.packedGroup 2 0x9000606fc0028001000e2e1a000c0090002000a002c0090016003c00240078012001c0014009800a061c0048011001a058c0018187030a0dcc390838902f6063c0c181bd007e005435e81332a6a0562008c00303960042002c00502c60014005c0030392000c00581bf1751)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38384 : (runProg 6 (evenMask 217) (s38384,get4 s38384 0) p38384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 53] [40] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h29 h56 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38384 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7126,(R u1 Z3 1)⟩,⟨Z958,Z4776,Z7827,Z958⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5339,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2484 u80 80),Z6006,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z174,Z3861,Z7407,Z174⟩,⟨(R u88 Z1122 88),(R Z4880 u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z1892 45),Z5480,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2677 u120 120),Z6561,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z349,(R (R Z4212 u29 29) u93 93),Z7534,Z349⟩,⟨(R u26 Z1308 26),(R (R Z5002 u29 29) u93 93),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u56 Z2068 56),Z5667,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨Z611,Z4570,Z7733,Z611⟩,⟨Z1430,Z5229,Z1430,Z1430⟩,⟨(R u43 Z2244 43),Z5769,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z6946 u70 70),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R Z7162 u64 64),(R u65 Z31 65)⟩,⟨Z997,(R Z4797 u126 126),Z7849,Z997⟩,⟨Z1774,(R (R Z5372 u29 29) u93 93),Z1774,Z1774⟩,⟨(R u113 Z2516 113),(R Z6080 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z192,Z3884,Z7442,Z192⟩,⟨Z1164,Z4923,Z1164,Z1164⟩,⟨Z1970,(R (R Z5533 u29 29) u93 93),Z1970,Z1970⟩,⟨(R u113 Z2726 113),Z6646,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4272 u29 29) u93 93),(R Z7587 u64 64),(R u88 Z389 88)⟩,⟨(R u26 Z1324 26),Z5021,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2101 u120 120),(R (R Z5705 u124 124) u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3009 43),Z6849,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4616 u126 126),Z7754,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1534,(R (R Z5261 u29 29) u93 93),Z1534,Z1534⟩,⟨(R u45 Z2297 45),(R Z5794 u126 126),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3351,(R (R Z6970 u64 64) u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7225,(R u65 Z65 65)⟩,⟨(R u88 Z1028 88),Z4841,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1837,(R Z5394 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z6310,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4024,(R Z7460 u64 64),(R Z269 u14 14)⟩,⟨Z1185,Z4943,Z1185,Z1185⟩,⟨Z2018,(R Z5557 u126 126),Z2018,Z2018⟩,⟨(R u56 Z2793 56),(R Z6716 u70 70),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u78 Z496 78),Z4404,Z7610,(R u78 Z496 78)⟩,⟨Z1392,Z5042,Z1392,Z1392⟩,⟨Z2197,(R (R Z5724 u29 29) u93 93),Z2197,Z2197⟩,⟨(R u45 Z3108 45),Z6872,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4686 u126 126),Z7776,(R u16 Z784 16)⟩,⟨(R Z1594 u29 29),Z5279,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u109 Z2324 109),Z5822,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3432,(R Z7005 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7264 u64 64),(R u65 Z130 65)⟩,⟨(R Z1090 u93 93),Z4859,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1869,(R (R Z5443 u29 29) u93 93),Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6434,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z4084,Z7491,Z328⟩,⟨(R u88 Z1239 88),(R (R Z4968 u29 29) u93 93),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2049,(R Z5579 u126 126),Z2049,Z2049⟩,⟨(R u56 Z2843 56),Z6760,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4530 u29 29) u93 93),Z7695,(R u107 Z557 107)⟩,⟨(R u26 Z1414 26),Z5202,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2227 107),(R (R Z5746 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3235 u64 64),(R Z6907 u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4740 u29 29) u93 93),(R Z7795 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1626,(R Z5301 u126 126),Z1626,Z1626⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5854 u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3503,(R Z7034 u70 70),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7136 u64 64),(R u65 Z19 65)⟩,⟨Z967,(R Z4781 u124 124),(R Z7832 u64 64),Z967⟩,⟨Z1731,Z5357,Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z6026 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z178,Z3866,Z7413,Z178⟩,⟨Z1130,(R Z4886 u124 124),Z1130,Z1130⟩,⟨(R u109 Z1931 109),(R Z5491 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6574,Z2681,Z2681⟩⟩,⟨⟨Z353,Z4220,Z7544,Z353⟩,⟨(R u26 Z1312 26),(R (R Z5006 u29 29) u93 93),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2079,Z5675,Z2079,Z2079⟩,⟨(R u26 Z2959 26),(R Z6817 u64 64),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z615,(R Z4582 u126 126),Z7738,Z615⟩,⟨Z1444,Z5248,Z1444,Z1444⟩,⟨(R u43 Z2248 43),Z5774,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z6955 u70 70),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,Z7167,(R u1 Z36 1)⟩,⟨Z1004,Z4805,Z1004,Z1004⟩,⟨Z1779,(R Z5379 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2520 113),(R (R Z6100 u64 64) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3976,Z7448,(R u1 Z200 1)⟩,⟨Z1168,Z4928,Z1168,Z1168⟩,⟨Z1981,(R (R Z5537 u29 29) u93 93),Z1981,Z1981⟩,⟨(R u56 Z2748 56),Z6660,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u1 Z414 1),Z4322,Z7593,(R u1 Z414 1)⟩,⟨(R u26 Z1333 26),(R Z5027 u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5710 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3042 107),Z6853,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4626,Z7760,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1572,(R (R (R Z5266 u29 29) u93 93) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2306 45),(R Z5800 u126 126),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R (R Z6991 u64 64) u70 70),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7244,Z88⟩,⟨(R u88 Z1032 88),(R Z4846 u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1847,Z5403,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6348 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4040 u124 124),(R Z7467 u64 64),(R Z273 u14 14)⟩,⟨Z1190,(R Z4949 u124 124),Z1190,Z1190⟩,⟨Z2026,(R Z5563 u124 124),Z2026,Z2026⟩,⟨Z2807,(R Z6724 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R Z509 u90 90),Z4480,(R Z7622 u64 64),(R Z509 u90 90)⟩,⟨Z1397,(R Z5048 u124 124),Z1397,Z1397⟩,⟨Z2204,(R (R (R Z5729 u29 29) u93 93) u124 124),Z2204,Z2204⟩,⟨(R (R Z3153 u93 93) u126 126),Z6876,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4704 u126 126),(R Z7781 u64 64),(R u16 Z794 16)⟩,⟨Z1607,Z5284,Z1607,Z1607⟩,⟨(R u109 Z2328 109),(R Z5830 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3439,(R Z7011 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3823,Z7285,Z158⟩,⟨Z1095,(R Z4865 u124 124),Z1095,Z1095⟩,⟨Z1876,(R (R Z5454 u29 29) u93 93),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z6448 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z4096,Z7512,Z332⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z4976 u124 124),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2054,(R (R Z5653 u29 29) u93 93),Z2054,Z2054⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6788,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z573,(R (R (R Z4542 u29 29) u93 93) u124 124),Z7702,Z573⟩,⟨Z1418,Z5207,Z1418,Z1418⟩,⟨(R u107 Z2232 107),Z5753,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3241,(R Z6932 u70 70),Z3241,Z3241⟩⟩,⟨⟨(R u26 Z901 26),Z4744,Z7810,(R u26 Z901 26)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5306,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5861 u124 124),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3519,Z7068,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7142,(R u65 Z23 65)⟩,⟨Z984,Z4787,(R Z7836 u64 64),Z984⟩,⟨Z1753,Z5362,Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R Z6050 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z184,Z3875,Z7418,Z184⟩,⟨Z1139,(R Z4895 u124 124),Z1139,Z1139⟩,⟨Z1955,(R (R Z5506 u124 124) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z6598 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4232,(R Z7556 u64 64),(R u16 Z358 16)⟩,⟨(R u26 Z1316 26),(R (R Z5011 u29 29) u93 93),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2086,(R Z5685 u126 126),Z2086,Z2086⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6840,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4592,Z7744,(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5252,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2252 43),(R Z5780 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3320,(R Z6961 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z7171 u64 64),(R u1 Z40 1)⟩,⟨Z1017,Z4812,Z1017,Z1017⟩,⟨Z1784,Z5384,Z1784,Z1784⟩,⟨(R u49 Z2524 49),Z6178,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4003,(R Z7452 u64 64),(R u65 Z233 65)⟩,⟨(R u88 Z1177 88),Z4932,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1991 u70 70),Z5544,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2779,Z6682,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z449 65),Z4340,Z7598,(R u65 Z449 65)⟩,⟨Z1365,(R Z5033 u124 124),Z1365,Z1365⟩,⟨Z2169,(R (R (R Z5715 u29 29) u93 93) u126 126),Z2169,Z2169⟩,⟨Z3067,(R Z6862 u64 64),Z3067,Z3067⟩⟩,⟨⟨Z764,(R Z4640 u124 124),(R Z7765 u64 64),Z764⟩,⟨Z1580,Z5270,Z1580,Z1580⟩,⟨(R u109 Z2313 109),Z5806,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3375,(R Z6996 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7253,(R u65 Z115 65)⟩,⟨Z1045,(R (R Z4850 u29 29) u93 93),Z1045,Z1045⟩,⟨Z1853,(R Z5409 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R Z6398 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z310,Z4054,(R Z7478 u64 64),Z310⟩,⟨Z1194,(R (R Z4955 u29 29) u93 93),Z1194,Z1194⟩,⟨Z2035,Z5567,Z2035,Z2035⟩,⟨Z2831,(R Z6729 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u43 Z531 43),(R Z4506 u126 126),Z7628,(R u43 Z531 43)⟩,⟨Z1403,(R Z5055 u124 124),Z1403,Z1403⟩,⟨(R u43 Z2212 43),(R (R (R Z5735 u29 29) u93 93) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3181 u64 64),(R Z6880 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z4726 u124 124),(R Z7786 u64 64),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1617,(R Z5289 u124 124),Z1617,Z1617⟩,⟨(R u45 Z2332 45),(R Z5837 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3488,(R Z7023 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,Z3829,(R Z7292 u64 64),Z162⟩,⟨Z1103,Z4869,Z1103,Z1103⟩,⟨Z1882,(R (R Z5458 u29 29) u93 93),Z1882,Z1882⟩,⟨(R u56 Z2645 56),Z6518,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z336,(R Z4112 u124 124),Z7522,Z336⟩,⟨(R u26 Z1257 26),Z4992,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2058,(R (R Z5657 u29 29) u93 93),Z2058,Z2058⟩,⟨(R u49 Z2902 49),Z6793,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4550 u29 29) u93 93),(R Z7711 u64 64),(R u16 Z582 16)⟩,⟨Z1422,Z5215,Z1422,Z1422⟩,⟨(R u107 Z2236 107),(R Z5759 u126 126),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3255,(R Z6937 u70 70),Z3255,Z3255⟩⟩,⟨⟨Z925,Z4750,(R Z7817 u64 64),Z925⟩,⟨(R u88 Z1656 88),(R (R Z5316 u29 29) u93 93),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5868 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3533,Z7080,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,Z7150,(R u65 Z27 65)⟩,⟨Z989,Z4791,Z7843,Z989⟩,⟨Z1768,(R (R Z5367 u29 29) u93 93),Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z6070 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,Z3880,Z7434,Z188⟩,⟨Z1160,(R Z4902 u124 124),Z1160,Z1160⟩,⟨Z1964,Z5526,Z1964,Z1964⟩,⟨(R u113 Z2718 113),Z6622,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4246 u126 126),(R Z7565 u64 64),(R u16 Z368 16)⟩,⟨(R u26 Z1320 26),Z5016,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2096 u120 120),(R Z5695 u124 124),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6844,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4602,Z7749,(R u109 Z659 109)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5257,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z5788 u126 126),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,(R Z6966 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7200,(R u1 Z44 1)⟩,⟨(R u88 Z1021 88),(R Z4824 u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u107 Z1819 107),Z5389,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),Z6214,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z250,Z4010,Z7456,Z250⟩,⟨(R u88 Z1181 88),Z4938,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1995 u70 70),Z5550,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6702,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4378 u29 29) u93 93),Z7602,(R u26 Z475 26)⟩,⟨Z1387,Z5037,Z1387,Z1387⟩,⟨Z2178,(R (R Z5719 u29 29) u93 93),Z2178,Z2178⟩,⟨Z3076,(R Z6868 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z775 u80 80),(R Z4664 u124 124),Z7771,(R Z775 u80 80)⟩,⟨Z1590,(R Z5275 u126 126),Z1590,Z1590⟩,⟨(R u109 Z2317 109),(R Z5815 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R Z7001 u70 70),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,Z7258,(R u65 Z125 65)⟩,⟨(R Z1067 u29 29),(R (R Z4854 u29 29) u93 93),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1862,(R Z5417 u126 126),Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6418,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z322,Z4074,Z7483,Z322⟩,⟨(R u88 Z1232 88),(R Z4963 u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2044,(R Z5574 u124 124),Z2044,Z2044⟩,⟨(R Z2836 u120 120),Z6744,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4518 u29 29) u93 93),Z7688,(R u107 Z548 107)⟩,⟨Z1410,(R (R Z5197 u29 29) u93 93),Z1410,Z1410⟩,⟨(R u43 Z2223 43),(R (R (R Z5741 u29 29) u93 93) u126 126),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3226,(R Z6892 u70 70),Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4735,(R Z7790 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1621 u93 93),(R Z5295 u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2356 109),Z5846,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R (R Z7030 u64 64) u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z166,Z3854,Z7403,Z166⟩,⟨Z1113,(R Z4874 u126 126),Z1113,Z1113⟩,⟨Z1887,(R (R Z5463 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2652,Z6542,Z2652,Z2652⟩⟩,⟨⟨Z344,Z4194,Z7529,Z344⟩,⟨(R (R Z1302 u90 90) u93 93),Z4997,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u56 Z2063 56),(R (R Z5662 u29 29) u93 93),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2928 113),Z6802,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z4558,Z7728,Z594⟩,⟨(R u26 Z1426 26),Z5221,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2240 107),Z5763,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3262,(R Z6941 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R Z933 u90 90),Z4772,Z7823,(R Z933 u90 90)⟩,⟨Z1664,Z5334,Z1664,Z1664⟩,⟨Z2475,Z5978,Z2475,Z2475⟩,⟨Z3572,Z7097,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z7132,(R u1 Z4 1)⟩,⟨Z959,Z4777,Z7828,Z959⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5352 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2485 u80 80),Z6013,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z175,Z3862,Z7408,Z175⟩,⟨(R u88 Z1123 88),(R Z4881 u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1918 109),Z5481,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u124 124),Z6562,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z350,Z4214,Z7535,Z350⟩,⟨(R u26 Z1309 26),(R (R Z5003 u29 29) u93 93),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u56 Z2069 56),(R Z5669 u124 124),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2949,Z6813,Z2949,Z2949⟩⟩,⟨⟨(R Z612 u80 80),Z4572,Z7734,(R Z612 u80 80)⟩,⟨Z1431,(R Z5232 u124 124),Z1431,Z1431⟩,⟨(R u43 Z2245 43),(R Z5771 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z6949 u70 70),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,Z7164,(R u65 Z32 65)⟩,⟨Z998,Z4798,(R Z7850 u64 64),Z998⟩,⟨Z1775,Z5373,Z1775,Z1775⟩,⟨(R u113 Z2517 113),(R Z6086 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z193,Z3885,(R Z7443 u64 64),Z193⟩,⟨Z1165,Z4925,Z1165,Z1165⟩,⟨Z1972,(R (R Z5534 u29 29) u93 93),Z1972,Z1972⟩,⟨Z2731,(R Z6650 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u88 Z398 88),Z4280,Z7588,(R u88 Z398 88)⟩,⟨(R u26 Z1325 26),Z5023,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5707 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),Z6850,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4618,Z7757,(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1537 26),(R (R Z5262 u29 29) u93 93),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2298 45),Z5795,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3352,(R Z6982 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R Z7226 u64 64),(R u65 Z69 65)⟩,⟨Z1029,Z4842,Z1029,Z1029⟩,⟨Z1838,(R Z5395 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z6326,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z4028,Z7463,Z270⟩,⟨Z1186,Z4945,Z1186,Z1186⟩,⟨Z2020,Z5559,Z2020,Z2020⟩,⟨(R u56 Z2795 56),(R Z6718 u70 70),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4470 u29 29) u93 93),Z7616,(R u78 Z498 78)⟩,⟨Z1393,(R Z5044 u124 124),Z1393,Z1393⟩,⟨Z2201,(R (R Z5725 u29 29) u93 93),Z2201,Z2201⟩,⟨(R u45 Z3111 45),(R Z6873 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4688 u126 126),Z7777,(R u16 Z785 16)⟩,⟨Z1604,Z5280,Z1604,Z1604⟩,⟨(R u109 Z2325 109),(R Z5825 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3433,(R Z7006 u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7271 u64 64),Z139⟩,⟨Z1091,Z4860,Z1091,Z1091⟩,⟨Z1870,Z5447,Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6438,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z4086,Z7492,Z329⟩,⟨(R u88 Z1241 88),Z4969,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2050,Z5580,Z2050,Z2050⟩,⟨(R u56 Z2846 56),(R Z6763 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4532 u29 29) u93 93),(R Z7696 u64 64),(R u107 Z558 107)⟩,⟨(R u26 Z1415 26),Z5203,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2228 107),(R (R (R (R Z5750 u29 29) u93 93) u124 124) u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3236 u64 64),(R Z6908 u70 70),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4741,(R Z7796 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1628 16),Z5302,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5855 u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3505,(R (R Z7035 u64 64) u70 70),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7138,(R u65 Z20 65)⟩,⟨Z971,(R Z4782 u126 126),Z7833,Z971⟩,⟨Z1742,Z5358,Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z6028 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3868,Z7414,Z179⟩,⟨(R u88 Z1132 88),(R Z4887 u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1939,(R Z5492 u126 126),Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6582,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z4222,(R Z7545 u64 64),Z354⟩,⟨(R u26 Z1313 26),(R (R Z5007 u29 29) u93 93),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2080,(R Z5677 u124 124),Z2080,Z2080⟩,⟨(R u26 Z2962 26),Z6833,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4584 u126 126),Z7739,(R Z616 u80 80)⟩,⟨Z1445,Z5249,Z1445,Z1445⟩,⟨(R u43 Z2249 43),(R Z5776 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3317,(R Z6957 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,Z7168,(R u1 Z37 1)⟩,⟨Z1005,Z4806,Z1005,Z1005⟩,⟨Z1780,(R Z5380 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2521 113),Z6118,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3982,Z7449,(R u1 Z206 1)⟩,⟨(R Z1173 u24 24),Z4929,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1983,(R (R (R Z5539 u29 29) u93 93) u124 124),Z1983,Z1983⟩,⟨(R u56 Z2749 56),Z6662,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4324,Z7595,(R u65 Z437 65)⟩,⟨Z1360,Z5028,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5711 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3044 107),(R Z6855 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z724,Z4628,Z7761,Z724⟩,⟨Z1577,(R (R Z5267 u29 29) u93 93),Z1577,Z1577⟩,⟨(R u45 Z2307 45),Z5802,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3359,(R Z6992 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7246,(R u1 Z89 1)⟩,⟨(R u88 Z1033 88),(R Z4847 u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1849,(R Z5405 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2554 113),Z6350,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,(R Z4044 u126 126),(R Z7473 u64 64),Z300⟩,⟨Z1191,(R Z4950 u126 126),Z1191,Z1191⟩,⟨Z2028,(R Z5564 u126 126),Z2028,Z2028⟩,⟨Z2827,(R Z6725 u70 70),Z2827,Z2827⟩⟩,⟨⟨Z512,Z4492,Z7623,Z512⟩,⟨Z1398,(R Z5049 u126 126),Z1398,Z1398⟩,⟨Z2205,(R (R (R Z5730 u29 29) u93 93) u126 126),Z2205,Z2205⟩,⟨Z3176,(R Z6877 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z795 16),Z4706,Z7782,(R u16 Z795 16)⟩,⟨Z1608,Z5285,Z1608,Z1608⟩,⟨Z2329,Z5831,Z2329,Z2329⟩,⟨Z3470,(R Z7012 u70 70),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R Z7286 u64 64),Z159⟩,⟨Z1100,(R Z4866 u126 126),Z1100,Z1100⟩,⟨Z1879,(R (R Z5455 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z6494,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z4100,Z7513,Z333⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4977 u126 126),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u56 Z2055 56),(R (R Z5654 u29 29) u93 93),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z6789,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4544 u29 29) u93 93) u124 124),Z7703,(R u16 Z576 16)⟩,⟨Z1419,Z5210,Z1419,Z1419⟩,⟨(R u107 Z2233 107),Z5755,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3244,(R Z6933 u70 70),Z3244,Z3244⟩⟩,⟨⟨Z906,Z4746,(R Z7811 u64 64),Z906⟩,⟨Z1652,(R (R Z5310 u124 124) u126 126),Z1652,Z1652⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5862 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3521,Z7073,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7143,(R u65 Z24 65)⟩,⟨Z985,(R (R Z4788 u29 29) u93 93),(R Z7839 u64 64),Z985⟩,⟨Z1754,(R (R Z5363 u29 29) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z6058 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z3876,Z7419,Z185⟩,⟨(R Z1146 u70 70),(R Z4896 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1956,(R Z5507 u124 124),Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z6600 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z360,Z4236,(R Z7560 u64 64),Z360⟩,⟨(R u26 Z1317 26),Z5012,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2088,Z5686,Z2088,Z2088⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6841,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4596,Z7746,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5253,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),(R Z5781 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R Z6962 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z7191,(R u1 Z41 1)⟩,⟨Z1018,(R (R Z4815 u29 29) u93 93),Z1018,Z1018⟩,⟨(R u43 Z1789 43),Z5385,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2525 49),Z6182,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4006 u29 29) u93 93),Z7453,(R u65 Z237 65)⟩,⟨(R u88 Z1178 88),(R Z4934 u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1992 u70 70),Z5546,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6694,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z459,(R Z4364 u126 126),Z7599,Z459⟩,⟨Z1371,(R Z5034 u126 126),Z1371,Z1371⟩,⟨Z2175,(R (R Z5716 u29 29) u93 93),Z2175,Z2175⟩,⟨(R Z3073 u64 64),Z6863,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4644 u126 126),(R Z7767 u64 64),(R Z772 u80 80)⟩,⟨Z1581,Z5271,Z1581,Z1581⟩,⟨(R u109 Z2314 109),(R Z5808 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,(R Z6997 u70 70),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7255,(R u65 Z116 65)⟩,⟨Z1046,(R (R Z4851 u29 29) u93 93),Z1046,Z1046⟩,⟨Z1856,(R Z5410 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6406,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z4056,Z7479,Z315⟩,⟨(R u88 Z1228 88),Z4958,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2038,(R Z5569 u124 124),Z2038,Z2038⟩,⟨Z2833,(R (R Z6730 u64 64) u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z542 107),(R Z4508 u126 126),(R Z7629 u64 64),(R u107 Z542 107)⟩,⟨Z1407,(R Z5056 u126 126),Z1407,Z1407⟩,⟨(R u43 Z2213 43),(R (R (R Z5736 u29 29) u93 93) u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3182 u64 64),(R Z6883 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z4728 u124 124),Z7787,(R u16 (R Z799 u14 14) 16)⟩,⟨Z1618,(R Z5290 u126 126),Z1618,Z1618⟩,⟨(R u45 Z2334 45),(R Z5840 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3489,(R (R Z7026 u64 64) u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3830,Z7398,Z163⟩,⟨Z1104,Z4870,Z1104,Z1104⟩,⟨Z1884,(R (R Z5459 u29 29) u93 93),Z1884,Z1884⟩,⟨(R u56 Z2646 56),Z6526,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z340,(R Z4114 u126 126),Z7523,Z340⟩,⟨(R u26 Z1258 26),Z4993,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u56 Z2059 56),(R (R Z5658 u29 29) u93 93),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2916,Z6797,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4552 u29 29) u93 93),(R Z7717 u64 64),(R u16 Z583 16)⟩,⟨Z1423,Z5216,Z1423,Z1423⟩,⟨(R u107 Z2237 107),Z5760,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3258,(R Z6938 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R Z930 u90 90),Z4768,Z7818,(R Z930 u90 90)⟩,⟨Z1658,(R Z5324 u124 124),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5872 u124 124) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3540,(R Z7081 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7151 u64 64),(R u65 Z28 65)⟩,⟨Z991,Z4792,Z7844,Z991⟩,⟨Z1769,(R (R Z5368 u29 29) u93 93),Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z6072 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z3881,Z7435,Z189⟩,⟨Z1161,(R Z4903 u126 126),Z1161,Z1161⟩,⟨Z1966,Z5527,Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z6630,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4248 u126 126),(R Z7566 u64 64),(R u16 Z371 16)⟩,⟨(R u26 Z1321 26),(R Z5018 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2098 u120 120),(R Z5696 u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2999,Z6846,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z703 78),Z4604,Z7750,(R u78 Z703 78)⟩,⟨Z1519,(R (R Z5258 u29 29) u93 93),Z1519,Z1519⟩,⟨(R u107 Z2275 107),Z5789,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3335,(R Z6967 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R Z7201 u64 64),(R u1 Z45 1)⟩,⟨(R u88 Z1022 88),(R (R Z4838 u29 29) u93 93),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u107 Z1827 107),Z5390,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6218,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z251,Z4012,Z7457,Z251⟩,⟨(R u88 Z1182 88),Z4940,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1996,Z5552,Z1996,Z1996⟩,⟨(R Z2785 u126 126),(R Z6709 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4379 u29 29) u93 93),Z7603,(R u78 Z486 78)⟩,⟨Z1388,(R Z5039 u124 124),Z1388,Z1388⟩,⟨Z2179,(R (R Z5720 u29 29) u93 93),Z2179,Z2179⟩,⟨(R Z3077 u64 64),Z6869,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z776,(R Z4668 u126 126),Z7772,Z776⟩,⟨Z1591,Z5276,Z1591,Z1591⟩,⟨(R u109 Z2321 109),(R Z5816 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,(R Z7002 u70 70),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7260,(R u65 Z126 65)⟩,⟨(R Z1068 u29 29),(R (R (R Z4856 u29 29) u93 93) u124 124),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1863,Z5419,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6422,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z323,(R (R Z4078 u29 29) u93 93),Z7484,Z323⟩,⟨(R u88 Z1233 88),(R Z4964 u126 126),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2046,(R Z5575 u126 126),Z2046,Z2046⟩,⟨(R Z2837 u120 120),Z6751,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4520 u29 29) u93 93),Z7689,(R u107 Z551 107)⟩,⟨Z1411,Z5198,Z1411,Z1411⟩,⟨(R u43 Z2224 43),(R (R Z5742 u29 29) u93 93),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3229,(R Z6897 u70 70),Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4736,Z7791,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1622 u93 93),(R Z5296 u126 126),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 Z2357 109),(R (R Z5850 u124 124) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,(R Z7031 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z167,Z3858,Z7404,Z167⟩,⟨Z1114,Z4875,Z1114,Z1114⟩,⟨Z1888,Z5473,Z1888,Z1888⟩,⟨Z2670,Z6550,Z2670,Z2670⟩⟩,⟨⟨Z346,Z4196,(R Z7530 u64 64),Z346⟩,⟨(R Z1304 u90 90),(R Z4999 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2064,Z5663,Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z6805 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,Z4560,(R Z7729 u64 64),Z605⟩,⟨(R u26 Z1427 26),(R (R Z5224 u29 29) u93 93),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2241 107),(R Z5765 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3263,(R Z6942 u70 70),Z3263,Z3263⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4773 u29 29) u93 93),Z7824,(R Z934 u90 90)⟩,⟨(R u88 Z1666 88),Z5335,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨Z2478,Z5986,Z2478,Z2478⟩,⟨Z3575,Z7098,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7133,(R u1 Z8 1)⟩,⟨Z960,Z4778,(R Z7829 u64 64),Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5353,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2486 u80 80),Z6015,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z176,Z3863,(R Z7410 u64 64),Z176⟩,⟨(R u88 Z1125 88),Z4882,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1924 109),(R Z5485 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6566 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z351,Z4216,Z7536,Z351⟩,⟨(R u26 Z1310 26),(R (R Z5004 u29 29) u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2076,(R Z5670 u126 126),Z2076,Z2076⟩,⟨(R u26 Z2950 26),Z6814,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4578 u124 124),Z7736,(R Z613 u80 80)⟩,⟨Z1432,(R Z5233 u126 126),Z1432,Z1432⟩,⟨(R u43 Z2246 43),(R Z5772 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z6950 u70 70),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7165,(R u65 Z34 65)⟩,⟨Z999,Z4801,(R Z7851 u64 64),Z999⟩,⟨Z1776,Z5374,Z1776,Z1776⟩,⟨(R u113 Z2518 113),(R Z6094 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3886,Z7444,Z194⟩,⟨Z1166,(R (R Z4926 u29 29) u93 93),Z1166,Z1166⟩,⟨Z1975,(R (R Z5535 u29 29) u93 93),Z1975,Z1975⟩,⟨Z2734,Z6654,Z2734,Z2734⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4308 u126 126),Z7590,(R (R Z401 u70 70) u80 80)⟩,⟨(R u26 Z1326 26),Z5024,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5708 u29 29) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3037 107),Z6851,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4620,(R Z7758 u64 64),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u78 Z1559 78),(R (R Z5263 u29 29) u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2299 45),Z5796,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3353,(R Z6983 u70 70),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7238,(R u65 Z70 65)⟩,⟨Z1030,Z4843,Z1030,Z1030⟩,⟨Z1840,Z5396,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6342,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4030,Z7464,(R Z271 u14 14)⟩,⟨Z1188,Z4946,Z1188,Z1188⟩,⟨Z2021,Z5560,Z2021,Z2021⟩,⟨(R u56 Z2796 56),(R Z6721 u70 70),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z500,(R (R Z4472 u29 29) u93 93),(R Z7617 u64 64),Z500⟩,⟨Z1394,(R Z5045 u126 126),Z1394,Z1394⟩,⟨Z2202,(R (R Z5726 u29 29) u93 93),Z2202,Z2202⟩,⟨(R u109 Z3143 109),Z6874,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z786 16),Z4692,Z7778,(R u16 Z786 16)⟩,⟨Z1605,(R Z5282 u124 124),Z1605,Z1605⟩,⟨(R u109 Z2326 109),(R Z5826 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3436,(R Z7007 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7281,Z141⟩,⟨(R Z1093 u93 93),Z4861,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1873,(R Z5451 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6442,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z4088,Z7497,Z330⟩,⟨(R u88 Z1244 88),Z4971,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2051,(R (R Z5584 u124 124) u126 126),Z2051,Z2051⟩,⟨(R u56 Z2852 56),Z6784,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z565,(R (R Z4534 u29 29) u93 93),Z7697,Z565⟩,⟨(R u26 Z1416 26),(R Z5205 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2229 107),(R (R (R Z5751 u29 29) u93 93) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3238,(R Z6915 u70 70),Z3238,Z3238⟩⟩,⟨⟨Z883,Z4742,Z7799,Z883⟩,⟨(R u16 Z1631 16),(R Z5304 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5856,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3506,(R (R Z7036 u64 64) u70 70),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7140,(R u65 Z21 65)⟩,⟨Z982,Z4783,Z7834,Z982⟩,⟨Z1745,(R Z5360 u124 124),Z1745,Z1745⟩,⟨(R u113 Z2506 113),(R Z6034 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,Z3873,Z7415,Z181⟩,⟨(R u88 Z1134 88),(R Z4891 u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6586,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z355 16),Z4224,(R Z7551 u64 64),(R u16 Z355 16)⟩,⟨(R u26 Z1314 26),(R (R (R Z5009 u29 29) u93 93) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2082,(R Z5678 u126 126),Z2082,Z2082⟩,⟨(R u26 Z2965 26),(R Z6838 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z617 u80 80),Z4586,(R Z7740 u64 64),(R Z617 u80 80)⟩,⟨Z1447,Z5250,Z1447,Z1447⟩,⟨(R u43 Z2250 43),(R Z5777 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3318,(R (R Z6958 u64 64) u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R Z7169 u64 64),(R u1 Z38 1)⟩,⟨Z1009,(R Z4810 u124 124),Z1009,Z1009⟩,⟨Z1781,Z5382,Z1781,Z1781⟩,⟨Z2522,Z6162,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z231 65),Z3984,Z7450,(R u65 Z231 65)⟩,⟨(R u88 Z1175 88),Z4930,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1986,(R (R (R Z5540 u29 29) u93 93) u126 126),Z1986,Z1986⟩,⟨(R u56 Z2750 56),(R Z6670 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4326 u29 29) u93 93),(R Z7596 u64 64),(R u65 Z440 65)⟩,⟨Z1361,Z5029,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5712 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3045 107),Z6858,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z730 16),Z4630,(R Z7762 u64 64),(R u16 Z730 16)⟩,⟨Z1578,Z5268,Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R Z5804 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3372,(R Z6993 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7247 u64 64),(R u1 Z91 1)⟩,⟨(R u88 Z1034 88),Z4848,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1850,(R Z5406 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z6374,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,Z4046,Z7474,Z308⟩,⟨Z1192,Z4951,Z1192,Z1192⟩,⟨Z2029,Z5565,Z2029,Z2029⟩,⟨Z2828,(R Z6726 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u43 Z519 43),(R Z4502 u124 124),Z7625,(R u43 Z519 43)⟩,⟨Z1399,Z5050,Z1399,Z1399⟩,⟨Z2206,(R (R Z5731 u29 29) u93 93),Z2206,Z2206⟩,⟨(R Z3179 u64 64),Z6878,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4722 u124 124) u126 126),Z7783,(R u16 Z796 16)⟩,⟨Z1615,Z5286,Z1615,Z1615⟩,⟨(R u45 Z2330 45),(R (R Z5835 u124 124) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3471,(R Z7018 u70 70),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z160,Z3827,Z7288,Z160⟩,⟨Z1101,Z4867,Z1101,Z1101⟩,⟨Z1880,(R (R Z5456 u29 29) u93 93),Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z6506,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z4104,Z7514,Z334⟩,⟨(R (R u88 Z1252 88) u120 120),Z4978,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2056,(R (R Z5655 u29 29) u93 93),Z2056,Z2056⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6791,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4546 u29 29) u93 93) u126 126),(R Z7704 u64 64),(R u16 Z577 16)⟩,⟨Z1420,(R (R Z5211 u29 29) u93 93),Z1420,Z1420⟩,⟨(R u107 Z2234 107),Z5756,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3246,(R Z6935 u70 70),Z3246,Z3246⟩⟩,⟨⟨Z921,(R Z4748 u124 124),Z7813,Z921⟩,⟨(R u88 Z1653 88),(R Z5311 u124 124),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5866 u124 124) u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3524,Z7077,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7144 u64 64),(R u65 Z25 65)⟩,⟨Z986,Z4789,(R Z7841 u64 64),Z986⟩,⟨Z1755,(R (R Z5364 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6062 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z186,Z3877,Z7420,Z186⟩,⟨Z1148,Z4897,Z1148,Z1148⟩,⟨Z1959,(R Z5508 u126 126),Z1959,Z1959⟩,⟨(R u113 Z2713 113),Z6602,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4242 u124 124),Z7562,(R u16 Z364 16)⟩,⟨(R u26 Z1318 26),Z5013,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2090,Z5687,Z2090,Z2090⟩,⟨(R (R Z2996 u90 90) u124 124),Z6842,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4598,(R Z7747 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5255 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2270 107),Z5782,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,(R Z6963 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,Z7192,(R u1 Z42 1)⟩,⟨Z1019,Z4821,Z1019,Z1019⟩,⟨(R u107 Z1815 107),(R Z5387 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z6194,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4007 u29 29) u93 93),Z7454,(R u65 Z239 65)⟩,⟨(R u88 Z1179 88),(R Z4935 u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1993 u70 70),(R Z5548 u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6698 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z463,Z4366,Z7600,Z463⟩,⟨Z1383,Z5035,Z1383,Z1383⟩,⟨Z2176,(R (R Z5717 u29 29) u93 93),Z2176,Z2176⟩,⟨(R Z3074 u64 64),Z6864,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4648,(R Z7768 u64 64),(R Z773 u80 80)⟩,⟨Z1582,Z5272,Z1582,Z1582⟩,⟨(R u109 Z2315 109),Z5810,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3380,(R Z6999 u70 70),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7256 u64 64),(R u65 Z117 65)⟩,⟨(R Z1063 u29 29),(R (R Z4852 u29 29) u93 93),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1858,Z5411,Z1858,Z1858⟩,⟨Z2574,Z6410,Z2574,Z2574⟩⟩,⟨⟨Z320,Z4062,Z7481,Z320⟩,⟨(R u88 Z1229 88),Z4959,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2041,(R Z5570 u126 126),Z2041,Z2041⟩,⟨(R Z2834 u120 120),Z6739,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4514 u29 29) u93 93),(R Z7631 u64 64),(R u107 Z545 107)⟩,⟨Z1408,Z5194,Z1408,Z1408⟩,⟨(R u43 Z2214 43),(R (R Z5738 u29 29) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3184 u64 64),(R Z6886 u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R Z4732 u126 126),Z7788,(R u16 (R Z801 u14 14) 16)⟩,⟨(R Z1619 u93 93),Z5291,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 Z2335 45),(R Z5841 u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3491,(R Z7027 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3831,Z7401,Z164⟩,⟨Z1105,Z4871,Z1105,Z1105⟩,⟨Z1885,(R (R (R Z5461 u29 29) u93 93) u124 124),Z1885,Z1885⟩,⟨(R u56 Z2647 56),(R Z6530 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z341,(R Z4116 u126 126),Z7526,Z341⟩,⟨Z1296,Z4994,Z1296,Z1296⟩,⟨Z2060,(R (R (R Z5660 u29 29) u93 93) u124 124),Z2060,Z2060⟩,⟨(R u113 Z2921 113),Z6800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z589,Z4554,Z7719,Z589⟩,⟨(R u26 Z1424 26),(R Z5219 u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2238 107),Z5761,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3260,(R Z6939 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R Z931 u90 90),Z4769,Z7819,(R Z931 u90 90)⟩,⟨(R u88 Z1660 88),(R (R Z5329 u29 29) u93 93),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨Z2435,(R Z5954 u70 70),Z2435,Z2435⟩,⟨Z3566,Z7086,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7157 u64 64),(R u65 Z29 65)⟩,⟨Z992,Z4793,(R Z7845 u64 64),Z992⟩,⟨Z1771,(R (R (R Z5370 u29 29) u93 93) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R Z6074 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z190,Z3882,Z7440,Z190⟩,⟨Z1162,Z4921,Z1162,Z1162⟩,⟨Z1967,(R Z5530 u126 126),Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z6634,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4250,Z7579,(R u88 Z385 88)⟩,⟨(R u26 Z1322 26),(R Z5019 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2099 u120 120),(R Z5699 u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u43 Z3002 43),(R Z6847 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4612 u124 124),Z7752,(R u78 Z716 78)⟩,⟨(R u26 Z1530 26),(R (R Z5259 u29 29) u93 93),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2277 107),Z5791,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3337,(R Z6968 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,Z7217,(R u65 Z63 65)⟩,⟨(R u88 Z1026 88),Z4839,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u107 Z1828 107),Z5391,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),Z6298,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z263,Z4016,Z7458,Z263⟩,⟨(R u88 Z1183 88),(R (R Z4941 u29 29) u93 93),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2006,Z5554,Z2006,Z2006⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6710 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z489,(R (R Z4380 u29 29) u93 93),(R Z7604 u64 64),Z489⟩,⟨Z1389,(R Z5040 u126 126),Z1389,Z1389⟩,⟨Z2195,(R (R (R Z5722 u29 29) u93 93) u124 124),Z2195,Z2195⟩,⟨(R Z3078 u64 64),Z6870,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u16 Z782 16),Z4676,Z7774,(R u16 Z782 16)⟩,⟨Z1592,Z5277,Z1592,Z1592⟩,⟨(R u109 Z2322 109),Z5818,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3386,(R Z7003 u70 70),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7261,(R u65 Z127 65)⟩,⟨Z1084,(R (R (R Z4857 u29 29) u93 93) u126 126),Z1084,Z1084⟩,⟨Z1866,(R (R Z5420 u29 29) u93 93),Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z324,(R (R Z4080 u29 29) u93 93),(R Z7485 u64 64),Z324⟩,⟨(R u88 Z1235 88),Z4965,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2047,Z5576,Z2047,Z2047⟩,⟨(R Z2838 u120 120),Z6755,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4524 u29 29) u93 93),Z7693,(R u107 Z554 107)⟩,⟨Z1412,Z5199,Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R (R (R Z5744 u29 29) u93 93) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3232 u64 64),(R Z6899 u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4737,Z7792,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1624 u93 93),Z5298,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5851 u124 124),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3500,(R Z7032 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z172,Z3859,Z7405,Z172⟩,⟨Z1115,Z4876,Z1115,Z1115⟩,⟨Z1889,(R Z5478 u124 124),Z1889,Z1889⟩,⟨(R (R Z2675 u120 120) u124 124),Z6553,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z347,Z4208,Z7531,Z347⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5000 u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u56 Z2065 56),Z5664,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u113 Z2937 113),Z6808,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z606,Z4566,(R Z7731 u64 64),Z606⟩,⟨(R u26 Z1428 26),Z5226,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2242,(R Z5766 u126 126),Z2242,Z2242⟩,⟨Z3300,(R Z6943 u70 70),Z3300,Z3300⟩⟩,⟨⟨Z941,Z4774,Z7825,Z941⟩,⟨(R u88 Z1669 88),(R Z5337 u124 124),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨Z2482,Z5990,Z2482,Z2482⟩,⟨Z3579,Z7105,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7135,(R u1 Z18 1)⟩,⟨Z962,Z4779,(R Z7831 u64 64),Z962⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5354,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),Z6023,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3864,Z7412,Z177⟩,⟨Z1128,Z4884,Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z5487,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6568 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z352,Z4218,(R Z7538 u64 64),Z352⟩,⟨(R u26 Z1311 26),(R (R Z5005 u29 29) u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2077,Z5672,Z2077,Z2077⟩,⟨Z2958,Z6816,Z2958,Z2958⟩⟩,⟨⟨(R Z614 u80 80),(R Z4580 u124 124),Z7737,(R Z614 u80 80)⟩,⟨Z1433,(R (R Z5247 u29 29) u93 93),Z1433,Z1433⟩,⟨(R u43 Z2247 43),Z5773,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z6954 u70 70),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R Z7166 u64 64),Z35⟩,⟨Z1003,(R (R Z4802 u29 29) u93 93),(R Z7852 u64 64),Z1003⟩,⟨Z1778,Z5377,Z1778,Z1778⟩,⟨(R u113 Z2519 113),(R (R Z6098 u64 64) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3974,Z7445,(R u1 Z195 1)⟩,⟨Z1167,Z4927,Z1167,Z1167⟩,⟨Z1980,(R (R Z5536 u29 29) u93 93),Z1980,Z1980⟩,⟨(R u56 Z2736 56),Z6658,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z406,Z4314,Z7592,Z406⟩,⟨(R u26 Z1327 26),(R Z5026 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5709 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),Z6852,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4624,Z7759,(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z5265 u29 29) u93 93) u124 124),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u45 Z2300 45),Z5797,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3355,(R Z6988 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z7239,(R u65 Z71 65)⟩,⟨Z1031,Z4844,Z1031,Z1031⟩,⟨Z1841,(R Z5401 u126 126),Z1841,Z1841⟩,⟨(R u113 Z2552 113),(R Z6346 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4032,Z7466,(R Z272 u14 14)⟩,⟨Z1189,Z4947,Z1189,Z1189⟩,⟨Z2025,Z5561,Z2025,Z2025⟩,⟨(R u56 Z2797 56),(R Z6722 u70 70),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 Z503 78),Z4474,Z7619,(R u78 Z503 78)⟩,⟨Z1395,Z5046,Z1395,Z1395⟩,⟨Z2203,(R (R Z5727 u29 29) u93 93),Z2203,Z2203⟩,⟨(R u109 Z3145 109),Z6875,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4700 u124 124),Z7779,(R u16 Z787 16)⟩,⟨Z1606,(R Z5283 u126 126),Z1606,Z1606⟩,⟨(R u109 Z2327 109),(R Z5829 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3437,(R (R Z7008 u64 64) u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z147,Z3800,(R Z7282 u64 64),Z147⟩,⟨(R Z1094 u93 93),Z4863,(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1875,Z5453,Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z6446 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,Z4092,(R Z7500 u64 64),Z331⟩,⟨(R (R u88 Z1249 88) u120 120),Z4974,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u56 Z2052 56),(R Z5586 u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6786,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4536 u29 29) u93 93),Z7701,(R u16 Z570 16)⟩,⟨(R u26 Z1417 26),(R Z5206 u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2230 107),(R (R (R Z5752 u29 29) u93 93) u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3239,(R (R Z6916 u64 64) u70 70),Z3239,Z3239⟩⟩,⟨⟨(R u26 Z894 26),Z4743,(R Z7807 u64 64),(R u26 Z894 26)⟩,⟨(R u16 Z1637 16),(R Z5305 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5860 u124 124) u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3517,Z7051,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7141,(R u65 Z22 65)⟩,⟨Z983,Z4785,Z7835,Z983⟩,⟨Z1746,(R Z5361 u126 126),Z1746,Z1746⟩,⟨(R u113 Z2507 113),(R Z6046 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3874,Z7417,Z182⟩,⟨(R u88 Z1136 88),(R Z4892 u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1950,(R Z5496 u124 124),Z1950,Z1950⟩,⟨(R u49 Z2694 49),Z6588,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z357,Z4230,Z7553,Z357⟩,⟨(R u26 Z1315 26),(R (R (R Z5010 u29 29) u93 93) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2084,(R Z5684 u124 124),Z2084,Z2084⟩,⟨(R (R Z2993 u124 124) u126 126),Z6839,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z618,Z4590,Z7743,Z618⟩,⟨Z1456,Z5251,Z1456,Z1456⟩,⟨(R u43 Z2251 43),Z5778,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3319,(R Z6960 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,Z7170,(R u1 Z39 1)⟩,⟨(R u88 Z1016 88),(R Z4811 u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1782,Z5383,Z1782,Z1782⟩,⟨(R u49 Z2523 49),(R Z6166 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4001,Z7451,(R u65 Z232 65)⟩,⟨(R u88 Z1176 88),Z4931,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1990,(R (R Z5541 u29 29) u93 93),Z1990,Z1990⟩,⟨Z2754,Z6677,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4328 u29 29) u93 93),Z7597,(R u65 Z446 65)⟩,⟨Z1362,Z5031,Z1362,Z1362⟩,⟨Z2155,(R (R (R Z5714 u29 29) u93 93) u124 124),Z2155,Z2155⟩,⟨(R Z3047 u124 124),Z6859,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4632,Z7764,(R u16 Z732 16)⟩,⟨Z1579,Z5269,Z1579,Z1579⟩,⟨(R u45 Z2312 45),(R Z5805 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R Z6994 u70 70),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,Z7248,(R u1 Z100 1)⟩,⟨Z1039,(R (R Z4849 u29 29) u93 93),Z1039,Z1039⟩,⟨Z1851,Z5407,Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,Z4048,Z7475,Z309⟩,⟨Z1193,Z4954,Z1193,Z1193⟩,⟨Z2032,Z5566,Z2032,Z2032⟩,⟨Z2830,(R Z6727 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z522 43),(R Z4504 u124 124),(R Z7626 u64 64),(R u43 Z522 43)⟩,⟨Z1400,(R (R Z5054 u124 124) u126 126),Z1400,Z1400⟩,⟨(R u43 Z2211 43),(R (R Z5732 u29 29) u93 93),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z3180 u64 64),Z6879,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4724 u124 124) u126 126),Z7784,(R u16 Z797 16)⟩,⟨Z1616,Z5287,Z1616,Z1616⟩,⟨(R u45 Z2331 45),(R Z5836 u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3472,(R (R Z7021 u64 64) u70 70),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z161,Z3828,(R Z7289 u64 64),Z161⟩,⟨Z1102,Z4868,Z1102,Z1102⟩,⟨Z1881,(R (R Z5457 u29 29) u93 93),Z1881,Z1881⟩,⟨Z2628,Z6514,Z2628,Z2628⟩⟩,⟨⟨Z335,(R Z4110 u124 124),(R Z7521 u64 64),Z335⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R Z4991 u29 29) u93 93),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R u56 Z2057 56),(R (R Z5656 u29 29) u93 93),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6792 u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z579,(R (R (R Z4548 u29 29) u93 93) u126 126),Z7710,Z579⟩,⟨Z1421,Z5214,Z1421,Z1421⟩,⟨(R u107 Z2235 107),(R Z5758 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3252,(R Z6936 u70 70),Z3252,Z3252⟩⟩,⟨⟨Z922,(R Z4749 u126 126),(R Z7816 u64 64),Z922⟩,⟨Z1655,(R Z5312 u126 126),Z1655,Z1655⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5867 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3528,Z7078,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7147,(R u65 Z26 65)⟩,⟨Z988,Z4790,(R Z7842 u64 64),Z988⟩,⟨Z1756,(R (R Z5365 u29 29) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z6066 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z187,Z3878,(R Z7422 u64 64),Z187⟩,⟨Z1159,(R (R Z4901 u124 124) u126 126),Z1159,Z1159⟩,⟨Z1962,(R (R Z5521 u29 29) u93 93),Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z6616,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,(R Z4244 u124 124),(R Z7563 u64 64),Z366⟩,⟨(R u26 Z1319 26),Z5015,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2093,(R Z5691 u126 126),Z2093,Z2093⟩,⟨(R (R Z2997 u90 90) u126 126),Z6843,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4600,Z7748,(R u109 Z657 109)⟩,⟨(R Z1464 u124 124),(R Z5256 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2272 107),(R (R Z5786 u124 124) u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3325,(R Z6965 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,Z7193,(R u1 Z43 1)⟩,⟨(R u88 Z1020 88),(R Z4823 u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u107 Z1818 107),(R Z5388 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6206,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4008 u29 29) u93 93),Z7455,(R Z244 u70 70)⟩,⟨(R u88 Z1180 88),Z4936,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1994 u70 70),(R Z5549 u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2783 u120 120),(R Z6700 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u26 Z469 26),Z4368,Z7601,(R u26 Z469 26)⟩,⟨Z1385,Z5036,Z1385,Z1385⟩,⟨Z2177,(R (R Z5718 u29 29) u93 93),Z2177,Z2177⟩,⟨(R Z3075 u64 64),Z6865,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4652,Z7769,(R Z774 u80 80)⟩,⟨Z1589,(R Z5274 u124 124),Z1589,Z1589⟩,⟨(R u109 Z2316 109),(R (R Z5814 u124 124) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R (R Z7000 u64 64) u70 70),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7257,(R u65 Z118 65)⟩,⟨Z1065,(R (R Z4853 u29 29) u93 93),Z1065,Z1065⟩,⟨Z1859,(R (R Z5415 u124 124) u126 126),Z1859,Z1859⟩,⟨Z2575,Z6414,Z2575,Z2575⟩⟩,⟨⟨Z321,Z4064,(R Z7482 u64 64),Z321⟩,⟨(R u88 Z1230 88),Z4960,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2043,Z5572,Z2043,Z2043⟩,⟨(R Z2835 u120 120),Z6742,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4516 u29 29) u93 93),(R Z7632 u64 64),(R u107 Z547 107)⟩,⟨Z1409,Z5196,Z1409,Z1409⟩,⟨(R u43 Z2222 43),(R (R (R Z5740 u29 29) u93 93) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3211,(R Z6888 u70 70),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4734,Z7789,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1620 u93 93),Z5292,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 Z2337 45),Z5842,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3495,(R Z7029 u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z165,Z3835,Z7402,Z165⟩,⟨Z1112,(R Z4873 u124 124),Z1112,Z1112⟩,⟨Z1886,(R (R (R Z5462 u29 29) u93 93) u126 126),Z1886,Z1886⟩,⟨Z2648,(R Z6532 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z343,Z4120,Z7527,Z343⟩,⟨(R (R Z1301 u90 90) u93 93),Z4995,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u56 Z2061 56),(R (R (R Z5661 u29 29) u93 93) u126 126),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2924 113),Z6801,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z593,Z4556,Z7725,Z593⟩,⟨(R u26 Z1425 26),(R Z5220 u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2239 107),Z5762,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3261,(R Z6940 u70 70),Z3261,Z3261⟩⟩,⟨⟨Z932,Z4770,(R Z7822 u64 64),Z932⟩,⟨(R u88 Z1662 88),Z5330,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R Z2456 u64 64),Z5962,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3570,(R Z7094 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3658,Z7161,(R u65 Z30 65)⟩,⟨Z993,Z4794,(R Z7848 u64 64),Z993⟩,⟨Z1772,(R (R (R Z5371 u29 29) u93 93) u126 126),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z6078 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,Z3883,Z7441,Z191⟩,⟨Z1163,Z4922,Z1163,Z1163⟩,⟨Z1969,(R (R Z5532 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u113 Z2725 113),Z6638,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z386,(R (R Z4270 u29 29) u93 93),Z7584,Z386⟩,⟨(R u26 Z1323 26),Z5020,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2100 u120 120),(R Z5700 u126 126),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3005 43),Z6848,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4614 u126 126),(R Z7753 u64 64),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u26 Z1532 26),(R (R Z5260 u29 29) u93 93),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R Z2294 u124 124),(R Z5793 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3339,(R Z6969 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,Z7220,(R u65 Z64 65)⟩,⟨(R u88 Z1027 88),Z4840,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1833,Z5392,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6306,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4020,Z7459,(R Z268 u14 14)⟩,⟨(R u88 Z1184 88),Z4942,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2017,(R Z5556 u124 124),Z2017,Z2017⟩,⟨Z2787,(R Z6712 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),Z4402,Z7608,(R u78 Z492 78)⟩,⟨Z1391,Z5041,Z1391,Z1391⟩,⟨Z2196,(R (R (R Z5723 u29 29) u93 93) u126 126),Z2196,Z2196⟩,⟨Z3105,Z6871,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z783 16),(R Z4684 u124 124),(R Z7775 u64 64),(R u16 Z783 16)⟩,⟨(R Z1593 u29 29),Z5278,(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 Z2323 109),(R Z5821 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3388,(R Z7004 u70 70),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z7263,(R u65 Z128 65)⟩,⟨(R Z1089 u93 93),(R (R Z4858 u29 29) u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1867,(R Z5428 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z325,Z4082,(R Z7488 u64 64),Z325⟩,⟨(R u88 Z1238 88),Z4967,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2048,(R Z5578 u124 124),Z2048,Z2048⟩,⟨(R u56 Z2841 56),Z6758,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4528 u29 29) u93 93),Z7694,(R u107 Z556 107)⟩,⟨Z1413,Z5201,Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R (R (R Z5745 u29 29) u93 93) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3234 u64 64),(R (R Z6900 u64 64) u70 70),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4739,(R Z7793 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R Z5300 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z5852 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,(R (R Z7033 u64 64) u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z173,Z3860,Z7406,Z173⟩,⟨(R Z1121 u24 24),Z4878,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1890,(R Z5479 u126 126),Z1890,Z1890⟩,⟨(R (R Z2676 u120 120) u124 124),Z6554,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z348,(R (R Z4210 u29 29) u93 93),Z7532,Z348⟩,⟨(R Z1306 u93 93),Z5001,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u56 Z2066 56),Z5666,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2942,Z6809,Z2942,Z2942⟩⟩,⟨⟨Z607,Z4568,(R Z7732 u64 64),Z607⟩,⟨(R u26 Z1429 26),Z5227,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2243 43),Z5768,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R Z6945 u64 64) u70 70),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z957,Z4775,(R Z7826 u64 64),Z957⟩,⟨(R Z1674 u80 80),(R Z5338 u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R Z2483 u80 80),Z5998,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3610,(R Z7106 u64 64),Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38384 ok38384)
