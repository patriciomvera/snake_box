import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34207 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408201) (lf 8707718983484380266544) (lf 155655)) (node (lf 128654337392778) (lf 11274911784) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939109294114897932) (lf 1135043453861691468) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 90170692059172) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 3383707) (lf 8707908152260916215888) (lf 900812294652502150)) (node (lf 105564995944616) (lf 139649520484396) (lf 105564995944616) (lf 105564995944616)) (node (lf 134705007206549) (lf 1062972118612672548) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074417) (lf 801722101290909716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954862087049461892) (lf 16913031292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 9372062981116543303732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 1098966279136378888) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 114359947362360) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274378863047984037892) (lf 9371756720948718764056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 6493992581253686394892) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 9003074047650059616292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 103366038847538) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 900812289551695912) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191291231262545068174) (lf 116009215295500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 855780695753605168) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 630797) (lf 11275624488) (lf 630797) (lf 630797)) (node (lf 1482805) (lf 9372062976718496792620) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 1062965522482430002) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 8707718968091217477652) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428896601853558792) (lf 1135012670153392192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 9298023804341949300790) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369933) (lf 103363220275208) (lf 8389369933) (lf 8389369933)) (node (lf 136905708339416) (lf 1071984265401319528) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 127005875298439) (lf 138548666662936) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503794375) (lf 1135012667535753280) (lf 15503794375) (lf 15503794375)) (node (lf 16577798375) (lf 7010528436916257636364) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 792726996664057898) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 114361826410552) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 9150666016837537234984) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 1826958) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834702) (lf 792721505279934484) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5435924489) (lf 878307492533633076) (lf 5435924489) (lf 5435924489)) (node (lf 134702322573477) (lf 136351522422836) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 14161526846) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 765703206855852070) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972865490711134344) (lf 1144037463741677664) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 103363623616524) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347548) (lf 7674611236765148987428) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727112241161) (lf 927825091357147160) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 9371954901322555981888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820872) (lf 7674647252368028483596) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522847) (lf 1098971775351849002) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 1062957276816310340) (lf 7305658333200028598407)) (node (lf 401453) (lf 7379517379178834346028) (lf 401453) (lf 401453)) (node (lf 131956429430990) (lf 116012436684880) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129856913489) (lf 7010510426915794632724) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704425491) (lf 12886237248) (lf 5704425491) (lf 5704425491)) (node (lf 31339772698647) (lf 9371846808334429126708) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885001) (lf 87970460794888) (lf 16711885001) (lf 16711885001)) (node (lf 9298262528114529304756) (lf 11409817642) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 123158188531864) (lf 94568200896536) (lf 123158188531864) (lf 123158188531864)) (node (lf 1581121) (lf 116562057658446) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 738678309214519308) (lf 1892547) (lf 1892547)) (node (lf 1720444884832141422) (lf 97867541135396) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 128104447402121) (lf 94569274638376) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 8855446071655795523656) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 7231979437793722482700) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506487) (lf 846774598292095024) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 8560226095687728234544) (lf 1204357)) (node (lf 59926672416811) (lf 131952670539816) (lf 59926672416811) (lf 59926672416811)) (node (lf 1504246261309063238) (lf 9298239993616737894484) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 15772246187) (lf 10738581560) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3506559) (lf 134154378182736) (lf 10403029131)) (node (lf 1080969475564863656) (lf 1080958476085723180) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9003002018649834406036) (lf 14161362986) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 97866467393556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691192343) (lf 17047249022) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 123157516910646) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 8560027915313891016712) (lf 2056395) (lf 2056395)) (node (lf 66528306077753) (lf 127555966599272) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125906229469349) (lf 8264961083723387158552) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 900825483691229248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 7010501415318493364236) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 792724797640802342) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 11945836594) (lf 2483101701)) (node (lf 130304812884139) (lf 1080956277062467624) (lf 130304812884139) (lf 130304812884139)) (node (lf 1712209) (lf 950357387305697292) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 1163320) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9463480452) (lf 1135014319756378152) (lf 9463480452) (lf 9463480452)) (node (lf 29140480991253) (lf 819754093328646196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 127558314950712) (lf 1728711) (lf 1728711)) (node (lf 68727597867061) (lf 134150351650836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028832560971784) (lf 109964249628744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94300641436780481776877608) (lf 1008906378532192310) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 16980386013) (lf 936852085713534984) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 15839002732) (lf 8389615723) (lf 8389615723))) (node (node (lf 8486322021408760414342) (lf 7600923333064909127704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503777927) (lf 8855365002464456196160) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 93467883945996) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 9002803834970951778346) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 1062953972912341048) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 9372080988917983051816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965261) (lf 950367283447365652) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 855771900063236116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 149538950184968) (lf 1116999922052169780) (lf 149538950184968) (lf 149538950184968)) (node (lf 134702859460757) (lf 864790089602433076) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967257) (lf 1098994320709419076) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028021) (lf 855775199403425830) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156136825323532) (lf 6641584554839210524696) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523358271) (lf 116561655005256) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 9530605580) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067180221) (lf 792723698129174564) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31338833158153) (lf 1143997876692156440) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 9298276011418640646208) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487591464) (lf 855760899175546892) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260709) (lf 1062952877561839658) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899282953) (lf 3449251) (lf 13960183888) (lf 4899282953)) (node (lf 532529) (lf 9150404810258172526636) (lf 532529) (lf 532529)) (node (lf 942163) (lf 1728672) (lf 942163) (lf 942163)) (node (lf 62129722695729) (lf 846770198366470164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5704425477) (lf 1597516) (lf 5704425477) (lf 5704425477)) (node (lf 93696104730989123407757334) (lf 1116991671688069172) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007709) (lf 720657313366704136) (lf 1007709) (lf 1007709)) (node (lf 8523817079) (lf 936845490254381104) (lf 8523817079) (lf 8523817079))) (node (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 106115691323553) (lf 139651802185806) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925283) (lf 801728703997820940) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529086) (lf 1062939679261130788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 128104984289417) (lf 810740297004122152) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053955576127045770) (lf 1008919572671742028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063176) (lf 104463000387596) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 97868346441776) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 8707908134668730171440) (lf 1204359)) (node (lf 26941055082509) (lf 7379562412976084877352) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967755) (lf 9372026976508780085344) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930605) (lf 1310862) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 810737553325326360) (lf 134155988795496) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 9150512896649229615148) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 122607358115888) (lf 974937) (lf 974937)) (node (lf 1085498367919390896) (lf 1098959680723943444) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893331) (lf 927847087293972544) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 139650191573046) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 7010510420318724866056) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 12751994942) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8412526040113757855906) (lf 105563317338136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954873085387358340) (lf 8855337980866691924032) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 846774597621006374) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 7674701316454277955634) (lf 2483200005)) (node (lf 130304007577765) (lf 8855364989270316662824) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465229) (lf 950367282910494732) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399415980) (lf 1098982772213448766) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 11543879812) (lf 107213927055404) (lf 11543879812) (lf 11543879812)) (node (lf 64325255864357) (lf 9371765743541136310324) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023647) (lf 1826872) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 801730904363253796) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88520954912905) (lf 131954482479180) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557138605) (lf 9371954895824997842998) (lf 106115557138605) (lf 106115557138605)) (node (lf 2089183) (lf 104462731952136) (lf 2089183) (lf 2089183)) (node (lf 17114816755) (lf 6567788577942053109796) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833174565) (lf 9150449835259330035736) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 7010555458514021908492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473693) (lf 7010564482205951082538) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 1099008059235991608) (lf 10134560903)) (node (lf 7449485355) (lf 810742496027377708) (lf 7449485355) (lf 7449485355)) (node (lf 7584096337) (lf 122606553661476) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788374758) (lf 10738630676) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3422724115) (lf 12214255651) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675319574676) (lf 8855301945472603127860) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901657) (lf 1099008065611399276) (lf 8120901657) (lf 8120901657)) (node (lf 139104664461525) (lf 792727003643379754) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2342934) (lf 756688305382555672) (lf 2342934) (lf 2342934)) (node (lf 1040447) (lf 138551887888456) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 6493920523659648335884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104127525053) (lf 8707655926492527198244) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728186064937) (lf 9371900836136794882072) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668971721) (lf 1008916274136842312) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 1098955282677432332) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 104465013653546) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 15973449838) (lf 110511187370119)) (node (lf 4362477613) (lf 109962706092076) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 1004399484933111844) (lf 1728659) (lf 1728659)) (node (lf 111225344864161882050265136) (lf 93468420816916) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 9150512901047276126260) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 738678308946083848) (lf 1827037) (lf 1827037)) (node (lf 16712130803) (lf 1098975076840013872) (lf 16712130803) (lf 16712130803))) (node (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 106115624304800) (lf 138552693194836) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876069) (lf 882793497290637324) (lf 1876069) (lf 1876069)) (node (lf 140204310388927) (lf 936852087592583204) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1044928033423917192) (lf 9371756729744811786280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1144027563506122828) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 114358605185036) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3178821) (lf 1062946276330897456) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 8781713125362212110384) (lf 1335435)) (node (lf 97318390292645) (lf 8855301938875533361192) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 9372081028500401651824) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016382146554406048989228) (lf 103365502681130) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 1089971177462849698) (lf 9150593961442522431532) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 581655) (lf 14161412144) (lf 581655) (lf 581655)) (node (lf 16577896691) (lf 1044938477575929876) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 1008913531800387648) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 7822284278442500816950) (lf 66524816023605) (lf 66524816023605)) (node (lf 794717) (lf 846773496096096264) (lf 794717) (lf 794717)) (node (lf 1121531563521933528) (lf 1062963872007028816) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 927847081589702720) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 6494019602851450667020) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 11140530214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 9003074055346641010738) (lf 10000343173)) (node (lf 103915460010125) (lf 8855446054063609479208) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 14966423564) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 15973073006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13825597578) (lf 819754099167117364) (lf 13825597578) (lf 13825597578)) (node (lf 103915996995749) (lf 113261777895476) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023575) (lf 1540179) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 936838893184614436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720660063086346376) (lf 1117009268907638868) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105565801316524) (lf 12885524544) (lf 105565801316524) (lf 105565801316524)) (node (lf 193520556802136) (lf 87970460827660) (lf 193520556802136) (lf 193520556802136)) (node (lf 14020088513050675347548) (lf 6494019616045590200356) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26940786663433) (lf 7600959361861928157208) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 9371900858127027437632) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 9002803818478277361676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 9002812842170206535722) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 1098982775300456510) (lf 11208351879)) (node (lf 7449600043) (lf 8855247897879028072492) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353737) (lf 14161281080) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 846766899831537684) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 878307492667850806) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930803) (lf 900818886621462580) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368537) (lf 720652915320127496) (lf 14564368537) (lf 14564368537)) (node (lf 9298276040563618513108) (lf 882798996190953514) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 19193643030) (lf 9297915701458217795608) (lf 19193643030) (lf 19193643030)) (node (lf 139650863194294) (lf 16107044940) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876163) (lf 7010429357724455305228) (lf 1876163) (lf 1876163)) (node (lf 1139548160517701820) (lf 846774597486788644) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 92919941079177) (lf 9372026936926361485336) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 1144024264971223112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 936852085981970444) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309875) (lf 9003074050948594499626) (lf 3309875) (lf 3309875)))) (node (node (node (lf 756688309476966532) (lf 3441021) (lf 130854635290686) (lf 756688309476966532)) (node (lf 106114751766697) (lf 123156845821996) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632900) (lf 950373881590972452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 7010555462912068419604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 16107724912) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161190) (lf 9150593965840568942644) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 87970057486344) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 1062947379332612146) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351717) (lf 7600869289869380583448) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1071944681640542220) (lf 7047258149) (lf 7047258149)) (node (lf 1148553160883421374) (lf 8707718976887310499876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 94569476931722) (lf 9297978760649094119464) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344237589254090412032012) (lf 1144037459110920268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 1044938479454978096) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 9002866888664269963312) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 113260972589096) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 8855446074954330406990) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 91270203686950) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294652502148) (lf 3408255) (lf 8781695128555888640080) (lf 900812294652502148)) (node (lf 131953275011240) (lf 9150485875051465343020) (lf 131953275011240) (lf 131953275011240)) (node (lf 134704470204565) (lf 14161313828) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 7010564470111323176980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087250813060) (lf 17046683683) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 10738532360) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363702) (lf 129753110380600) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517413531813) (lf 100065759117336) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 138555109113976) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 6567779557548658819084) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 129753378816036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3424599) (lf 855781789896474674) (lf 1089541)) (node (lf 95119232770189) (lf 9298059825442386935848) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 122606285062156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 936845489046421552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167751181) (lf 13087604776) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579237) (lf 9372080991117006307372) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777863) (lf 1062972119552196658) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 104463537258516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 1135014321366990912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023593) (lf 9371810780636921724982) (lf 66524816023593) (lf 66524816023593)) (node (lf 761933) (lf 1044909887320424456) (lf 761933) (lf 761933)) (node (lf 136905574121688) (lf 15570567272) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 819747502366670982) (lf 139648178307096) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490512007) (lf 1144019866924712000) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 7674611223571009454092) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 846773498377797674) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 127555966140472) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 9372026945722454507560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448841) (lf 116009215361044) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 801728704534691860) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436219405) (lf 954870335466537012) (lf 5436219405) (lf 5436219405)) (node (lf 134702322573461) (lf 138550545711156) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 14966833214) (lf 8120901717) (lf 8120901717)) (node (lf 134706483601589) (lf 792724804620124198) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 972865490711117960) (lf 1117024662070427760) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362592311) (lf 136352327729216) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764496) (lf 855762003921715212) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436585663037532) (lf 8707628904894762926116) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 31339370061861) (lf 1080947480969445400) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614661) (lf 9150666030031676768320) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205487820840) (lf 8707664920497642422284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 11408965674) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3375481) (lf 13154877508) (lf 1122313)) (node (lf 7583703085) (lf 819749695282135084) (lf 7583703085) (lf 7583703085)) (node (lf 1080987069898670280) (lf 129756533358700) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913457) (lf 6494019607249497178132) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3556974613) (lf 13087801408) (lf 3556974613) (lf 3556974613)) (node (lf 34638307680295) (lf 927840484519936052) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 792711608869978120) (lf 14564270233) (lf 14564270233)) (node (lf 9298276040562678857908) (lf 801737501433020464) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15033958561) (lf 7379472332187444281368) (lf 15033958561) (lf 15033958561)) (node (lf 175926223028272) (lf 123159127523406) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 747685508469276684) (lf 1892515) (lf 1892515)) (node (lf 1720444884832141374) (lf 103365099323428) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 97318121808009) (lf 98967321215016) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302231115) (lf 9298239987019668127816) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 7674701295563557027852) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178809) (lf 7010564485504485965872) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 8707800048277673082928) (lf 1335429)) (node (lf 24741897609229) (lf 136350717116456) (lf 24741897609229) (lf 24741897609229)) (node (lf 1504262754050629706) (lf 9298276022413756923988) (lf 1504262754050629706) (lf 1504262754050629706)) (node (lf 9224444023324234301610) (lf 12617777294) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3539327) (lf 8781713156148537688168) (lf 11476770955)) (node (lf 1466419) (lf 1116987273641558060) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 14966669354) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 103364025581588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 188435) (lf 900827140743299136) (lf 188435) (lf 188435)) (node (lf 35737953558553) (lf 131953610063926) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 90169080578056) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164312) (lf 129754989854828) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413499013) (lf 9150404799263056248856) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 7600959383852160712768) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 7674584201973245181964) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8560081975002093977638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 855787295239290930) (lf 4630585349)) (node (lf 130303739125901) (lf 1116985074618302504) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 116007872430092) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399416036) (lf 114361826918480) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 94567463469188) (lf 11544059948) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412517) (lf 8264961099116549947444) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023635) (lf 129756532932664) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 747687708834709540) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88520954929301) (lf 1144024267454660680) (lf 88520954929301) (lf 88520954929301)) (node (lf 94300641436780481776877592) (lf 1135007169977614390) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 16980353237) (lf 1044938476770623496) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 15973220462) (lf 17114833147) (lf 17114833147))) (node (node (lf 1035927981061849222) (lf 7822284261949826400280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 9150512907644345892928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 6567833600744187363340) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 96768432144426) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 12751192120) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 6715425585324827770924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192777) (lf 1062965520469164052) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 1044923084413141012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1225023082331209736) (lf 1135014320561684532) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 134702322458773) (lf 7600923348458071916596) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 1062965524495695952) (lf 6510288921) (lf 6510288921)) (node (lf 136905641205973) (lf 1062940782262845478) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 19059671060) (lf 6715371531134182948888) (lf 19059671060) (lf 19059671060)) (node (lf 516151) (lf 123158724870216) (lf 516151) (lf 516151)) (node (lf 1013431976446263456) (lf 720657313635139596) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139104664527069) (lf 846773497975144484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57728185999397) (lf 8855364980474223640600) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 9372062987713613070400) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 936825693676175372) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309861) (lf 1098981674580869162) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 15570796648) (lf 40134926082057)) (node (lf 7583834161) (lf 9297978762848117375020) (lf 7583834161) (lf 7583834161)) (node (lf 1745107) (lf 1826976) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 7010528441314304147476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704687637) (lf 13825761358) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841255) (lf 1135006070465986612) (lf 105015642841255) (lf 105015642841255)) (node (lf 680011) (lf 666607515399782408) (lf 680011) (lf 680011)) (node (lf 8121147447) (lf 1044931881311469616) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 9150359763266782461976) (lf 319523) (lf 319523)) (node (lf 106115557105825) (lf 123159530176596) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990851) (lf 87970325921804) (lf 1990851) (lf 1990851)) (node (lf 140204578889967) (lf 1098968476816965668) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 792726454291169416) (lf 8264952085320225423400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551710789) (lf 1080977167783411788) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063144) (lf 8707745985290935238668) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375425) (lf 103365904629808) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 8781695110963702595632) (lf 1335431)) (node (lf 59926672416805) (lf 864783492532666408) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858300559) (lf 9298276029010826690656) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722466349) (lf 103365234245670) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 130857722298476) (lf 11476885643)) (node (lf 100617462112403) (lf 9298086849239174463532) (lf 100617462112403) (lf 100617462112403)) (node (lf 729111) (lf 116011094638640) (lf 729111) (lf 729111)) (node (lf 1085498367650955440) (lf 9932570644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10268893319) (lf 954868685058244672) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 7379562420672666271798) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321749) (lf 8560036922513145774088) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 936856485370658884) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412490009117514285188) (lf 109961363914776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 9150485886046581620800) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 747674507715854348) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 7674647266661679644710) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 8560145031993947045938) (lf 4630683653)) (node (lf 103915728511117) (lf 9298086847040151207976) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 950373879980359692) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930598572) (lf 12751847486) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597698182) (lf 1080958479508570156) (lf 9597698182) (lf 9597698182)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826967) (lf 116011631607876) (lf 1826967) (lf 1826967)) (node (lf 112434528969722038816768052) (lf 90170691354660) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 119307817394325) (lf 138551552344140) (lf 119307817394325) (lf 119307817394325)) (node (lf 139101174472885) (lf 9298276005921082507318) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 747687701855387684) (lf 17114816747) (lf 17114816747))) (node (node (lf 22542605918217) (lf 9298023787849274884120) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 8855392024062220468288) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 7231916387398939181068) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 7674647268860702900266) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 15838576696) (lf 11208302727)) (node (lf 7449485351) (lf 7600869300864496861228) (lf 7449485351) (lf 7449485351)) (node (lf 123709085573321) (lf 116010289201200) (lf 123709085573321) (lf 123709085573321)) (node (lf 1080995317913796814) (lf 6493992585651732906004) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 9150449850652492824628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 15973736558) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461493) (lf 801734202898137130) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 19193643030) (lf 8264898033328603856920) (lf 19193643030) (lf 19193643030)) (node (lf 140200686117047) (lf 139651399532616) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 6567707499954620760076) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 9002803831672416895012) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727649128457) (lf 8855446045267516456984) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 1080973869248512072) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 9395699724) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 107763548586026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 16376103028) (lf 92919001325701)) (node (lf 7583703085) (lf 11543347244) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 122606552809508) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510795824) (lf 6567833605142233874452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 9298086853637220974644) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 747685508200841224) (lf 1810643) (lf 1810643)) (node (lf 17114800375) (lf 11812470832) (lf 17114800375) (lf 17114800375))) (node (node (lf 1368227) (lf 7084360455804573614104) (lf 1368227) (lf 1368227)) (node (lf 106115624206496) (lf 139652204838996) (lf 106115624206496) (lf 106115624206496)) (node (lf 7315726437) (lf 936836692819181580) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678942) (lf 1062952877159186468) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1044931881915957384) (lf 100066832859176) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928820162573) (lf 1117009263874179148) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 8707908114877520871436) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195205) (lf 1098975073886732336) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 129754184122416) (lf 1597579)) (node (lf 103915728511147) (lf 9150449844055423057960) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405532717199) (lf 9372081032898448162936) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 855777397218721834) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 106507) (lf 878307490654584856) (lf 106507) (lf 106507)) (node (lf 8929043885775664726162) (lf 9371954890327439704108) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 14966718512) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 1062952876085444628) (lf 16846332147) (lf 16846332147))) (node (node (lf 819738705199775878) (lf 1080969474624847936) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339638497305) (lf 8265006136212335362102) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820749) (lf 8560081958509419560968) (lf 6241820749) (lf 6241820749)) (node (lf 136905708437736) (lf 1098992669026058320) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3691323431) (lf 123155503644696) (lf 3691323431) (lf 3691323431)) (node (lf 5302198343) (lf 1008911876090331200) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 6567806579146423091212) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 12617826342) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 129754318340146) (lf 11074084997)) (node (lf 130304812884133) (lf 9150593959243499175976) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223439) (lf 14966587534) (lf 6510223439) (lf 6510223439)) (node (lf 8523751535) (lf 738678309751390228) (lf 8523751535) (lf 8523751535))) (node (node (lf 13825597574) (lf 878301994975412276) (lf 13825597574) (lf 13825597574)) (node (lf 103915996995733) (lf 116560312827956) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002143725928598) (lf 1728700) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320661) (lf 1062939682751217700) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7969714099905612644488) (lf 1135023667417153620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138551351550132) (lf 113262583201856) (lf 138551351550132) (lf 138551351550132)) (node (lf 193520556802128) (lf 738668413609869324) (lf 193520556802128) (lf 193520556802128)) (node (lf 1711436586065756268) (lf 6567806592340562624548) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57727649128487) (lf 8855337958876459368472) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 8855446067257749012544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 96766418878476) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 97867943788586) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 12752224318) (lf 13355835527)) (node (lf 7449600039) (lf 9150395803058917769260) (lf 7449600039) (lf 7449600039)) (node (lf 1080987069898670280) (lf 14161510560) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 9002749779680795328532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013756563) (lf 1008913531129298998) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 8265042163909842763828) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 846753704886501384) (lf 15101272265) (lf 15101272265)) (node (lf 9298276040563618513076) (lf 1044928582776586282) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 123708011454617) (lf 9371702677753190219800) (lf 123708011454617) (lf 123708011454617)) (node (lf 17047224511) (lf 16643981388) (lf 17047224511) (lf 17047224511)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 7010564478907416199204) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128104447402149) (lf 9298275989428408090648) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 8855365006862502707272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 1062952875548573708) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522869) (lf 129753781469226) (lf 3522869) (lf 3522869)))) (node (node (node (lf 900803497552822404) (lf 3506557) (lf 134153170223166) (lf 900803497552822404)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762089264516544363790356) (lf 1004417077119418404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 8707655917696434176020) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 810731505810817156) (lf 16644333688) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220161174) (lf 9371954894725486215220) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827027) (lf 936836692550746120) (lf 1827027) (lf 1827027)) (node (lf 16577880247) (lf 11946688562) (lf 16577880247) (lf 16577880247))) (node (node (lf 29140078370853) (lf 8855247886883911794712) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 139653010145376) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1098966279404814348) (lf 7315693637) (lf 7315693637)) (node (lf 9408965512754617893054) (lf 104464611000356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128654404575394) (lf 9371765736944066543656) (lf 128654404575394) (lf 128654404575394)) (node (lf 100344827885064449117683724) (lf 1117024657037197388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 130851279847436) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 1062952877964492848) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 104465416306736) (lf 1106053)) (node (lf 26941055131685) (lf 116559507521576) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028197556295) (lf 9298239990318203011150) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 93469226942506) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3441023) (lf 8781713142954398154832) (lf 2885787659)) (node (lf 131954281685164) (lf 9298059827641410191404) (lf 131954281685164) (lf 131954281685164)) (node (lf 9003002018649834406084) (lf 14966620196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 8707664924895688933396) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 17046986878) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 12214435894) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 134151156957240) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552453) (lf 7084369463003828371480) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 139654620758136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 738667308461096972) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 134151425392676) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3473751) (lf 1062947375842525234) (lf 872488965)) (node (lf 130303739125925) (lf 9371846801737359360040) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 950349690724188172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 11812323376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5167751181) (lf 878307491728326696) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023641) (lf 14161510456) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 9003074038853966594068) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 1144021520621748288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023577) (lf 900819986133090358) (lf 66524816023577) (lf 66524816023577)) (node (lf 1024093) (lf 9127264264) (lf 1024093) (lf 1024093)) (node (lf 2056315) (lf 1071986464424575084) (lf 2056315) (lf 2056315))) (node (node (lf 1035927981128999074) (lf 7379562404179991855128) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503843527) (lf 7822347334334842257472) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 8707628891700623392780) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 7010555475006696325162) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 134153036005432) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 9298275998224501112872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 950356288330924052) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 87970862792724) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219401) (lf 1008913530995081268) (lf 5436219401) (lf 5436219401)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385241) (lf 950373883738456132) (lf 5973385241) (lf 5973385241)) (node (lf 139104933028069) (lf 801732003874881574) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403070090) (lf 1135039060579942512) (lf 10403070090) (lf 10403070090)) (node (lf 532543) (lf 138551351017536) (lf 532543) (lf 532543)) (node (lf 8302034753247350751392) (lf 936826797214531596) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139105067245805) (lf 93469494558756) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26940786647049) (lf 1116976278525280280) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 9298239982621621616704) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 97865930522636) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 855787294702420010) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2751668233) (lf 3408249) (lf 1044949475376562256) (lf 2751668233)) (node (lf 401449) (lf 7822239236948668891180) (lf 401449) (lf 401449)) (node (lf 131956429430984) (lf 134154579869812) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856716849) (lf 6567806583544469602324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704458261) (lf 13423108168) (lf 5704458261) (lf 5704458261)) (node (lf 34638307680279) (lf 1008905279020564532) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711884953) (lf 103363623583752) (lf 16711884953) (lf 16711884953)) (node (lf 2023543) (lf 96767761121328) (lf 2023543) (lf 2023543))) (node (node (lf 123158188531864) (lf 774702703892070424) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115691421873) (lf 136353267253326) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 765699906978791436) (lf 1990891) (lf 1990891)) (node (lf 1720444884832075838) (lf 855774093315080228) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 128104984289445) (lf 7084360464600666636328) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 9372026963314640552008) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 8707718963693170966540) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211577) (lf 8707664940288851722288) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 8781587024572645507120) (lf 1597573)) (node (lf 59926403964965) (lf 138549740404776) (lf 59926403964965) (lf 59926403964965)) (node (lf 1504262754050629702) (lf 9150666047623862812768) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 1941613) (lf 114359947870288) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 774708756306296856) (lf 129757942218856) (lf 13624254603)) (node (lf 63225610002451) (lf 1135001672419475500) (lf 63225610002451) (lf 63225610002451)) (node (lf 9003002017000365523092) (lf 1004400585250062384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 855765297222058004) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 188423) (lf 105564055633984) (lf 188423) (lf 188423)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056347) (lf 6494001586253917896712) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466164280) (lf 134153036365940) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229502117) (lf 9297978751853001097240) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 8707601870102859120652) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 96768163708966) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 936852088532107314) (lf 2483134469)) (node (lf 103915728511141) (lf 1134999473396219944) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 950363984375562252) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167084) (lf 1540238) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11543879818) (lf 13087637548) (lf 11543879818) (lf 11543879818)) (node (lf 64324987412501) (lf 9150404814656219037748) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 129757338239032) (lf 1728663) (lf 1728663)) (node (lf 68727329300565) (lf 765702107344224292) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84122774184073) (lf 1144024269602144328) (lf 84122774184073) (lf 84122774184073)) (node (lf 94300641405253634983526424) (lf 9150593966940080570422) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1843423) (lf 1098981672299167752) (lf 1843423) (lf 1843423)) (node (lf 16980599027) (lf 16375873652) (lf 16980599027) (lf 16980599027))) (node (node (lf 1384489) (lf 8265006119719660945432) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9298086860234290741312) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 792710503989641228) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 801734195918815274) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 13153894456) (lf 2617319431)) (node (lf 3288686631) (lf 98967589650476) (lf 3288686631) (lf 3288686631)) (node (lf 6510223433) (lf 14161182740) (lf 6510223433) (lf 6510223433)) (node (lf 140203773485263) (lf 1062937482922655764) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 149538950479884) (lf 1144013272338382900) (lf 149538950479884) (lf 149538950479884)) (node (lf 846776247694688404) (lf 7822284277342989189172) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120901705) (lf 14966980688) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205941) (lf 1098969579281874982) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 19059671052) (lf 92369177608216) (lf 19059671052) (lf 19059671052)) (node (lf 8523341879) (lf 131954818023496) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 7010555471708161441828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112224777) (lf 9150512885654113337368) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 9372081002112122585152) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 1044912086343680012) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 12617859114) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869319544422404) (lf 3506553) (lf 1099008064067895404) (lf 79791760605869319544422404)) (node (lf 925745) (lf 9371765739143089799212) (lf 925745) (lf 925745)) (node (lf 1728707) (lf 1004396186398179364) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 8707628896098669903892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83418980840614172431630340) (lf 14228414548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841239) (lf 1144013269854945332) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007691) (lf 846758102933078024) (lf 1007691) (lf 1007691)) (node (lf 7986896951) (lf 1062946279820984368) (lf 7986896951) (lf 7986896951))) (node (node (lf 352291) (lf 9371720692151699734552) (lf 352291) (lf 352291)) (node (lf 869299194305052832) (lf 131955623329876) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990819) (lf 103364831576076) (lf 1990819) (lf 1990819)) (node (lf 140204578889919) (lf 11006312484) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1044931881915957412) (lf 9150395800859894513704) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 1117005965339246668) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 107761535320076) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506497) (lf 855780690384846896) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 9003056039848619868208) (lf 1597575)) (node (lf 59926672416781) (lf 7822284270745919422504) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967751) (lf 9372063005305799114848) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 11141234726) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 10939990040) (lf 134156257230956) (lf 13624500363)) (node (lf 133602945179827) (lf 8855392013067104190508) (lf 133602945179827) (lf 133602945179827)) (node (lf 680007) (lf 1044957720908464176) (lf 680007) (lf 680007)) (node (lf 1085497268139327664) (lf 855787293226024980) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12282175639) (lf 954870336271843392) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542185) (lf 864791189114060854) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 91268592222216) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554793) (lf 1062957274937262148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526037914533249156) (lf 10201169944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 9298059838636526469184) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 846767998806310924) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 8560090982201348735014) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 8707718984583891894322) (lf 4630814725)) (node (lf 130304812916909) (lf 9371873823335123632168) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434569) (lf 1062965519932293132) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399366828) (lf 13959807056) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 113259295359110) (lf 1080971124496269356) (lf 113259295359110) (lf 113259295359110)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 129756533588076) (lf 2023623) (lf 2023623)) (node (lf 112434676543674628493180980) (lf 103365100175396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 119307280490633) (lf 1008922877850550356) (lf 119307280490633) (lf 119307280490633)) (node (lf 139101174472877) (lf 9372062982216054931510) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401323098192) (lf 114358336749576) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1144052860663513322) (lf 8560036937906308562980) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 57727112241189) (lf 9371810764144247308312) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9150539929242110165056) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 8560081960708442816524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 8560090984400371990570) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 16375513144) (lf 13355786375)) (node (lf 4228210727) (lf 7822230229749414133804) (lf 4228210727) (lf 4228210727)) (node (lf 132505178595529) (lf 116010423418930) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374734) (lf 6567779561946705330196) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319459988) (lf 9298023803242437673012) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564368585) (lf 16376389748) (lf 14564368585) (lf 14564368585)) (node (lf 139104664330421) (lf 93469226237994) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2342974) (lf 8855193843688383250456) (lf 2342974) (lf 2342974)) (node (lf 12886466742) (lf 14227767372) (lf 12886466742) (lf 12886466742)) (node (lf 1925349) (lf 666609714423037964) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703804) (lf 96768029491236) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57728185999369) (lf 9150666008041444212760) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769540) (lf 1117002666804346952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 855787292689154060) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457327) (lf 8707800044979138199594) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110511187370117) (lf 3391869) (lf 9003074061943710777406) (lf 110511187370117)) (node (lf 4362477609) (lf 113261241024556) (lf 4362477609) (lf 4362477609)) (node (lf 64327403610181) (lf 950363985986175012) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577312605488242360368) (lf 792714902036152340) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235077) (lf 16107044899) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 9150539922645040398388) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 765699906710355976) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 103366039699506) (lf 16712130791) (lf 16712130791))) (node (node (lf 1400995) (lf 7379508360984463310872) (lf 1400995) (lf 1400995)) (node (lf 106115489988768) (lf 131956428636256) (lf 106115489988768) (lf 106115489988768)) (node (lf 7852597349) (lf 1044923083876270092) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 1098981674178215972) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1044931881915941000) (lf 7084369471799921393704) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928551661581) (lf 1080987063388209228) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 127552744914956) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 11811618864) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 130853695766576) (lf 1335443)) (node (lf 97318390292621) (lf 9298023796645367906344) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532684431) (lf 116011094310920) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 96766553161776) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 106501) (lf 900809545872900120) (lf 106501) (lf 106501)) (node (lf 1089970077883973778) (lf 9150666019036560490540) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12618104419557378146326) (lf 950367285460631602) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443662515) (lf 1098981673104474132) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 1080971125838446656) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 8855301946572114755638) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369941) (lf 96766150443016) (lf 8389369941) (lf 8389369941)) (node (lf 136905708437720) (lf 13959954512) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88859811120682653817520134) (lf 131951596797976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1080969471202000960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 765688906225369100) (lf 7449927719) (lf 7449927719)) (node (lf 3522833) (lf 104464745218086) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 134152364916786) (lf 13221568645)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965263) (lf 14161510542) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 747685509006147604) (lf 7584211023) (lf 7584211023))) (node (node (lf 113259295359110) (lf 12080930868) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702859460787) (lf 123157382692916) (lf 134702859460787) (lf 134702859460787)) (node (lf 1777753) (lf 1827004) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 1098968479770247204) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 972865490711134356) (lf 1117015865977405536) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 138551351550124) (lf 116561118134336) (lf 138551351550124) (lf 138551351550124)) (node (lf 193520556769360) (lf 747675612864626700) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436586065756252) (lf 846770199440212004) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 31338833174537) (lf 9298059816646293913624) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 9150593972437638709312) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 846774595876175884) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 855777391849963562) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 936856487249707076) (lf 11208417415)) (node (lf 1360147564766560294) (lf 9371756731943835041836) (lf 1360147564766560294) (lf 1360147564766560294)) (node (lf 123159329751240) (lf 122608298491966) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129856946257) (lf 90169885884436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7748434236364146507923) (lf 1135007172595253302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 8855337974269622157364) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711950553) (lf 7674476113383164837896) (lf 16711950553) (lf 16711950553)) (node (lf 9298276040563618382004) (lf 1062942981286101034) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12886220952) (lf 6641602569237720039448) (lf 12886220952) (lf 12886220952)) (node (lf 139650863194294) (lf 16912449612) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925351) (lf 9002677717688710758412) (lf 1925351) (lf 1925351)) (node (lf 1139544861982818492) (lf 8707664933691781955620) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 97318121824393) (lf 9372062965723380514840) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 9150512912042392404040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 1098981672567603212) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 134151828045866) (lf 3359031) (lf 3359031)))) (node (node (node (lf 900812293645844612) (lf 3539325) (lf 114362363281476) (lf 900812293645844612)) (node (lf 132504104607917) (lf 136350985551916) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400632852) (lf 1044957720103157796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 9002803822876323872788) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954846693886673028) (lf 16644595832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 9372026952319524274228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 1044923083607834632) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 12617777208) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 9150395792063801491480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 136355548954736) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 10738565132) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 8707800041680603316260) (lf 3162371) (lf 3162371))) (node (node (lf 1053936882281627786) (lf 105564391079976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114947084) (lf 1135039055815114828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 134149814779916) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 1098981674983522352) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1138821) (lf 3375437) (lf 107763951239216) (lf 1138821)) (node (lf 26941055131661) (lf 123156577386536) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551622) (lf 9298276019115222040654) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16846250155) (lf 96767761825840) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3473791) (lf 129756331606096) (lf 9597722763)) (node (lf 131954281685160) (lf 9371846803936382615596) (lf 131954281685160) (lf 131954281685160)) (node (lf 8117540287063797563540) (lf 14966636582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 9002812830075578630164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 204823) (lf 17046683715) (lf 204823) (lf 204823)) (node (lf 31339772813337) (lf 116560447045686) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 6493992579054663139336) (lf 1728667) (lf 1728667)) (node (lf 66528440295481) (lf 1310776) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125905692598437) (lf 819738700165857304) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 139654889193596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 846766899294666764) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 765703199876530214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1098976173398360114) (lf 1409359877)) (node (lf 103915460059277) (lf 1008898681950797864) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092016033906830) (lf 1004392886252634124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 97866064789554) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 94567463469188) (lf 1134999476013858856) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864371) (lf 7084369478396991160372) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777815) (lf 116012436029496) (lf 1777815) (lf 1777815)) (node (lf 68727597867093) (lf 129752305074196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330573028832560988168) (lf 109962102145096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279021593) (lf 9298059833138968330294) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305045) (lf 882808890184990728) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 1099008062188847212) (lf 8523849851) (lf 8523849851))) (node (node (lf 1035920284480454790) (lf 864774696439644184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165191) (lf 8265069192104676802624) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 9002776796880513089548) (lf 16577847527) (lf 16577847527)) (node (lf 3424537) (lf 8707655929791062081578) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 1540152) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 9372062974519473537064) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223437) (lf 116011094409236) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735783) (lf 103364831641620) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 149536802701320) (lf 1080962877555081268) (lf 149536802701320) (lf 149536802701320)) (node (lf 134702859460773) (lf 7379562419573154644020) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 1062965523690389572) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028053) (lf 91270202982438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 19059081228) (lf 1135043458626453624) (lf 19059081228) (lf 19059081228)) (node (lf 8523358271) (lf 139650862661696) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714764448) (lf 1044913188271620108) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245757) (lf 6567833613938326896676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727649128485) (lf 1134990677303197720) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 9372026958916594040896) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 103363488710668) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 882808892466692138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899151881) (lf 3424633) (lf 1071971073140834384) (lf 4899151881)) (node (lf 7583703081) (lf 8264961094718503436332) (lf 7583703081) (lf 7583703081)) (node (lf 696403) (lf 134155385176180) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 765693304271880212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801155093) (lf 1335372) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1080962874132234292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 9530572808) (lf 761931) (lf 761931)) (node (lf 8121147507) (lf 103365905481776) (lf 8121147507) (lf 8121147507))) (node (node (lf 123158188531864) (lf 7600833261072361553944) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115691421857) (lf 138552290541646) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925315) (lf 792721504743063564) (lf 1925315) (lf 1925315)) (node (lf 1720444884563640382) (lf 1044925280483213348) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 128104447385737) (lf 7379508369780556333096) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 9298276015816687157320) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 9002866868873060663308) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277113) (lf 9002812845468741419056) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 114361021104176) (lf 1138823)) (node (lf 59926403964941) (lf 139649252048936) (lf 59926403964941) (lf 59926403964941)) (node (lf 1504262753983479878) (lf 9298240000213807661152) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 68727060930637) (lf 134151157170292) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403045515) (lf 878296495538143256) (lf 130857453863016) (lf 10403045515)) (node (lf 11289650596080848748562) (lf 1144008871808434220) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 729159) (lf 116010288349232) (lf 729159) (lf 729159)) (node (lf 1085498367919587504) (lf 1062930883168108564) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 450583) (lf 107215269232704) (lf 450583) (lf 450583)) (node (lf 31339772715033) (lf 138550679928886) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956932425629850) (lf 747672308692598792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466033208) (lf 1540256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6641602578041397330052) (lf 9371765728147973521432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276696404162) (lf 8265042170506912530496) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 9002749775282748817420) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 801731996895559718) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 12617924658) (lf 4630618117)) (node (lf 97318390243469) (lf 1144006672785178664) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 1004407179904008204) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152620) (lf 936853185627815998) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 94567463469188) (lf 94568939356204) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638464533) (lf 9297978767246163886132) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827015) (lf 1728568) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 792723705108496420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520954929289) (lf 123158389325900) (lf 88520954929289) (lf 88520954929289)) (node (lf 94300641436780481776779288) (lf 9298167919530025418806) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1827023) (lf 12617580552) (lf 1827023) (lf 1827023)) (node (lf 16980599019) (lf 6494001601647080685604) (lf 16980599019) (lf 16980599019))) (node (node (lf 26940786663461) (lf 8855301930079440338968) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 9371873836529263165504) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 846773496364531724) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 846774597889441834) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3162479) (lf 13959299128) (lf 9597689991)) (node (lf 4228259883) (lf 7379508371979579588652) (lf 4228259883) (lf 4228259883)) (node (lf 7583965257) (lf 116009483894820) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 1098966279941685268) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 149538950479880) (lf 1144021519816441908) (lf 149538950479880) (lf 149538950479880)) (node (lf 1098981675319574692) (lf 8265006135112823734324) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5973286937) (lf 15571083368) (lf 5973286937) (lf 5973286937)) (node (lf 136905641074869) (lf 11141382182) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 156136825323532) (lf 7084306412609045069848) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523341879) (lf 136352864600136) (lf 8523341879) (lf 8523341879)) (node (lf 942183) (lf 6272559594774731063308) (lf 942183) (lf 942183)) (node (lf 139104664395965) (lf 8560081973902582349860) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31339370061833) (lf 9298113859841822457880) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 927851479636213832) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 1062926485121597452) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 9002866885365735079978) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 15839232108) (lf 92919001325703)) (node (lf 3288703017) (lf 105564659515436) (lf 3288703017) (lf 3288703017)) (node (lf 1990867) (lf 950356289404665892) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 9002776801278559600660) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322675) (lf 8855364995867386429492) (lf 135802505322675) (lf 135802505322675)) (node (lf 1558312547454173258) (lf 7231790284410349322248) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 8523800631) (lf 1071953479075741744) (lf 8523800631) (lf 8523800631))) (node (node (lf 417827) (lf 6715425574329711493144) (lf 417827) (lf 417827)) (node (lf 106115624304816) (lf 136353669906516) (lf 106115624304816) (lf 106115624304816)) (node (lf 8929278100447367282850) (lf 855771899526365196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578824383) (lf 855787294299766820) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8560081976655523119240) (lf 9297969753449839362088) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 1135020364117164108) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 8707800028486463782924) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 1044931877552980016) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 127555160834096) (lf 1204363)) (node (lf 59926403915789) (lf 8265006128515753967656) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 9372081019704308629600) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 93468018278442) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 134156391448686) (lf 7453250302387237781643)) (node (lf 819754100241744018) (lf 9150539918246993887276) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 974919) (lf 1098994319367241776) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 882808890990297108) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 1008911880586788928) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 7600923349557583544374) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389402717) (lf 792708304966385672) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238745) (lf 13154648132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526040113556504708) (lf 113259898847256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 9371846814931498893376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 1044926379994841126) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 104465550524466) (lf 9463472261)) (node (lf 130304007577741) (lf 9150539916047970631720) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 1098994316951322636) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 15570419816) (lf 1957999) (lf 1957999))) (node (node (lf 113259295359110) (lf 1135014320024813612) (lf 113259295359110) (lf 113259295359110)) (node (lf 11363716797751741415444) (lf 12080218164) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1630359) (lf 134154580099188) (lf 1630359) (lf 1630359)) (node (lf 112434676557187076642734132) (lf 882795697656070180) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 119307817394313) (lf 1080980471888609364) (lf 119307817394313) (lf 119307817394313)) (node (lf 139100905971885) (lf 109964048269376) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401323098192) (lf 134149546344456) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072701) (lf 91270471270436) (lf 2072701) (lf 2072701))) (node (node (lf 31339370061863) (lf 900803493458673688) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874249) (lf 9298113881832055013440) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738601) (lf 8707655913298387664908) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359007) (lf 8707664936990316838954) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 1062953978281427006) (lf 10134610055)) (node (lf 7449436199) (lf 8264952087519248678956) (lf 7449436199) (lf 7449436199)) (node (lf 132506252353743) (lf 122607493185586) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788341966) (lf 738671706507608084) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9371810779537410097204) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 639588122027458568) (lf 16711885013) (lf 16711885013)) (node (lf 134705544077493) (lf 103365502828586) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 19193643030) (lf 9150341748868272947224) (lf 19193643030) (lf 19193643030)) (node (lf 139650863194294) (lf 15033172044) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990885) (lf 846758103201513484) (lf 1990885) (lf 1990885)) (node (lf 1139548161054572732) (lf 801730897383931940) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 97318121824421) (lf 9298239960631389061144) (lf 97318121824421) (lf 97318121824421)) (node (lf 7969930299079227113608) (lf 1135017065582264392) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 882808890453426188) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162419) (lf 127554758180906) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 129755123646526) (lf 110512261243017)) (node (lf 7583703081) (lf 116559775957036) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 1004407181514620964) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 846773496901402644) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136316053) (lf 16107462768) (lf 117110136316053) (lf 117110136316053)) (node (lf 855784546461073558) (lf 8855446060660679245876) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 792721504474628104) (lf 2056413) (lf 2056413)) (node (lf 16712130743) (lf 936846589766008882) (lf 16712130743) (lf 16712130743))) (node (node (lf 1466531) (lf 810731500911099928) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1062937482385784844) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 12617809956) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3020251147) (lf 9150404808059149271080) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947140) (lf 1117015860944044108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 9003074034455920082956) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 882808892869345328) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 134152230699056) (lf 1597587)) (node (lf 130304007577771) (lf 9371810772940340330536) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 950340894631034892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 103365905334320) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 368653) (lf 927831143637172248) (lf 368653) (lf 368653)) (node (lf 1089971177395601554) (lf 9298276000423524368428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777875) (lf 950373882530496562) (lf 1777875) (lf 1777875)) (node (lf 16577880243) (lf 12617678868) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 1116999922857476160) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 9150449851752004452406) (lf 66524279119897) (lf 66524279119897)) (node (lf 761941) (lf 7010564463514253410312) (lf 761941) (lf 761941)) (node (lf 1121531563521933528) (lf 1062977066146562152) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005875314855) (lf 136349643374616) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 1116998268757835840) (lf 13893181639) (lf 13893181639)) (node (lf 16040927463) (lf 846770197829599244) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 6567833617236861780010) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 104466221613112) (lf 10000375941)) (node (lf 130304812884109) (lf 9371954888128416448552) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395977) (lf 122608298344510) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735119) (lf 765699907515662356) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288440841) (lf 13087703092) (lf 3288440841) (lf 3288440841)) (node (lf 99517816152213) (lf 131953475846196) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 1062972120357503038) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 11007164452) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 972861642219094152) (lf 1135030264486920288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551150149804) (lf 123158187999296) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709890896033) (lf 792711609138413580) (lf 123709890896033) (lf 123709890896033)) (node (lf 1711436586065690716) (lf 7010528450110397169700) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 57728185999399) (lf 9371846792941266337816) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485877768) (lf 9298167925027583557696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 7010564465713276665868) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 1062942977796014122) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 1044942878306795588) (lf 13356032135)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 131955422773448) (lf 116011631378500) (lf 131955422773448) (lf 131955422773448)) (node (lf 62129856946225) (lf 747678905762365460) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220629) (lf 1135014320695902262) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 9150485879449511854132) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 76974940848136) (lf 15101272217) (lf 15101272217)) (node (lf 9150688575524852891828) (lf 1098971778305130538) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15033704600) (lf 6715389545532692463640) (lf 15033704600) (lf 15033704600)) (node (lf 17047216310) (lf 17046683724) (lf 17047216310) (lf 17047216310)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 9002812838871671652388) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289447) (lf 9372080980121890029592) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 9371873840927309676616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 12617613324) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 801737494453698608) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7379454317793297612932) (lf 3359103) (lf 134153572876356) (lf 7379454317793297612932)) (node (lf 132504104607913) (lf 138550008840236) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974726246480931749908) (lf 1062965521542905892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 96766955749396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087250813074) (lf 16912769148) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107989974220062870) (lf 9298276004821570879540) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415)) (node (lf 17114783927) (lf 104464342564920) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414894044227608610) (lf 9297969744653746339864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 138554572243056) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 6272631652368769122316) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 114360215797796) (lf 3187075) (lf 3187075))) (node (node (lf 1053936882281627786) (lf 109962437656616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939107644646129676) (lf 1144046255204073548) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 87970863497236) (lf 15906726059) (lf 15906726059)) (node (lf 3375433) (lf 12617908272) (lf 3375433) (lf 3375433)))))))
set_option maxRecDepth 524288 in
private def p34207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47dc8515211898e113429b520f8a561222906c519237d45562359154a41746fc08392099076054c3e0c7ef0f81481e77e8f0d05623ad2902c50d0ead480e43487dea403146426591bf024a47fe41991fd90d21e9a8fdc60f212947e637a86f10add47de0a191c090ff22043db81528fd71fac43f51f58c96107a8e8d1d10f6d47ce20c8652a3e31ccc398856ea3df11ac24447ed8fda1efc0aa51ed8b0618b28f5c46b090920de41c8836a2d717e433c916aa3d3035c14b51e7829647963d687a4a3c7041c8bf8152810742ec09240818102001404151e18a521d5a8cbc5d7232d438e2cf858321c5477e05680a11bbd47768178f770546411a8edc6bd0d9a15ba8ebc6f30a621ae4362872b23ad4766072919d88ce46728ebc77323ab190c323856ea3a7139409e51d1910220ba863c539105e22043db887f218d473e2729194a37b14b48de51cd90721ecc0a551a5898a119c8d251cb89c2178439051a7a34e20628e4c727214e47048e3c82f238b220443f51c38bc21a528e0c6ef069e1d8a8dfc4cb0a7146f626b85270a8d46ee31d876490eb145c8c091a910ea124443b91b9906214e28cfc52d233d46de1cf83dca36b21dc43a51b390f2206c23e51b19062429a8d7c0a100ce33628d6c819100321dc400481b90d2206a8d5c467097e11f42e590a6a3531c9c8c0876310ea469e43b8882a34b11f409291a3903221dc3d250c7a18e054a8d0c81910ee1ee28cfc4dd2319467623e881b10d21ebc0a5519b8b3e1dca8ccc73d0a72433e8678874a32f1bcc29885cd0ade1ccc3218772a32b045409e519388d61b2c870856ea3231ae4362856e8f7f20e43df518f8dee1c723d6c8770f5946362948546a31712e438e51898e1e461e41b883910d91fae44087eaa30b045437f82faa30714c43798774a3031c9c39e517f829645f63db88810f5544262969108a2f71bcc8bcc6cf22ef135c38e4181806a06028bac3e7218545ce045910ca2e316bc2d684baa2df00fc05747a990da20e43d4516d8b0617aa8b5c5830c5d07fe0ba808b044e07fa8b4c5ff011608ac0ff51398b4a44e28b3c74d0b1618ca8b2c5ab0ca102c6049850e815b02b400380b0a2c7138425d51618bfe07ea8acc17722b1457e2c886daa2bb16940ef912aa1e3128c25290f0a2b7167c328515981ae0b0c88851578f3e21443e451558a4e12228a9c6f722a313842f3871ea29f02440fe514d86ee0fd41c4514b800a02ca3fcc82d0ff145263e787c2a28f087404581f8a28b0e8c010514386ee11dc1c3514182ee15742b281ab00220a7a89fc4d5097544f62c285eca277011c2418100a1c719e42f64723808e438a38dc71b094a1c8a89cc05903551df63be800290c3181c287484b90c2212a89bc7510e92023242dc85b10e2210a89ac3770afe11dc1c4485f82e2011416281968faf1354244475d90de1f5a1efc3df10bd1d563aa84f70eb90e5e1bd8396a267017c25d51318b3e17b2897c59f0bd521763fb878190a221723bfc0d10d2e05bc3f887f70efe1e043eb879f10ba0a44359831301d944b60b880410472063a895c059034d443e0088100a21705c4887484d82e2442a3c3c78710991f3e43787cea25305c402485950329449e1be805b083a16a41d551258c56448e2fd85fd0a1d44860b885930d3a065c004829aa23f1a7436d511d8bfe07f2147c0d1051d446e3eb886f0fc51e861bd80490b2a0e4a3c1c0ed07bf1e0c3d0400182de06fc16d83df00020a4288cc4a705fd445e0b880490b2a064a3e3c84b10c21f1a88ac609012a07fa889c0d722231a7414e510f8b261a7414e8009032d443630281fca2170a5c14c80090aae065a884c52709a6151231ac23f0c6318c42aa8634a20f1e4c882c8810f6d440e2c385e8a20316343a940bb893a1eec4348822817302e400780baa1ff1a7416086dea1fb43f487f8bd308622f6a87fc449087a2f3a87ec44f088610dc5f5507f9a6e0ed483f5097a12e424256fc97d00ce2b7a84bd0950cb6425a87dc1f303d616242f450f9812a143a87bc69d0b0a1b6269bcd250e1234da87ac56f0c9218ba879c0910bfe0802878c52d0a821dcc284841e900b21ac2f9c857100917c62f985530be143be296846b09a612ea684c1bb035e3422876c52d09ba151a862c52f218943ae045821d014d43a63028652a1cf30b461784baa1cb181c0fe43df8b3606721ecc3df09460f62871c37b090616441cb50e18c06180428750df89c604fa86ec4e30281172e41885c990ee20622a6c5cb0a9a172286dc51f08f643660a490d79036435643487aea1a714640a4853721a31eb4867c877106143361f183f8902705c40b981f08edb14c425d876d0a1d1e263c48812a197136c2968453218613d42a150c981ee04fa863c49b0ec543161cf8424a1870e7c296845308414306350829ca17f343468b81bf1a35195e30282008cab195c2ae8654a17b049c85dc7b711021e8a85cc6ff06b542de2728140a16b1d8c0a1c7bf1072222209cc143094e04e2859c09303fd42c62fb8616a15f16142f450ad8c4218a42b750ab896a129403b83daa1531344189870ea14f12fc2898538a14b429c8528b1f060e2b4a853c9b113160c0c4be50a5862e0c2c55650a3821e054a850c515088e427e2658534811b0224046850ea13b035c14d509b82d2060284cc03f0151) (ReplayFast.packedGroup 6 0x47d20c0c581030120fe2929180907b05d48b048398af64532416c1b91a110a3e15d911282df05bc14741fb82e607ea3f7c4d921910a460b78290870b0ddc1c2438786ee0e1a1c4c377071105fe0b4817e88fb119c23e447988ce11e223fc46708fd05f60b4817c8fb71fbc3ed479b90721e6a3d9c8390f651fce43887f28f8b21c43e2482b90e22122405c85710151e6642b87988f0b21a43c2482990d2219a411c8771045202643b880889df220427747e98fd2211a3fdc7e90ff50e76416839c8f1f20b43c747e790a21f9a3cfc8510f3d154643785508efb21bc3be482790de213a2a8c83d0aa1209641f855089df20a42774823905613ba24ec82509391ff6413849c8f0b208c24e439d8ffa0e72001c785000506762cd816b82d6067297cd2f50aca07e497bc017053942a637590a8a33714c48cd52b589ca4ad28f4c17723d14636298918ca26b00cc89a513982e644e28a7c175229d44ae0b9912aa2e705d48b950f382ea43ca87fc59321fd44460bb9110a2170b04885512185824482872c17521c943060bb90c08caf05d432b419782e2065a0cac17103290e3e1bd838e872b0dec1ca46a388de1a8a859c1752165037623880dc832305c40c8419382e2064a0c7c171031d06a60b981a8835705cc0d541f982ea07e22a4c52d0a91151e29685468a8b14b42a245438a5a150a0d3c173034d06960b981a4834705cc0d1448d88d61232243c46b090d122e235848a87d30dfc1f4439186f60e421c9c37b0725108629784208a9714b42a543ab86fa0eaa100c17504014bd60ba81fa83fb05d40fe44238a5e108a20fc52f083d10962978424884f14bc213477b8a621dea3b9c5310ee51dde2988776853b05dc14e429f82ee0a7a14dc17705350a5e0bb8296853305dc14c509d82ee4272979c115216d1dd629887748ef314c43bc52f18e56460a956c35324ad45a60ba9168a2bb05cc8ae511582ea4452939c4432559487638e871b24e61bc490e52ef874212ea84fc4cb024e47fc84f52ed8bc21c628cdc6fd23354bae36886bf23a94ba630e9242a5cf14bc1cf84baa5cb0acc15a8f62a5c70f2425d48018d5e2002970c52d09c211642a55271861e49c296cc2770ce9212e30c87f590961fd28d9c6af25b12006233852523650ef61cd90cd077a200440452df8b1217b296ec115027d46ce39e80eb23654b6e379871d0e421af48cb52d98a4a4a6a090d1e702414b5e1a890b4a5ab049c3d48710a5a703dc92a52d1820e054a909c17124254b3e2fc862ea59b037c8f752cb8e5e1cb42b7480390d2200a948d2910e354b2631192c88f6b1fbc3da52c98c3a15ba963c52924814b16296918ca5870d040a952c1a30e1c4295fc7af23fa048295ec6f725771b2438e52b989ca1c72863d0c709264ade24890b4a56b1bdc39052b38d921c6a958c311255f1bac38852ad8b7e01a41c183c0a44b136491247ff87c610b426485bf07060e6c1dd8409101a1ffa23dc46708f54aae050814c890b12141c5862ea553038c28f86ab23494a9e296815d0a8d4a9607291a48fbf1eec43487df24d91f562fc924284bb215c3ea825ca54720343c9520f89ae483a950d16b0ea9467628f919ca53f05c4167529d8e42168c25d529b81d6467294cc6f30e394a5e075814aa5070b3c94182d0a52b146490552258daa4892886c17522194a4e0838124891311ac2958488a52319e43aa528f80ca049a946c0a1151d4a2e0508a62a513037c0a55287869e428a942c46701be11f2941c045032547d61cf91f4a503148c930481f9072207a3cec7ef0f392036440880ca4ff00e403c511d806e029a094c175223904860948493024149f61a6926ca4f713a40a5520f88d6483a93cc49309220ba293bc467098603ac355851f08f949d605084310199215642b8854a317129c8c552738dea173438c5271821248023ebc46b0a561b543eb526f8eaa49bc38e520f8d8e483a91bc4c5246d4896235852b244942fe7c581d5217d49be311861d23f149b60cd82e8a4d71154862526981ca052a3f6c46b24490d8e13487ed06c5496e29280e32436479409250d589a2496a3d3c52301421e9c86a8148a4cf492c38752658e4e498e3549248a4c302840a4525f81e2008292ec6bf0add462626490a70d5646228e3c5170e4e471a92dc1250f521c3a17cc0eb0a3e1aac8ce42f785ee12e417c52598f6620e443d48198e4e1ba423384c30d4e206290fd21f0e1542d685a8152a4af1bfc91e5255822a494e26c813ca47b14c491e525188ce1a9c23e51d98a4a134435391d8a49b14b4926524f883202e2926c4df0a8d1fae3f58362903311f440c881f10ee20e4432888310f61c2c3b0865b0e71492e2e48864a3531ba48d452498992466628b9198a48f119c1c184788fbb22043ee524590ca1c3a921c6f90dfa15ba244c4d909114906296845909b6150a91fc8871023215c408523d8e561dd291dc067024d48e636a852b0ead48de0728124a46b02846be51f7869e47da919c5190a7248c641787b791021edc917c34b214548b60508d76a4570ccc1ba52298992489e28c8538a38f1d8c8e38538a44b03dc24451bb86a246ea29ac4c7089614d2911c5a50bd948860468020a43f125c1df521d8bae48542b7521b81c6052a90cc4990245485e0338122a42b18743978752a42716240c851f78e4e)) (q (ReplayFast.packedGroup 6 0x21ac8828855214619bc1a086370eed37ee32c84db0a862594056862f08a602842fc89670c7a37ea967c659259e297ca2dc0e50a3e0d3c8f1542d8a5250b2967d45b01ca147ca2e810725164b3aa2ec0e50a3e479c9c9545b94fa468608384c501ca147c8d0928d259f4cb40a451a1a5e24b3c1a086a502a6468423e542d89ba50b2a11d42312c151663d6814aa847513ca114a6b94d64e4c85d9286a89f041c8ec8a6b289e4e4aa11d42314c24a6e54f91f714d1298626280e50a3e041ca2c81490f561ebc88291fd10364a1c092812308fa019403386a513c24a6c530545981424a2c8fb8a8ca8472a0453e84dd098a039428f942308fa1a9494c5423902e441452f810728454806071831f2401515e07183072401000e050809b070a1fec001545580ca019c19483850fe61f92a29c041014d51462c18754a59f4bc41b3871b0eaa160c3aa872b0de64b3c3b951a581ca4692400c7271001469618991a4a89f1e8c8829422a89b13d42a1544ba8861d52a24c30702494a3e193928ea88f429ca22d36f105d1f763ee87a2a8871a1c38d5441807a0e5aa1fc37f0a1d50f613f836ea8770d041b75439820a0beaa1bc5ff0c6550d62898536a86744144179210a8634744853542f82861d9aa16c72b0de64bc43b9836725321c843ac86c50d72167ca09542b8dee4a641a987210eea1de436694298b3e47c23d4c0670b721ea2a13c7750ef24a6439087330e6250962cf85850add508e1a58156a84347c43b947e18fc21efc943541f86a24b42a0ec041032d506e374870ea83315540fe54178b161b7aa0ac58b282717e42b754118696412a412c8250ff20e129cdc5e70e414a6e031811f27364a6aa07c193000a069aa06c1c51fe9502e3fd87cca813193c326856ea80f47bc8f5875301ea50162c68392a8070e0c0758866a7ef1dcc3ba863706824fdc20654018f56052a9ffc0a10c1e376a402c3bb100a1c2a9fec3ab09754fee0758e9ea65711e49958400a7f3146c866932b08f1492e925870aa7ef20543e08154a7eb1b7435780eb1d394fce3c28884a7e31eac9f7d105101a4e8e9d18150a7db49d432f83fca7d744140aa53e98b0a42bc9f3c55f0db54f962c8838ea7c7179422c83dca7c3052c9efd0d10a714f7634d86daa7b7044c03e53d986121c3a9ebc11502814f561cf841ea63b1eb48da931ca7a713b41fe53d19052200c98153cf8c961dca974c62325d14f361f184eea797010c1c853c989ca4f0c9e3c4b902794f162f192b2a78713949e0c5e30e414c9e28984bf087e0e0c99351b9a37211f29dfc05903554ef63848f02a7771bcc39053b9a3a214da9dbc72b276b1bcc3b953b3894612dc09f53b18dde4c7a9d7c5df0add487e4018829243d4eb60828150a757139409f53a98b2a0e5a9d3c2cd21ee0b529d2c4b902814e8e24c8408a74310349cfc49902a14e761cf8460a7370e0423d516189a645829ccc05303d94e5e26d84590a954e563d68148a72704241899236a7230e041fc538f8b3e194a933d26708f94d9e0218392910f4d9c443538da22607d29c5d1fd26b54d5622a9354a713178c38d521987364d6c40183be87830f041df847724314e1e1fe84ed0e714e1628e80e70d5e11f29c1c04f00f54e0603d937f802203ea9bec7750ee60d0431b815708164dee40887bca50b1a9494253298996039c9945379863e04949bbc49b0e1d4dd62948542a6e749dc3559266a6e31bec14a86a2a6df441494350d5863e1aac07390d4a6db15bc9b5c3e50c8a107a9b4c5f50ae6171430c882b10854d9e408840aa6cb1c9c37487608f534d4c3d492aea6c700e403d5361802e03ea9afc55f0db14d761e091ada35a11e2149c11705254436048910ca6b71eec0a851c1869e4d148e053598dd21d8a9abc63f0ecd4b3635292cca55f0c4c9575355873e10829a9c1090626049a9a8c6e9238d4d3e1cd8408a69b00f41c8521f8d4e16e490f534b84da033a9a4c58b0c594d1e04380ae91030464440534591121efc0ab5343a65e205a9a0c4dd0a854cfe2518542a67b0d4494a533b820e054299cc5130d4e429c99bc5cb08f14cd63a4850ea667146429c9331905e4cbe8828150a65b45f40a851b98b9246e2203d23f080d4cae405881ca653144c3559314a64f11ec2e49325906214da991c4070cde1e263c48858a6431ba498fc7270ec54c7693d873c8ce7183c339529b89c2179c94d83daa637025c010429385260372922c59107251b8e29485488dbb1b8c2ab86dca34b1314353851d08fa46942e4849b24894c6626e854aa62f0f8c20453158a6e172c23e53138b5606aa988c72b0eed468e29180e5246e0e0c8d1530f8c761d9a986c6ff0ee94c2e2c38392a6074c0c38553098a4e134c2a153078dd21c9c96b5305809216540cb5303892e0eea980c64b25ff1cac3b952eba5d61dca97ec2bf03b60bf297dc7ad10914a6e25a871ea4fb47ac8f780f9072549ce25a8720a437011c1c951a3a34611ea8fac587071d46ae37b871ea3270e7c1ea4d0989ae34228b0c5270a8d45363528738a22700e401e8486a1eb046486dc0550975432630786769a13149c2a14881822e008243bc6bb23251216235848490e317e487a486f89ca4b6a434c51f25351dfe153877e90cf119c86d4857898249ca428c6ef24f9213e28991aa9093149490d484788aa) (ReplayFast.packedGroup 6 0x44b4a768d7d1e52083c770532993e605ec18e8f6c9dff3a1c19992ad154a3a1c55694f1247a12949628335066612e49568eff06e654240f1814129e62c2c5848983160e114499455099e0e541e1518ebeaa03445430290b3a166143aa79c52b094a05c4a6781970aaa1564a7950779fa240141028209040e3dec83b94551bd13bfe13f83729d0f2ab4a78923d094a0ccc25c92ad2a020dcca83904b05b63a1c77f8f9caa0f0b647835501a9e248f437e92ad034a54147ce82db2a01541617182d91f31540e30292f4aa03412c1718f98a9ff066c7cc54f38a561cac92186d129e61d4aa7ecaad066a0ccc9568a4d14be0c2478354f983823cba960c4c90b764b0429c4eff83ba0502556d2ad25e20ccca78923d094a4b145bb94fd28c63bfca7c898b155a0a9428c91e2a9f33bfca7c82a5158153f625c84a5027a037ca7c8b0ca9f7078c0c754f98a3253de0a587b70f55462653c918914ed53d6a7a94f7041a082c6e154f79eba083c6c154f59f6e3cec10b8d9aa047408ca7a8fe5040a3d72a7ac209041a3d1a813c0170201408e7db8f9f04263cea713ce2720453d7e04694ab014d389e12a8f8f277e389a743ce87063e0c4c5524e8792e20c244c14e55a04e3a1c7af82b31ca93a1e15882af1d0d409e8138e81056a3d5aa79c4a5297247ac2c694ee85f3130c17c54f1a55a0ccca5e8efaa9df007400f9242a9db163c0c854eb807e0402a74c00b001a490a9dfc5ab277d539e04f8a78a9cb132429c46238a56188c3688752a9c7102c2738536a9c31ddc3bc86fd23e1537e2f28dfaa9bb02b46be54db8086536604380a8a963019ca5854d7811602a2a6ac8450b89534e34a84190d1d5346022848ca99f01140248486a99b06ac37e85ab0ef54b3e08786eb09920d3c9679445a88a14e2975c75925d61d5aa64c82923fa5322275c7bd10221eec1cd878509d610229cad3950f71532e3dc80a10a464e52092c4d102491ea626887a8a993134485492cd0249531e34e94c58b161b6aa61c4d30a4e52e68f594b923dd53061398d66a97f42b43ac54bd85321a8434f8774a97747bc8f580d72973011c07d542f869e50bc94354b7a5964f72a5ac005015152ce8b881aaa963028422180c8a95f0f9c01054ad89aa0f72a55c03f0086121a203c63f07360f8c2038768a5d71cac97492eaa953490c3bc545580825152a53c087016d0f4622683d0a94b403c05f8df0a9471714a50c7e90f99527e91890a6a64b0e0c28990cd10124c92a4ec0910cad526e25384b707b550c6a1890a2a93342a48c3920ca92f159436f51c78dde471a8dcc51323715256a058384a927005c0fe5491897e2a8a001c09d0005523e10882171cf551dea3b8998a91b1064230548b8116522601b80a8a90f0f8c20554858486520e1259481811608029b9c4c326e551fe3138758a7c7136c9f1547d8a52505aa3dc26d0199505e91e872b0df21d5ca0b8758a8f32ccc3578aac810703942628082a8ef038c72852a58a3e0424952535389a2019c9a954758aca18baa39c3e90a1d4cae28d83832655020e0878083214551c612090f3049551aea35947328e23e8aa39c2050422367aa38c20b1b5d51ae7a5946b1e7951be10282131f9151b61068ffaa8d7081c6c3546981a6046aa33c04528cb164c0cb546386962c32a30c10701064b4284fc047072d0f46033909e878f0f441e384baa8bf168c2d084baa8a31614a28545da0e640bc1558f76a8ab163c11e8196a89f0e0c23d54498dd21bac4c75423800e07f2a0cc38327f14d0e22b8548a5af022ca0c52cf89d242d294dc2790495499e26d8546939f1aac35489cea4c334e467080bf1c0d37ee1cf845507b92a7e228853a951b146491490d102952a1e03b811521b919be3378a7694d71ef405084430f320322530d44107a9223e07194488cdf19bc4b046ad8f5a0532337c15f0cde29ec35692c7020e1314072851f14e2019c09187a50f5a498453946ad950e2984447888901ca147c35686a706a24b443dc87ad0292028454646ad820e0b5c26280e50a3e2a7c35691b3283e1ee43dd87ad0b9247f40a4847b246e048c04e80a128a92986530888925361a9c5354a87950e37ec8ec8a7e950f513c53e8a8723471a944444a87898a137438d92990bc617845478a6d13c22a1c083830f234546c637b91ca8b97172c93b51a1a3a250d2081c7ad236103fe081800901fd435618f8a4c9547111c05090d292db16940d5466f8cde29da40cc00700f519be537815f103225844b6866f154614a4374810721aa22243528a4d06661d5c39292d6954737ec4b0496d8cde4ab432c896d1112468455086ab14ba0ccc29486a50eae1cbc3aa92ad0cb24a34056862f1ba6160c542c7091be920664b08a6f02be19bc54280e50a3e2a8c40c8a7e954737ec3374a9389ba463a444c107098a039428f8888950b29bc08384c501ca37ec8ec8aa30dfe0d4c3ba84f70e4a2a4c54280672716048a549c51f08ce136c2a18a8d08a60284549814907c613bc3d54dfb94fa223e08384c501ca147c26e86f70e3a1a94444d34308f919bea1192cf12be19bc4b687bfa50e1efc444888d869e1bbc987466fa8464b3c4af888f111a50b44b586eb0986147c337895d10d703ac355830924cd19be375872b0a520ccc3ab87590d4a1b4c3068dfb12c6113c2dc870b10c6))) (q (q (ReplayFast.packedGroup 6 0x2b423086050bf20b0c0af813f00ee43f447d8dd5015a027c6ca8dcb05be520247dca7d14e629dc7e28a7514f229c42619324915b0d84a7a82cd0cde03bc05c931a80c30d84008829f29ea19bc03780b900c102be23181ff247a12d4252872b0eee4ab445686430c9a17e430292e90eb253348a08529000a003c029886b015e0dbc23081df03ae0f74a7a90fd1f8a3702456d23d24861cac91e84a522024ab40ff86fd0df223ec0d294cd03ba001400888ad053e50f2456c1ff06e248f425c84a525e251f4080813f02bd22ae003801701f91b96002801101f9118e14581ff0e561ddc37294990e5607fc3ea86e5247a1be43bb87590eaa14a436980ad08c63f1445588ad14e629e4a0491d5088e11846f84463813e1b940ff872b0eb24ab491e87770faa48e482b87550a520a2c36980ad0df236540b992e914ca0dc41b7815f03ae077c16694cd213e0054855940908c643f46ec52e98dfa069282bc72b03fe1f54372923d0eee4ab482b92e90eaa1b4ca0b82e3290302b452f809f04aa36a2974c6e503fe1cac3bb85f925d2514433c862ea5d31cac3bb85f903fe1f54372828b25d22994a4052e9a47a415c0ff92f1255a41ac17189f311a6235458692e90b762c2aa85c67d0c5d023e04780b2a9d3006c00680aea82f05d4302941703f9415e37281ff0e561ddca749503015a37540568de91f8b02845394dd5a0ae3f141078dd4a93323ec2fc867d293153a6395877711f619f42fc81ff05161b94a4cc7d505065206317943d83121b4c16752c1826201e2802c58f03251b960ff92ad247a1be437e872b0dca1d6443590051f36416c17188d311aa42b2802c17303520054856486b84f20dba372c7d5051607fc91e86fd0df212d4252872b0eee4bc4295852910d640140c1818b031a0e5c37291d528123e1c23083d521fa41a2372c7d5200a060c0ff85290a2248f437292f1255a0dbc13e88a311f223f446a92c111e540163ea828b03fe40143a582cea00b07fc14587d5247a1cac3bb87550da64014a748605049200fc166500583fe1cac3bb90050486092c3029480a00b1f540ff87550da60a2c435872b0eee48f413c827d200a09243028657282f006c9215005a47a1bf497881ff1f0e1f543aa86d30a560e5c29486f9096a129439587770152006c043940908c20f548025315897e4c52802d0fd08c238d2435c019001605c40ba929f0e961ffe05482488fab07fc3ea85290a56401491e86f9096a1294395877725e221ac3258a6511f609f433e86810d0627843aa86df0b220f548c48a5514ae296c5288a530ffe293a8c4ca7314f22ab453b4a6583fe50f2435c1ff0faa14a42959005247a1b9497892ad10d60dbc13c8a4d29de46245318a65155a299a8c4c30923113ef63ce883a90d71f54294852b0a2248f437292ad2932505c4358fbca9331f54294852b25e22ddca4c8ac0a82f4bc491e86fd03fe1f5429485110dca4ab4a0b950b06120c744f9550b9f0e410aa77cb7729332d6c5568b6ea34312fc8d05417954a2b0455f89e3157a4b0618892c08fab07fc39587770eb21f5447d821f2a0523ee0ff836e8fab07fc91e872b0eee1d642fc84a525e2505c88094ef095614c447d87d500360dfc0a2850e91f722f40b8801903fe48f439587770eb217e425292f1282e4404a7490050dca4ab4455862701525264120950f04f2234c47d950b1142543447383090a2a4b02a4cc1ff25e2505c91e84a50e561ddc3ac85f9220253bca7480fb090e4ab480288ab0c4e05c400c80130dfa12d40548393048209e48b680790ca60f7422988d303fe1cac3ab86a525e223eca869499112954466ef820b1f99543e0ad92c4aa1b23c447987d4aa1723dc47c87d4a923164c0c85005840602b40ff8fe9813e377a435c86b0b76278a7decabf16ea2db45568b58856f1aac15b486b8b76281c4f98a05099221aa7c3d4510bd53d96a488ab69c2f09bc4f14dc9842e3cf2556c0eb29211f6e020818e8fab07fc91e84a50e561ddc97894170eb244043ea46ad8d5a1ee20ffd2f1066a3d9453e8261200a3d943ed8aad06d60cd49788a7d03fe0d2c7f641ffa47a1cac3bb8333066a07fc95694bd1c2e1f6a0ffd50f1f7a372430281fe9ecb1f6c556836b255a0ccc19a923d0e561ddca85815b015a3fa47fa8f872a1937266e48211042a3d927c3d5112a06367410282091b0a3e1c6e75511840e084410a95111f0e3db27b2cf651f0e4122a86ca79021e132428c8dd301864ee69dc81509fd352f47f4830904c22932a85c7db06665434a8587db255a0ccca5e83350e561ddc70b904aaa23540c7df4e17849e385a7c3c5f90b1e53a40cb4e17aa063eb41718f87277e385aa87c2050412081c7b2904928aa3722a85c7db155a0dac95683332a1540169568333155a0dac3ed94bd1fd3401416c8fe8aa17542ca86c309062625c2a85d4bd0e561ddc7ef8fed05c63e249df8e1ca9e302348b747db86660cd495694bd155a0dac3ed94f12a133fa47fa82a7054a0a8c80f8e7f28ce3d52880c52b0da244048f554fd898621a2a79c7ad028d53c619a92ad04c2297a994d0d102993e060b881751e893bfe0728e7e8fb74ab41998aa4856f49dc07588210fb60ada6c7cd8f1f0208547a94e879eaa364410a8f82955b3bfc74394fd155a0cd4199872b0eee4ab4a818aa52652) (ReplayFast.packedGroup 6 0xb2ca3355858a524d02ac1c115228150b6a16919e926703ac49954af884a108c1d394aeab03056c8b0557f8dfa1be48f891d50eed44fe235913e8fdf045403b87ee878b01541e283aaaafb0b54166869d0db124ee033934a9267144c25f93e0926311b41be84e50de612ea45bc6c90ea922c645888b71266184c4a248cb9262230c35388ca92631aac354893a916b069c17e48b19162183c30a88b4916324c430888b0aaf7134c29391eaaaf30cc41ba55778de63dd2abac37b0ad6156426c848723d603dc36d5083825a12ea840d0812012197c84155739caa3a441518e5aaacb19442134d0583c6064a416cd052aca20b479a81c51a2555c6a4d90dcaadf126c0a9556d84fe178c0f9556b84fe0dd2ab4c53108da0df4aacc6ff2ab1559e6d68dcf04123672ab2cd051a363d3c0d98f8aa653144c9948ca8aac7139495e556183ca4a0aaafc1e521cd557626b8486aab71394236837d0dee556608a84baa34346840a95557830609e40fa55558d92554e2729298aaa308c43aa554f832e09e40ca554d921e0e0c48a45fb9f6618ac2fd87728ce71124339519388aa464aaa5c527090d120e2418394aa9351a4069800501f54ebe2ea93ae8c03167c300856e8e87137437994268e771cec2748742aa8f14ecaa2d1d102a94d5e3e0888b26ad550e274920aaa830d3c52f553f808616341cb540f8b4a075c2c4940eaa7b07940c9553b835607c2a9cc36906b554de0298078aa6b52842e1553382ea07f42b38020aa630594635500580824012a97c08b03f1439e2c48cbf8082064a250c52d096612840b1813c895f12bc25884b3094232fc873552d99220854656552b8b4a0692a94c2c90e39549e2c481e72a4b00ec0c941a983c206a2a91c55d0c5d32fe10b8cbe81070c3c04141a98b4a014c0d455218a6254761a5835116214b5608392d498bb547462e551f8b560692149c0ef052554761a285312a370d445a35519807201f2a66c5a52999545e02981a6aa2b014c0d1551380a654462d281a6946b14bc2988a34aa1b14bc2988a430c7e28c251ac63d146953e60a18768a9eb0d445074a358c7628d2a66c1a7002a15ba863c727218d52f601081a105f9528e1ad82faa933077402994838b56069aa40c52d02c505ae026816aa8fb14bc298865482ff15e43318599294605faa1ec5990b8950d6298835aa82f505c5074c418a5e02e46205417869e27ca995c51902914c964178ca8a6371c8438e85cd23b532a625f943498fb16ac89540bd80b202f2639cc7d195232440e38c729eeb13943904c95855e3dd263ecc7d192a072c6384c7d8386074463e52e98052426a8a7c5ff043e453a945c57d005a49c63e38618a3e717e42d5867b23e500b6016909aa4131e841c9803d03e9452e31f8764a283137c0ad813ca13f12e43b987750b560bcc0d550578d3a0a6a819c03729b12f6e5ed8bd308662faa818c5850b3e181485786bb0add40b615782a51e8d3ed67da82af054a3d727dacf69055240925e7c4450872112c5e74bdb885a10fc5ed4fb38bf218aa7d7ce511d7e0abc7834f9589ae14ac36391ea9f2719241d2841e9f2310c40644f5b88fa435c9404f3b89824caa798c5830b161c6229ec4c70a793c9624784991e43482429b4eef9b5e3d2c10b8ffa9a1b520c97a4b2d827e299601e8587079e0e4a457c5ff0b1e089431747ff9e4a3bbc3348f2088c7088ca2941ff860e2cb2030d23d0df207fc3ff8061003e118c956829f205d22b607292708fff07fc91e86fd0e561ddc97887ff115a3e1c340836e8fff1ffc456c8ad02ea05c4005801903fe09e40548240915b05d40b8800b003205dc23181ff0156299445780a11b891ffe231817502ee05c40b988a10ffe3cec7ad82551e611ffe3ff817302ee06d445647ff82ea05dc0b987fe9a0f16342c887549a0b341c0e381bb03a63412683cd07039a06d46864f599eb23ffa683d4f91a0d3d667bb82111bbd389e0458dc9a29602a2030c1ff00c20dba3eac009015102be325845d0d2901860ff923d0dfa1be403080af215a1f52456c1cb1f1d1ffe7da8f9504aa40ca057c0af00c21ffc7ac8f91247a07fc37c92ad115a3e4c6e481ff0e5648f4252910108c61ddc97892ad28fa29347d78dc525160c247138fac9f5f2a2c54c8aad152d3e4e05780611f2248f437c92ad053248f40ff86f9255a372636987550b1e372414148ad8e5622b27c8c72b03fe118c3bb92ad0cfa09f43aa86d32a0652f47d7902b04aa3e427acc06103fe3d643eac7550da61f527acc62901591ffe0308203015a1ffa532cf591f5e082c6de47ff83fe1ffc2c78a651b9754447bb4dc9a87a370616a8d9581ae0a7a532c72b040622b6a8187768fff080c23181ff0e561ddc95687550da6164c0569503297a53d2030c0af08c607fc91e86fd0df212d4252872b0eee4bc49569243281247542fc86050eb21d5429585290dbe01842f588ad205e0a7c00b80090ffd23ee47d8a651b3e08346c34a65841e372247dcddb1ee6082c7e447ff8ffe0a0a456d0ff050611840c5839707aa43f48188f9304aa3eca030d23d0df24bc40ff872b0eee490c2fc87590a561d5436f852909f24754a0480af08c612d425c84a5255a09e423080612242078c0f283dd21fa40b2030c371015a18142fc860306c2018447d94f5059a22b4079866e91f7)) (q (ReplayFast.packedGroup 6 0x5a4c43651a7a642469c9285693906e59fa7d0c60d2ace083c10a8fa0a17b041c85e81508ceb10a433a520b8a2e482ab48c04f00415a3e083810f1319219e050838310cd139e273814cad1b148c052814caca359440aa47838346066c767416f82de03443c1568b8ab20082b44cf2d1e461c2478347d9888a26523c1c7830fb15a1e05c8e10ad0b027c0a6568380b202ca1c6d4ab0151012e1c691132956533c025564fac9e192c22b84f509ee107cb40c4b50ee556a63078525014211240a687b10f6a202c43e95a8acff1324b3e52518a3a4942510ca2117a616fc5144a218b7616e4510567d8a2e14e29bbc49326ed59ee20a84baa2bf121c8af91eeacf30d140aa43f78a421cfc27683f6acef49640a653f19de6340c0e28ebe8be70f8c9f8814c888311042f95317885a4c5a386c31d0e1959d61a78b02969b0e0cb3945f38a360e0c2dc85f293ff27fc2dd8b4cace7130c28d8478a9bf01dca6f56718e024bbab37d113027d0e3e2c6838e8be713342f9566d8e5659ae1aa8774acd30d6481b8ea305523deab33c6d30d8215bab2dc45726114c0e26d886588a6150a40ec7a12cb60e4a2f9c479103a17242f9886526051c362dd870caccb18241f450cd88624332b31c26901995986031965cacbf126c0a85647ac8e0ffa9a7c44307c64d3a8aac4d322a9597626d839f08a60f5a8a2c37d2289596e2c68242a70f20248da9386a7c70e649f1565989a652acb044a6188a60e7c26d8a6104e9595e2c6858307a959560318274aca716e45635651a20e0332b27c64b08ae4d0c8788542ac9b50243b9564ba3aa1dcab24c6ff0ee5591e1c086a52af559161028f76ac871c9c5a345e98b0617a28d6c3e3235959061a89320ac7f4414968563d8e5651faad5c42f2b5558ee59f834916f558e62ad856d0db558de2aa86252c6b0804122563380d6049a9f3c0412bb540862a993e69ec73d8c81082a91d1558c6a2f85e8ac5f07ac89c81f4aacb15841be856706fe5592b16d51702812aae1888aaaac570d2c598562983c657b2b13c04f0165589617f82f70df60a72b11c27906e94ea602493a8ac4319ec3b9561f87062662b0ecd07071d586e18f8313155d586602281948cef184c33b52d580ca4b52b0bc0452bbd58560c182d49b8337041675613810e02cab08c0d70539583e2ad85690c5d5836a33960b8f4255ea0d1c1a3034a01748b8560989a64554922954aac0f0f348898392ac0b184c13980a31b6d580e43191c51119580604a8200a8eb155ca3a4a35946a334a200c17102ea09021fdc3fb09ce1002857c1f503d61694857529b83064a6a985c3cb2615494626192508bfb16342fe862aabff0c9c4ae55fd8b1e0652afdc5ff0c5557e613e8374abef129425382faa98b15542b286daa7bb5784a6247358d361cd42aa93dcabeb013c03c55f386a64c32af5d5eb1e0557c62aa85650db157be3938a0eabdb164c1178cbeabd7393408f8cfe822f0bdc17f8117053956c60f695b103e9575eaf095d6abd30a8c74255e78dfe1de2af2c69d2b71578e2c5858d091957862ab85650c554de63549378abbf163c0cb55dd84ca38923b1c6e906a21d8a6fdc0b3009e37eaaedc593032957661a88b7aabaf162c36c428b86261bac414920321520b9c352828b05a157563958758aba7090c3978d0ca27f14bc1cf913eaba30e6c20454d58b220f521bcc37929a94e669cc81f4ab9f1b7474855cd939e25faae5c6a70d522aea1d0c3a10b61572613e836eab8f0d4c1b755c58c3e15ba88cc4a52231570eaab818327334e6403d40af815e1a3aae0c35306e156fe13080ccab7b0d040305379899214e4419882923fa4de29cec3db273a0f629ecc6eb27b156ee029807c8e7346d42e4852109861a9c23c873923594cde21f8383266e14daadcc5930db556de2118427073e119239cc3eb0e7156d62c59484ab670c4c94955b180a606aaa4bc555292d550e0b882cc890b13542424763aa861d8aad7c18905a956b61a18b108f13112431e95ab0f1219caad5c63d290d4dee0028007016509d626d8453236d09c613a827113c110261f1815126f61022ad4c73f27a713a49e955a78c2618545bf52d589a24b52ad2c6eb0dd22c8a566d5a50d521a9c56655a595aa1aac5db55a3830607aaad0c1fd0aaa065aacfc37d08da12eaacec49f095a04eaacdcdb908ee3542accc5550aba17ba9e3c4a5278d35366ad8d4d04263542acbc17702e60bf2acac4ab08de0a7417e4ff79fee3ff423b8e76872f0f741eb8587072d564e027803700f946b6233851b10451c4ea4387890ce90eee8d683ba8e1b1c342488712ab2348fca43558f85aa0b3434e829eab1b044c038813aa647183c2dc844107c60e6c991544f8a36513aa66c173299905fe0e3817ea517085c945550d8a3251127e2c09f1f894aae29192aa911f0424447528f89a24a3a8e0c10f23812f6e1a28362946b28d4a864bcf979e2f6a960c039258121ae198886aa62b144c98a4c9585663252a36c20528d94ce625f9338a55f1344957439d8a32052a1bcc379073924c62988930ab170ccc45b44838b22120a84fc05d213d118e0458462a9f700eca7d5589812207e29c2c4dd2531211e2629384830314c4423416982d206028a3c175228d561e10f883c907300bc41c428f82ee0a3aaa5c4d32a95543e26f950ea8cf) (q (ReplayFast.packedGroup 6 0x475cac257a580be069a8ebc72b0de658848eb8752af47465c39893b4aadf18ecab745a18eae1c6c38e85a125955e868378f77041a3f32bcfc83724515e768899244af37149c8899608af331b34bcbc5830e3520961bb8824af2b1bcc3bc55e3abc612348f784d526cd1ade7238f0d05663bf22bfc57f0d6d5e4e1f783b30709217626f854a8d6f11dc8a1885d0d6d1ace23b914310ba1acabc8c20303f15e3e08a84e32ce15e36343916c9d6f00cc75d8eb71ac20fd43cf578b9a960f7c6b45789801e001c03e5787801e001c03c40ed81a203b2148c69705215da616d9768af0b536c81983d6af073c3c78883651de548ee267923aaf03013ca5356c582b649329edc80d220a5b1235ac13d27b604e21efc0d108ee1a5c07683df0d691e7e076879f07113a2674482af055240a2744ce9305463a22bbfce512efb0aa477d577baeea4e7423257799eee3a7c154902eaeef34bc1da906285870b0c84e577589c21374232577387ca109abb8c011002e02da849c6630cd2424abb7c0d502894cc6998853aaedb0cd43aa53b9899214649dc576b89924cca7ded7411f7a0332bb4c7cf0eba05ac2a78290aecf1ba43758ab0a30f13242dc8535230e1c2abb2c19b1f395a2e0b8968b03295d8e01d97618b120652bafc47108d6040299ac7512669497634e82988c4714ac311925d0ea558661659618aebb15cc2cd83b70cce1712b7dc0910401208693b80eb10421ed40a34eef9dde5bea1dfc49309320efabadc069088634d23f6c4d90fd95d660ad866eaeaf1474b8f56a181be5a82a13c3530dfe135ca1356ed8dea1bc42b791912dd95d5632593b6a01f403c82781c31efd5d4e20f8423074e02caba8c6e12aba1b6aba7c2b904425ccc14e80172b415d3611081f89ecf3d247b381bb1e655d2e18d831d12d5395e72b82ad1ed53bbeba58eef0422376aba5c217042636bab7dcf732df63bba75bcebd1c7611dc75b5749a2e24ff2ba3c72b23c15d1630392f4ae87038c8f148b7866e22daba0c515088e14ea93ac3e30862102c9519274ae7f14ac3958752ae7b3aa482a82af1f095cee06a80faae7311ac23786e0ae6f179cb9ac07704e94fb622393de880b12542028822902b0f8c21885230142054440a87b90f7a20243cc93ecae670024003822103fa159414e5731804a15cc1fa972f876a0e12b72d6e5171e113c5dd572d81d6355ab95c4e5022a4bcc8e786f7256a463c8ac81e92a260bf2b94c6f327855c9e0729460ae4b041c9005723815a48b2b90c11905f55c7e07291e2ae3b045437b9596ae37178495a45dd8bba174c8f854e3901a44149d0448f8f7a538c408848f08195c6628b853aae2f441440693eb06821de431b93a0ae2b004c00c80b2adaf12fcb6b544f8982513aac6c4e32b1958063049600a9930c4ca6443c1899e0f027adc51f1eb53d7e2358f5ea43f130490f54078a56501a818c17520615426150950889d710dc27544078856101a9e8c4cd27a14d76260935ca8071304a0143bd88560ef2b89c51724215c462e98718ae0b135cb82570f8bce0f6ab86c2c12e171a743705709905e5c1e1a893eaae0b1b1c8c75273894649cab7fc3510c765bfa992c43b27d64c92b41c0912d05205640a840a84bb09940cd825d0f795bde9b796f6ae07077c143570181ce4c52b7fc82f2adf44148e2956f0ecd5bf62c986e0abfb091cafe8240adf708546c356f98dea1c82b7bc82f0a755bd60228196ade7174c39051ffa3fe048a711c7270e7d35166a280bf1c4521461878850963b2c741878a18824f019409352fd8c221cfa911c6f7059e1c6c38e8589094e138417e92fd2445049e1878126ade30d448a556ef802a006c1be80b308415bb62eb871aadd7169c38145cf8bb2173aa4dc4e3293604fab65c4c92d95173e2e7856eadd3138c973543f88da50fab73c13103e55b9622684511721528e7a28f83041e3642848c115294541fe83f9090adc7145c8c056e188de1b7ab6fd0f500f9550e0bb9542adbb01c486f56db8d564f62b6cd0cf0e7d1e7e3cf87f6adaf144c23c56d588e211bc14f53a3901a441427693a2ada748bc58856d18fe6210a33bc2730ced5b3e353870aad9b48bc4c156cb863e4a4ab64c06325b95b1e37f83530ef15b161f193a2a9c71ef48828811105e538a9f0c51927c14f7e9188536a65714649ef932aa497492c23e44418d561102b61c4ad022648821d2c3a50975172e2e590a6ad8313649eb53a5894a4e92958c5bb256149b6375831124d95afe072847ca553041c18f92a8ad7b002c00e80faad7747bc24684d50f4155feabf8774ad735ae44a7831d12e55ae618f832713c95ade004855705395ad61068ed6ad67035cb58c0450201262618683251311120e0238482ad5f10a488456ad842e3bb229ec44b0a795aae2518420ad5307cc97e81ea8a7b20bc29e5245890e49148f756a7808a063ab0fd61f13290c8e18c8323064a2522025c4e301ea012a8e8d1d1245156b61a495acad4b1b548aa56a3a31a129491e56a18d4a4552b4fd4090ef55a7627b8774acfb1324918967cad370d440aa56998d4e2cf2936c10f069649b2b4bc58d0b1647aa3efc10f06961f7c9174815902a1f040a85695a3ca4a4a983c107260d5a4e29286152d1a496439f5487885a521a9c8c3e3272123ae2ae862c8867239421988eaa643) (ReplayFast.packedGroup 6 0x3b4476085730cd2166c2e28ed71082602415c87cf0eba3b7c769869700011e2e76a878d1d5a012410191170c1a1e2c76081d7300e33fc9f7478b8f1a3ab402482030b2a065c1509117035a00941d6804d107238fc013811f00da1e2c7268ed305723b5a726c0d12ed120e63c68ead0406165442f8ed6804b1e347568ecb1c9a1e347568f2703ca3b6c0eb8ec10b3620e42b981ad0c1a3b5c67a83b500560e0476a82031e2a021476f91210e12011401285c71aca210c77cc7f31df13c5616282c71c7e3b7c78a91429e4f393441c8cf50f1a3ab43068203222e3b642bd802b1e4e3b6c2c497c321ce064cb5a8d65008a0b1c1fa8e3f1dbe3c5489a4f278f1a3ab41018f27008a063c1628ed69e4f20e467a878d1d5a080c88b8ed9076a00ac2bd8e4d0c1a38fc79396b51aca5cc478a94911dbe448671f8cf51daa04e408f82b312e93c561638edf08ee3c52793d1171db215ec02095ed031e3b7c23b91431dae3c5615c8ed30efe3b5277cc02b076a0e1c2398101002e45ba765c7a11db13936101878d1d5a1834c0393ef008233fa41cc60d301a1e3475682032a4e3b6c2b9803b0c1a53ec68281e30b26165476f8ed91c0a5ad46b282b9058a20e2702d789014d33fe9a38e048f1b0834770408584065244a33859328ca50740d68023009200ec3c6980719fe5f0c0eb96d11dba393478a8f271e3e57ac765816d010a0ddc2cd804d00da1e2c3e7877d02d6034416b91211df15b461078e3f1db23b6c76a8ec1076a5cc408f804d0ff61e44036478d835a080c6a593ef1aee35c466c97c303ae15ec6ba8d631ad60ed42cd804d023e01b43c687910fe61fa41c286130b895ad6c0c8d6c9e135ad478548399c7e3b4c76a8477005e1dfc41c4cff99fe083c67a4d05807634122b8ced704163ad2012c20328ce217c16285710b1e080cbe18025008a3c240c781ad03ae4ef41078f1f1e2a3c9c765859b0b8e210c3f980a307094ef676e8edb1db23b04b9883b50b365b42793cf1f076a3c52784c203008a4ef479398190b1e064c0f28efd1e121c247864f2790be16242c78f26a77b080c10798171dbe217c2c48edb0e123b52793cf27277a3c7ac0ccf0b302f083c76b5815b02a35941028d60b02b08441038eacb027603c6be8ef3040e3b82c08c5650c65603e10180acb01b080cc0380ad27dd602e15c90c0b0130b1ca325807b00e08541078ed0b00f3b741038eeca7df359c6bb82091ac9139e3c9879527de1eb4273580581ee4552c01c109299146eeb4d81432375600626d8453289a4f52bffc7b92d355ff627086f72735502e2c08387281605a2a68c04929a15fee19a947e877f019c21b80c882af113c9a587930f2e441440183bf02ad5fe637b84e5256a44f438e57f78dfe0bfa0acc10f0dde0d3c0ac440d873610dc20657f5a40649e29b8c72d26e15fce072847aafe31a9c8dc56478f621ed4405887d0e7e1cec2769646a6f314940719378ad7f147cb5f52bfa57e051a7c8c0a127b61e4c7c848658a4e134c43257ef806e01ecbf6c00f01515fae28f80e502915fa6295850eafcf496441f57e589be14a42a186c71f2a483c07a930b0e355f8e1d68383088635cc9e58f12910f0f8c44357e182724f1c1e98f74acef59dc8c05419899a1a9ca0c57df8dea1bc485657dd8d9e1fb2b3cc0df2501598eb3c91072cc517ce05084310be55f6e9ed87aaafb30d040aa46038c060fa2b26c4e10de64a6439086cd0d7a1774b2657d78aa6167cbd657d58222474a1eec4e107b95f4e20c8654ac33164cb0c57d189760f240a0569d8de65a74876572f82ee05cc17b45778aee5cbabe7d0711f9a095c7cd4291854e0a42b85c6f709ca4ad438e85852e155f361a893452375437603b90dca167044407791d28c5f44542ff90b287270ccc36a852b2d4a55ec3aa875701f216343978393248218ba96cc5bb25b1022604480a8adbf0a8c81c56c988de0a72b61c1e90271546608a82ff028204f45f9c0532a310566275815884e309c4537826f04e62862465c6af17e5232646588c8ad3f47c4b4f5559aa9a242a86dc5312ab13ce608990da928f251c7574acd841e3ce2475c55311d5251e768820b1acd24e65668bc9176a1abc56948c9927223243578946a8df04541aa546d82225b0a970c0df2d914b562dd832725a9458e979811523a600e437b84df0a5a43b49e192e109e65b7a7a5c5ed0bd61bdc8b14f3d9e7a51bca368fa29e7b3d2c7b982091e795f2e04f86acaf9345f494b57c7a08e3ddc0d88f9aaf8b1a04bd152e580120a7a822d0730e1241aa745ce8b25ca4112be1c1e524255f061a986ff230a43043ba57bf88864d761c1935caf7b19149ea57bb9eea1614aa952978a3e4a5abdcc43d29c5446e272939a865b19fcbd14291865a446c1484575804e15d41da8477070e5b46b6885c6a29300a40b5914921355ede11694faaf6b15f410b802c910f18fc4438760a3af14a48eb57b38dee0bea54ac6150c1e2a52bd8c11505f51f7e18887dea5fb149497e57af888a14eabd6c6e10e3d5e6626e85290666562c36497990b415eae01d8078af53139408a86f70a5a2a4c0ad95832d8a21747ba92f322b213cc1e3858528be0bf40f085ecaf4f0cd4ae44cc19982068c7ce5585a0960d947fa48b78c4e22da9a8c4c926a112563dc87bd1046204424a840ea3af))))) (q (q (q (ReplayFast.packedGroup 6 0x2b46b844078dde0d342034f2789d60542756cead0e353c56bed92809df305741b0866e9d97137492084590bc2472c293871b096a3b2a76fc25f28753b6e26792169db3041c9c5923a8d671acc9a681389daf533ca324ed5ae76001cbb74ed3899e019c90c4ed18a52137c2a1872b25fe48f4b10966d0c86191ca3787532b2e599a766c51f24d13b2e1ea83dd0b225102763c4b50de24db2762d1332e910eee260838308560e6c1dd4ec38e3603e49854ec186821a5a756d30922aa55ec755c047261539361ce917d02a5382686892aa9c0b0bf4701c1e12a25380679982a91f1d37fe08a8d7ba2b20bf2161c69d058535e608a962c8b9b1bd42e687209aeb0b1ca484d6f8dea1bc46b444b9897242ac03b872321bd35a634a94150d2535968f2812290a30424428406d8a5611ac7ca86c7241e1c6c8bb837b0b0e011cb5e84b10dea1bc4b9d856f259601b26b1cd95053e0b54004953c99ff55841674cfd99f2545476348398d9220e267ac55f0e0233ce14e82fa99b300e49c0485b8a56135c363921c9073512c1ba48258a2a4fb23fdc51927bd1fde8f292368aef00ac2bb47f184da0284b28479f802a007c08d959e8f2f0d4c17f479189ae1c823c6c6f309c21774390478b9f2e071c7c4478182a220bc3bfc4930a6d1de6379979528521dd23aec6f32f463dd2376c34b0d2d1b9e298951f034614149da46b3808e0e42358c4c52e4d049e08481268d2f1494ba145c7834a547c2d687788b83006c00f8145287d165622a93d48aff146cbdf4575a9da52443aa455180ca0482205c0e30815153ea4894d1031d153628f971e893b0fcc94544698a4617ca205c0e514a90fae083925a87bf595c34a438982ba45821c3c52b0e564baa178c45926110a4635d91d483ef13dc9da40d18c7e49d2036d1230ea501262fc867d269100ce2fc950a80475d4c05c40018f1a3afc0118f1719fe00041048ef30092080c2ca81970572445c0d6980910be083c68281e503ae02b466c8d6b1aea35ec6a58d691ac60b6c384811f01a20a42012c11f004e01b2011c78d1d7e008c000820f040600940568d74804b00940158cff0af6000410782090c1a080c2c4885f03ee4fbc6b58d4b2f86047c15082c7057235ec6b484772f16034401941f78406162442f802b0af60104873941d3012079415082b91dca39047788ee3023e11dc06883df006718543cf40258046000410782090406102c0128cf719b2557c67e40258406549cc078d74804733fc000820f04121e341018023076a00940198d61007e07da019c033015a359a019c2c500650a3607d816d89b247aa012c023076a0eb467f8001041e08243c680251c7633a47228d4b1c82078c01d97b72c52020403e86b50572393c9e380530226139472187091c7a0bf40df82db13ed00963c680251d7d02169e38f74804b008c1da8cff0002083c3068203004a6034019d7b7015a3362012c023076a0eb467f8001041e082410182c7004a3bc468080331af5009601183b5075a000410782090406009467c8ee51ad600ce0f1803b1c09009623b8cff05720a840198023076a0eb42bd8001041e1e2cc078cd91ad2078c3bf80810712047430a978a804733fc000820f04121e341018023004a3abc6b38041225a602415082c51de239040428ee4804b008c67f80010816083c1018025008244b4af682a1058a4d1c7078dff1c1202163848084804b00946b783650501009612a82591ac635e463e8d3880470004107878d04060094011802b02da35840fbd3471c0105b60b6820f03c60e1a0b6c20f041207dc67b402599fe000410782090f1a080c0b6854f0b360a347578d671d8601040ec98091dca33dc778802505420acc153941d1c823b8c2ab80d7213a0bc408080fb09b20502146c16d0b36153c67f8001041e1e34101828d07d6102c0eb8ec71ac60104c048ecd004a0a8415982a7283a38f4762855701ae427408096c101f505b60d68cff0af6000410782090f1a080c0b68eaf1ace07dc020838730123b9477887090aea171c7208843058a3be20b6c16d0002083c101840b03ae358c1bc8e0288171e3475f43eb851a33cc0eb8cf0851b07740f18eaa83ef080c7578d671c0e00ec9a3416d835a000410785f7041205b43c681f704ae095414683871de6078c75f4387840633c466c8ce106f301049a3428d8af60ddc026828d1082210c42287cf0aa21fcc3c7816b08d25e4c2bb838700da0424376861307d6131406687930f322034205837909390a36026857b06ee171c2e2975d0c2615dc41287f10ff61b9c3e7877d0f2205ac0368109051a0c4c06682e724061e5a042c0330af61d742bf86b30ff218442a788450b810096384857b0056075401283850c2a184c358885b0a9900963fb87f90f02211435886110a99000676a80011db215ec01283ad0f1a3ab430682031072021476f8cff0d2e063c0c880450076162471f8cf52ae23b6c15981d5023e252267fc60d040602b4b5a4085840602142c9869703260104b5a48399dae06b40008ed90af600941d6878d1d5a183410186970f160214be197b703ae3b7c76d8cf51d821c242cd93bd0b8e15d46b288431c7e010477c478b8c1a60323aec03322851a5e78a82c5006638fa000c025075a1e3475682030b2a012488b8197035a0a8476a878b19ea549c68281d91db6) (ReplayFast.packedGroup 6 0x23a422b8f32969b1a9c5a6559584e659b205ec087083202f2ab2c1312fda4d8aaa3c68329194cc628f97428f131464998416984da1e2201ac03502d146e625f91b8a95b1344ad954958122589a1ddc51b0775502e01a940aa8ff0454bfb5407898a5fca9b8c4d32f354d0e2bd9792a5271bccbdd4e578a2a395a7a7c4711e9d494e8029252a4971bcc949523f898a5afa85fc3e52f79401615c97329fdf14a49a14f3386fe3cca7ded56511d13e5e11e9004812b0254b32428b82120a2a1bbc2792b85000e1bb80029f17130c9254713885e1c4a7c4c43108113d9e26c94068cef112433b4f4f895a565279ac4c32db53cceb7788e886470c8cb5c4f2f8a5251fa3b0c5272cb10d261a49674881b1d8491f840c9e4345f49554d618dea16947ba4d238aa6157c37a85d50f221b8268dc5191e4116062238fbc82d31604a4a81689a2f010ca9f94ad2809036e15e80db2221344e10982151ac1343e7b482151b0906e60dc8d0f217e07440e78d129a1f06e46878f8903a63e5a0dccd1b1a2e06e40dd8d229a2f346c68b81c11fdd346e0db81bf037a346a3c5c78b26e23d9c0db81bf1e9d1e2e797878b0386072c7c54f2f9e663cbc0e88f34a6e306bc0da9370a84734940d98f6c9e3317fc8b34f138322063c2aa942291971aa44654d559e320fd47894d539aaa35741538d529e3f15f49744eebab321a3a3ffc7ff1dd6197c3318f1e9dd73bb432d8eeaa10f37c484382171efd05261298e3881d31464aa3409d8a3e02740748148926b24d449f53a783064e9ab67c1072f995b06294854926ea5a8626f815cad2b129497f566d813e0332474c01b002a02d4006801b015223a46a456638d4e039475451af801a005403d801b0152226c48791af1215595e8f582cb090d46e607291b8ac7f543cb01562dab0255c2a5ac6f3296a007c00a811b112e55c454991a311dd53e61a786ef29f24a1a474c0a111d153ce41880e529e5294e1a68a52a5f74bec41854e38a3210ec3c0c48f29c61e02934c51924d1534629894d0926b1a9c49a55ed89aa2516295837b001a007caf68486926f24dc3538944ac53138c86d55edabda47aab01c37b001a007caa5957b2bdb1b5407d55eb9f0637e41058fdaaba3081c6be55c59f9a3ffc104906eab4311b41be84d921b54cde35389149ed7552ca33957a9e9b019c7a684e112153d361bd837d00c6019cb87890a9e7f13849cd4e57897e4cda72ac00d003e39548bd80fa9cab1bcc298837b09ae121c27b877506a61e7a6ffcf6b1caa0a9c1558e569b4336847a68f3f040e36226bcc4e50dee473c6bc8dff231d55d628c85250a3e55d2acfc1cf037a3e32abac37b127e3e5449a55738d4a4e12ab8c37b001a007caa5957b0d9e03eaab0c4d70d9e122a90cc6cf2431557e26c8486aa3f1324bf8550b8a4e55d2a68c72b0b814a6e198929aa433136490c4f6b9caa55cc15282a91ed5532e28f94c986a25d0aa5ac52d09ba567aa2bc1e72ec53c267848eb499d701ac675544b898246ca863c351218d510626487faa87f532c0a94fa58a0a13fc25d47c789e213cca2f46178bea15f430b87c725d136866d0821104163e926d0cdb1040a3682a1dc4d1063e0faaa14d695028d4fb6a6797609aeb08b46ba53818a5647aa769c1071da54d6e0519328a53f1894ae2529389ba1c62941c5932e19494e11082b92b4148ee10c8d04a38f13042dc96cea1f742641204ef9810e3b46a5a94a6950703dc9294a598bc61a3a529c4cb238d293e94f928292db3ed4747496783863e324b1d603256125760f5896d03e91e9e0d590fa8ecb0424a2b440b868629e21b1c26b0ec90d0e2058a7f246a0d0ca878ef906c6257c52580e314b229a4268831f25261e943d6928114c50d8e1b18a7b2a1e14a49c08ef9021e10a496384570f4e293c52895d114a51e9ea878529270210a408792c706c219bc269845712c629644ae87a692c7259c4b295d112c50d8ea8783610cde3be4294938106c62966a878ef906c201b43374363821e543c1b18a5908a61e9c76889608f4f25ac5418a8b060e038c3d3923a94b3043c52c8a91102a2a2a52cc4d32a1e14a452c4ed18f5229c252cc10f12ba259c40a896492bb043ca64935a86c71964087895d14b61ea4527845314b10d0e2058a5f14de0d0c1b147f188921fc2205ca7f0a52102c540872b2c923b442a4924f1c213b4653f840b15024fb476892ad02b93b46294872b0a5a170437f92ad09be150cb1087591da20ce29f6ca7b255a1cacb248a6f0a5209ac7c8815d09be150c142924f1c494f7e5ed8a6ea783137495e53bda1ea444c03c4ef982ba0e4c77c4a5994b2294440a8a52a70315249848ef8a6e306c47f753498d824dc2205ca7f0a52102ca8784df14de150c2148fc52cc5102e2058960a5d7050cb4d512d82ba467a205c40b023a44b47c8440b94fe0474537840b072643563378f908f47039476d440b94fe0474205866f2e0a0d4497586e92c7e218c3d190d509a24a4cb50870ea5d7296c07197070f564a04545440ba2c204742059120a4b7137491ec6f7278148d60568fc51af9487600381969c133824ba0521981ee122a90bc4c92465450e26e93c0a26b1b3c8aa512d86c205727c8c0ad246a29ca3f5c4311f210ff640383fc8ecb1fac3b2512181fe3942868c4570a9542ae08388149f1f)) (q (ReplayFast.packedGroup 6 0x60a439ccabb0e722adac14cac10992489c417910530561cc439584f72f165844c14582b86820d4c8518aa4a5134a24bc558298992489c4179105230a609e9178aa4b04b1cfcc108abd12e2483441991fd105e4414395897125a20d040838ac1304725c40af928f2716278ac10c75d0e621cac27b96c512e2041cb31932d3041598e4b88ac101fe1b74b318abab0435e8c944c0df25022ada39fc75d0a4a1cc4395872509ee1cfc94496c516ee1aa439e887b0f66207c93b97bb16d54a2639f85250e4a6054354873d10f61ecc40f9277302a1494398872b09ee50ec4cd899925125e8ac0ac99f301b041c99688488e7f1494392980d19d6267c9068831236a605439f580d8e621cac39284f7301a1494392873d0e7e1aa4c0ac60f16b5603643d87b324c624cc1ce8b6f01be5e2a9ecd1972aed4c8626486a926424f62bdfd8152d8d58b637987310e5614c414c970b0a1a4fea9c5c37106e609e419f51eb86a65cbc398872b15261d0cbed962d0dc133ae35487252491039e18f80e70d563a42605c31b19d5237ebdf918e91bb5a5c3b5868e8c031cc4bca9577252618023aec72b0eba2f6c9c58b450e5613dcb628b788ed7161c2c291ea8ebb4e2c3b5980d0e621cac27b98250eba5e5446e86ff022a0becb08978b1816489c41885c9170649dc5b848dd8eba1cac587834b0e565e54c10475d8e621ccc39585050a620d041a998212aee1394949982711ba237cc11875d0ade2c9c585945f098e112c0828d1ab04f1cac48088ff0f1a1d745a88b7f098e112c3fd582197062c3c26490a3220a20bc913538bb04a6034c1080e30ed61cacb638b0f020e609c1a0979517064e2ca565827820e606ac10c72b13411dae39598210ed62682286c50d09ee135c8bb87210b3e21da3b5d8250e621cac28684f70a621dacaa995772526167c37098272aba23fc43b555d86f624c4095955cb04f55dc2cf92930ede1cac1b983710d020cfc13c85ed304e24042ee58278e5623fac11c72b11ba237c2ee476bb01a608c3b55815a8fe5f048c2837301ae5e4ea4c81388ed71cac5bc872b0ed65e4c0758b70af271cac5b8872b0c6e538ca20931516ce192cc0a54418d562e0a605c4c9097e302a3b5c76b0ede1cc439584f72f165e4c31b872b29c62d9c3258b83302a5104587582597b61cac5a2582397b61cac5a298210e5613dcb6289a0b0431cacc0b8b7911fe24043b7980d303e1d0c5c1581f820e038cc0ed38b3031606ea1f8b5cb0330c7c0925817820e132c999581588a22dfac06c72b15855fde004807cafe701a40ab57f18a324842aa4d5492f795f6e37984dd270a5efe2c28720af7b40bc8239769854a3a7aaa4c6f30e621ccc28284f70a6203fcb5e84d72ed245dc365856f0e425524a2f57bba5125e2abd1c4d322bd5e6e38f813f28ae3252bc9c1152c220beabc5c4d922bd5da600f800d06f603ecaae5763a77e3e6a966c5250e4a13dc3d691b502964b3439e5753a252164cba85749808a5d82b64c7211eea13740b053fb8e621ccc2828531022a139495a878d0eba4ebca2f97f8999711c4b644cc581fe4fea1f8c3f1198a332ab99c35115015c9e25584ad05f55c7e114883cae1f0f349a6570d8326001c09456ef88d64ea2b6fc00704015b6e1019502ada3003c32b542588de11b4a124cc783da1e2c4f043f187e2331aa0ac46f08da5052b5fc1d92a2d5ae6237846b0956127c2c982c72d231c8436f567588d611c4b58566d8cb20a1aa46c67f29192a5e35786a9152d295652d86a714a9559e2fc86529ff71c244f64fbf88de11c415d829c9f4700dc2368471010e5a4260ecc47023e30727d0c2030412367c42f8d4e9b5f3fec6d7820f1f453d0e7d09567040e3efa6d2cfa11fe136366c68211042a081c7a14d8d9afe36341028da49aff08241098d7e98ff084410a8c7eaccb1e84b0c91eaac1b09ecb0681f0acab072c94555c385625b7aa9cc4432ca146ee39391ba998b0fd46624321864227b2663c3f3198d491e226845117a542e60c68248882f005400d80b2811f0da485c836906aa0da40ae80b9011e058c26f8417249e04547d28e58a36f1304923408f86d205740479538a0ff5954063408f97b6023c9bd80b90a5e0da41a081632d8259b4b27930909be0a1414385432b8646dc1c884f509ee59943b9841d21b612ec9df812f03e2060c49c86dd2cea41fc5e187f1173d59d65c487f1172146de2718077236d2f46224845117a1599625a8771083d570eae18720a1e313d420f50c1812202ca745c4431a6539661aa964906b532567458c951cb20ac474e476d972a0e0c5db408f81720da404781632c9e0d6a20dd6c102c5104e00880170165023e1b4835506b6058c047849f2ce9023e05c836926f6457414381e92cca104c0b190b906aa14bc0ae946f09be0bf425d92dd01ae016c15d90c1011e0404293850e88270da41ad80b909ea140c28583e7083602cc0b1805700b643c43b684130a8559b628284ab09e60da40ae816309be59b43b9566586d205740b184df050e07940f4828522ba02e41aa835b28de4b7437f82fd22b24e14b32967589e61414b24966da49e150ab32c6ff0a5e436c973945f00b617a405980870122092285cd0b906a959662948fb2ab871bdc379835cab37035c07e4db3ab3636ca4a3d815128d56cea0493b6ab33) (q (ReplayFast.packedGroup 6 0x4bb61b28060a57f03fcacd82cea5130d9c0304ff3b00e4fba7f3c34506962c0a7a9cff325123f9c1518f52a5130ac41538f46a4d336ac1538db89fe73fcc7a482ab1fbd498e27086f325d9492e355884ea43712ac87091f8a3d74e2413f8d6f0e414686292931ca13755ec90d91549fab115c98c4f7d81d64a5c774d0d7289d3a6627292ba9d2f013c20c8e00870b0b04aed402f8af600bc1c24e558cb64da2700c091016d35ce7068e07018a338267dcee919f602fc6b94d698af2073484d4d558aa6548a351c6b90d4533ce0008d771dba082c75d4ceb8b1207942f64c0b8976015c0594ab99aaa35ca51bcfd51bde082c7be48f78b1e08ec42f48e58dae47ba46ad0fd1e3922feac28f7b054640da08cc7310dfe045cb6385ab034e004408c8cf290ff3254b08945c90931cc439991d529511ede3d5849310fd1e3635486af146d1d96002937e8aa3038c18d85508ebb3db41528f608e735864ba94601833e0bfa081c10324d117ce07580e31355177600393608a6b56e4b054083822a3b14180407f8eba14945ed87250a6a01fc5a08ab301062d0c9318b3f2c9e2cec2f98b388a1b038c03392be81072f6c03f88e30e62238429a8b41232e1bcc559872b06761e347ba87210e362cdc4c884d709ba1a9437080e3167a03fc59f85911d323a5c1d8970080ff14d43ae808300fe1ce45ba88f711f21cc4399872b0e4a141427b853124c62df4286899d2aa655dc27292932c5a18042ee93af299a17b4a2f86e106820d4c504810527da2c2c0cd830515711436392926316fa1bcc47b88f90a62132c34b91b306822db428697948e7314d403f88f711f2020c3ae84f72d8a2674a1d869711aa2df203fc75d0a4a13dc03f96c52c9e1edc39c84f700fe56648f596c501061d7434b884911a901fe39c86f300fe020c3ae873111e223cc8cb8f7513361d943768b08912b135cc1047658de623cc39888f1232e3dd44cd94270f222daa39cc07f0eba020c39c811d2876605239cc5250e721d944cd964f0f6f265c2f989948ecb1aa429284f72d8a1d94a7e8b6a8ecb13dcb6287310e565e2c06f80f12f8253dc584473989ee267cb628b7680ff1d74041873900fe1d9467587310e5613dc4cf978b01be03c41ce97c10f561edc586476580fe020c3ae889501061d749bc807f023a14cc3958765161a0d4c0af938a8ecb1d94041489589964de4505831b07d501fe39c80830e621bcc26b8895023a038c72a88bf023a135cb5e87210016004c08e85e30bc2228403f8c0b11c9225627b86f309ae608439887330a122254abb93c3299a4fb444b919702ee5c7445088d303360c14087834b15733804726489786fa23a420b864b084d225637984d70e62225444b88bfa32e1c8239cc0830eba1ce4423c0e325f60e723c8c6af11111ce639292630e721cfe25f91b28e731cc45b788ef11da4f644cc40838eba1c9427b808315821cfc4b896c5157a48a4418873909ee5b1455e8ac1245220c43d687310e564a2239fc535157e020c39f8abb0f222af4560920d106647f44179105023a1cac083982b30451e46398872b09ee4c24b2797a308522ae406f8f15156d1cfe08e80830eba1cac2399662810714d455f88bf117a1cc437991971eea25c439f8abb0f22020c55e4791a346492a041c535157e1cfc55d86f3117a1cc445f91971eea25c439581070f225e54041834113c646849c4827f0852348c6b447918c6e192ca718ab881075e54b63834101062a9239fc6f3117a1cc445f91970f2114d639f8bdb108e2acc29a91eb154a0d2c9fdc7f1156d14d642388bf117a2f6c559873f0eba149455e93fb284e2a94aa49295214625c48829577105e177429a8ab4aa9322fc45e9427296b0d2c55253fb908e2af439f8bdb156622fc45e8abb214e20bc882982b0c0225c407f80e51ec7057c72848478e7e1d745ed88471ec62cf49fd8933167d4feec06899109ca1bcc27b85430852512c94b8b370f56114cb8b8b3a9ec72f6c3ae873f108e60344c8872b067651dc27b90ed17b6238c398873311c21bcc27298210ade58b4395833b0a0a14c49c296c90a1a4a7469193ed27f604ac4fe8b03060a3d8aa3bc1631e1d4bee3d592cda20a4cea423c75d0e7e13dc42396c509ba47ac97d86971306428c3dc87ad252e4b344cc52fb8eba1cfc27b88472d8a47ac42494b511ab0d043a14849912a1bb446948478e7e1d74292884711e224cc47684d7259a20c454f48478e7e1d7442388f3126623bc72a84d72b424b3446a87b9245d211e39f86f30cb21cc439985050a62211c42492fb2aee139494986012c5a17749d785ed1e0e0d0477d929d054a041472652fb90921d74499873f0de61cc4399850509ee14c497d84d730424b342b787b9275a4a7297dc0ff28ed21263ae89330e7e2124aa497950de61494298878d0a1a2d244cc92fb0a695526398835306ce0a64aa448498e621ccc39584f72aa655dc27292930c0258b437093af27da0d9c8ee48478e7e1cc439988472aee18042d985dd275e0d045a597f3140d211e39f875d133621243d587af220a206c4238b6b284e48bc58458218ed61b2c38c57bb8c1e2ce239fc75d0a4a2f6c398872b0e4a13dc39f8b4315661aa439e887b0f66207c93b8b3d15662d0c292943b2f76264239fc75d0e4a1cfc5609821157a1324c1292271062) (ReplayFast.packedGroup 6 0x31de63b821319460a8c6564c7799220a8c6464c6daa5a31b4640821518e131b61518217194509be0bd836b251231dc70b8c6d04de46243d688311e925fc45a9807703ea179c2f28b85099236228c4c09f028d3d26869839c84df31b470b851904de4a24199806d23124794a648f48a3cb385c6368a8ca313268c5c2839d23ca5b2a636c26f01be385c2998c770a560dac19a833302be13648f787470e9a31b4b0593d9285131b606f91ef1ef23d7ca559111014e394c7da808b0412084c6364e1798ee09bc295836b066a385c06f80e32312266c26c94e723de1d340569720a313037c63b826f0a560dac19a852d22aa1d1c3a6809f30465c5a70bcc7725120cd470b932b2a1e268c04f9188a6572deca739189828e434eb8387aa9e9301b44cf4e1798ee041c04f932d028d36e690694e5133d31de19a826f0e6e0d0c53c92891502146463b839d01be0d9c1a8973c98ef1cdc1a18a790f561eb49b7883114be5394c18426f866a1cdc1378343231109be0bd928918ee09bc0758b731332543c5b58519013e05343d587ad220a20c494394e52fe22c1c5b797fd169109be199826f01fe543c6dc8e1716de2dac2648eff813e4caa70bd42729dd36e61b5817b066609bc07f813103ea543c19a85e30bce385c6dc893316ea539c13997531b01385e5b58b49013e113426390d29b73385c5a58db90982467270bc84f1b730ac4b054d899702027c22890d298ef0dac199811d01c63622137c36b18ed05ee1b59289066a0ccc0bd89e113c6283c137894d01c6582c183831f13e6282cb828d8981fe31de73f97011cba1d341098ea684df543c5038519013e05343d587ad220a20c494394e513e6282cb828933140905ee19a833318ee05ec526826f2a1e2af428c809f029a1eac3d6910510624a1ca728aa515825c148538aba84df05ec137833312e20cd4526836b2c160c3c1938aa515825c1407f8eff157509be199817b066a385c526417b86d60cd4199954104de36e40bd8f4906360c744cf806d01fe36244cc566386d60cd4c0a93d919063214c03426faa820cd413781c3035e07140bd896101c63e646928e9300a64b02137c33504de5b244b0554198ee0d9c19a950f305e60ccaa081c32cc560ce19a8fc4aa8309bc53c89331eda3dec53b831d2a8260c6b828a7cb05f0dac19a8db902f63d52ba9c335015931de1b59289066a0ccc5628a8104de31da946c6a5231d40b604f89e09ca7394c8168e7505523f7a816c2af054639ca729cf49205a394a7bcc0170012029a6dcc9e11eaa54247fa942922b25d4a6c4c0eb1ca531de0568c77013e4a3263bcd811b5a0a8c15882af1b5636e48ac8d5098eb0d9c63b8c7506d60cd46c48da1300e3de2c16cfab041636eac15cc99193618bac14d01b304b085c6dd58239ebe134c26c815e9bcb37946d85027800e409ac10c08b22dd60566c88f55040e3d12a78c749066a53c2b05c36b066a32bc7b68ff519620814b058fc3300f1d443a4862eafe704c4be0c03901f55d4e15881c3203d5cf68258ea3055e3dea647c215191d51fe665947eae433534b8bce87055e582c6d64f69842a3da2b80d73d2e020ac41598e5cae033a4c15a8f6cadbb4bdc0fe56c986363db27bcc211042a3de2b4ac58910bd3f8e7f18fecacc702b46e9562d86d63d52b05d05304263db2ac2c5932839552605881f8aa47519c7354fe3a0060a9c7f154fdaa123f0c1028209040e3db482994551ba553de0ed9212a94b529469a54cd9f4e527e272918ea9270a6414b8565292551fe06d850ea85339fca8482af05663d54885901ea84f027c41053ef863e038c2689428a7db097c0628d449bcb37941098d88a7b3097c7438213042237e29afc55326bd4e2e984852709a611ac296911300f64c0c1e6954b0bba5ceca39537f9e520dac80d53799e420cc41b8536186a651fa986d695258949d63f88b0499fb01941878cfc823309f413c811906620dc41a08a090fe2280283dc1070996346a82cc13d0222563a77bc2f70b563bda815d1712a2d3c3631e92748fab005c3ea4ef581d650fa08cc11906ca09e44f186b79c8e1adc903915920551ade35b8e479dfa3bd415182a7054a3c3475a96191c8d40feb849228a0573bf475a82af1c8d3dbe031934a9e2321ec3d981469e0311442238a289def06940d386ff2e413ae62c283da9d2b3ae478082a31ded1ade74a86b7222200241c24e95808a58442ab81948f1b40fc7b7878d05620abc82c91591d291e3681f8f6f054640aa08cc27904be0dc411683351e221e344f1811929ea41ea08cc119261941eeac28f7b117e0ac4157907b22b23a8a3c6c9e3141a1e348b0848e8f1b1b743c68f2c9e2309e49b08f10a6d3123c50653619e42505c37b94f502321dd29a2c351148d475603f95f29e431bcc03f8774940711443fd48a382265b72450cf21250d123e24789f3140e59f4505448f93e6281c8fb8a0f091e45eca4f8a04891f47dc50786f31142228c4f1807f0e7e4ed43ba8a050c6e0d048518697129a554c94986bb23aa50245048a030872123a3b4c41f0c6e4d143b44fa78532497434f92b89ea301148b08101058a0dd23fac16302711dfe3c98799220a20d43bf81508c3736347a88fa7041636da145d1fd0516037ca56402f8af600bc3fa861aa63b37147b0820b1f753e1615182a71f09)))) (q (q (ReplayFast.packedGroup 6 0x443488a84209acf041c91f881706de4414961451b8a3646da4c9d61f13253576295872d0d7e1d5a6accf99049a3f0a69bc00b003a03f4aa14d1b820e1fde3fb97ea887f10fc68d4d1f9ffa37741038fca9a273fac73b82a51fc13446a4e86909947081c6ef4c2f9b5e30bc65182071bb5328e7e48c2f842a08246cf4c2d85663af257ac46b2fd12ad627285cd23225bb495c4135826a5d7c8414aad83f24bd400780170aba15940d3829d05ed274600880050201217e272918f022a473c8ac97b2909b3f7c7ab821320491e8e0008f028e1f13641bc46abac4a0bfc06b93c68c37409cbb744bda3f21c72172c001097a0b9477644bd80023b72172c2051d750b8e1718d131d7608446bb42e39d5e5ab46b342dd9b1a186a137c33302f2027c16e8abb22c22af428c814d0f561eb4882883104de2a94b8294e515810b7628f814d0f561ebc88291fd04de2a9416e8abd0a52543c9338971156a041c3d142dd8a3e05343d6883129ca4ca4bf88ac108a22ad48d88abe84df4a1c85195bd158905e619a8333251209bc1728179149a2b1455d851f02f75f2c943417985c605e4a87826f05ae0cd4199817b109a0d9c25e904b206e0b741528e4d14f112f661682e382f2543c172826f06664a2417184bd16e62dec5568b5e897b0d3c13742e3869e2b120bcc26f02f20d3c25e82e306660b9407f83670d563a340728aba8d5712f4171833305ca03fc13782d7066a05ec426836706261aac387811f01ca2bd43888d1105b6347a388c03b2a4e519438d470f9d060b6c73046ab897a0ccc1b382e501fe1aac08f8ea28d570ccc19a817b1b7e0d9c69844bd85c60ccc4b842e384de0b94199833506c219bc07f82e3133203ac04f8d5885c70c1c15bc0e31d2505e619982e501fe0cd413782d702f621340bc928906ce2b144e889a316e60c1c95282b71d1a3a043528b8505c61c6ca7b8e5e85cb09bc19a833302f64c149448f6b06f2136426a82e5158a268c5bd8b53060e042428c83d085cb0ccc19a817b06f2135426c84bd260a3dac7ca826f06ce1aac172899b01c6223c3d287ad29ce051a172c51905ca267c5a7830702120f42172c5190dde0b5c426930506125394814904d209620cc17282e3105248047cc870f0e22264c6df86a5076a34da355c37909aa13649828f6b1f2a25c455a8abd1582042428c8ca307a10de629593051dae4e02137c335066605ec9828367185e09bca33885f06f24e04afb8a5e86f30cd40bd826f28ce5a5438d8379185e1cdc1a186aa84df0cd46178a5f066a1cdc617834306f20ccc0bd930506ce09bc6ae86ab94ee29f407586ab1042213ca734d5d8a561234243910b2bed30be1bc92891aba2c44199833502f630bc982910b10be12349448d81284e2dca6c0c333066a0d9c0bd826f25122e12246c52b091930be0bd836b25120d9c19a833305ee36046d08dbf1b3a57dc617874f0e9a561476b89d118e930be19a833302f64c141b592890916274461782071ce639f41538e7493a303ac07189d09b3b04546ce813e9b7f00ec0ec818e9b433604199833502f63664616836b28ce23dcba98d891b42081ca844da1849e49a26cec4a505f5360619a80ad06660cd40bd8d9906d63674a3388f71b4236246c082a71f6e369e10a8f9e9b4b36947338fc1055a3eb26d2cda51cde0a947dc4da585660a9c7324d5d9aba0de26cec09f1b3a353c1528d9a9b4336646cd8d89054e36067d48da7042a3f626aec351185935461598dd2985f05ec1b58335066636041048d511d1e3a146ad82a72b0a30ba6a8c74d28aa354a63acc75040e083c73d4c759aa208246ad4c2f9cfa357410494551d4930b60bd836b06ce0cd41998d991b4a36846168c2f18ea412c6f382a52b0a36fa6d2cd9906d60d9c885885f1bce385c6d28de49c2f385c8254de79b32412c6f38e179f9e0acc7354de79b4a31d242fc85f0aae58426f2c207041e39e447b90009b4b36941038fed0566400a6d2d04b0566400c6f3820928aa41d26d0d04b1f620a9c15295231f9d366697a81f90aaa48726c4cf431b49360673a8e731aa20a9cac28e7c9ab30cd463bc0ad1abd30bea3388f71fc608246174c759cf2356410494551d4130be81a9049054e41d2616c207041e3f8c3a6900086f30cd41998a4d02f60dac9448367066a0ccc5628261013e0d446d883791c4109be61694f705ee442c1374c2d8dee1c6c390910b094e5eca137c6f723160bfa0bdc335066609bc526817b18ee30bc63a8211185930be1b58367066a0ccca979076985b31dc1b58367066a36846168de5185e601a651c31312e2543c9678abc98ef05ec19a8c77194632b4a978fdb04263d12656c20504123e0a651cc7702f609bc1278335107a1d343a883331912322c7ee94f12bc639c4a9f8fd308ee2aea63bc17b066a4f64b31883d159b08141088da882f705ec199836706d631dc83b417b82f60dac65681f506d62b3463b8c99066a326c6518c90995b0dac5668c77251232347d582592039328e89b911c992360b47aa4c8d8bf219e48ad4c77959a1d243a8836b066a60aa566c36b20360dac63b98252c59186e30d8c8d042e2b32646cd81041a366263bcc7706d63d547d5820d26fd31de19a952e98db03944b84c2798da31dc613496d84263ed4af4896c8ebb3a243ae8e5c9903084c6e182a31b9d) (ReplayFast.packedGroup 6 0x29963678a648fb31f6429d4a65a3162992726c39d1c9a1eb42498ec4a4fb4c6c93e531f88d64ef23eec4cf0fb94c6e3b5871a94cb1b3c07b92192756299438d530f8c964ed2975d5a916ad4a965c0863d16d14a46235969722494a2626b86c7253145e637b9178a50b471498f526f8c4e3cbc13d95d2a4d713ccb74520589f248128b4d169059d49a627194de87c30f8422b8768a4cf47dc5845259a3f24c6a913c6f50de24a7a90ec5e30971480610b8d6c9dd33ba40a351eb814a2d5a8f2c6f72f6146de377942ea35b452c17e51898bce12e488d518182460304bf5517faf925a6a8b4d2850599452e25d91712f493c4604f8f1125f9220e8a591ad110544f638e913d0e4102ee3779287021e02ea8adcd612a2d0d8e31d83470e4e0d8a89bc64b24d5219e2608866a21f184c3088c008bb7154c2ed95b0a21b11cc39b86af2b9d3f8613d8fe0a20f1ddc39996faa1cb4bfc310924287fb10c41fe50c7806e5e2405450839cca278254bc243152e091a83bc01102224ff283ac24327ce091a44bc1630d6907de342867903ee4d02409c35510910b4e1bf88968027004c005807b102500760bb800b003a05c407e82d2a0ab3cc429486c50ea541368f893b4a093502405c503d80c6257281ac0632755123e2478a3ca05313749dd5003820e45fc0a85001af72500221acbcf16ea2f3c5a58bcf086a2d8a24cc3e327ee12649be4ffd8d924e127f0c6250bb61a527e9c63f086256449b24fcb97b63aba7cfc3511f953c960ae92669e1b09b47864eaf88122cf273ec15b06e1302627286c92b164accaa1929124de1a146ce4b718df60bea5b7c27f16c300e4887807c960f01dc4ae4a7783064a6c3cdd4d704851dfe31897228283044c0a044098efe2d54291879b14ee543c5b5844708122dcca878eaf16d510262238523255a01845838341021e3c949dc840916de5d545b04a778efe1e6c5aa8a7716d6056c42e8457014235f477c8e1094ef2dc453b8ebb16e529de3bf8b552e8220bc41891051fc629dc3d4922f160d2db6b8497408eff2d54291879b01422db422487f128f60d2c3ca877f160e1eb45b596792b052d2608a86ff06a61e5c8c295e72f7e0dcc7cf837095774414a0f4a05800a5fb24ccc3510fe10ff6050852307c64f6c1fe48ef88a6152a476c4490142216673e947a902b0d2c3f8479b9fc21e6c5aa8999102a4b1c5a4844300ce11a4050885916c120563cd8999020e3f842948b5516da20545b093031fa5205640a8b6c90b3115c6f897ef1a691e6e3cd89988f5309f48ea83312b8d1e6e3cd87a916e240047fe47a996e21e6c3d48b5511da23bc5b68b07181247dc5b98abb2c9a3f4a2fdc6f31e6217ea3cdcfe10f522d543cd91b124b602046048b49140a115cbad479b96e221643cd5001a3ee2c1a3d4c7a916e23f3c5b747a98f523ff67f08ffd2c9e2dca7fecb55181311a45b047a98f363f845aa8b6f16da2c1c083881508921ea41898b611692114c827479b8f3630245aa80a11b6e09f4ae38b729b6f02b46ef4c0996aa02846db8331015a30246be4db7a3aa2dca604cb5506c219bc7f18a958f724cea42cd1bb16d91e6e3cd8b710e4e5b3c5b6479b96aa2dccb6391d506a618dc0508a9506de097c5b88b6d0142112433988590f3651ea54acb55066218c40568df91afa2a541b58db71811160605085809fdb56dc2304db794fe18c4056861304e636da7f1c7ad2d193f864cc981716d5214627a85090ead1f7609387dd10a13f7e1cd843727ed3f660718eda9fa724ec5a44fcfad36050cb204fcba5d64c3a7e4c09f1af92126424957e9f830bf470192b49f730b24a4f4fb59ffe0da482d4fb1aa065d149da4fad8a4a4bf492c96849f53411c74f8de5056644448394e05822a139497986f7239e3dd438e91591c092a7e28c8a9e9f3f0aecbc94f6d89ca5c74ab48f6c9af34ad42f184e50b9a35e27c2c0bf1dc93e0e03f93b49edb0d4c272942b1e413d7628c8f57a45e44144178a9e9e935c24a724f47a8665a6a7a1c5890b261c7a776c4e50f5a46d47764f039eb245a46cf4eed8296460406f86a52f353b7619895c89d8b20c49134ebd86a2478a75dc519218d2aee790834116e2266434b8aba9d5f5c2429d4ea186a255ba749c09f04c236ea746c36b1aed3a0e2f191ea9d0302b47f4440d8c7e103249dc44f127639f6883933a9ce739e47394e7b84960904b4b95fa85eb0cc4a4242f385e60bd47624e798f42595a73bd4cf271939d629384d327d21dac84d4e73a99e5994aed96ba9cdf156cb1c909a9cd7134c9ee96972135399e31e9322952f0104bb04a55952e2952732cd2f1eee07348354e61a3221d52710ce2106410c5e73083170606252a730c9f5060e253a72fc1a90f1538861918317062a255a190c32312fa0c845694e179ef253aa381c6990e05363e6c78d830426570a6c7c2a3054e363a6edcddb20523d84158903c9b07360c7a382151eb9379e0d489e09bcb5da48174ddb9f0a3db415590549b43577ca328754835f06bc7ff4ca389ea13e404b41af99463f320d4cddb1b4206a44b38ff5035e3e624b3c1b112cd376e7b68f55039e06dc68581a91e6d36fe4f08daf9b423db47aa81cf1a1536866d08d25038634726d0c1c92819367e7e696451ffd36761be837f083e23a26c6c08b22d243943ac4d81883e)) (q (ReplayFast.packedGroup 6 0x1e9455e8abb15860cd47738abb1586037c07284090a4e134c8aa954b26ea0cd42c88d2f023e411a2c8c5912c0d2aee2928ebd01be039420491550d4a20fc55d887290b7053c092885b0f4945fe18f8b7690b713bc42d811d23c6038c08383513035216e42d80e31dcf04748f7485b866a2e0c0718ee68f4b2b14092814f023a1e9442d91e3182e053c09287a52bb21a5a42dc14f024a1e940718c15063e50ecaec885a8f4b1e94c06917f15261a9444484092e0a2e1a8bfc0e3023a45fc19a91ef9d3e17743b280b31c5945fe60d91ef063e45fcb058ff4a3df58e460d47a5b01a04743d28b8723c70cd4b20517f89a24fbc05f90bc90b7518482384d1066a306a3d2c73d01c6041c1af904b303a518a39ec31f060e2cd2092c14f17b6049439e8acf0f4a2ec4b1d93308f4b053c092873d17b62b3c2778bbf22fe038c5ed8919122e1e9442d8bbaa2ff038c5ed8bbd1dcf0c7c1a8810723c6518427492b68f4b041c1a897cd09d2478a39ecbdb15661cf4a658fca8e7b04741c44125829e04745ed8bc115ae04945e5873d225a2f3239ecbdb301a2b5a092c0e3020e2f6c18f81250f4a1eb40a58523174513be1a88696829f053c53c873d09de053c773927b16f647bcb82840922fe2af28f7cb7923de527a93dc14f13353b9e39e814f13362dec77390471f4e40bc55e82a5239a2c22773c14f09de2dec19a926716f11cf60a78a7909de1cf4204814f16ee0be455e473d89de053c55e8b770e7a2dec295833524f609e4aec8ee72d3609b43e08b7511165394bfd527ba4f6281a39ecb7716f62de429287270d521cf443d87b329ad3b9e7da8ee6a4f70c7482351cda3824dbc3d5927a89df053cab742e7855a0acc173414f829e1cdc1a184ef066a543c8e6952d12e1473619a950f0a52265405084691bbe265c9818760955f4fdcafe44efab2213bc5ed8999167113be277907d155e434a277cbdb09dd434e5ed8b3a955f2f6c2348b38903f11ac9fe44efacca2e720a7c14f09de4734869815b237a137c776881f154a2abc4508aeaa1a756049c8958301be102428f90d2a723056c36e840927223cb456182f9252e51e49b787aaa723592c552d1f71549434e869814aa39b47344d091f709ba260c8c791ef8d4a47ba8e6c9a11f833f3c4cf44ef958a053c277881f13453bb608a86f727ae5c2c7e0481fab0255943d5910502b63c1c20495bd1f4e3bec153886909260542277c14f1346560420482f917090fb6882965e829f570cb319591239a053c1f695ce88ff219c5ca43ed8676149408a86f71dda5ffa0a7d59117b626cc2928727071226ac2f984670d5e20fc439887b09de1ecc40f89a7029e0fb423f51cdacc65644b2291cd17b62f2417c8bb726124e445e2899917414e465ed8457174211a45d651cd97b6473449c9390975711a45d55665a1a64aaa8e6c52717b647345a15565a5564a5c5aa51ef907e5c1c43951cd8a4a55943548341107e47bc43d80df239959165ed89b32c8a26c2b31d5912cca598cb265665ab22573c5ed83492aca2d0ab26cbdb2c9a5992b31cecb17b6598cb32cb2111422e82b31cbdb23ee2c54589846928962c5cb2d8b18acaf0c24825564d97b647dc58595a91629592e35797e7252d591e8dd8b0aac8b0d44ab2564180da54b20ffc31f03fd58e618f9046856f03fc15b563180ce0194508562d81422ce2b12c6c701fd587ea4e9070ac170dac78355fba8762ddaafbc0e510cd57a631d863f15dd579e3938b84abcb2f6c59e55e3ab522ce28f7c4d9022a5e2c8f786fb0d3a0beaae9cbdb11c1573e5ed8b44ab872f6c55955bd82b635e4bd4559197b62d1aabfd12b1c4955be5ed8b3eaacb1aa48d4554197b62d02a9fcbdb132154b66628408a35314948d4537386124dca300c7010c01548e0c1827b03dd53de83897631c5953c635286a70fda3f2a543c163150d53be0b19254a9cb1c949ac54df8f5a535e9558b56a993068c7c654afa80a092aa55c72725f951b61fa906ea637147c98d507d88ae5b026f8d07d279637c29eac7f116b9487e227921ea7231b7419d90728a17142c9ea5371a722552a66cccd926e150ce033806912b51d862698527295602a42ee87609e2b10c478a5149806e55920d9c1b3229150be6ce94ae9c430d847104d7f842a35fa46fc6f711bd1e5e37f8796a7b70704bae518588624f6a6b4c3532309089e1139820805300a46b446a38de21a8a78cc2291e31501e16095e4a687147ca03402b80564d0aa14c043261542fe22a90bea84f191c321864b11d215baa0cd3b70c86191cbaa88e923213ade1c08eb69ac7358c14c535b888e4d6a769c4732fc5330e27197d09983330c6604ec78dea3b1a72ac4b328d910ae21594188b33166472a4437886e3b4aa0fc5252d09503629384d30496090ca00c08b07194db6380936ca7fb02341c6538d8c2a4e329fbd4cf04814fa63d69684a6db12d437d936ca7bb1dacb1853bda60a3daa9dcc2bb057a45521dfd2a3077d4e8606f96a4a71b149405296472d19203e3dc880f27414df636a8754828b0eac0078144874b14bc38083a4a6cb1afc7b34cf599ea545a2ebc6f30bae1b3c35d86f300fe592a996d2cb1e5d3b5676a8876a6571bcc26e8f312cb14c8e1528efaa637148c5aa42918de63e0c93185d705213b16a2b8d028baf135c36585d70e31) (q (ReplayFast.packedGroup 6 0x590401d8bdb1f36411c8228593070a3414817827d05b63c3c4fa8e2d011e0bdab2fcddf1a5e027c06089e120d2086434197cea7fb2f6c50d827d20594d9e5ed821713c209f40508a129c333e6c70c965f2f8e4d9c697825f228e08647e68f0f050e48ee12a8fb49c33597c7cd93671a5e5f1c9fe85891c3248eab2fd7c71f364d9c697964127fb4ff483556418d02162491dd23b2f9d451e68295270b261c6a82fc5f312e51a3622e868c9e973d2c82f821d050528665ed8a18a0bf3d2c7cd8fcd050608bc9ab96409e97451c7a5822f015701040554f4baf9e1a04341906f1f363f347bb906b20d208340da965f20c6536c716405d80ba3d2a695c72109c20202652d4992d8e545260ec58922612f4660e8ca4889f113c5e84d2786d25ad21d8c3b120be0edc69343b187620ecc695512b8646388418d89b08af344ac9bd8553032500b62cd85790b86528401656d1a1b24ed2b65d7450eed54d62bc81cd2a6a00a2ac9d59308aa5e029c7c605271d39ce2698e72ad830034b6056c9abb65b7c83a56c1803602a2b56c137025e12eab4ac6bb22ed3a0604a8e80ad0b167c2d38720acef157cbeb51338a6207ac4ae909f226544be10192f49c3316248974d239a461c6a709ce19049a384ab25c59f0b1217ba672d64b19c9598e0f685ab2b6154de01d9536a953220417e5421895614143b94f398e6647c4a54819f06a916c625184a50b62508265bcce5017e3502659c07d0102139479c4c47996e32cc23b8c46a087598c69581cf2085598e0e981d11a41597e1d88034a4e315f49388f1eac97031471556459c5a3c3c047964184aa416ab1dc1e304324ff44f05639809e01f296fc3d325bd582e74b8e2cabfb52747165565ab1238b2a96c0c520d153de1268fcca9bb53747e6423d847a02b2a73c0bf1bbd4ff60df9046a7df075482352df8cfe4b7a875c0ad045e080c2998d2f21d641a49fe8e2d015a080c1178f771e3e1f343f4857d043a3f34a6d954720c641c49f7825708ca3e6c1d6915d287a41aaa72ce2d18fa2cce5998ffea40f100c90354dd849a3e6a95bd5931c5902ae95b80aaa99b5334716403587de00d2923c447248d535e2a981a6a99b3ffc02080870156088c7e6824d1f3602f459953fd9eee4ff4697543d8cb650f29f7c6590d161a0c8359071076a50f2875cf771a5e533483193fd008615f46978f1f0f9a1e1c223845121d618669f78618a99b3ddc69783b307de4ff401a54cb9ffe377c0619068a8db163c1188d04a7fb072482353f7a2ba38b296fc59f03ce4b7a9f7c5f71f994d9e0de90468b1b16349b3539196663f329b7c2591f990f361f983f520d20f348315357850e0da4be381188057418c0159068a60f0b7c0ce52b7810e38b2903c3ad08b9480620c90e8a3df09ec05651cdada24c4a8bfd77720d5448629495d4a21b418ca368dde91df136c47750d98c0e5bea7b4c2511f993d7e4d28069129d3cee31091909e17093412894f69d6b17fcb008e8181620802702c08f1c5931de2908e2290c358044304c1ba08e3ddcbe381c9293234ba599c25120e12a6e308861517fd200616382c52d751cf65ed85230a4a2e82277c51f21b24942274cb3d16861a9c5a243078a4a59da15bcf0b24023ad20ffc203050904960738a9b0249039e092820301ce13bc137833881cf13a408e80e318ee13bc0bc912118ee13bc0bc80e722c25c14274917f1e0d039e63b84e901c604740ff80ff23de13a463b81ff0812131409280e7056e0c1c5988801165d0ade274811d056e07fe09284e918ee039c08e84ef00da07fc0bc8f0689df20fc09240e78406039c277833e81cf038c08e8c1b081203fc8f784c5023a03fc07186dd01ce1cf440091cd1665306e269883f02f24b1239ec73d221a306a63bca570249216e1088f688f67080c137833e8f1b03ac20445918aae6042274cc77157a3cec7408591256e31dc092820314a2102407584e91c0a05e4a738f5e8b2331dc55e8f3b1d0231dc2c887b3081214ac3c647b390422dda3c6c125256e080c76b92b709b2049463b8e811e76164442d878d260e1ecc35292068f1b57643c6530784060da46ef952f1b3d216e0bc87b310b63afa2c8c09f024913a663b8591024a13a458451eb9f6a3c3a79dcc77024a47ac10180ad04063cea6dec2a31b793b5e26c93051dae05b295bcc77133549ee1a893572d353d7e6ef8e171d3d3a06ab78c77824a080c7408f5f2a1e31dc1378977014a36da277d50f09dd47be0bc8e50a3c702943098df8a3831854b914c77aa1e470420480ff01d631da8e0c20322c2027c05681791bbd31de101809f18ed3aa675489d70c2a270a7afc203015a027c79dc33f1bbd3aa63088613138d273e0758ea90d5e273c4ed4ee7854636aa740ce8102493af62348ba49d03080c056809f0672377a274d36f23821eac274968495775f9ca0f4a9b84063a0252ecb9107062e7252bc20306711646092859116f5294627286c706f253346ed485b85623c1a41fc203067d1ece295820318d63c3c6be8f2d0e8e3d7a2c8d5911346056c2c847a58c2a3cea2c8c203013e5372277d641029f05e48cf4125829e04942c884ef14ae1ecc3d28a5a8f670d0c8fb8a4b15261a9441f887b0f664aac52847a589de295c983834289df29e427783428b232a6c52e980d0685049642d814f024a) (ReplayFast.packedGroup 6 0x377c03f808722de56ba0bfcd1902fe3ffc69780290cf654b20bfcfff04aa34bc0148cb720d6074c6938e2d18fa41c43318a390a3202fc0628ddf20d214ec7cb80ad08ca536c418939d2eea3ddc10183ad20c61724520817f24ee502a693ce2d1ffe34bc65b80bf1bbe021c054804103e932de12a8cb71a3341c47168fff005243cc7b44cb79ffe00a41b78c8d06a647347858fcc8b5b08c414142559c5a16b4014914f04aa3f322d6ce2d1f363ffc014824d21e63f322bcc1d7046215e21dac5f90b5619441a993be87630ec41da41b78bf24592029d5170b5a014ca8881b71a55306e16f91f923952eee85680ac897b17b427084bc96672f6c5e1484b935a0c4c58d43cf8a621dbc1e7481981b20a5a25ed19109790ed68328d29076a41722e1cd410b86387a3e5c00f1031089611285830bc65c322e1c0c31c55165e79f807a8b17178c2f0807c8ae3355c6eb84771bb90b7e2c59796838f15c46b640358c524392014c029006a5a0c71640bd842e377a055c203050100d68378cbd197600a401a8659015602f47ff866920d607160ed81c6817b02ac01a906f0052075c05e8d1920e102f60eb8659197a32ec32d81c720d502ae01a86591f9a2f6c83780291eee08340558fff048619ac334865f14de41a4835907106de38b489c83532fa502ae01a906f005202ac0ef906b0cb6199c8389069249e38b2055c25f1f9a41bc7bb820d005202f405589e1023209247da936f196e41c205ed66d006902ae0558c1b20e102ae83780350052196c9fb906a806b00a401a80ab03ae07647ff8d2f1c5a1f2ca7340ab806a02f48378fcd0bee00a47bb820d0156090c53d802920de3f342fb80bd006a3ddc10680ab1ffe2ccc0e282df1c5907160f0867f2a5a34ba055c1ad03ba09e469791df24e100d601a8fcd29ca00a201ac0291a3200a48378fcd017a071401a90710156349c65e8cbb208e071c83581d51a5e54542e19516838f162402e952a815741bc7e68203041e02ac6ef40358bee09f488b940f0b2e00d4831906b1a5e377cb98857b041e0fd442541c5a0de3f340148f77041a2eec7ff824313c207140e38d2f1c0641aa5ddcfcd1eee02f45dd9071183602f47e6906f1eee08345dd9071005252646b089e1147243ac1244d618d0209f48414bbba0de08340148bbb1a4f097c4f08ce58232096612c8fb49777411c0e481cb1a4d02f67e68bdb005233945dd81d703b23ffcae28d2f14de091c7168b33017a54b25ddcce520de3f345ed80291eee083453782490486077413d90eb177533960148d1919ca4e447ff4d27a0d6544c6974ce58052339468ccc7d1c5933967e690711e1e0964702905a996f16ac50281a690571a64adc47f99112275a3f3c5a51f0d1f2e02c96128f93410c7fc8feb03aa346230ccce51c3d01762d2951100be01722e1c03b00a654dcbc7807c8b2f075c68285532a2d00d601a8cbf001e535a0dbd2b51ac206aa014cf9b00523ffc0db85968b33080c0fe4597805253747ff42559f36097c12a91ea805351dc01482791f365914ab28fcc805719fc0154587996e387a21fc4c7087d0f3e28780930cad0f3600d8656870b349c6ea41bb9e3e52849ed4035845e514a015c59f240100a6015906f1f363ffc01a906b037600a41c2803b079e27842c38ddf048e532c7168e972c7241c41d683cd0b31161e7ff906b037627842e18384879f00ac7cd803520d600a47ff906f070a00ec10195c5042a064c96b8dde870b3ffc0dd906f1eee084c4f08243036f094cb0f8e2c80533ffc0dd859b005206dc4f0825320e218640dd87ca836f3ffc83782032b8a08546ef92d7197d00a68378fff0cd200a201ac02b1f363ffc8378597036e27842c38d2f006a0e1412394951c590e164f0822320660e1201ac5871a5e41bc7ff8597036e27847bb824b006a41a41e990c6806b165c95b83ad079e00d483145878b0e3ffc83787c929ce165c0db87cb8b8627823e4d06f1ffe165c0db89e11ffe090c1299071018a38b42cf920120d11866afe82468b0f3ffc837858720d61a5434781bb0c321f24a668ddf042a2784b0582468f933ffc0dd906f1eee084c4f0960b0485186632c858720d6166c7ff81bb005234bca7380411ffe38b42e19346805334bc83785731ffe3ddc109802913c21f3412587e91c5a1714a6d97768b0f3ffc2c386191a5e38b48378fff0b2e2784a4a9033048d186612990710cfe54b22e1c22329ed165e10182150426377c8738f768b0f3ffc0dbc1b7208d0e167098e1e865f00ecaed42dfa9a602e20cec7150e2e4b8c659402d80d22e52015c02d1c323d2c6ef8f9b033a00b401587051c322f6c7a58ddf1f3641bc7bb82172f6a27843e487e7050e4d5c08c905b208e0b7c197811d02bd00b632c802b0e0a38647a58ddf1f3641bc0168f772cbe5904835859b0ae6170c421882b0ae6027c050963b0c3100b632c870517b6085c01689e120d609f434585e1142e41a42268a10805738647a583850056377c7cd819d84be40b410c8fcd050e48ec08c402b9f3638647a58ddf20de3ddc10b89e104925ed43e187cf0f961fe41c2802b1a5e4d5c82d825b20e238b474b906907e63c04513402b93c23ddc2be8f9b009a4d5c82d904704b60b7c83881b3033a165c8358e2d0bd648042c3802a870b41bc7a58ddf1c324d9c7bb93fd2cbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33749e58d3281a319dc5ed84dd02422d545db8b19171a1c9c3ee8a150bc64e24366872101a2115c2038ba481a3178c5ed8913122a3b1c6b78ba504be0342090d1a327122f6cb1880e50242219c5ed8b13014214820f0cbdb08fd0486072873d17b6375409041c3804e137437b87210e3a0af416481c3022a4b7417e81e122b5070e01384dd0dee1c7416382c90dee137438e86a522f22f6c0e18a8f111226cc65b89ae951f2f6c1ddca8f16a9070e0ae93190dee137438e86a50e4216cc8bc8bdb2362496c7ea868b03860eec4d541c3810205745ed963117b633e46748cf119ee03940e18a14951f2edcad48bb28f4b1bdc8d1871c877726944d383bb13511dfe06f920f0be515fea4f81150afe0b2481a47098d4a0eea383d3e523ea1c6a2bfc6f70e421c742d986a50afd19de3678eac898b3b2c013447b814a1e92162c47317b6039482f416fa15e3402018c3671f8a00c2013c53301ce05bc01382c522c205e4984833117062d6c23495a9271a2a7422b8a9082df14cc0b780e685b31344071831f28c105be01382c522c20d9c19880ad098a19dc08fc0a100634ee429388010542134c98484731b8a37a46e98d9105b211ec6fe82c90dae552c6af9607006205bc08f8cde8cef02b47e28dd308f62d7c55d8a72898b009c16291610662149c400817906d60d0c04f8b5d068602b46e98d911b7611ec10293d90cee3c646d4447ba6121a94384957b22aa3aac6fa42c58a66039c01384c502b60cc47c88027098a056c54786b3066202b423d82c52bce1c1c26f840900aa1cdc30a8ab321a21dfa559c0a108ce4aac6b887ab07064f345ee4a8f804e0cc438384c502b611ec39b93971f2218c48e04707858a2d6a262c53301ce009c1628331015a2d6c0508d7d08f6009c162833116b60d8433795e72d2511ee162802708f6543c5c1447b804e0b14204870701fe11ec19a8179015a0d0c137809f01d6352a23dc4092636276c60080e5098a02840a387af103611ec1c080e510ce2f9c2348d652cc2301a383c02706662e0a162c533058a039a183d39708ae11a45ef42c5858a009c19880ad08120c1c353815b2a1e2a3c3838f90951f02b40ad8ab31f922a3a559c6a706a246a2443c0a108ae11a44108af2860f009c162853301ce056c19883068cef02b41a180a31bf90b160138677058a1cdc19a8343081209bc0518820858b009c2998125066202b433b80a11f960d8444380270a660494198834313420cc405680e51abe35f416482c506d637f46c88dd31b761c2410293d91bea36a42c19436910f1a9c86a87078146221a33bc0270a661c1c5aa8b5d23b22652183c0ad1f920d0a013c02717b62f2cb328b9e804f564433b802715660c1a6f6c1312f392ace91280ec860f0c1c0764a8596aa0be456443078cee009c5ed833714de02b426f9375013e2ce418388a1167a2cdc58183831dd204546f680df269a04fa183c45302fb11a459d4027804e03b62998124804f19dc18393090a4e11cc5ed84df10024ee407b954b11ca581c26f92dd0542047419e83591a36080c6988ea31ef640dc82581c9004e05f48ab80ec860f2f6c1838b44910f18546fe8df92be2459a33bcbdb16862f6c33b89908a1b2acc59b831f0a1919de44385330cee0cdc0734677815a2f6c5378339110e3da4051867726125a9436a80f92af637f46e9930b150919de7578a6f014602b419c80e51abe051c43382c90f622cdc6fe8dd310aa4b1c38486771681221e5ed8b471ed22f6c5a296431e16221c9844b91ab522e42443c4290dd2355c5a08457110d3da65ed8b389e97440484d4f398dee045417e44e7813e139caca4f27899a3c6e08786eb1e4d25ce17c89729e1747647574f0197b62f225d6cbdb17592f165ed8bc49db318ec95245b19e7216c274bc4dd0e413a46ad68d1a9c57463c8bc8e1f8d4a384a70cc12522f2384e44484089c0b2f6c581456d8dba25fcae6856d01d63a4231ac09f04e618446dd863526fd35b6b0d8ce49acb041c6b647078666039a21bc4d1020e3b6421b87071e4d14860848d6480ab1474290405180a201548774307ad3258b41834e03963e47dc5e54d65898a03946b281469bbb134cc014dd781be039489a8bb89bab2c541878a129b6f131407281229adb131476680e51ac935ae0ba82dc8b7316e40ab4d618a4e5f726abcbdb2bc524365ed890c8adb586c2b64d2ba22611ac040807b273201449ee4d29ab522a2a66bc4df27ad15b64bf83091319156e0aa8151068250e208dc11b029900762ad856d0db2007208dc1470a3e335a02bc0570235349e67c8f851ad5346e1a48b469a3333944da4d01aaf607d40f583cb0b4a440a672c1070a3e03948f3923699af4e847e54cb7ab52269a15dc2bb05f50fde40491b507ed31de3078c76910f221c59d48cb91962ba22bccf1b1de2031468045218a422d521dac0c319ad09660608d3e84ab0c9c04f8d1a83a7134c2939802836f2e4c2218b9e82ff50cc5124049a8ee00a6014825502fe012413f827d036e2784716914f0af23f347bb820b1b6d06de0bf802900921a1c83593ef1a5d01260bf825f04aa00a402495871f9a38b463e915d0af241c47328ce5050501260bf825f04aa34bc0148e2d229e3f34024907104b23c3a024c279005217e48f993bf036e0ed483492ad0dfe0304024862d0eea) (ReplayFast.packedGroup 6 0x3cc3bb96cb11ba1ccc31982dc81e719eca8182dc80eb490427c84f709e6116426d80272c9e23a429686ff022a592486d82932b2e190c03a914501e6051c651823f04661a520a3c21b2e3e1a52079d5970bca173c14a91ac80eb04540798075027d007692084f7004e0bc422c84db2c9e23a40ad836b06ce00743ba8849096a17641ef41279d9e09347794121a0524edc364916b0ea5033626986d51e9502ee4938929065a2f4a013c53301ce049c05d91610812009c0908383075a028414440278a66039c09380bb06623e440a780cd004e4c640a383070c625c8c54d86131831053e0138127263210a40668bd9098a23bc5ff84e717e1049e29980e7024e02ec0ad80cd004e0d8419886770cde102404f814f1dd203944d1414f880e049e05d815b019a051c0138121029e056429184dd01424aac3d587af0f621ed488291fd101621f41a483bb0892183c1fd93d307021d04352918f2af61c6c20486af08ea2b844c08ab10bce049c4f843bba67627621a4d33b13bd056629184dd1d9624b44df892b15c211a42a88bdf144a115c741414f824202ec1b5815b019a051c0138361066219dc056866f029e18c4b028b80829f3b2c5a9412196be033629980e7029e4aac3d8880b0242110c0508159019a051c01380bb06c20cc433b8409070657dc14483fb02b63aa4337414f8a66039c09080bb004e053c8b08409069205640a38331015a2d741dd97a923ee35f404f8a6287771c9c4e18fad12c9053e23f812182b203340a38027017613740a791610812130405088a1255604843da918f10fa1a9444483bb239e0b2477644c1829e05640668147017614cc5e98bd70e4e04947d683311f21053e0ac80cd028e009c05d84dd0a66056c0a780a111424aac3da887d0242463c3528e19077726f463b89ba8243148c0908b26829f033401380bb09ba14cc4db814f07750a268b0802701760cc43838f8e82b3599414480bb004e13ac8b08409069213040a38159132a458c8fb8b048a4345f4a0f41599faa2fbc4e3815922c62caa275c28908ff009c05d85330776101e05d815b132a0d260338d64851303340a3802701762f5c14489b702b6458c8fb8b248513051c0668bd70a4a009c05d84dd029e102433b8ad901c6400a0a7d45b11124a3459241478176053c01340cd8512051cad4814701420d2447782890a4a03342628027017611a409097a91395051e01383492632033426e8533024a051c4ca43498512033426280bb004e056c1b383492b520284292846902424aac4e586f72ffa1eac865980118fa44149d682fe869302ec0ad82890e4e03342628361004e14cc4e181251f5a0cc433b866e8513033426280270512467c477834913320d621a4d16126364c6421488ef233e2ff44e38bef2fc218e406f9459101d0a2606680bb02b605e44d04147afc20b2438d871d07a64e92066c0bb004e0d248b0840901ca0a2429184c509ba02840a387af103648fc352918f024214cc07380bb004e0d248cf8289098a0cc40568631019a0d0a1fec42907974c24204434981760a24262802709ba02841e59303219660041cf84530a4e0d24bc2840901ca051c3d787b110361e649a183812cba0f54031804f0bce032496083ef1ab50f2e14483cb2b520a2405d817908d22d9a1f0c0ad0c6258141a143cb8512028405d81790a46131401384dd06b211a409097fd1c5628c42a88aee87770eec204435988d230121a4c2df2cb10a2629980e7017613140138289233e23bc8b0931b081203941ac84dd06620d247c8435997fa2fbc31c90008513009c299828906b20eee33b80e686b314cc07380bb004e102408e84c506c21374198866f06930394393809f028e1ebc40d923f0d4a463c788945b16150a2605d817916b9070e7548df8819b569c91640bb97b62d1c01380bb233e0574bf281c3019a3da45ed8b3d17b6570c0758867166d09c686b92aa8387009c05d80cd1ed22f6c9e083370cee4acc1ac8349077602b453791f5013e37841c188a11625033629980cd01cd03465ed84691595033605d92c717b6009c9e0833725660d641a480ad14de179c04f8271051236c205dc33b17b602ec5e68ba3004e137433b8bb901a203345cb8bdb0afe4aac59187ab021e441468d8152819b2f6c7658bc70c1e2f6c050844907fa4aac5d787b12e6e1e6450f8277019903465ed84dd136a34646eb888910ce1a945cb871d0e361bdc2f38b23061e287a05dc53301ce009c0e180d101765932090c14d0f561ed4882887d250e048205dcd611d960eec05d88a117b62c4c05084690706110c58b84571be102ee233873d17b62e245d08b1509821c9c3779287021e0d3c05d87b909d60e6441183e117310ef6187963287772f6c5aa88a1163103460688bdb13222f6c01383cb077a101c1dd84dd0a4e49f2203c02707960ef40728f6901422f6c0f08ee917210f2e5ed86a50d9e22241dd43bd97b6009c1de83bb261255ec1e5871a877b070c0138f69014203945ed83bd028e1ed438d887d0bce101c63b8b1c880f28741878b20877b03945ed81470fee1ed4084887d1642048663b8b0a81a3070c39e8bdb004e137433b84c501a2269444c889b1356269c1c184c10142110c09085e327121a94366872127f226a422b8ec6824326944d38443135613041c18081129e01a41de89a908ae)) (q (ReplayFast.packedGroup 6 0x18d453940d18686139c5f740cd804e01d400e8409019a01fc36e80ff2be6034408d89cf12de20544bd411b8aa218e2068c0d115d230043c889c4819b01d420483310236033400e80ad0c62048413841c3814201d400e8ea91d1a58120a3c075066202b40138bdb11de0dac1b38146824302940e1411b87be01d2066d31b098901d608d8075004e4a2401380cd02363c841aa80cd004e01d408d912d1e420d0426e807f0de64154ab4971d293e570c35c95b3077611d4090411b80ea00745ed836109be4dd42148f691682028408d440795a2594c569436180ea03345ed802702ba4584b518fcb06820d842a689728513038c4c8412197b62b241dd8b54819b2f6c066807516860cdc013872b0a5204820bec4f71fbd046e0f092aa81e755cc44440cd804e03cc7e5852702361cac9128f250199046e00e870501e63f2c8b0852709a64c24013815d01ee542c3f6954b11ca1b0cb03813f25ba04140be811b1aae2f6c48d84072556117c3d59409220a4b0ca70411b97b62f1440a8b2081e703cc26f82890e6e0cdc9ba83430852027c08d87b10f3256fa144c17d003a0a2435384692b522f6c52e92ab21ae59ca234c0f3003a009cad4840789be2f6c23492ab17521eac981839f220a13cc86d830782aa0d2c5854289978a0284955844903c31ec43cc947a82fb00745ed8b9d1aae2e82079c01d004e057407996a306821534a9f40f397b603cc0be86a7111256a44d7417d82ba2f6c5e289b3215603945d688ef03c101d600e8bdb00633da4ae795a916810076013964f003a00c403a8293060e05f4ac0815b08124e5c144840708f60284234940317b911ee2348af0880f2ba4600944b17a90a260be807502b621749cb95810812009c183803100fe57cc00e82932c9e0a2405c86dd081215fc3538e0e8513130c17c8ae315523c6c56c417d860e009c018807f00ea57cc00e82932c9e23a4296817d006201d42048289060e009c03f95f3003a0a4cb2784070c7211a44e6430780ea00c401384dd0de63c841838f82880f01d41efc409080e2652144c027006201fc03a95f3003a0a4cb2788e90a5a1c14144817d00fe57ccb27840909861c1407f85510ada46cc234897885131c14013803100fe01d4af9801d0526593c474852d01a210240bed16109a6149c178881f19b239bc1b583671092154c2ab876b2f4614d40fa85dd034a58dc66340d1898611ec4bb91b3138d01d6013803100fe0074b278bdb0a5a29bc14484df02fa01d4068847508d64c2429382f1103e13043798f832e52588432186831ce63a0412240d181a2593c2608f2106820eee94b917d02a901d60be8031004e593c4748bdb121a01d20bec031004e2f6cb27817d00fe593c5ed8b9907760bc45c48fdf1e4e1bfc58a43bb97b62a12144c3891f960e241448031004e0d8426e92a70a520cea1b0cbdb15a626c4998888919ca0d0449c925721490a267b48bdb00620a2475782f113222f6c050850c85133da4018802705f2034203acb9f23ae0cea018c01d17b6009c03a8331006245ecbac82888063007403a8331004e593c0188a9108d22a2a018c07506620d842049161015a00c21b0c01d00ea0cc4138815b1f2109c62398bdb21a901d65ed807511c20f7a03acbdb16862f6c00e8a6f066e009cb2788e906c2137c7b4807508ea458429380f705e237b4472960925ba002c4094075804e2f6c00e8a6f066e3da41dd964f00ea11a45c58271169901d60138bdb003a29bc19b83611ed20eec353847309be593c22c924109ee02e403a966b1fce0d5425a86f91c621b642ec94d486c32f6c1c48fcb01e62644b2788e917b6153467295f723b20d041938921172a212450e84591fc103ce5ed8ba123b2269a00ec02704060074079836109ba3c841b392c5067d0d8600e820306c2029423f833e8c7322242a6834b28f115fe44384088aa347646b6447f804e007407982032a1e05e4371826f25da4584986867b015a102407f950301d631d46a7436196b6009c00e807f01e657ccb2783612a1e05e41378061258e45841a0931b081211fcba189c088ff027c4108aa91e4e2b6223dd2a923b22baa1b0c01d107d03ce00e8a5681a3593c068401d804e593c1b0847f01e6102400e847b09ba40a414483df253216cc2f0815b113a1c2444f447b88f60d84013964f08d22d92275c469180d007623d847f01e610241b08027111257dc3529385003a2d3a23dc47f01e610241998361014a080c0138705003a13ac23d815b015a009cb2784f9817234e223dd64f13421a9c23489b9088611ea275c523098b039480140f388fe0ccc0798026803b0ccc00e939689832f6c5d5447f804e0d84b278bdb02f911d65ed8ebc8777593c2348bac86c30d84013964f11d22d6c47383ba880f4bec766436186c2101c23a840923b2130c353941f233a1eac06f9105132a4eb48a04475880e009c1b0873701e7080c984916109a6149c40080ad06d60d9c079440786c21cdc1fdc20306790f7e013964f11d20eee26e92da86c33da41998b5c86932d5435388ca865b3964988430786ce4c6433f872085271cdc19a83428513009c8769029263213dc33f93b483133bdcb634159aa065b2a0a7c2dd058e3f146fb414789b64c0c8659801073e114c32684f70a4e4decb8a9589082e0e5c3ba866f2bea490c0c482dc81e7) (q (ReplayFast.packedGroup 6 0x2cf20abcb0314a626420a3c5170062055c19882710e4e09cc149814716150a4e0188271259e09ce8fb8b0c84e30cc4127cb81047f03345404147828e297a0b7c60f14e503ce90690cf295501aebdd812c80632f6c018401390de1bcc00993890bc659ac36693bb10921dbc2d840138bc6004a018c0f3006201ac013824f09ca5ca437992b923960b2444b800b001a21ba0acc6cd0ef101ae079806a8207144c30896d9214d01ae0138b3f04e61bfc0b7815902062d0c8e59179132227f459e806b166d040e4c8827302de040c0ac8b4304e216cc906883510aa2d0411f8b4480d701ac6b24273804e2cfc4c8824f02de45ec58189fd115a2cf211fc9fd1672099c22290c883130c3ca7f416f81e6062437f8159004e05bc127827104e62ec45df851d004e26b41388bb105ae06b4150816101ca15344448ce51aca052c1a086a506521ebc8d591530fca206c2538b8f0fe64d0ca2782bb0aee392a009c6ff2712472c00993bb0d7a1b341699427047d09ce0c4816f049e2644138810382062cf2138c6cf09ae46aa0b7c16f049e26442f185e716822cdc22581070f11093e0ac8b42847f16c49da418981e6009c59f80f30311070e9178a5e83130cf40ac83311686264458186f3241a042441991fd22f62cf48dc80e50d4a454476d8b3682b32f6c079815902df009c59f415997b603cc5a28bdb0e0a03cc0ac967d023a59fc4198829106246d42e487ad105e441428b84c9004e0a84581839d0dfe04540a680df0132058c5418139027a4aac2748b3d00c6138cbb5855b24921cecb6b80e1166e126c9bb82bd05721ca4306857b1d6e487cb2a870a82b359fc4179105267626420abce091671053eb3f88311012145c30a80a3088e4f4c09640bb8a3202ea066c525019902ee05d9228823f0cc408f41478c2204b6b6c967e8243000479440f3866203cc05680a11afa0dac1b38dbb1bd205641278da8823f009c53c40f3866229cc19880ad1f920cc4056836b1d25033654f80bba7d220c203ad23f0811009e0138075019a137405d8179231902ee03a8027019a1bcc26e801d0a5a03cc03f8f212be64ed41a0836706ca45848769319270a1c84bed931b081213cc21486a524ba16cc8cd86e10aca194c2298415226212ec082811f024204e4031945701764d743f88ef515b902ee2d98f21068204b45fe85b31e420d040968ae7289602ea096c75d02ae2b62090c1112be604b47a89132823f033426e8075004e03cc790836721da13cc379931900fe4ed400e8721233645849c297db0dc215943298453226210641b295f3067e17ec08f91330472498208fc7cb2fde515cb1a40f3819a137400e802700ea4a6416480f32d8a056c42e97e109ee117c9da84191c2103ce066807509ba009c94c86a522f61024198801d0bf61bcc29680ad023e0d0c3fc809f01e60484309879f029e35da079c0f3138d047e03a8331019a137400e80270bf602b494c82c70d7a5f6c379852d023e04843cf814f21da4c64b4e814709ee117c1b293b52812540c16e88b28243033426e801d004e17ec03a8331023622c4090414f819a01d426e802725320b1c8bd833117b60dac1b3866f1ad61d0a08fc027019a137403a801d0bf60cc48bd8409023e183c079814f2e45051e066802700ea43b427b93b52d3a0d9419880ad09ba4a641639029003a051c2e98f9121d20b720a7c075066202b4066802722f6137400e85fb17b6070c337412180ea0cc405680cd09ba009c94c82bd0d4a45ec8148bdb2d8e0d4c17b95032d3a06240ef814f0cdd047e079899482370d4cb97942a81a31bac9b940cd804e01d429680cd0a521cac19a817925da0a4c2a3930d093e5404c0940cd80ea0074066958109be056c98d854b023603445be80a1085207840a640d1823601d4066958101a21b74204811f09860074050816f024246cc55f416f90422b0a090c6a70c1e37f411f9094823f034419f411b96b6034403a80cd02b6560420486dd02360be4575411b86923cb2068c075019a056c26f854b2b02102400e83310c6202b408d84530d6603447c891e3014a5c8c6b8861507062f8a068c075066200745398b59004e01d406696c509ee0cc4056801d0c62056c068836505061dd43bb93a52a06078c679411b80ea0cc4056801d0c6203340ad84df0a9610a47c8811f013e046c6bb861509d5047e03a80cd02b60cc400e8f91015a18c408f80a51bf218543098358823f00745ac8075019a056c198801d09be152c22f8f912d8a13dc01380d106ca1dd49d293c707a60b24b4440d1813e02b4a6040cd804e01d400e852d019a11ac984916109a6149c1b380d100fe1dd43bb84b50df25e8c2ee811f08225dbc287411f8bba11ac22f86030a1e0354a5c97f322763ae436d40d180ea03348b0836b003a0cc4068811f16fa02b431896051a520f8208fc0d1019a01d419880ad22c20d9c08f40d180ea0cc4056801d0c620334293880122c20dac26993090a5a03442298d2b02de17c40908bfb15162f54515809f221e16f46f94121803a288413889c30242271a138c075066202b400e8271151228a404f83271b9909c603a8331015a45841b581210686027c1398db48243149c4008075066245841b5801d0c6a36fa068c0d10199046e5fd8bed09ce2a2a068c01d16b201d4198916106d64c24214801d01a2) (ReplayFast.packedGroup 6 0x172416480bb106a215441791050ab6554cabb85b302aa0d04bca836f02b218dc12f8f330cea23e22adc539105e4414b8396d2813710247b68837013609e404ec09d06d25caa04ec1150dee479417f809d06574564a4f409d822a014c9d5409b906e045437b82d70e0a12fc28c853910621eb404e80bb10761e744179105023a2f6cb8393330ab6240c4838b81021a042c228826d269651ec031809901364eac3be82bf0fc651c41958e1c906f12fc28c853910621eb4a0f882f14f63a84540482381ca1ee43dd87ad23fa4602409c409214e202c4b88409214e202c4d08409214e202c41791052d9a02ec20490a7101614cc0af8ebb2b82268a407c5bb0e16126c999480ba59a20ba400c53302be3c3a3fcc35326f11c1e88287068fef4ddc99947078e0e48bc55847eda8622cd2383d50d1d422c2a164c17702e20b220a6c0ff1ec503be077814c82df0d0494a89a31d762682077c16f0d92558cac58e99116e4f1407786f1053e1c1a2f5d619065e04e20a6c15f029911d6a8885a50bd645b40078a050aaa11d2309c6f301764edc95986c92576167ca28861309c217b40af96228fcb0ac471d47dda23648749c447d98a561b1c7ca921506f62ad23d9c17702e20b3a3cdc79b04951ec600f837b1f2a04023d7d5071df51e9605d8f0e8f230c44783476f9e0e3bec16d8ece8e8309b4504472981760b2caa847118cb64032387c55f26be1432384c6f525dd1c1e286858f09891b8e0759441109d129625286f922bd1b6e02080a88d6f367c6c68f588d6709bc52646afa712178c13f95b10b26065c3888005035655b2351c6490c8a3982337c60f15a918e65ed89fc8c6b1e84a574613a76e4a8438d46038e560f7a2ecc29516e116f605d8555031a16c631294848aff0c9c18989f88af74114823456d864e09947fa4475840211d22a8c6a50a9b037c16a454789b237b229ac1dd194914864c4884a8a2f06b489545138baa348a15cc2150571143605d8dc089d702ecac744e7ac0e5c3a262c0bb149d13062938e72896b02ec3d940e78176039a24cc5732879124605d961488ff009c73e447b817634da23ac0bb217111a605d95c6889b009cafc444ba44a1c3a20ac6f12d290f860138f2e87bf02ec91c42d181760b4216ac0bb05a90b3e05d82ce859b02ec166433f81760cfa19cc0bb06710cee05d833a87a31cb435143c181765eda1ddc0272e8d0e7605d954286c758340f94361817629da1acc2d719f90d2610194fc868f0a847d4433d84be363a19bc5271cd50a2e05d828a8667465482c433181764e9a196c0bb19fd0ca6013932c859302ec8b4401d803a49ba163c47120ed04d601c8134857b0af4a3f42bb8962486a15ccfa11afd0a4e37a929c84e702ec9114031806255f2127c02720b505be1998c08829b0ccc41c402f87ea00ba08fc2a10d6d040e29397a2818f000c06340bb804e02ec01883332add02ee5ed80ba819b10b424c40bb80620ccc19b8a6f0a32027c0a687ad106202ec4c89225214e2cf205dd0a11671019e395832c806303340138b7900ce03340188b8680cf2f6c0668b45019a0cc453f80bb019a0cc453f810300ce05bc53284090a2605ec5874103819a4cf44d040cd819a040c018802716f503360668103004e3f3c5bb40cd823e040c066414f97b624620a3cbdb1635047e013810300ce047c0b78b09066229e42909286823f040c0a3811f0199051e101833d0206009c93381030062009c8bc8409133657642a6410397b600c475d8103168e00c475d8a81029e00c475d89051212093c0338a6516e6051c1b5809f265210ec214844d16d22d4c85f8c1b238505be0b78d78849f3aec01889a317b63aec033803102062d1c540824f029f2e140a78b5e849f027c28b824f1622042413984090d9e4e2438d8a0f0bc20c3c1e88b5284e74d6c5af424fa36245e45a98b7329e648420abc1a51cbd051e101814702ae178c2f095272f124474127868704e307e4679424f8406251c09482e2847f3a1c9ec982526fd055e7ba871b05924f1a0a3c4e5274a54a409c412d840603cc41e93d930523a1a079cc91159a6052035cda9042e3d12033c02700ce01ac5bc40cd804e55ba035c067004e2dd4033802725d5019e03580672b9d01ae0358067066229fc05dc0bb170501ae0338031170e01ac066806714ca102425f950d161d01ae033833114fe268428c91bf10621eb4b468b5c80cf019c0a380f302ae04b40358b3326a20d1c5a0412d82ae019c0a3872701e6145c19880cd14f62df4096861516b103360b780cc82af019caa080670662267453d920d10623f8c5ac406ba93e1a9415e887506824792033c1470e4e03cc0358067293e1a9415e96e302ae46620b7c367293e0af48f2406780d603cc0a3816f17b645e44c88b3d241a1e948dc883309c21a9440191fd166e1c6c22585b300ce0f020b7c3310e4e05bc9068831236a31dca558a7282df145c4b092fd10f620dc3ec4157a3ca21cc2488341250903367dc91ce80d7051c1b181470e4e145c035833102ae033453e406b9686051c393851700d5055e096861102dd051e0a380311701051e5ed8031047e040e1988b4681e72f6c018814702ae0cc412780f323ee2c2a079c727066203cc5328409097e54340818a5e81e747dc52f80f31305055e0188147168e055c5818a652392)))) (q (q (ReplayFast.packedGroup 6 0xd2c7ce416f8bf2091a0a6c4cb020e47fc8df40e981c238245ae40e181d20334070814d1c1205ba0a6c30716b5038607480cd23aa053407092650755038607491d501c105368ea814c82df2adc9908b0481d303a4066816f05920c1cb3f882f106244147f181c32fb23b72183cb0d021e111c3c442c996b6485c582416f81d205bc06384d9019a146416484332cfe20bc41891050f5a111c0509281060e183c8da880927a645341fb443396fa2c3422292312e310b260748519091503a6063816f052203dc26c92dd00c60334074814d2cfe20ec3ce844701420322074c0c701d20a4607b84d925ba045423585312b421bfc1a9936121ea17648b881a72d7e1fbc16a86d7059105be0b780cd052220bc88296cd019a202c148416f82de02ec299815f2b810a4628c8db882df05bc05d853302be0dc2074cebb16bd033606680c7013645ec790834100fe57cc379890111fe2d745618b0f021e428c21f87bb16a2480c1488f3f16fe28342228305033649e43fd40cd818e026c8bd8f21068201fcaf993b50de614cc905849b05a64f3c06695772e5203a48e5867f0d024da40b88433201d03364ca80cd132d126e063809b22f601fcaf985191c12122e5ac8f571609026e24d8b8716ba026c5879287220a20bcba0409b8936146404d849b16ba2e1c28c8b7f088a5bfc29d43f781be122c1c083f68a734564888818b027d126e75d83ab9c122d7a04dd1b101350e765528ac4872b041c7ec432d9d620a9475942c98a620e741a986ff21b64d8496e90f50b5e5a7c1d542738b7e27fa0a6cebb170903a62eb955281c32b1475d8ac2818f038420480c701d21024001806106820b22074c4bf0a3214e441885c9105e053493b9707158903860748409097e146429c882f220a000c070827282b30c4482540e98176000c956815916be111c2c08edf01d1056628c8409097e0562168c409097e146429c882f220a000c06382d10cea0384a3187ec85a3102400180c7255a0532164c4bf0a32551429c414d897e146429c882f2e0e2e12086ca69288a2a82077c18304f2228c58340e1afb20182063c409126614cc00180c701de102407080df1ec903862998003018e043407780530a66000c063814d01de102425f85190a7220bc88280e10c4e5e9c3aa834106be506485188b881c3102425f85190a7220bc88285330006031c086814d09ca173407786af0aea09cc37993b71f6255dc8e580e10d02438c79e42738a32156a029c4e523621bdca4f8115247a04fc02982fd2222062e00897f6829b03bc19a86b2821b14cc00180c701de10246368533018e000c077814c82174ae4bef8754818f102449980030812031c9788341264a043408595532526555435c8155220a20bc654842908a23ccc46395b315dd043625f810704e64b42085c5330006184c9568409097e25ec501896e818f000c20480c70316042c25f85190a72213c41786a5293e1c1a085c0bb0d924accab187b31d32042ca28835f0de20dbc6ca810d0a19062e20484bf018e2a8c299818b029909ce411907a831714cc0af8003081202ec36492b32b160b241b88851191a0d041af9325257a09cc25184e12b364dec2138bcf20f62702063c003081212fc06f818b09ca042c28c8539105e20ec3ce8707018e04542288f6f027d042eab1835f0215062e20480e5097e062a164c6c92566562c16a922b03ca16b20c5c5190a7220bc882969b13450436394832c8217139405d86c92566562c95d82d505a20dbca2886f10462358a001c409097e146429c880b000603ac42786a5105e1cfc37189a12aa65c1c5c340e1a45e292a063d70715f9026e5c38f4716a1000e0018409097e146429c882f220a609c0018409097e146429c882f2e0e475456240038006146420484bf0a7220bc8829707245e2e1c587846904be16045ae40038812000c25f85190a7220c43d6941f0b920b2441791050136070c2ad815504fa0b4c1a085bd1091026e4098409097e146429c882f220a20c42e482c90f5a507c001809b10761e744198829022a19d4063827d0b7a11a40aa8b8512060d04a8f86a72672176406f80e126661b6424d810d26ee1244385839529e9031e54096c70c6e192ca718a74813702ec272809b05a64b6a04dc15506825724b9940038136102425f85190a7220ec3ce8833105220bc88280c7245e4ccc5858b0d11a2126c086810b08a21a9c99c91c70e1651ec2da8002818f026c4098409097e146429c883b0f3a20cc41481150cea1df43f1818b04be09e42db8b7d11ea2824a8f86a726720384999849b021a4ddc063870a8b6f102425f85190a7220ec3ce853308a24d2c03180bb0091062e20481150fc60d4c2ec8d69017612fc28c853910761e744198829101e062c5be88f52a3e1a9c99c87f701be0384999849109360434504870b072b0994063c5b70b7e0754063418b822a1f8c28c84bf0a7220c42e4883b0f3a1144136934b0b02062c06f925116b5062e03180bb05aa437c0c6818b072a3fda407d5f10db243fcada47e3897e146429c88310f5a507c41d879d106620a453e8a7b2a3e11449a580df00c64ccc86f849b238e29c23bec409097e146429c88310f5a507c4198829105e44140aa83412e6621aca7a8b8517021a9c4074675897e14640acd7090a71026e409809b0a32102425f85391062) (ReplayFast.packedGroup 6 0x3494698832728c5070e0d483690b8e06260d4836902b6070c1f6815b03520da40c481c38386260a0d4c15b0352056c148898304ca21d47fa41a384ba068c13e83ed96160c1e032810726761eec3de91fd0f3236dc1fe934a834714b41878caf034653fa12ec30704ba2632183c19b101633020d4c4dd04ca14b47fa8c990346567c0d4429184ca01940ad81a884e709cc4eb8835131909ce3c8825dac8e263a067c6f509c25bca02fc05f013a057c07480cf1eda2de427281a5033b09f40ce41a596ea46ec5bd40cf81d2017c04e815f09ca0db406783691982066c58440cf89ca069429880ce834b069460b8b2f04ba18ec0ce8c0e834b069413282731932066c2f64273961646ec598415981be3e2a02fc0e9052209f402f88670b15017e0ac809d052209f4074815f26c24754b6395f318fa520c282805f2c5211d45bb82731c6d0a46074829110ce2dda148c0e902b202740af8d690f520fb414882950812203c5bb826516f21a9c64b830716ea138c2f8843287db35a46658307026e138c2f887c882b315041af80e907da09f40ac87ec87db099423f415987da17ac0ac45ed993653222c5cc15181a46ec6094541813a03a41b6826508fe2c241b485c72ec911fe0748b7701d22c241888ff486db0d2c58441a99a3a06a471241b18362342a160c3511c6506a69bd95f4833b1734132957f033906962e681a5033b09947fa8f8d1c4a567c0df937b1a3a405c027858a823357cc39985090a0a5b1c37f85310f2e31f4a4185ab2296017c32985410841033eaa995770dce09947fa81a91932567c68e812f0076067204ec2c1019e027408c8027017603a40738953147a27ac3fc87fa82330b04067811906da0d4c42480e9147e28f48dd95f91471033e2f6844d08fe027433a80cf134119d633a80cf0edf46ec4ce46759346033e083806504ca4cec3dd87bd23fa1e646db883b019d17b623f867501d217b233ac0e916f203a404e847f05825764092876f0cea0194393810725a2204c3dd91fd1b6e1024b67917918191dbe0748b7a8ceb46ec4e9447f813a0b041a9847f0ff203a43b78783017619d23c1c0e916ee0c9c77e476f81d20d4c4cd847f804e0dc2160c47f004e0b0441b43d38626282a1acd64713f50b0623f809d05820d6403283d31e0e0c9c586435986b20b0604e8983058211fc226809d0f061dbc4ce47838a5a43b426e87828edf1dbc43ac311133d1dbe4d1876f133d20d641a89da87a714b498c84dd1e0e31a468181a301023b3c1e981bf1e4521ce0328b350ab70c9c2ad484b93b21fc44e4483593be0c443b747918f2247dc4ec47918fbe46ec4ee476f833622341a689632fea2212160c47f013a458420482c101ca01947288d030dca49fa160c983004e047c783831112e2267c26e93850dce1dbc160883488ff123c23f80e9161117b607395f888ff03a404e847e8bd70d34b15447f9e0e0c3c4cd435983360d621f6cb311f9e2cba14fc32700ca156a04ec09d023221243f7809d87da0274ade809d004e0fb41b8835f21da009c1ba84e504be0dc41a09319085213dc22697db253255dc9da85fb233617b447797e121d2586412480992ca102761f6829f0ff203a409282651882027462991cf25e600e437b811509ca452c8d68cb319860afc3c5429f853e1fda12ec34d04ba4a1a14fc29f01d2039c14f80bb07da139494c93792aee17ac1b281a8853f03a458483ed01d211fc14f95f923ee3044b1587f117f10a7e85984e525321b9c35e829f0ede2c2223fc12509ca4a6437385eb2f8d0fb61f68a0b07da04643c8847f06a621b42268a0d107f28248dd8a0e88ff0db401387ee87db1e4441f844d07da11fc1a9870797062e148dd8b7c87db1e4441f844d1096102423f83530682560c06f80270e0e469c1f6484ba2c220fa1f6c525170216ec08f8ac525a6102435392511f160fb440b483f909620fa436c0e910cf2dec7e78b7890971e440748b7916923f3c5bd483bad5e10223c8c79102322124247c0e9091d1e4641d87911095213e40a8b5a90972c3426f852d2d8a1e0e27987828f2320ec226847f06821e4493a8b0a9093009c1ba483b907620fe0748b76907703a43ef8b0890730c74555483782320dd2222ca43088a27ea3efc6eb0fbd20d67678ebf03623c1a411d175291116c631090ad23f25c420c3c555030e16c2409c107251e42ec0a9480b869e268a404c0e902491feea1d8a3a8fef03a45bc46758cea2de23f7c0e9140d1c2623584d70a561b1c7ca920f1aba25143ab875529725af402390ad09fe5014069870884e706b413947ed970a2c345be8b7708a21464b7b47e3a58e189c3dfc4c128191ede19a86270e7e5064bb6479d8e5614c419a846b0a56136440f95d51d6a2aba3bed1b30f6e4a5a39fc019001602a42004729a4da267a383d3d516fd1b8e9fd8abe8daf1a14a0646b381725772357c6e925a919d64cd95fb157918d602386348c270d444f845d9902a30322dfc4c928365e7c43645b7948e46dc4fb45b589b60e5a2d7c5af13da3f3c4f845afa8764d1434b45ad92ae256c7e789588ab7134485e449b881203fc9fa448b92aa252c40a8950888b2054517443fa1ea5eaa219c5bb04ce40521fbc7bf13b90e361c68e7a8757105c7de4307822a14c437f914b26c1022604492908593099406741c38336)) (q (ReplayFast.packedGroup 6 0x4c24ac0805f04f2009c08c91d50a4e11ac296819d2482061c22b810321361774a6287352ede51ca0cec4d30a4e11ac013852d011206140ce85dd2e760bd20cec185033a4c2217ad0992522091c0d4c861040106760d484532c1105be08c809d004e017c13c816f0306067422695c924b6056c0fb95f10b7a00c4177c8ab040243ea0cec05f04f2027408c816f0306009cabc836f02b60d4c0fb847b0756094c26e817f23b6067416688ab05de17fc87d42ef80be426494d419d80be09e404e8027023205bc0c1957902b60dbc0fb825308f60d4c1d584dd02fe476cbfe82eb2b461f2c0ce9489253506762ff819c84a7017c13c81832be2575c17a41f785aa0b3c95f82ef05da0bac01c96a882df102408c809d004e017c13c837502b603fc0fb8a9309ba237c35286e10d3a5ef46b389708233027402f827902de060c1298119261209dc07c8089060f4c242938183004e09e4920940d0d0a0dda164c2790523060c04442778a4e134c0c184eb2a962394004930b09ce555a08cc4d3004e056c08c425380be05bc0c1809d004e09e4abc836f02b6094c13b86e506be0a2e13c86f312ba3cfc9b1427784f255e40ad802706de060c275835f0023002400882790de6165c4ae4253813a05bc0d2c05f03061c3c13c957902b656c419886e512ba4d8c01c85e5034907ce0ad8848834b017c0c1827906c25784aeb850c82df0274013805f04f20dbc0d2825306be017c13c802706ea056cab885270a261374296807f0de64e149da91431e7e1c84818816f2a965af476a416fa612009ca14816f03e5094e0d2809d09ba09cc02f8279004e0dd40ad80ff04a65ef41ce42738532497434f871c84a7102402f81a5013a09e4013836f06820dd40ad86f3228633143714103804e040caa585570f421b5c90441a5813a017c13c802706de0d7c04e805f04f201fc12985272612069425281032a961dcc2ab855f0aca07cc178867f241107ce984865308a607ae3d08088834b149c235807f004e017c13c837502b614b42ee876528d25dbc28781a5030e593c178909b298a0fa20d2d30908d614b40d29021298a06ac9c581eb0f4e07cc41583c6834b149c269846b004e14b48aa957b2986035428796010bfa0692129c09d004e017c13c837502b607de204849b12e22b04ae58d66838751748f48c948353149c269846b004e14b408191550aca1a6caf08e81034b207c12340898a4e134c0138089000e0e320bfc5d52df1056657e87f115d9022629380270a5a50340448e7a82830df41bd83d480df01bc0a040dd81e20372077c02700be09e40ad8374813b03bc074809d02b2017c0af87f9101202ecab581a481df03a404e81590dee017c7b693c303490276074809d10da2dda04ec05f02fe09e4234805f02fe09e404e815f2af102760748b7702fe02ec02f80ef04f21cfc074809d0b7a060c6208491059a13ac018869d2daa0044088841309b2509ca598e391c2a094c712419da9120902077c0e916ee03a40bf805f01de027607b8b090dd60272077c36d030609e424880ef215e018c5ba85b91695062614587ba82ff20248ea815981d20db458490a329be1ee20a8c5ab0b525ab40f9409d8812147404e411981ee0cca04ec18304f2102438786a72b6216cc0ac833080bf017c506811904fa05fc02f809d0312009c0ad81511526067435284091ace25320a8c09d0312056c0bf81190f52017c2d695ef004e57241a092d10f82222c50793591415046602f809d02fe062441f802706a60dbc08c96c704be041431b81510f7a282442a86731401062602f87ee82ff017c04e81c302fe27e40748a3d004e056cae48959068204240a987bd0f32062452486ef236e18dc93d8a333002288ca588a2c831322a4453827d2c9e02e40c48e290afe29120cececb004e1cfc0ce87be82ff017c4f981c304fa017c04e81a902b6009cae4873f04e625341a0810903ee3b2c8fb8153145e28940bf8a6a84e709f4b2782d3031209cc4f94189804e1bcc26e938503121c82139c0b9129a0f4c71441c380be28340e1805f06b2017c0e191f7088907dea0b810902a647dc2d787bb0516291a0e1c09d03ee070c02f8273270a27cc35286ed1112102436789e284e727cc13983690e820f4c7fa427394160976189941083ef070c08e815f0139070e02f809d0352056c24541a980be123a0cec4dd0b9a55c420a929e8313465c0fb92db0aca046eb64948480bf027402f83670176046c79088088237017c05d8809013a017c01380bb06d60d9c08d807f0eee192c359411b90124754074811b04ee2dd208dcff510722dda02fc09d00be062408d819d15261a9470984dd11be1bdc3908a9302b614b4235852722f2105498f87391b5e09f41b4805d022d067602f8189023606740838065035257241a092d10f761ef48fe87991b6e10249848429059106a6032855b0e0d06763d48065060e156c5be411b8312027402f815b0352268426e86f70e4206740ad811b0ede268a08dc4dd11be57cc8ea96c70236142489888e9082e430a0d4c09d00be056c4d0809d00be056c7e0809d00be056c4d18189013a017c0ad87a92be65b1c08c84f70c6e129c0828543085226744cf92d9265e214a0d1c6e91f3d062604e805f02b606a413e83690386062426e81a28313070c0d4836902b60624139951500ca) (q (ReplayFast.packedGroup 6 0x1ecc3148621046207ca0a8d07904ae3f42085c1eb01f20da4057801100620cd40af810b0d8e031caec905a821709f41d581eb06d2004401883350eaa042c1188149ae2a070c16088cc823357a483c40f9815e004419a835f06dd02be008803103d60cd495680610e564edc379815f06d23a647d392b91eea4a4c3db83d123361cfc057874b01f21194230911b2b660f3483a40f9a76e05bc395919b0de63a6479995b321d241d488d90fd1c6902be39583350eb25344856405d8222415a028c36f022e09e402e8ccb2e4d00d6a87847b2f3100c60088031255a00d4028827d02322e12028c01100a20cd41b78031006a02bca8780f90232189c0a88152823306945be40f980224ab45c240afaa1e267a01ac01100624ab4028950f006a09f413c80af053e0462057c19d134500d6008833500624ab4028950f06de0d04057815103ee134429492d10f721eec3e085c91052222c07c93590e4a1d5c352803528360c7c37140f98022014419a836f068200c4956950f015e05440fb8149066a0dbc1a092d10f7647f43dc85c9020e607c0ac8afd17ca060c01a80f882b324ec3f88bd88293004401892ad00a20cd41b783412a1e02bc0a881f70a524c0c05c8655066a0dbc1a092d10f721724956981f1c4a05640a48183006a385417582ce83ef212c0cec6e91f3e26720a8c52d0c4e0f84963873f003a061c3aa85050e5a06140c186df09a6580cb2d82f30652582466c85d106c502be008833500620144a8792ad015e054431381538fc6387c3aa415180220cd401892ad00a2543c057856d023328240d18a0e815f02bc96387e32c3a25341328993200d02be05789550346256a057c2651fea02bc80b85bb133902be64c852d1f0e1f9c2f8870112ce567c26d8f55087e3472044d2cb297d01d626c9129299e576c0b6405180a22ddc0088031255a2e145b68b5a80a3004401892ad00a2576403a8089066a189c3aa86a504fa1ba4b83969b24f6205c3e08b6311161d9c9ac86370e4a1a44bfd84550a560462044c6e91f3e2dd203ac01100624ab45bd805180620044914882f00a25e9c1a093ea80a30044956903f170209b42c08b5e806b1a9436a8074806302bc0188011066a00d41af97a716160dbc13c8051161a022435789f2811321cc4fd4051931651247cf898e806b02bc01881eb00220cd429880610e560d041b4815f0a520eec1f094d12baa1a9458586290c420544444840909a635741ef881f080200d4921816f011201449c541518fe2261a068c313021e054c35887bb1bba1022057c03100220cd405780d106be518cbd3836f209609e40a8830f1482291c31d85b682a30fdc4ea40d180221cac06883e1109e2df2057c03100220cd4057835f06de09e412e89a30fc21ca44a640d182be07aa057c03103d60044030872b0682057c1dd83e10d4a043c0a987bb105242a44ce8815132900c60fb80112a1e2c2401881f70022543c2f580d104ee02ba068c03103ee0044a8785eb01a248941af965715790346375803103ee0044a8785eb021e054c3dd9203081203441af8abd2f4e21ac9368b751f3e28fa057c19d181900c60fb81eb0022543c0578031161102be008806106d21cac298833502a100c608781f703d60044a87836d21461f043dc85c90f7620a40308369066a102498d80310c4e58f4bb684f30d4a2ddc23385310dd6130c3fe870b08f211f41cc85b30702037c057868f29361dc4b56403183ee0044a8780310bb22fda018c1eb08120044a87836d21461eec414806106d20cd4068803116ea130c85187bb10524ac43f88a2704da060c7129471206658ba018caf7102a00c20fbc01104a607dc13bc35f2f4d094e0f58011066a14c4030872b06d2031c0a8c46b0a56489426c8d5d22021d64a68879d103e188420092430ade00d48cd815083ef07dc585921716f907de54f882f0a323d5cb838b1083e714342af856b097907ae008833506e20d041ba825f23d506964cc8b5a833b043c0a991050f8220bc4458a9f111a3052081d247020505beb8a8417209104665ab8b4b0a362daa081c44f17c2110c5fa40f98a9a3b6a077c51b0aa24c9a044ce2519ce02fc6a4405f9f3234540e48f3680632ca45728f3516a9004602f82790112046405d80310022040c0f98a9322f21a942048d6713410046018811900be03bc435835f030645ec00884eb0dca0a2a018c1191882017c13c810301f203bc435816f006211ac269852726120c1c920845722260bccad140318176061c0c181f7006257c4177416f80be03e408c80bb10d603bc081818304f20a4412981f681f303bc081805f023205bc0d29309060e03e413b416f8232040c0d2810300be0b2408cc08915860224081805f04f20464424815b02de009c4d097fd06de0d0496887bb23fa0e545a8416f80be09e4081802706de0d04424815b01125a3c0b780e3303504660448ac300be09e40818027011205bc071810706de0d04968943f0f7647f408c416f81de02244d04119b0323002077c0ef020702243fb409d8abe175437a97ac8113017c13c809d004e05bc26985270112060cac0930905220c1ca0686851ced022602f8279013a04640b784d32b02040c549925b2ae21bdc390819d2d7a17748ac8089030a076ca54419d820602740b7811900be5ff492d827903d6552a081c09d02de) (ReplayFast.packedGroup 6 0x1cac9568067070e190c19c86270c45020e5ed8b4280eb020c04a8049002211ac26c81152ce2140427e85310a5a01d41d2855d01ea489497a80b92bb202b404b80dd24aa0da461f40dd8e02158c2b0855f022a03c4b0894bc812b11ac26c8115010659c429887010abe489404a96112121025623584d9022a59c4a409254810713642af80f5244a14ac04196112489020e085809500ea13642358115074a1c042b1856101ea05b4041830109fa14040d080b901ba0a0401081530466086c04b4153812a01d408581150e0205b414082870c4e11ac26c83a502a6020a0b6c10b0e02045426c846b05fa50d48b8410b812a01d4380855f01ea045426c9225033e0da40b693d702161ad20cfd50f012a136408a870101ea0bfca8c95bb02f200a20b6c3692c221ad204ac0750e02157c08a9225033e180417e809506d2584492a4095822a48942af8701033e0bf404a961129dd025603a8701022a067c17e855f244a43bc04a81e32c224eca04ac4d908d604541d2809500ea09ec296945f033e14ac0f8845f0a8e442204ac701022a067c17e84d908d60e942af9225012a5dc414e409589b203d4295924500ea0a140cf844b0ba207c40988e1080eb0254380811509b24894295846b02da45c42d5819f0b4a01d463981f30e3e32c466a8c85199e0ac47fd41f38e9a1a3c51a416d812a0454380855f244a0bfc17e961124aa0d9ca1a8701022a07ca04ac7010abe157407a811509b248942358095089607dc17e8cbd2ce2517c25d8cc707525b742b1856109b214ac235946b1e7a16340b684870e8a03c491041f7997a45c204ac0950a5607dc27f875883ef11ac26c81150e0245c40f9c55f244a0bf4b08811508d61364b3880f50a5649120f5c1eb2012404432e901283d707ac3338661203107ae388900a83874204332866b21150696331866d2109025626c846b022a0e9407a92250a56189c04a8075115e067c0d2967128be4914b73845f11a9069664d8c8b049a321a04ac0f5022a1364295846b012a08ac0d2816d038620720d2c0950c4e03d408a84d90a5611ac3a281a5011a59c484c9244834b08ac64d8c8b28fa094466940958a5603d412081eb0e8a0254296862709b211ac08a83a508c206920f5c11509b214ac235848902da18d40e1d67109fe1d5a0d2c0f50a561d1404a8c9b199a030c61c409589b211ac08a83a5012a1c042b185612ce212ec28792450752024c92f40f5822a14ac07a415f9b0e3dcc1f98f7082a713fc295875882931b1ca4f412d802202b208fc7e51c8902de885819310a2001c7c980b6809303a40638149023e14cc024815f1e1e004405d84b51e0e04b41a08373034a3ebc75f85dd056207e4796874d024104b60089783025a366405695d11dc104b60088faf03e617740fc404981d2047c0a480c70022489422584d9009205e49eb812d03860dca024c0c709b203a4b8292ad0092054c8ca41c383ba033a0a9c0c70022112c9128d5d2c2247740e1404981d2031c299811f02a601dc02441538a56151c0244149802203a49568a8101d2031cb82851900223d2453e411f823e0524400411f818e03a491280110a563b5cb828149255a054c0e180c71aba14ac008887f0d4a047c1b486b713c229f4540831d0b7d070e562903f1581054e0a4836f04be031c26c80e9244a00442958ed7022a11ac956853323d6054ca7a414981d205e405d8011018e5c14295854f038607ac783814913c1070e07480c702f202ec92a84d901be03c49eb81c3068239320e1c115038504b61a08365025a54bc0f9cebf2f06081477041eb82f202ec00884b51f5e17748b78fc8838733d406741a586f2075c88c419d85623cb207ac4d901e90626171982105c905be1078faa82a700a465e902b2f8d054632a860a82935d2caff8a5a82333afc79482171af9042e5f982fc81eb03d4b3740f9899e0ef2067c1150d560bda057c24d1f3101865808afd15c25d9c8c340578a325c94a2489d9230e26fa029d39525a10146750853c806b0d2c0c4922e8063031c4a04011802200c40f5833500a614b426e80350dee4f0454988df0e421ae402b827d06d2014202bc03100a61374008803511be14a49a0833500ae1cfc2e6845711d20ca202bc01100620cd41b7834100a600d454986b92e0a543c9e080ff09ba237c95685290a5a0eac02b97bd0dc5015e0bb82ed19960a4c044403583d6014c0088031015e09f41b480610756015c33b803480af00c402981eb015e09f4008836900c20eac13c852909ba543c19a870901fe09cc20483d101f21a94362810b0292022437a80cf0e4244c42d1811900ae1d6410f815306a2054466040578a123e94213841300ad04660a983510231054e444898082932224448410b868e1d74004954e81f309f40f5801106d201841d5803109ba0cd438d87550e3a51443108231029247e2057c4dd002214a419a836f06be4edc1dd95d529a24eec39f859f1e75014e01880f90dee0044b8280af03d6057c2729563022a527c08591b12786014c2e6853913a222d2085c03100220cd41d5816f09ca0454b8e92b511be042ca4f86b92ac60cd406797fd215a054c3ac416f88ca0566081906882a713cc27286f7022a13c425d92b50f8e46b4bfc96110792437a085c50509fe517c96540f9802200c407c827d04f2042c364958b2566))))) (q (q (q (ReplayFast.packedGroup 6 0x436008803502820dac08c40a7ac7e000a019c559006607ca001cbdb014e04344918011006a000c01388e9001a0dfc2b3837d0ab2053422b8d810c6653a40a288fb04fe064a0a6c10d014e248c00885670ab218b4458819e821b04340a7814d002200d40d286110ace1564053862d033d053e0868031266e247a0a6d5990005043600180270ad600c42ac80a70299000e053803111d20dfc001814f17b6248c48f8915121e1a9c72b890b040a06040864205814e000c5ed89230062247c48a86a7121e15ac2ac86d90ace18ac8fd891c83ef00c447e414f8006053a0f9c6891b3906960538031126e250a0cfc56b0062156405386d9212a232405d906e8007004401a80a7000624fc018893d126a10242b585590db2003400f819f01760404462819724ee03ac40d8e5b09de21e410b873a833f029c0018031127a24d42b58559029b1b6483940a78062067c5ed80a7127a031c48f40a797b6067c0a680a7029e40fc49240a7829a029a0cfc14d2b320eaa0acc3410eea1bfc7f3414d82865344063852911e5050e5ed88e28283004411f8034821b249475d892281fb22dc01a4031821a00c407e812397b6226a07ec10d01fa037c1bd8bdb01ca038c48a9561118103f600a800d0062048c03c810d17b6229403280fc8247043401888e90a5e0034236837d002a050c031807b09c2179c0a0842908a6053caba84cb0a6e20cc8fe8123020a042425d86f717b623620a1c10d17b63d3407ec0fd029e55d40a640fd821a00c4474837b001a007cab8965d01fa242caa68cee821b050c053c3ab0022003400d80a711d20dfc2b3837d03fa3ccc20b810d084d054e1b58cf2821b19ec341810c82870b4c47486f3006214bc0a192ad1e665dd43cf4143803600440fc800d014e159c2ac862d021a0cfc0b68d050de60a0c0f2872109ba3cfc1bd977b02b104360088035001a15640a282dd0176065a018d6c1006204340a1801111d2159c2b08559004e21247ea919f0c6623bc0b6914719d64e947ba414380621e94086837b02a63e542048011006a5b04474852f2ab600342b5801f0ab20a6c3d881970286031c0d2819f0e9e53420d2c0c702490686008833e82a704340088031067e3c3a0a4c07f261d04365ed8153029200c4b6088e90a5e556c2b38559124604340138fd5121e247431593fe821b149446c82a111d247dc492807f261e04320a9c14900625b04474852f2ab60dec5ed88d91182486448a8153029e12fc412890e82a7248c474837b0ace15647ea890f123a18ac05084490c1e37bc6f584532ab10526018919f06f63e54474852f2ab655d40a78bdb11b224540a988e90de64c040864031ad8200342b3801f0036156400a8149002254cc0d08031067e55dc16991ed02da54f40a241a18292056c479837b1f2a031a0cfc8c5013e5cb2018c14902b65b040cf88e90a5e556c1bd92190062031c46d91f7127d067e2ac80110ace18cc01a800d032e05b41b5823e829305240b1416d8ace006c0fe80e082a7511c4924149ad821394474852f2ab60dfc2b3837d003615842ac8015004e02cc79984272186115c29f865112621bccaae812b1eea44f40a495550c56054c675818303fa05120a9c01f09d505265ed88c1121e24547be890a828b30bc123803482871394474852f2ab637fc94c88bb11862314a2388ce821b247448c8f5711b1042e59e8b3707062ce2070c24911f600d2068c3452a35026e9d482d4806b03445ed8a6f006a033406384d708d603841bd809b0d8e14ac08580bb2576562c68392050f6612c489191f882172f6c53780c7006a033404d8a4d14a201b2066c0c725120332070cbdb14de038406380d181a229e2070c0d1006a3e540708a7e81a300d45ed8a6f01a24c248de852708d61374085810d260a03b403f86f32be6460c44a836909ce1c848998de6821b4c2489a86cf1d85042e01a80d12af61b3c076834317b629bc01a80d12af61b3cac0807f23062934760896081a32f6c0a44035828600d408680d117b629fc08586dd14aa3cb2086c10d14f1050e0868737081504365ed8a6f0092297c90b8a7c806b2f6c5378143028a00d454c82d10a3205b4912860312d6132c0864035828605140cf8a6702a600d44b4419fa42e054c914882f238a2f6c53780c70286257c0b686030ec629b20b6cbdb01d229ba0a9cbdb14de05140b68a7f244a054a0b6c14501c31cdc5ed8a6f01c229e20a9c0c714f1052608592348287050c0a2cbdb1f22042c068c47301a229f20a1cbdb14de012453c410baeb229ba07ad6f102860552068c0f517b629bc2698527004e034408596c506a6150cb63836f08521a0c4b08a7b1f8a2162085ca811f9e0d0a068cbdb14de149cb62896114be0d2c06840f588124f7a06ec25f034a070a033d2ad2ba6019a056cbdb17350256567831d142d019ead0807500ce1cac295846b09b2436c37f853125fe02b4870864d012a0b1c0a240958e5614ac37f92ff2b4211ac26c90db00ea4ab403380ad0bf21d4c352864d0eea0d040a480dd012a03d49128bdb02162b3c5de8a170e1a4fac431410b8a56136472680df090e0f141e1841b027103d637f95a109b201d495680dd150d02b6329839f01590376395852b004e1d646ae910128264bfa04ad5a100ea0252056c4d922024d942b7409580ce2f6c9568b4080cf) (ReplayFast.packedGroup 6 0x4401a816d0e921d44096894718463084317416d8022062401a411f8176475402480e6821b004401a94ed0fb63c4c7f94009823e00240968011006a09bc0868dda823f00240bc8011006a09bc05d82470d3a05b48f4811e82db091c34e85650abe0024096836502f2004405d8027009206f4067885f03f605b4bc6968916ed06f6123869d0aca00240968179002200d413780bb023e17740fe81bc848f00240968179002200d413780bb053a584400b811f0e9a09c2004c12d017600440c8818f2d6e00220b6c011048d0026008803504de02ec88b8d75001253b4b53848d1b4a05b4204820f01d6354a193cff70ae2085474d906108ee41b2044c011011200d20a7c60504f102260a78e5c8007000c0444325800616c2191c0030d45004e0018012863f000c5dd431780064132187c00324b10c1e001936c8603000c2eb42ff8006489a17bc00315690bd600191f88577000c15d42f3800656ca177c003253d0bb600192c885cf000c3bc42e58006599a16fc0032f890b5e0018e5485a7000c31142d18006173a167c00311010b2600193ae8583000ca1642b980061d0a15ac003296d0a7e00194088537000c437429380064b2a148c00323b50a3600191908517000c43b42858006490a140c00323e109f6001887084f3000c2b7402180060082035d5eb2946083403541cb802200d425a8374821b1d3408641b5839606d46c9401f9e26007a13bc0fb01fe011c9c042739bb647a4b804263942228542208a1284bb0c1418e8b1e84a70a840924249862e0c1418a831b1309091e6798034823f047c12382af1859091e78282b51d65090e121977d0659090e7218e45054638ea08fc11f1c9d08fe0d0833a846342746ed422b81f6145c01c81f5044f0c8c7108a1a840b32c464282b119a907e67bf82b1211107de7aa8ff50562407a0cecf07033a3afa0dec36b002203a401a41b1a2ee4ae407f405f80be508c0de81b0818f000c475862d0ad217e4826401586ca004400a8034817b3ddc05e906e801300446cc4001818e004405d8d99034a004401a8001001107ce0f981f7054a0ae473141f79b4e366a0f9cc750412083c1528daa833f36240f982a5033d05b60b681f7204a0ab482841f782da0acc152903883e73f946e182071f6d00260d280091e5106960bc81a0833f31d4736416d9d4a3a141538e8e82a7360c7f282111b85031e0638143802200d4137833e818f050c06380090176004419f8f79053a444435087530a56385cb80414fa91e35320a1c0090219031e0048011006a031c096815305b90336ad38b590c222d72063c14300224454066816d006a00240a795892a0606940cf836b018e009c0fc92f501260cfc3a7850f09525dcc7f6814118c1067e25984b105f6067a0d2c2271d11067e0048011006a5484257416d8022445401395892a0605b20b9cc7918f6143a0b6d5b71fda05047bf40cd818e0044004803506ca0cfc3a78747029e05b4066952f002200d40a6cd83029a3972066c011006a0d940a79115044e309c066954882db004488a8c6f18e255220a7c14f044e05b40b982171dce36b20b9cfe505463fc20b6c2111901053e4b68e52829b0a94687414380225d12066cc6f18fe3092063c01100120cfc063852b2e8a1d4a063cdff002202ec81381f8814b3d4c19e884d10b637441558d8480130044318803504de1d34a3a80bb014a0a74b0880092bbe5c02052c0c7002200d4318826f0e9a1d440528ddb0176515447b814d0f1a354a063c0110c6251d405d80cd02860b5c14c92ed002200d4137874d0ea2039c0638ddb029b23dcb5d4143802218c406692ed0286039a066c0110c621d2401380cd02862ca4af980e68287012458240cd802218c45ac8179002200d4137874d004e2d5c08780cd16be1bbc1a787e11c9a0b9c79640cd804e2d5c0bc8011006a09bc0668b5b04c60c24772414182860504218843b17e9050e21e844908a22fa20a0cc03088e2faa091c02723c10466313803481d33b8475f820b1af9015e5ed805711c1029e05480e080c3090c79e803480af015c0308011006a09bc0ba817102ee029c0248ddb0e9a03a412f8365117e04647b08fbb041a40ea08cc1732a0a234a074c06100ae004401a826f02e205dc6ed874d02ea0d24a849023054632b47c040a780ae009c47840618342015e45e817102ee4772019c35100a500c67fa8fc30412414a00fd4ed031e01040a2401b802254ba00ac369038d0036001875505be14a426e85a08007000c074852b06f6003426c848701be006a006c00d01d2000c1bd801b01be123436a8143002a01240fb84c92a1a224cb9288ba801b03a4001837b0036037c24686d50d4a57b400a85190286012429594d1001a07dc018805700c1006e0a1801503ee13240088eff006900560748143014e23ca006c01501d202ec006874711d2000c295852f0b81003600180e90a560dec006801f051a123200ac0150ace006c1004015801a006c07480a90006007c00a80330c4e03840a2827b26fa5a2a019c00d003602a401a8119006606ba08cc035001a006c07480a9023223a4001965b03ee038422595ed0246059c8d783250f4504660068559002200d40d7803304fe064c07040e997b6238c0748011006a159c2ac863329d2046449f892f0c2a02946fc411980060dec0138f6b02d9)) (q (ReplayFast.packedGroup 6 0x4a2088c363000e5e4405d83711b1103c6000812281cf167c0a740e38602498a069c2a10a2e089a068c027040902d63a9852b06f501be19d86c70d4a009caf2806f097e55ba037c86902850176b0c832f027d005e05d822900ba005c03780d3256a415c16197d480df2f6c35281430176009c008806f135a22245d886c7177e1a5c1a08f2101cd01be008809d002e267402e822901f6050c7918f291266196c4d58f2b0d761b1c03780270d4a050c05a89ad177e038c8d08a94816b1a9405d80570286146404e899d136624cc4d586cb053e26a421c853b0f1220bc24993a323310276423814280df26d475d89b2802f004400b82290176015c0a1832b0d8e5064068835b01fe39245ed877e802f08a40a181170222474c06b8259022e08a408891d301e2035486e801709ca01bc122805d01f602ec2c98135016a04e4b7e809d0d3230ec16341398176015c3a793c305761a3a09ac0fb0176015c19582f70c8a1a3a08bc22909ca01bc122805d0176015c008813503ea01cc08b41358452139403780bb00ae00440c2811780420cec02b87d9204e4f22069c05d045203ec05d80d3045a164c0c28117010a04d43ff8f83006504d605d805700220cec363874f0c360aec7ba4117822e050c11d8e50822f02ec02b80ff2e761b1c24081170066144c3ff8c6b0515045e26b93ba81a708a412c814280bb00442f385e300ba050401385d519d608a40a180d308ca3a52069c05d03be04d438a80bb00ae004434e82c901b61a7405d833b0532045c3a7874704860d6a02ec2290022034c02e828f0676050c05d806d0455017605d817b0e2e474c8ca805c81a708d411480bb028604e419586c701a504e60a180bb0272515c3ae40d381a609663d78f0681a70614a2b810101a642da11ac5e70176004411a80ff09063e5419d42438a6243849da42358452050c121822103b608d411dd3231e0d08d67208e3d049a38fa115cbdb0be6394209ac7150452050c05d84f308d613ec2818505057a04d407f8c5918aa0a94621413589f612a425691d3026a42da114c0270022058a102c13102cd07e63ae814281f703ec08c832a818b3514062825883ef050c0138163048506c63a6833a8283009c5ed96e481f703ec11f413384da267207dc229047608d40a180bb004e00443a6874904de5c046ed8205199658448f4855f0df606c407d8115026612ec0fb93811ece4b9c1e1814103f107de0a1874d2e0202ec6ed96110abe47a437d81b10266045466580d7040a07dc8138101007236bc11592e707d25dbc99a422b8bd207d450c826b04c6286a099d7010266067207dc1430e9a376cb8080d703ee02ec13b80ff0eca03ec26a80390bd207d411581a71ab10f4e23b8b5487a314bcb3d41f983f2413a1e6ce912cd10f2601383c797b6285a142c1810a124c3a0a1c1430176570a0f5c2850ee9070e2b9859b0382171206ec1eb01ba19a40e143c583ce1a52195c0110675080e6e28d5f055a37f20bdc32b23d100ceaa0803300922c2c0bd8e0917fd05ee28c817b0021007e101801e877b080c2c840c78406031a08dc2030fb500d608d8034830f061c01a43ab8e7e00d21d4c79b006900460088034874b080c7d8439d84065bd21ccc20322dd0e5610193bc8727548c01a438d892200d200ec01d00690bfe17f8034870f2a5c01a437fa0ea00d21bec2031b410dee1018e1686f3080c5564377840636021b9c2031aa90dc6101958486df080c6cc436d840654ba1b3c2031e250bbe177803486cb080c9094363840660221b0c20326090d6610197c286a7080ca48434f840650721a4c2032e890d16101946486870f8401a433fac7a00d219ec2032bbd0ce61019616866b080c41e4333840651d2198c2032c1d0cb610195088653080ca7d4325840653b2171c2032b110aa61019466852f080c97c4283840645ca13ec203222909ee101827c84e3080c885426f8c4200d211dc23b006906160c28034832f080c0cb4235846a00d2116c22d006908e611c80348447088c01a422f845e00d2119c233006908de11b8034845308a401a4221844200d210cc2190069087e10f8034843b087401a421b843600d20c1c183006906461018190831f080c0c7424b84060a0a123c61f0069091613d80348483080c31841fd840618ca0fdc24b006906f61228034832718a401a418d8c4a00d20c4c18d006905b612080348253080c19f412384060ce208fc52709a6009c90786c71f2a357408f81230eaa011c3979405064a1212001c0030069047e0138d070da255ea066cbdb176500ce5ba8253019a004455f8b7f1702543c1c9899d1f96039428f8011006a027c01940cd802200d429287371702507c3da887d019a388a05bc011021a02dc2c98cbf1bbe00447e240b7816e004488b81890b1e064c022848d000e3e5c0868035081204a408f40b7802206242c7819302da13140028f9702e204340de829303f61a2405b80111f8a35220fdc011050506f608681890b1e0044a92812300510626086875482db04340088574823f347c7fb8571040e39a423b8fc6821b02ec0bc8009021a047c00481790176004401a818902da3144627812d05c6601c4a34189802200d4a4982971ef2251a0b6c00902f2004401a826f03123b8c15582a91de239043a6816c8313004401a826f001205e4108977f02f2) (q (ReplayFast.packedGroup 6 0x12411380608093570c024801b0022050c13f836902363c22024c01b007e570c0088143028a52d41c2401bab86004419a80492b86006c008827f06ce050c05e401b8036570a024d5c30022050c1308ffe807f570c0a18049007e056cac0958319ae4e5c5b78374807f01240db80b72b860044c0782610286027c02a924108b2136c29383cb0dba03fc0b680b926f600fc1cf83972bea09fc6d9836102a905b6ae18011013e050c6a04055ab86004404f980f04c2050c02a930908ae02e46a04055ab86004404f980f02861b7420480ff00aa09fc0b68db2816f0124ae18011013e603c05b8fef09f102de02495c30022603c04f92c7255a09840a1823504fe0da405b808104560de407086871cc908d60088d3f26f60b8c1be81548457184c4f4953913cd0126ae18049157906de0a195c3036e004413091b10092475456d8afb013e0d44b28844315c906de37b801124b61374549980f11be1c841a9822b26124dd43708565077a06dc070422b8d161a1408b4227ab8a51540d741418aba15940a0421f8c92191414642058232091452c41fba76e4a64b42864d051907ce28a97ae83bf1ccc1214187848a061a0dfcd0d00c104260df930681f3042407c41b980ae0ad2073c17501cd06de8978010836b0b740de419f8b3200420bbc1770d3a09e20abc1ad02ad05ee2d3967682db0e3c9d493cb022d05560d7816c829f10c471a414185da04be1498758822f3bbc0fd40f781ee050429384df1cf2151cb0482cd25ba4b92089cc891926082465a409b97b6026a072cdc72082030469040c5899a2012061c9b51352269439386e90819015604080c300aa03944be894912ea1a9c0348d2c80ab33b402a8e9c818727bc4bf825515fd026eb188f5e80ab1a9c56f402397b6593c01f907d00aa026c0a7803f20fa1cf401684df0a4e5004b278bdb0136044c382802308ae009c0508117179a030c0bd8dd88187593c22b8bdb004600fc01680c301361c1483e8bcd018a11ac26f852d02ea09d4934919307164b9ca4580712056287c18390c11a7a066c591411781421ba4b83969b1f9e0d443c987ab100e1f04940888b01be4d643b3954b09da18dc1c083ff07f21834221868f172a097c83f4113822e2e8204dc055007e2f6c22b809b173e34245aa409b804600fc01680c300aa026c83e8bdb08ae593c0979309256a2ee45c6835d06a20284089412f89be2f2c5da85270a8e5a6c3dc81df0f5a59e496e409b89be2f6c22b964f02ea09d47659193025e04c40388bb522aa43041c5913f218a0c1c34c96ea80ab00b426f803f00462f6c239809b00aa09d453092691d96464ca4580710aa6286c0d38b9f275243040508d3b036a351a02ac09b033e00b401f802317b6115cb278055173e2e8c9a0872706a24ad427a81551629015604d803f00462f6c22b964f02ea01545e58b9701424d04a0184f515ae3e4c939871b26d60a420aad2730dde043c3b4405588e6026c0cf805506a202843568154833f00b401f907d00462f6c22b964f17922f345d08ecb01420d4495a8b9506ba044e2218e2f1c4e378a04dc473005a137c01f907d00462f6cb2784c302262f345d0873d01422084b4d8ad50f721eec3de87ad0b92200c3cc928101be067c23c86a501362e5422188572b7e0e3450e409b89be026c8c9419f8702464c3b64113807e2f6cb278fcf168d03165d18115025e044c1ae8b2304ea43041a5817b1c5d030e22b9109007e41f45ed964f018603140a7cbb91f9e2eda062c03f20fa2f6c5a280c3007e2f6cb2780c5022f3f3c5d140c58186115c01684df0a8a13d47ea803f17b6593c35384c301423d6c76980df029e5634860935481873f5401f8082805b00fc83e8bdb08ae593c0ae8fd522123abc0168f0117962e7c4d8805506a202840728052805b03145ed803f02ba3f5422b910920fa008cb2780c3005a089c2a584f52d5500b60ae91091d5e02449bd96831b92589c13a8391005a1a9c08b821f033e22244d3419f82f62ae208bccfb0372067a061c24501860244b41962707261b7449c8578818735cca458e0d1a72030c70340c588ae00fc0ae827d06ee128c2a5403f88ae00fa02dd80f0179008e22b8023007f004413e8377074e43040f9402388ae00fc3408129044e024427a8022807f41f422b964f004e016c062803f01224dec1d48c8d046900fe22b803f0456108201fc4b720fa016c0628027022e0ea400381fb2912128c01f84570a9604fc0ae414f829e2e4a0bdc1b70886053e7e78b96805b2e545d0876d143a00b4745411788ae593c6468128818b053c0bd405b80b61624231845702ea0314102803b28ae045c11d90cb2c9508ee862818b285d081623184570165045e22b817509ba04a4302830e818b079c059c0c5022e338a02dc457012202cc02d8204846b008c115c4f5044f150cb508548840b4dacb7d41f3adb6108a0efce031e01034e0698320833f28442218a1282f7009cc078eee829f17fc2c181fc82831b0cc024129884a108c251944c822f045c9f68d34822304a40888363000e02ec1b8814305521d34138974d033d04460a0860d022202ec1b881430552164c13881f282830d8c0039253022202ec1b882a90286053c10a8140829f0cb40a141419b8a0a946af41399b5208246fc41359856323c6554117a7da0ed2088c1110e9a) (ReplayFast.packedGroup 6 0xcdc73a908c80eb006c55f800523762b5a032d779059a006a029c69b037201d436f403f8dee3a5a015c4e10e320e84148402180420c5418c830313ed008612e8a1b061227d200cd03b055a3a9a005cf41041e362a003c8430fe6028c2bb4005804e137437980b10016001400380110582092c1d2803f2fb6031cbd0400789ba1bcc00280b1050e00fc005802b00424ed432693850c9e0a448c183410282056c00380272fb61c8414f81772e061054032931900a60bf400c9779204e426405380e501ce1df45aa40e7814236f40af40658de61374005800501620a1c01093b500565f6c9c2864d0c9e0a440a0815b2e7205dc01f9183004e0f4420c8053004e382a029c34102ba04acbbc8018805702c426e800b000a0a1c0109183270a1bcc0158287000e0d540ae92dd256a0454b818d7a805713742a5939b08bd008637987310e660b24390400783d21c82002d385001602c437984dd004e14c408d813502b6001427984f70a4e460c9da80070d7a1b3414f80f125061c849c781c5028a0104c078ef90152060c1aa8f3902ba5e1c31c953f00ca3382003c00509ee4ed409a9385004e00ac01083532bb60dfc003865680431374379802b02260014293813502b613dc9da817b09e602c4013853100420514874805301cd044ea2b872081cf02cc29f9260814f2f6c5e28b21102a2e82029c41d0122302a010c4dd0de61c8401581db000a149c01580410152409c9c2813502b64a0c27b80270132460c288811b01620d041aa8f39014e008416280530265029e68995c2805704d400284f7031e4ed2002c135004e00140788135004e0014030811701164ed43998200800b13743798721270a164c00284dd0a8604d400580b1004e14c4173802b0baa0c5c14080a7028a010404680a8814f4e3c20883ce8057029c9c28593001613742a1813502b602c437980270e720d4c1c3855f062e44f49c7802b2195029e9c2800b0b261af401384dd023604d48768543000a0b2c053827905ce14c40b640a78aba1ccc18b92df01ce0514020815d05ae04fa002c13502b64e1400580b1004e11bca1090290b0a50940739739014e044c0c180051839063e01380f082b7009c8904135826a050626e86f31e624e1400580b10bf61ae41794135826a13740a090ed0de63cc408d800b0a621c8415c815b050205b6a2f946f02b9056e26e86f30e4202c49da919b2acd050605884f726564ed209ac4dd270a002ca1096852829046e00580b10de6137400882c102363cc4063411b80220e9401395c481e3029c0df40cd9022103a05bc99d0d620332053c6050bf2018200ccbdb15921fc455f400b80ae3ff405884dd004e05d40b8800b003217ec05340b1ac9e02e40138e2c813f0b7c9dd40978c0a1a3a03dc6ef069a4fcc9d8407987e230c461a83ef186501563378ac8805f0dac0b3402184d209b45d94005adde001405d8cba800b11ac03c80212cea001401d802f068a0cf402a8143064e3f2a02ac135016e02c460f82b3186d00be03c800528ae01541108c892d7259d41d6802e80ab0014a2b846f08d612ac24f80550b265a4202ad67508d62f6c6238eae800b0154008800480ab127c25483db01e20502002d67500f601e404b80fb00aa025c0a1967500f6567424f84a907b61624010807908de11ac36f85e7032a001404f82491a4d027ea888f4e812f127c25483db0b1205c4237846b09e6046cb3a807b2b3a025a03dc07b013e050624f84a907b61624b3a846f08d612b41b285e721be1b7c04b409f80f6127c25483db0b1205c4237846b09e6027c08dd7390dbe174c001409facea12b486f807b012f11ac6238bd1009101ee24f84a907b659d40788011023500be07d8011028611bc238833b053a1cdc03d8097013e17dc017411b804e12b486f816681e30d942f280f0816f04d462582b319a102c63068215026a31141598c96813f307c61b82ad1851025e6258cd1055a328203dccc918920ab464e402188d611c4b5884a9093e00841ed83d70d160d640f28011050d0086254849f28ae0ca40f183c107aa00440108c5b00f6059a010c03b03c606541e0850509e651b4197875b00f2141c1948219002212a424f945707aa05c42818471095601c40108097249e027c0478f430ef602c40198347003502c6235909717b624e204fc1e300f251b4197805480f7116414340559842318c62f83f500a901e6254849f00f20f6c2c4834f047232ea03cd80f02e23e8c11c8c3c80ab11ac62f8c6507a6310a024c40917b626aa01fc1e50e4100b616a8c95003500a613e834901625e4200dc1432b86004400d8029005a0c940c781910236001c2aa819f2d6900b60a1956a8053570c008980f2b86006c0088143038e050cae180110036072cac382b68037015400d803f2b8600440a1815b06d2603c014811702aa00b405c85870092001c00785ff002201e403d85db258e07f2014c01b2b86004402a814300520cf49bd95c300aa050c00d802900220cf401d980f06d2161a024c5ff033d00a60ad8011072a03fc2048361301e0da402b8145064e00b42c983450172001c01d80b3033e14fc2b281412ea1006e00d95c30022050c01482271b3d00a60a180550092006c01f95c30cfa0d7c01485352f9d01560a1905b007e52d2024c03f02860124a5a905a8093006cae180110286)))) (q (q (ReplayFast.packedGroup 6 0x5804395853101262bd48138605007201b403c8084812b0004036822104361e2a044c001047e005c32b872b0a6200a4005822101f6086c05d874f026a0232042c02900160004008814317b6286c17c8a1480f30004110821b002207b417581f680db00a400580010442036202ac0170c0a08fc00080fb0176015c0a9973e802f08fc395964900021dcc37e80290016088407d821b002203640ab868f002e56c450c4029800208fc00880bb004e058402a85dd01fe5dbc235852b00520d6c62e81a8805308fc295802880ab009c000801102c2050c5ed82891ca100a629881a90cae508200bc017211e423432f9016800300a4091800104fe04f2014c123066a00a201cc0bb00ae01fc0f5402980aa0db401481110016050c05d823f007201b43c6808880ab00a409e9389000100a6014823f017644bc14b834906de525c02a4029847e04b40a180bb08d614ac14b836f184e00a202ac1431bfe02ec05a80a48043050c05d8272802f424c80d865b0cd24072006c055004e005c0058249001a02740b08ef31f5e07440e78ec51e45005e02a8bdb01a6008400b925500bb009c0b1401782862f6c063805d063a005a02ec143004e2f6c063831d012a492c50a405597b6411c04280d30042045402a807900ba41cc1598e9f2e9241ac2bd8a1b03aa34bc0988f0e80bb0174b0c84d921fe379203ccbdb010a411c069802100aa3ddc15780791d3d015608a8cbb197a006c08d89e515a616ec83585f109c659c48b68f8700aa41ba042c0850a6651da042ccbb197a411c5ed8125000a1bcc56783c7060a0c6c0a389ad293e0454272805d22965f1a03ccf77197632f48238bdb01a601e409280210dfe045404290730562279456797c709be452a010c021154e27941888ad2810b411c0698cbb197a045437f9159235a40bc26f82a3012a2be203cc0d317b63c3c0988d2f03922a3450d406f812e0512023c0270a5204ba022c0191ffd00b6062802c8073002c05d9625047d00be0a191591f5d00360058143001a04f4091823f01f608b47d786f7001602ec02b814301fe177423584d71f2a1b1c29580470e3252ec0a087530ed60b3ca2f8292801b009c017400b847e002c086800c802f03ac50a400d80de002ca4f84e50176050c95c871b23161bc40069749046100360a180bb027e515c14c8dfe801713940a1800b001a1c6c8c5813f03ce5c02006c00d0246005a006c00b001a0dacb618084801b004400584e5028602ec088823f0e9a05e4072980f01e9002e006800b047d003606e81430176527c95c871b0de20794118400b8176009c36389d10016035406d8101008a00e48c4800d2786000403c8465025501e600586c7017603544e88101008a00e400693c32312009c081400d801a1bdc38a953a801703743a786c70e8e047c05d86c50e9a003402b828d0d4a037c0a180270e4646240af81e50bc6000403c845b086a0544005817303be3efc64f82a3194d01e629783e50a1e119403c80ad16aa040c98a4151a3120374013845b086a002c843821b02a1002e05d86090015057e8c480dd0e9e1b1c2728747023e1b143a6800d0176015c14680270e4212ac25882bb0a1e18241f2815f08b610d4005c017073a002a0afc0270d190376006816d047e05d40af871503ea011425c80dc82bf02ec38d85e700ae003411f85df05263d9c813938902ea009c84c815e82eb08fc0b686f101761bdc84e800d028601dc03980dd0e36079c6ed40dd8de612c425580bb00ae009c38a86c70e9e0a343a6810101aa4384347846501b905b611f911b09ca1c7424180bb1f2a409c84c84e50e3a02ec88d84831f2a4f0c013816d00e6044c23281010002040c06b812a82db446c9e1802702bf119408194a482a71afc3688278829b0afcb5941418282314204ec3c917b602744a7414198ce0aac62b413d821a08fa09ac46b2dc1036606c8135002204e601381630286456412c4135828600440138163033903660a197010022050c05d80270b0a04e40fc869d22221b7c06c813502ce3eba09cd11f0eb904d63a7955f09b22cb2072c13d022a2062063c0c71769023604680e5037903d607a8e52818f2f6c0a18027018d04ce5ed8bb48257050c01381631d29047e05d9027073208ca08dc01b157d00669ec811b04be0854103906f1fb6050c0889095023e01148028018823f085483780bb04be044484a8143040e3f6c0cb85572e9e40ec153905282374f6412f81391bbe02ec0a181111bfa046c0cb85572e9e37141538dd28237050c0229005040501d6218807481eb053410882131b9e0a8c0a9400b946e03d410b800a81eb362c6f7820d1b45024604880870369037606e803281cf14b4a9840e5812643e2063c93317790316b808142801b13940bf40038a521374013817f001a1ae400140a782e205d403040a386a203d2025c01b157e012c565843d159201d629180a11e2a461406f880726e1012e02b801b157e012c08f8ad31592112405180752a9612241c086a5014e219456393d1018a1eec9cf40a795a6006c55f85b3080e16ecb9a89e481471ba43758ad700ce2a9a03acac90142006c55f844901be0784940404b95aa134c293801b157e14b456484490142183c03a8453073e012c0518def01525e148ba40a388d65a5c8928fb30a1501d656a801b157e2b243078075080e) (ReplayFast.packedGroup 6 0x27e02b809f01f70044272800501eb059402e40f385fe01bc17a40f1a4c6191c321829081d700440a340e9802255ba073c01106a901ae022802f00d600c2000c001076101be000806e814f0004053406580020192072c0010c310386000837c81bb00048bf401f8002007a06dc001067d036600083aa806b000401a40d78002061a06ac0010751034e000832281a300042bd40cf8002170a063c001035d0316000837e817f000472340bd8002051205dc001022d02d6000961c816300040aa40af80021d5a056c00120c50296000875a813b0004838409980020382030c00100c1025e0008e9e812b000465c409380023f32048c0011bbd0236000906a811300048234085800240ba03cc0011c5901b6000905a80d7084c010405d80023c3a008c01100b7603c0008fe880b300046e5405589be04ea022c0011e0500e60008d2e805f00047ff4017800238b400b802f00020664be34017801a005c017c0011f360164b0990c101c1005e0008017008a02c43af8659004200bc02a868b1eee41c4697906b1e3e1f0c3e688270fd200e490381c280ab005c0228659004200047bb907120d217d412b849d1f9a08746ef40398bea00e201ec0010afa5ed49748cda805f00047bb8001009e005c017865900420154ac9907101c2377c2fa8e0125161154886803d2c710156000804f0332005c3af86590042015483385f50b3a40cc0708dd91c025ed420187c3104e190202ac017008a000432c802120e217d424e8ddf043a5f3a00bc001008a00bc010864b0d021a0c63e8f77002e41ac8348f9b037634bcbc0804f1c020382022c00101e200040488061040200bc08b96d11da242fc77540398b3a190201bc0011f3500c60008f76805f000401b80f1006e02c401780310072179422e800100c2022c77c94890c3100e63478037805e09141b680012f420912018c02f23de0004017803100c2022c32582010c0e5a04bb94031800200c412280610022192c86c8e59220d00c600082e32f4100be0008117017a0912014cb99173e2e2421b89a6804f16140bb4021800241ba00cc00120d1005e00097a1050602f200ac0010ea90036000805a8017000405e4009808a000600081a500ba0006000800d028602ec11f800900220484074874d06723c1c79682b31ca1002611f81231c221cdc0048d03001a35f4005822d017e3bca005c0fb1e52002468180011dc200340058ebf002a3cac0048d03001a35f4013954701823c7200ac2571d9e457479181cd0cb6185a006c0090002009c0968015001a048c11f823301f61cdc7708d031d7e3bcc9f88f291e3e15f43e6878721623844334865f0cd63c8c795948d1e3900560918238801f44443ae400d825a0172004c00f001203440068143033a003400781390013002400780148013050c0069701001232bc0104009801e00a419d800d0012005c1198c8302865c0407d80370e9e1d1c00c4029801a050cb8082af189a008611f874702860034b80801701f6002411980370e9e006604680a8802f003c09140158942039a006c009000202ec11c83c128aa00c40048239017651541e08371001a515c00081430566006400b801504123f5a00bc0bb001251541e0823906e2003c0a18e7f002e0cb200cc143001208e405d945507820dc400682b3054e003c753903b002f0fec06b980b016900560a18009047202eca2a83c106e2003415982a7069e15542a9800f0002015c10486691ce23eec1fd80d730160534b9f82d3006500260078009000202ec6d48dd3002a0f0401d94571b7609346cb81d92bb637f438d801901a604c46be40158012374c0a180bb1b220abc1518d5f1b8a035cbf98d7c801f002400080bb028600440968dd3001e364415882af054637f46af931d01ae4442007c12d00220f0401d8016801b00047ee90950412407a005c00101e6003a004c0090022002c0a1800d0eba034412c400d801208a4006800b005d003600480110016050cb8080d1033900260058001013201ac0a1800903620034b80820b01a23afa004c09900160004079806b001207740a180bb002a0dac0d0874d2e02376c8f480d7019e5f02004c0ab00120682007c0fb037900360008f4502863f741588fc28017003c1e0803b0176002c0ca800d0aa6545c093400d801602641e0803b002e00440a180bb01a20034010400f800202ec01d800b2bb63f741e08099002e00440a18ee101a239c41598020801702641e0803b002e00440008143004200a477080d11ce20acc1528fdd1f760044068802702ce002c09b807721fe003ca0340298782026401d8017005208a4779401781760cf400b4029849a081c0ec82291d9d008600080bb1fea3f0c10380fb037a00ec01081950aa60934a8b8f98804307640574019828635446af40178002006480d816f1b75003e295979c800300a400580010022020c5ed80bb001e049428c8001047e004401482210286009c17c9229167a20c43d6814b01be1224a77925d0799003e00780210aa6015403680010442086c00b878b0109005e007806d0002088410d81ec801f00842a980550aae01b411f80170e5602ec84f8657001e4bdc81381ab29061bfc03c82fa804301b411f80170c0a1cac29880bb0072580432b800f01262bd48138021290601e49894021811200041108095004202ec11f80170cae)) (q (ReplayFast.packedGroup 6 0x1a24341808d007200dc010809d009a166c00b824503e200c424c82571082211404987cf0f1e05ac01282db012e021415f829680630eb43d080dc802f00842b9859b0072025432c80ab007a0ee41d7804f0062005ca9a861703660c34170807b01fd013e10c8257012500f6055849904ae210c04987c5043a045c01e8030808700dc340809d00f20174047825b00d900061ec8001020100ee406842d290e4c5c9d184048057178493186f309c21b9c07886cd0056157418b4011933a004416c86d5023500b60e98b74804f2f6c07e402397b6049a006c00d020200ec016802708ae008c26d839f2f0a208a006cbdb075a010c08e803b010200b4013800d2fde091405d4043875a00ec016802708ae010c006804f218e008e0118098809f01cc12280d480870eb4bf7808101fa02ec22180428077008c01d4043a10e091201dc457261200b4013809908ae00ec9e58043073e16d2020c111020100eeb2e8101005a009c0308039001a0914088400d805a009c006402d8082115c016852727520164080803b009e091404f80690071013e05581e50001010601d804108ae009c0598d11017900ee01684f508ae013c21083a70075013e027803b80760164013845700fa079c0f1869480b301040168527275213d40138457073e136c9aa859507aa1a0402c4041805a149c9d484f500824d54819965c8083115c0208027301e431c11783c48083010422b980f015208bc04380e48023004405b404b8022012a061c0110185054e008954082a30044ae1414d80220562085c0110215004e0088012829700447b44149802238120a3c0112a7d05160088520828700442744141802253ba09fc0111fcd04f600895a48277004495341398022244209bc011142d04d6008891681570044055413380222262098c011164504be00888d6825b00445d1412b80222e62094c0111629049e0088bae824b00444d4412380222c5a090c011174d047e0088bb8822700445d840ff8022287a07ec011134d03ce00889ac81c300444c240d9802226d2068c0111605033e0088b38817f00444c840b580222382058c011159d02be0088bc2813700445d9407180222f02037c011168d01960088b4480bf00445a0402d8022019492087a1020200b422b805f0156078c000405f80ca490422b8245098204042a184df00bd01960168457004e1a52016c45726824904016806507ce01bc0f381e50db602ca037c5890bde592c2d1842480cb115c99f842080b3527405e403f80220572016c023005a490422b8027017a07942a184df0102004404d8038805b0104a6c402788ae00fc984806f005a19e4c008101071e009a016c03f0cf2115c27a841f074e14a402c9801261201c4016813126c500b60f38065005901c622b803f0cf204a481984f5083e0e9cc00868700fa00ec01180b080cb178c0f390f700c901be22b803f0a8619e426f98012612040402fc0111f963da4afb953e80b3152c2a484a321e100fe22b803f04ea0404984838f0001011641681ef013d00fe0228059047a00fa02cd80f0319011622b8045048e06349848a6100b2017c3e58081048a1a4c32b80b080bf115c26f885d0a8604c427a802d00ca3e4c0bb4059808a063422b930914c2593c296817128da1a4c32482ef08de016442e80cf224e5ab437886fb0e060344041405980764e0c067404588ae011402c817128da00ec34985f90c9209ec03781fc80b3011402c867d0bf2017c058405988ae0162022c4570b1e011402cc1290d26453c02c40458b1e19f4022406f82e20464070872d0a520b94057405f83fa0cd408c403f88ae4c24530980f0232091c11b86930c92017c42e90c701b24524b31811304f2019401f8295298d017e22b930914c25fba023c0910072030400c4003808e03d400880030232005436380fd008e03fc00d92c7016a020404d8bdb0be6042c67740038232091407e8057002a081410f85e30d2a1b14079800323961172023c047023203f4037801500360cbc02f971b00e1017e08c801501fa0cbc05f4047802201bc2728119002a1b1c36280fd00ae173404f80470fea58644e881a700bd02fe08c80150d8e03f40c58b610232005407e800f003501c603880bf24ba1d7205fc2c3258202fa037c0fd00ae04642f182f7048a01ba08bc01101560862066c01121a5028e0c186de80ff14643c0407581465a6c93d84ed0f7a125c0664055877e4d3a014c01100520e248b080050202015403a8b9f1e4e2c5437f8fdf01ee01fa014c0112c9e0404014815d1676004426f931b000a045c0998b551e4e1fac78a92e11631045e008811716710156008964f167500a6008964f020200a45cc8ba501420e0c78b93cb1af900a6008931b000a04040148bb5022e2e7a014c10107364c6c793843700521fac7c48f15022e018c08280df00aa0122014c0112c9e00140808029162a493437f817c822f02848c28383100e4332089c1f5026200b2088c069013d020e0088082821b00441ab410197b60402081c011071104060088b3681f700440ff401f8536007a04fc0110c7100d60088162804f02b401c83b30031007e04f805701f61bcc0028531003605247c186470c86472c9dd871d0bc619e40138301020203fc3ae801f0069040638e8027058e04043ae94eb01750406008974902261fd207ac01101e9) (q (ReplayFast.packedGroup 6 0xb40068ebb00061d7c0038009022a002c00286f7000200cc0288ea1020220bc89f90a703e62d52006c00f0202131c00a80070012045400280130022003c006800317b6020c757810b2671005606f93e0802700d48e94011800a003c08084c727c2037c00381410011003e011800b000e002408a84e30dfe4b9c002803518d1003601180090016001c006971d0031003600580070dfe4c040a9800900ce020c7e585cb02a248a4418882f000e1bfc9a492ff001e005a004c009000a03a2004d817028d00160048bdb000a009c006872b00be033c0a687f0801b2f6c0378007000a0024013803301da4f040d18082800b0044005800d000614945ed805f237601bc0028083019e0284224860f28f61e549c3803102850046005800d17b602fc02f88ed019d002e06680098042052c00f80090022005400180830a66100c0038bdb04a6006c00581010142004c7e9842b0186047c07b92d2802b000c0b4803280230024001801f0106052c5ed800b020200a473381528017052c2188403017238d422c80090006052c5ed816900bd002600f80830296002404f800b02b60094306863d085e099c2dd867110a62034ad5400b8012027c00f80830296100c00880330016099c2dd87128023002404f814b258e028413280108013016c00f80070012009401992c702320d0c12280d7003a0054053872d0526060c0c285d100a61b7c3b096090d1e02f42ee8656804b14a402d80db02a5008e5ed806e803f00140a5800701420024019925b013e09948d880118862010408080cb25464d3a004cf0d0295001e5ed8009000e100c00f8023002200a400282f108b2020c05c814f02522d54087922f0dd61f7c23384c30f76027c3c2807727c500460038403003e008c05c810d17b600941a5922f0f7a2044015812d0c7e0044a7c402b88624d3c717845902010096003801f00462f6c09481310a460f8c31f8011092a5a6a011c0070043100c01a9686803f00840a940078042054c012810117b6009c00f802b005e048c011950d1d7613240038002805700245ed810d005603ac0988ebb00060004016d03f010500ae934809f0fbe066c1a5808324d20e7c22a85e107ba00d4a8a8ec8803f009c0128101003e0024934809f03020f9c2819137050a020c85f84e317b61f7c09780eb2ed6041497386f905a237ea00fc02700122f6c01781230272007c91791d10105009e00680cc804b00840128027005600cc00680228057009c1d6802117b600a402f4027804a00240108bdb004e00ac26684c7010604d400f8b74805703a45ed923301a1009e5ed80710262131c9194025804a03a428c8f46804b2f6c010875f00660034095844317b600843af8033001a04ac0508123069a004405c810d245e53e46a196510f7a0944c078a0504be09943cc8e1b013e0324111903c8027028402a40118e4a1c9c001805b0685002601080090022001426e8033001a040c09d85290006004c5ed80250262048c31f8074804b2f6c1a591f72eae047a009c011001213740108005006604ec2948003020600345ed80e101b2009c092804906961c9c4414011801200845ed80110006004c4ce80e101e604cc1a591f7245e50c406c9105009220bc07197130201004e001802117b6605c5ba813501d647dc376922f00e2006c3dd801323fa04dc01580f902010046000815280132f6c01680090072020c5ed810f245e5dac3dd80f323fa00949a98100801300b4294805b010600845ed8009161603841a180db020e1c94a8e813d216a04c2004c02d00b6020c010922f06961eec901926d013e002408c8343003a005439680d70206028a004c0830066002400883ba805b020c0108bdb000600dc585899d021e48bc8d2976b0f7600b404d4037807e00dc0069686806f2f6c01b803981c2605c07540378006020c5ed86eb021e0d2c91787df2ed61ee43dd809f01e605143d68829240613441f590bd283e4abc174801b00c609140c185b303320112018c52717b653c4354804a8043039c09f824f004100965ed84d1295a4e4c44780df02261f5c058402182923d74074401989ca07ea00bcbdb00b61cac06785c9220a02d428f922f007603440668115053e06240c980ef014a49ac080400f8c6e2f6c05a86d30d820a7c066843900fd002e76c803280132c2c4ce830b062602ba003c0010105000e5ed8064800300240008003002e001c364800b018a4f9c04f808b291236ba005c0090002005c00386c900ae178c102869501a611743ee80f48013000400180070d92006c363822f0faa53ac0074001802e001c3648009301e002c1948000801301ac1b88008802f001c30e86c900ae0bdc07a4007802a0464c0780152886005408c806b018e089438d4001802e0094003803d0d121a1c0004007807a005c0218001004a1a0c01080370072006401880ad011a024404e80070931010e01281e5015500de01281d70155005ec078025015600dc01e800b035a075c00b8088806f00dc01ec0fb004900de01b80250d12011a01bc025006e00f434486871a2d00f6120837306660cc418f40378b1a0e8c1cf94a700f100be5ed8120804b09840174019811a00e40e08036802f010c00b808d007200dc00c80c1076e013402e80790122023c043806d02121f443e9878f0fd200949ed809700420e6411b40178086) (ReplayFast.packedGroup 0 0x280e9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34207 : (runProg 6 (evenMask 217) (s34207,get4 s34207 0) p34207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h15 h16 h23 h29 h30 h64 h72 h78 h79 h87 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u15 (R u14 Z622 14) 15) 45)
  have good : Claims4 f s34207 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,Z7663,(R u1 Z9 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5365 u29 29) u93 93) u102 102),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1969,(R Z5835 u102 102),Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R (R Z7053 u7 7) u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3881,Z7833,(R Z192 u72 72)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5463 u29 29) u93 93),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2200,Z6336,Z2200,Z2200⟩,⟨Z2873,(R Z7238 u92 92),Z2873,Z2873⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4548 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,Z5651,Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z6777 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3045 107),(R (R Z7356 u16 16) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z906,Z4990,Z906,Z906⟩,⟨Z1731,(R (R Z5749 u29 29) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z6934,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3324,Z7484,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R (R Z7688 u30 30) u92 92),(R u65 Z34 65)⟩,⟨Z1126,(R Z5382 u102 102),Z1126,Z1126⟩,⟨Z2044,(R Z6038 u16 16),Z2044,Z2044⟩,⟨Z2769,(R Z7110 u7 7),Z2769,Z2769⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R (R Z4270 u29 29) u93 93),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1307,Z5507,Z1307,Z1307⟩,⟨(R u107 Z2227 107),Z6518,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),Z7268,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4582,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,Z5670,Z1430,Z1430⟩,⟨(R u45 Z2337 45),(R (R Z6839 u30 30) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7389 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z982,(R (R Z5010 u29 29) u93 93),Z982,Z982⟩,⟨(R u107 Z1818 107),(R Z5766 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2603 113),Z6963,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3418,(R Z7568 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R (R Z7735 u30 30) u92 92),(R u65 Z67 65)⟩,⟨Z1142,Z5412,Z1142,Z1142⟩,⟨Z2061,(R (R (R Z6168 u7 7) u64 64) u128 128),Z2061,Z2061⟩,⟨Z2808,(R Z7176 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z366 8),Z4432,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1342,(R (R Z5605 u29 29) u93 93),Z1342,Z1342⟩,⟨(R u43 Z2244 43),(R (R Z6626 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2979,(R Z7307 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R Z616 u92 92),Z4708,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1572,(R (R Z5713 u29 29) u93 93),Z1572,Z1572⟩,⟨Z2479,(R (R Z6892 u7 7) u30 30),Z2479,Z2479⟩,⟨(R Z3183 u30 30),Z7417,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z999,(R Z5029 u102 102),Z999,Z999⟩,⟨Z1863,Z5782,Z1863,Z1863⟩,⟨Z2649,Z6986,Z2649,Z2649⟩,⟨Z3467,(R Z7595 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R Z7778 u30 30),Z139⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5445,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6270 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2846,Z7207,Z2846,Z2846⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4514 u29 29) u93 93),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1368,Z5624,Z1368,Z1368⟩,⟨(R u107 Z2276 107),(R (R Z6732 u7 7) u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2997,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R (R Z4955 u29 29) u93 93),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1625,(R (R Z5732 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z6917 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7443 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z1025,(R (R Z5316 u29 29) u93 93),Z1025,Z1025⟩,⟨Z1890,Z5807,Z1890,Z1890⟩,⟨Z2671,Z7009,Z2671,Z2671⟩,⟨Z3578,(R Z7634 u30 30),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7673,(R u65 Z21 65)⟩,⟨Z1099,(R (R Z5369 u29 29) u93 93),Z1099,Z1099⟩,⟨(R (R Z2018 u7 7) u47 47),Z5858,(R (R Z2018 u7 7) u47 47),(R (R Z2018 u7 7) u47 47)⟩,⟨(R u113 Z2726 113),(R (R (R Z7058 u7 7) u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R (R Z7842 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R Z1253 u72 72),(R Z5484 u102 102),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2204,(R (R Z6446 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2882,(R (R Z7247 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4552 u29 29) u93 93),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1417,(R (R Z5658 u29 29) u93 93),Z1417,Z1417⟩,⟨(R u109 Z2325 109),Z6788,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3067,(R (R Z7365 u16 16) u30 30),Z3067,Z3067⟩⟩,⟨⟨Z924,Z4997,Z924,Z924⟩,⟨Z1756,(R Z5753 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6938,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,(R Z7502 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u1 Z38 1)⟩,⟨Z1130,(R Z5393 u102 102),Z1130,Z1130⟩,⟨Z2049,Z6058,Z2049,Z2049⟩,⟨Z2778,(R (R (R (R Z7136 u7 7) u64 64) u92 92) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4308,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1315,(R Z5590 u102 102),Z1315,Z1315⟩,⟨(R u107 Z2232 107),(R Z6552 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2959,(R (R Z7292 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z591 u16 16),(R Z4592 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1435,(R Z5682 u102 102),Z1435,Z1435⟩,⟨(R u109 Z2358 109),(R Z6850 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3113 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z986,Z5014,Z986,Z986⟩,⟨(R u107 Z1830 107),Z5770,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2613 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3437,Z7576,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R Z7744 u92 92),(R u65 Z71 65)⟩,⟨Z1146,Z5417,Z1146,Z1146⟩,⟨(R u8 Z2065 8),Z6206,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,(R Z7180 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z4460,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1352,(R Z5609 u102 102),Z1352,Z1352⟩,⟨(R u43 Z2248 43),Z6646,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2985,(R Z7312 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4939,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u15 Z1582 15),(R (R Z5719 u29 29) u93 93),(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R Z2485 u128 128),(R (R (R Z6900 u7 7) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3193,(R Z7424 u92 92),Z3193,Z3193⟩⟩,⟨⟨Z1003,(R Z5035 u102 102),Z1003,Z1003⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨Z2653,(R Z6993 u92 92),Z2653,Z2653⟩,⟨Z3493,(R Z7601 u30 30),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3861,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5451,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2853,(R Z7218 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u14 Z477 14),(R (R (R Z4524 u29 29) u93 93) u102 102),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1385,(R Z5629 u102 102),Z1385,Z1385⟩,⟨(R u45 Z2300 45),(R Z6748 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3005 43),(R Z7337 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,(R (R Z5737 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R Z6921 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3237 u47 47),(R Z7449 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z1034,(R Z5344 u102 102),Z1034,Z1034⟩,⟨(R Z1939 u102 102),(R Z5818 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2675,(R (R Z7015 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3613,(R (R Z7642 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7678,(R u65 Z25 65)⟩,⟨Z1107,Z5373,Z1107,Z1107⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨Z2749,(R (R (R (R Z7067 u7 7) u16 16) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z232 65),Z4070,(R (R Z7848 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1278,Z5491,Z1278,Z1278⟩,⟨(R u43 Z2213 43),(R Z6456 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2890 u128 128),(R Z7255 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4562,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1422,(R (R Z5662 u29 29) u93 93),Z1422,Z1422⟩,⟨Z2329,Z6798,Z2329,Z2329⟩,⟨(R Z3077 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z931,(R (R Z5002 u29 29) u93 93),Z931,Z931⟩,⟨(R Z1779 u102 102),Z5757,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R Z7513 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z7706,(R u1 Z43 1)⟩,⟨Z1134,Z5399,Z1134,Z1134⟩,⟨(R u8 Z2053 8),Z6074,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2784 u102 102),(R Z7150 u7 7),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4340 u102 102),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1322,Z5597,Z1322,Z1322⟩,⟨(R u107 Z2236 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,(R Z7296 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z602,(R Z4636 u102 102),Z602,Z602⟩,⟨Z1556,Z5701,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3143 109),Z7400,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z991,Z5018,Z991,Z991⟩,⟨Z1849,Z5774,Z1849,Z1849⟩,⟨Z2626,Z6974,Z2626,Z2626⟩,⟨Z3455,Z7580,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R Z7764 u92 92),(R u65 Z116 65)⟩,⟨(R u23 Z1152 23),(R Z5435 u102 102),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u8 Z2069 8),(R Z6236 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2835 u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4469 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1356 u92 92),Z5613,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2252 43),Z6694,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2989,(R Z7320 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R Z4944 u102 102),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u23 (R u15 Z1592 15) 23),(R (R Z5723 u29 29) u93 93),(R u23 (R u15 Z1592 15) 23),(R u23 (R u15 Z1592 15) 23)⟩,⟨(R u49 Z2505 49),Z6905,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3204,Z7430,Z3204,Z3204⟩⟩,⟨⟨Z1007,Z5046,Z1007,Z1007⟩,⟨Z1880,(R Z5791 u102 102),Z1880,Z1880⟩,⟨Z2661,(R Z6999 u92 92),Z2661,Z2661⟩,⟨Z3505,(R (R Z7611 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z176,Z3868,(R (R (R Z7795 u30 30) u64 64) u128 128),Z176⟩,⟨(R u8 Z1215 8),(R (R Z5455 u29 29) u93 93),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6304,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2863,(R (R Z7226 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z489,(R (R Z4534 u29 29) u93 93),Z489,Z489⟩,⟨Z1400,Z5635,Z1400,Z1400⟩,⟨(R u109 Z2313 109),(R Z6764 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3028 107),(R Z7341 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4980 u29 29) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5741 u29 29) u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2522,(R Z6925 u16 16),Z2522,Z2522⟩,⟨Z3255,(R Z7455 u30 30),Z3255,Z3255⟩⟩,⟨⟨(R Z1039 u92 92),Z5351,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1956,(R Z5822 u102 102),Z1956,Z1956⟩,⟨Z2679,(R (R Z7026 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3632,(R Z7648 u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,Z7682,(R u65 Z29 65)⟩,⟨Z1122,Z5378,Z1122,Z1122⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,⟨Z2757,(R (R Z7098 u7 7) u30 30),Z2757,Z2757⟩⟩,⟨⟨Z247,Z4082,Z247,Z247⟩,⟨(R Z1302 u93 93),Z5500,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2223 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2921 113),(R Z7260 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4572,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1426,Z5666,Z1426,Z1426⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6820 u30 30),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3099 u128 128),(R Z7384 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z936,(R (R Z5006 u29 29) u93 93),Z936,Z936⟩,⟨Z1784,(R Z5761 u102 102),Z1784,Z1784⟩,⟨(R u49 Z2576 49),Z6959,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7728,(R u65 Z63 65)⟩,⟨Z1138,Z5408,Z1138,Z1138⟩,⟨Z2057,(R (R Z6100 u64 64) u128 128),Z2057,Z2057⟩,⟨Z2795,(R (R (R Z7171 u7 7) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4422,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1338,(R (R Z5601 u29 29) u93 93),Z1338,Z1338⟩,⟨(R u107 Z2240 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R Z7301 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R Z612 u92 92),Z4684,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R (R Z5709 u29 29) u93 93) u102 102),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6885 u7 7) u16 16),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R Z3179 u64 64),Z7411,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z995,Z5022,Z995,Z995⟩,⟨Z1857,Z5778,Z1857,Z1857⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,⟨Z3462,Z7586,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R Z7774 u30 30),(R u65 Z126 65)⟩,⟨(R u23 Z1163 23),Z5439,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2092,(R (R Z6254 u16 16) u92 92),Z2092,Z2092⟩,⟨Z2840,(R Z7193 u30 30),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4476,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,(R Z5617 u102 102),Z1361,Z1361⟩,⟨(R u107 Z2272 107),(R Z6715 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2993,(R Z7325 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4950,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R (R Z5728 u29 29) u93 93) u102 102),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u113 Z2509 113),Z6909,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3208 u128 128),(R Z7435 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1018,Z5053,Z1018,Z1018⟩,⟨Z1886,(R Z5795 u102 102),Z1886,Z1886⟩,⟨Z2666,(R Z7003 u30 30),Z2666,Z2666⟩,⟨Z3560,Z7628,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3876,(R (R Z7816 u64 64) u128 128),(R Z188 u72 72)⟩,⟨Z1238,(R (R Z5459 u29 29) u93 93),Z1238,Z1238⟩,⟨Z2176,Z6326,Z2176,Z2176⟩,⟨Z2867,Z7230,Z2867,Z2867⟩⟩,⟨⟨Z505,(R (R Z4540 u29 29) u93 93),Z505,Z505⟩,⟨(R Z1408 u92 92),Z5644,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3037 107),(R Z7349 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z883,Z4984,Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5745 u29 29) u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6929 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3262 u128 128),Z7464,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5361,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1965,(R Z5831 u102 102),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3639,(R Z7655 u30 30),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,Z7665,(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5366 u29 29) u93 93),Z1095,Z1095⟩,⟨Z1996,Z5843,Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R Z7054 u7 7) u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3882,Z7834,(R Z193 u72 72)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5478,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2201,(R (R Z6346 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2876,Z7240,Z2876,Z2876⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4549 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1414,(R (R Z5653 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3047,(R (R Z7358 u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨Z920,(R (R Z4991 u29 29) u93 93),Z920,Z920⟩,⟨Z1742,(R (R Z5750 u29 29) u93 93),Z1742,Z1742⟩,⟨(R u113 Z2549 113),Z6935,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3326,(R (R Z7485 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7689 u92 92),Z35⟩,⟨Z1127,Z5388,Z1127,Z1127⟩,⟨Z2046,(R Z6040 u16 16),Z2046,Z2046⟩,⟨Z2771,(R Z7112 u7 7),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4272 u29 29) u93 93),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1309,Z5508,Z1309,Z1309⟩,⟨(R u107 Z2228 107),Z6520,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R (R Z7271 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),Z4584,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1431,Z5671,Z1431,Z1431⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6843 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5011 u29 29) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5767 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2604 113),Z6965,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3432,(R Z7569 u30 30),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7736 u30 30) u92 92),(R u65 Z68 65)⟩,⟨Z1143,Z5414,Z1143,Z1143⟩,⟨(R u8 Z2062 8),(R Z6170 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2815,(R Z7177 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z369 8),Z4448,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1343,(R (R Z5606 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u43 Z2245 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2982,(R Z7308 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R Z617 u92 92),Z4712,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u15 Z1578 15),(R (R Z5714 u29 29) u93 93),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R Z2482 u128 128),(R Z6893 u7 7),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7419,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z1000,(R Z5032 u102 102),Z1000,Z1000⟩,⟨Z1864,Z5783,Z1864,Z1864⟩,⟨Z2650,Z6988,Z2650,Z2650⟩,⟨Z3488,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R (R (R Z7781 u30 30) u64 64) u128 128),Z141⟩,⟨(R u23 Z1205 23),(R Z5446 u102 102),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R Z2100 u72 72),(R Z6278 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2847,Z7215,Z2847,Z2847⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4516 u29 29) u93 93),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1371,(R Z5625 u102 102),Z1371,Z1371⟩,⟨(R u107 Z2277 107),(R Z6736 u7 7),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2998,(R Z7332 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u79 79),Z4957,(R (R (R Z827 u72 72) u78 78) u79 79),(R (R (R Z827 u72 72) u78 78) u79 79)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5733 u29 29) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6918 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7444 u30 30) u92 92),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z1027,(R (R Z5341 u29 29) u93 93),Z1027,Z1027⟩,⟨(R u45 Z1892 45),Z5812,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,Z7010,Z2672,Z2672⟩,⟨Z3581,Z7635,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7674,(R u65 Z22 65)⟩,⟨Z1101,(R (R Z5370 u29 29) u93 93),Z1101,Z1101⟩,⟨(R (R Z2020 u7 7) u47 47),Z5860,(R (R Z2020 u7 7) u47 47),(R (R Z2020 u7 7) u47 47)⟩,⟨Z2731,(R (R (R Z7059 u7 7) u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z3886,Z7843,(R u65 Z226 65)⟩,⟨Z1254,(R Z5485 u102 102),Z1254,Z1254⟩,⟨Z2205,(R (R Z6448 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2885,(R (R Z7248 u30 30) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4556,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1419,(R (R Z5659 u29 29) u93 93),Z1419,Z1419⟩,⟨(R u109 Z2326 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3073 u64 64),(R (R Z7366 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z926,Z4999,Z926,Z926⟩,⟨Z1771,Z5754,Z1771,Z1771⟩,⟨(R u113 Z2553 113),Z6940,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3351,Z7507,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7697 u30 30),(R u1 Z39 1)⟩,⟨Z1131,(R Z5394 u102 102),Z1131,Z1131⟩,⟨Z2050,(R Z6062 u92 92),Z2050,Z2050⟩,⟨(R Z2781 u102 102),(R (R Z7139 u7 7) u30 30),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4326 u29 29) u93 93),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1316,Z5593,Z1316,Z1316⟩,⟨(R u107 Z2233 107),(R Z6554 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,(R Z7293 u16 16),Z2962,Z2962⟩⟩,⟨⟨Z592,Z4618,Z592,Z592⟩,⟨Z1436,(R Z5685 u102 102),Z1436,Z1436⟩,⟨(R u109 Z2361 109),(R Z6851 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z988 u87 87),Z5015,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1833,Z5771,Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6971,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3451,(R (R Z7577 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3813,(R (R (R Z7747 u64 64) u92 92) u128 128),Z87⟩,⟨Z1147,Z5431,Z1147,Z1147⟩,⟨Z2066,Z6218,Z2066,Z2066⟩,⟨Z2821,(R Z7183 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u8 (R Z376 u7 7) 8),Z4464,(R u8 (R Z376 u7 7) 8),(R u8 (R Z376 u7 7) 8)⟩,⟨Z1353,Z5610,Z1353,Z1353⟩,⟨(R u43 Z2249 43),Z6658,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2986,(R Z7316 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),Z4940,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 (R u15 Z1589 15) 23),(R (R Z5720 u29 29) u93 93),(R u23 (R u15 Z1589 15) 23),(R u23 (R u15 Z1589 15) 23)⟩,⟨(R Z2486 u128 128),(R Z6901 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3201,(R Z7425 u30 30),Z3201,Z3201⟩⟩,⟨⟨Z1004,Z5038,Z1004,Z1004⟩,⟨Z1875,Z5787,Z1875,Z1875⟩,⟨Z2654,(R Z6995 u92 92),Z2654,Z2654⟩,⟨Z3495,(R Z7603 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z161,Z3862,(R (R (R Z7790 u30 30) u64 64) u128 128),Z161⟩,⟨(R u23 Z1210 23),Z5452,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,Z7219,Z2856,Z2856⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4526 u29 29) u93 93),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1397,(R Z5630 u102 102),Z1397,Z1397⟩,⟨(R u45 Z2306 45),(R Z6754 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3009 43),(R Z7338 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4963,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1665,(R (R Z5738 u29 29) u93 93),Z1665,Z1665⟩,⟨(R u113 Z2518 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3248,(R Z7451 u92 92),Z3248,Z3248⟩⟩,⟨⟨(R Z1036 u92 92),Z5347,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1949,(R Z5819 u102 102),Z1949,Z1949⟩,⟨Z2676,Z7018,Z2676,Z2676⟩,⟨Z3614,(R (R Z7643 u30 30) u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,Z7679,(R u65 Z26 65)⟩,⟨Z1108,(R Z5374 u102 102),Z1108,Z1108⟩,⟨Z2026,Z5866,Z2026,Z2026⟩,⟨Z2750,(R (R Z7086 u7 7) u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z4076,(R (R Z7850 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1283,Z5492,Z1283,Z1283⟩,⟨(R u43 Z2214 43),(R Z6458 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2891 u128 128),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4566,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,Z5663,Z1423,Z1423⟩,⟨(R u45 Z2330 45),Z6801,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R Z7377 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z932,(R (R Z5003 u29 29) u93 93),Z932,Z932⟩,⟨(R Z1780 u102 102),Z5758,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6949 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,Z7516,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z7707,(R u1 Z44 1)⟩,⟨Z1135,Z5401,Z1135,Z1135⟩,⟨Z2054,Z6078,Z2054,Z2054⟩,⟨(R Z2785 u102 102),(R (R (R Z7151 u7 7) u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4354,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1323,(R (R Z5598 u29 29) u93 93),Z1323,Z1323⟩,⟨(R u107 Z2237 107),(R Z6574 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2970,(R (R Z7297 u16 16) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z604,(R Z4644 u102 102),Z604,Z604⟩,⟨Z1558,Z5705,Z1558,Z1558⟩,⟨Z2435,Z6863,Z2435,Z2435⟩,⟨(R u109 Z3145 109),(R Z7401 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z992,Z5019,Z992,Z992⟩,⟨Z1850,Z5775,Z1850,Z1850⟩,⟨Z2628,Z6975,Z2628,Z2628⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨(R u23 Z1155 23),Z5436,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2080,(R Z6246 u16 16),Z2080,Z2080⟩,⟨(R Z2836 u87 87),Z7190,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4470 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1357 u92 92),Z5614,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2269 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2990,(R Z7321 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4947,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1605,(R (R Z5724 u29 29) u93 93),Z1605,Z1605⟩,⟨(R u113 Z2506 113),Z6906,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3205 u128 128),Z7432,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1008,Z5047,Z1008,Z1008⟩,⟨Z1882,(R Z5792 u102 102),Z1882,Z1882⟩,⟨Z2662,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2662,Z2662⟩,⟨Z3506,(R (R Z7617 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z181,Z3873,(R (R (R Z7796 u30 30) u64 64) u128 128),Z181⟩,⟨(R u8 Z1217 8),(R (R (R Z5456 u29 29) u93 93) u102 102),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2155,(R Z6312 u92 92),Z2155,Z2155⟩,⟨(R Z2864 u64 64),Z7227,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z499,(R (R Z4536 u29 29) u93 93),Z499,Z499⟩,⟨Z1403,Z5636,Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R Z6765 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4981,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5742 u29 29) u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),(R Z6926 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3258 u128 128),(R Z7457 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z5352 u29 29) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1959,(R Z5825 u102 102),Z1959,Z1959⟩,⟨Z2680,Z7027,Z2680,Z2680⟩,⟨Z3633,(R Z7650 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R (R Z7684 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1123,Z5379,Z1123,Z1123⟩,⟨Z2038,Z5872,Z2038,Z2038⟩,⟨Z2759,(R Z7099 u7 7),Z2759,Z2759⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4084,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1304,Z5502,Z1304,Z1304⟩,⟨(R u43 Z2224 43),(R (R Z6492 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R Z7261 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4574,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1427,Z5667,Z1427,Z1427⟩,⟨(R u45 Z2334 45),Z6824,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7386 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z5007 u29 29) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z1789 43),(R Z5763 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6960,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3397,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R (R Z7729 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1139,Z5409,Z1139,Z1139⟩,⟨(R u8 Z2058 8),(R (R Z6108 u7 7) u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u23 Z2796 23),(R Z7173 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4424,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1339,(R (R Z5602 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u107 Z2241 107),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2975,(R Z7303 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z613,Z4688,Z613,Z613⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5710 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6886 u7 7),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7412,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z996,Z5025,Z996,Z996⟩,⟨Z1858,Z5779,Z1858,Z1858⟩,⟨Z2646,(R (R Z6981 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3463,(R (R Z7587 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u23 Z1166 23),Z5440,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2096 u102 102),(R (R Z6258 u16 16) u30 30),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2841,Z7200,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z449 65),Z4496,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,Z5620,Z1362,Z1362⟩,⟨(R u107 Z2273 107),(R Z6722 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2994,(R Z7327 u16 16),Z2994,Z2994⟩⟩,⟨⟨Z822,Z4951,Z822,Z822⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z5729 u29 29) u93 93) u102 102),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2510 113),Z6913,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3209,Z7436,Z3209,Z3209⟩⟩,⟨⟨Z1019,Z5054,Z1019,Z1019⟩,⟨Z1887,Z5798,Z1887,Z1887⟩,⟨Z2667,(R Z7005 u30 30),Z2667,Z2667⟩,⟨Z3570,(R (R Z7629 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3878,(R (R Z7817 u64 64) u128 128),(R Z189 u72 72)⟩,⟨Z1240,(R (R Z5460 u29 29) u93 93),Z1240,Z1240⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,⟨Z2869,Z7234,Z2869,Z2869⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4542 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1409 u92 92),Z5646,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6773 u16 16),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u107 Z3041 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z894,Z4987,Z894,Z894⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5746 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6930 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3263,(R (R Z7467 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5362,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1966,(R Z5832 u102 102),Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3641,(R Z7656 u30 30),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R (R Z7666 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z5367 u29 29) u93 93),Z1096,Z1096⟩,⟨Z2008,Z5848,Z2008,Z2008⟩,⟨(R u113 Z2720 113),(R (R Z7055 u7 7) u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,Z7837,(R u1 Z200 1)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5479,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2202,(R (R Z6348 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2878,Z7244,Z2878,Z2878⟩⟩,⟨⟨Z512,(R (R Z4550 u29 29) u93 93),Z512,Z512⟩,⟨Z1415,(R (R (R Z5655 u29 29) u93 93) u102 102),Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z6779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,(R (R Z7360 u16 16) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z921,Z4992,Z921,Z921⟩,⟨Z1754,(R (R Z5751 u29 29) u93 93),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R Z6936 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,(R (R Z7488 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7693 u92 92),(R u1 Z36 1)⟩,⟨Z1128,Z5389,Z1128,Z1128⟩,⟨Z2047,Z6042,Z2047,Z2047⟩,⟨Z2773,(R (R (R Z7117 u7 7) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u14 Z267 14),Z4276,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1310,(R (R Z5587 u29 29) u93 93),Z1310,Z1310⟩,⟨(R u107 Z2229 107),(R (R Z6534 u30 30) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,Z7288,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),Z4588,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1432,(R Z5672 u102 102),Z1432,Z1432⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3105,(R Z7392 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z984 u87 87),Z5012,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1827 107),Z5768,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),Z6967,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3433,Z7570,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R (R Z7739 u30 30) u92 92),(R u65 Z69 65)⟩,⟨Z1144,Z5415,Z1144,Z1144⟩,⟨Z2063,Z6186,Z2063,Z2063⟩,⟨Z2816,(R (R Z7178 u16 16) u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u8 Z372 8),Z4452,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1350,(R (R Z5607 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u43 Z2246 43),Z6630,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2983,(R Z7309 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z4716,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u23 (R u15 Z1580 15) 23),(R (R Z5715 u29 29) u93 93),(R u23 (R u15 Z1580 15) 23),(R u23 (R u15 Z1580 15) 23)⟩,⟨Z2483,(R Z6895 u7 7),Z2483,Z2483⟩,⟨Z3189,(R (R Z7422 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z1001,(R Z5033 u102 102),Z1001,Z1001⟩,⟨Z1867,Z5784,Z1867,Z1867⟩,⟨Z2651,(R (R Z6991 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3489,(R Z7597 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3859,(R Z7782 u30 30),(R u8 Z158 8)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5448,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6286 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2850,Z7216,Z2850,Z2850⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4518 u29 29) u93 93),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1372,(R Z5627 u102 102),Z1372,Z1372⟩,⟨(R u107 Z2278 107),(R (R Z6739 u7 7) u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2999,(R (R Z7333 u16 16) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z4958 u102 102),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1653,(R (R Z5735 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u113 Z2515 113),(R Z6919 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7445 u92 92),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z1028,Z5342,Z1028,Z1028⟩,⟨(R u109 Z1930 109),Z5813,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,Z7012,Z2673,Z2673⟩,⟨Z3582,Z7639,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7675,(R u65 Z23 65)⟩,⟨Z1102,(R (R Z5371 u29 29) u93 93),Z1102,Z1102⟩,⟨(R (R Z2021 u7 7) u47 47),Z5863,(R (R Z2021 u7 7) u47 47),(R (R Z2021 u7 7) u47 47)⟩,⟨Z2734,(R (R Z7062 u7 7) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R (R Z7845 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1270,(R Z5486 u102 102),Z1270,Z1270⟩,⟨Z2206,Z6452,Z2206,Z2206⟩,⟨(R Z2887 u128 128),(R Z7249 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4558 u102 102),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1420,(R (R Z5660 u29 29) u93 93),Z1420,Z1420⟩,⟨(R u109 Z2327 109),Z6794,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3074 u64 64),(R (R Z7368 u16 16) u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z927,Z5000,Z927,Z927⟩,⟨Z1772,Z5755,Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z6942,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,(R (R Z7511 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R Z7699 u30 30),(R u1 Z41 1)⟩,⟨Z1132,(R Z5395 u102 102),Z1132,Z1132⟩,⟨Z2051,Z6070,Z2051,Z2051⟩,⟨Z2782,(R (R (R (R Z7144 u7 7) u30 30) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4328 u29 29) u93 93),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1317,Z5595,Z1317,Z1317⟩,⟨(R u107 Z2234 107),(R Z6556 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2963,(R Z7294 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z593,Z4620,Z593,Z593⟩,⟨Z1437,Z5699,Z1437,Z1437⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6854 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3137 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z989,Z5016,Z989,Z989⟩,⟨Z1837,Z5772,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z6972 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3452,(R Z7578 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R (R (R Z7753 u64 64) u92 92) u128 128),(R u1 Z91 1)⟩,⟨(R u23 Z1149 23),(R (R Z5432 u29 29) u93 93),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u8 Z2067 8),(R (R Z6230 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2827,(R Z7184 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z4466,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨(R Z1354 u92 92),Z5611,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6672 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2987,(R Z7318 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4941 u29 29) u93 93),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 Z1590 23),(R (R Z5721 u29 29) u93 93),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2490 49),Z6902,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,Z7426,Z3202,Z3202⟩⟩,⟨⟨Z1005,Z5039,Z1005,Z1005⟩,⟨Z1876,Z5788,Z1876,Z1876⟩,⟨Z2659,(R Z6996 u92 92),Z2659,Z2659⟩,⟨Z3496,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z165,Z3863,(R Z7792 u30 30),Z165⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5453,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6300,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,Z7223,Z2859,Z2859⟩⟩,⟨⟨Z483,(R (R Z4530 u29 29) u93 93),Z483,Z483⟩,⟨Z1398,(R Z5631 u102 102),Z1398,Z1398⟩,⟨(R u45 Z2309 45),(R Z6755 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3015 43),(R Z7339 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4965,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1672 u92 92),(R (R Z5739 u29 29) u93 93),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2519 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3250,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3250,Z3250⟩⟩,⟨⟨(R Z1037 u92 92),Z5349,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1950,(R Z5820 u102 102),Z1950,Z1950⟩,⟨Z2677,(R (R Z7021 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3618,(R Z7644 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7680,(R u65 Z27 65)⟩,⟨Z1111,Z5376,Z1111,Z1111⟩,⟨Z2028,Z5867,Z2028,Z2028⟩,⟨Z2754,(R (R (R Z7094 u7 7) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4078 u29 29) u93 93),(R (R Z7851 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1284,Z5495,Z1284,Z1284⟩,⟨(R u43 Z2216 43),Z6476,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2892 u128 128),(R Z7257 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4568,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1424,(R Z5664 u102 102),Z1424,Z1424⟩,⟨(R u45 Z2331 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3080,(R Z7379 u16 16),Z3080,Z3080⟩⟩,⟨⟨Z933,(R (R (R Z5004 u29 29) u93 93) u102 102),Z933,Z933⟩,⟨Z1781,Z5759,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R Z6950 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,Z7517,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z7708,(R u1 Z45 1)⟩,⟨Z1136,Z5402,Z1136,Z1136⟩,⟨Z2055,Z6086,Z2055,Z2055⟩,⟨(R Z2786 u102 102),(R (R (R Z7162 u7 7) u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4356,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1327,(R (R Z5599 u29 29) u93 93),Z1327,Z1327⟩,⟨(R u107 Z2238 107),(R Z6586 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2971,(R (R Z7298 u16 16) u30 30),Z2971,Z2971⟩⟩,⟨⟨Z606,Z4676,Z606,Z606⟩,⟨Z1560,Z5706,Z1560,Z1560⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨(R Z3153 u93 93),Z7406,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z993,Z5020,Z993,Z993⟩,⟨Z1853,Z5776,Z1853,Z1853⟩,⟨Z2639,Z6977,Z2639,Z2639⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z118 65)⟩,⟨(R u23 Z1159 23),Z5437,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2081,(R Z6250 u16 16),Z2081,Z2081⟩,⟨(R Z2837 u87 87),Z7191,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4472 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1359 u92 92),Z5615,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2991,(R (R Z7322 u16 16) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4948,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z5726 u29 29) u93 93) u102 102),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R Z6907 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3206 u128 128),(R (R Z7433 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1009,Z5051,Z1009,Z1009⟩,⟨Z1884,(R Z5793 u102 102),Z1884,Z1884⟩,⟨Z2663,(R Z7001 u30 30),Z2663,Z2663⟩,⟨Z3540,Z7619,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z182,Z3874,Z7813,Z182⟩,⟨(R u8 Z1218 8),(R (R Z5457 u29 29) u93 93),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2169,Z6318,Z2169,Z2169⟩,⟨(R Z2865 u64 64),(R Z7228 u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4537 u29 29) u93 93),Z500,Z500⟩,⟨Z1404,Z5640,Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R Z6766 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3033 107),(R (R Z7344 u16 16) u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4982,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5743 u29 29) u93 93),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2524 49),(R Z6927 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),(R Z7459 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z1041 u92 92),Z5353,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1962,(R Z5828 u102 102),Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3635,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R (R Z7686 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1124,Z5380,Z1124,Z1124⟩,⟨Z2041,(R Z5994 u30 30),Z2041,Z2041⟩,⟨Z2762,(R (R Z7108 u7 7) u92 92),Z2762,Z2762⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z4086,(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R Z1305 u93 93),Z5503,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6506,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u113 Z2928 113),(R Z7263 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,Z4576,Z565,Z565⟩,⟨Z1428,Z5668,Z1428,Z1428⟩,⟨(R u45 Z2335 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z960,(R (R Z5008 u29 29) u93 93),Z960,Z960⟩,⟨Z1807,(R Z5764 u102 102),Z1807,Z1807⟩,⟨(R u49 Z2588 49),(R Z6961 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3399,(R (R Z7545 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R (R Z7732 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨(R u8 Z2059 8),(R (R Z6134 u7 7) u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u23 Z2797 23),(R Z7174 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4426 u29 29) u93 93),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1340,(R (R Z5603 u29 29) u93 93),Z1340,Z1340⟩,⟨Z2242,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2242,Z2242⟩,⟨Z2976,(R Z7305 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z614 u92 92),Z4700,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5711 u29 29) u93 93),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6887 u7 7),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7414 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z997,Z5027,Z997,Z997⟩,⟨Z1859,Z5780,Z1859,Z1859⟩,⟨Z2647,(R Z6983 u30 30),Z2647,Z2647⟩,⟨Z3464,(R Z7589 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R Z7776 u30 30),(R u65 Z128 65)⟩,⟨(R u23 (R Z1173 u7 7) 23),Z5442,(R u23 (R Z1173 u7 7) 23),(R u23 (R Z1173 u7 7) 23)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6264 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2843,(R (R Z7201 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z455,Z4506,Z455,Z455⟩,⟨Z1363,Z5621,Z1363,Z1363⟩,⟨(R u107 Z2274 107),Z6725,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2995,(R Z7328 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u79 79),Z4953,(R (R (R Z824 u72 72) u78 78) u79 79),(R (R (R Z824 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1623 u79 79) u87 87),(R (R (R Z5730 u29 29) u93 93) u102 102),(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2511 113),Z6915,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3210 u128 128),Z7440,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1021,Z5055,Z1021,Z1021⟩,⟨Z1888,Z5799,Z1888,Z1888⟩,⟨Z2668,(R Z7007 u30 30),Z2668,Z2668⟩,⟨Z3572,(R (R Z7632 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3879,(R (R Z7822 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1242,(R (R Z5461 u29 29) u93 93),Z1242,Z1242⟩,⟨Z2178,Z6332,Z2178,Z2178⟩,⟨Z2870,Z7236,Z2870,Z2870⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4544 u29 29) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),Z5649,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6774 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z904,Z4988,Z904,Z904⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5747 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3317,Z7475,Z3317,Z3317⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5363 u29 29) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1967,(R Z5833 u102 102),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,(R Z7658 u30 30),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R (R Z7672 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1098,(R (R Z5368 u29 29) u93 93),Z1098,Z1098⟩,⟨(R Z2017 u47 47),Z5850,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2725 113),(R (R Z7056 u7 7) u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R (R Z7839 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5480,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2203,(R (R Z6400 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2879,Z7246,Z2879,Z2879⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R (R Z4551 u29 29) u93 93),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1416,(R (R Z5657 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z6781,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3061,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z922,(R Z4994 u102 102),Z922,Z922⟩,⟨Z1755,(R (R Z5752 u29 29) u93 93),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6937 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R Z7491 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R Z7695 u92 92),(R u1 Z37 1)⟩,⟨Z1129,(R Z5392 u102 102),Z1129,Z1129⟩,⟨Z2048,Z6044,Z2048,Z2048⟩,⟨Z2775,(R (R Z7118 u7 7) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4306,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1311,Z5588,Z1311,Z1311⟩,⟨(R u107 Z2230 107),(R Z6546 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2958,(R (R Z7289 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z590 u16 16),(R Z4590 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1433,Z5678,Z1433,Z1433⟩,⟨(R u109 Z2356 109),(R Z6849 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),(R Z7393 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z985 u87 87),(R Z5013 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1828 107),Z5769,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),Z6969,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3434,Z7574,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z70 65)⟩,⟨Z1145,Z5416,Z1145,Z1145⟩,⟨(R u8 Z2064 8),(R Z6198 u30 30),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2818,(R (R Z7179 u16 16) u30 30),Z2818,Z2818⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4454,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1351,Z5608,Z1351,Z1351⟩,⟨(R u43 Z2247 43),Z6638,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2984,(R (R Z7310 u16 16) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4724,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 Z1581 23),(R (R Z5716 u29 29) u93 93),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2484 u128 128),(R Z6896 u7 7),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3191,Z7423,Z3191,Z3191⟩⟩,⟨⟨Z1002,(R Z5034 u102 102),Z1002,Z1002⟩,⟨Z1869,Z5785,Z1869,Z1869⟩,⟨Z2652,(R (R Z6992 u30 30) u92 92),Z2652,Z2652⟩,⟨Z3491,(R Z7598 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3860,(R Z7784 u30 30),(R u8 Z159 8)⟩,⟨(R u23 Z1208 23),Z5449,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6288 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z7217 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z475,(R (R (R Z4522 u29 29) u93 93) u102 102),Z475,Z475⟩,⟨Z1383,(R Z5628 u102 102),Z1383,Z1383⟩,⟨(R u45 Z2299 45),(R (R (R Z6747 u7 7) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3002 43),(R (R Z7334 u16 16) u30 30),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4959,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1654,(R (R Z5736 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u113 Z2516 113),(R Z6920 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3236 u47 47) u64 64),(R Z7448 u92 92),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨Z1031,Z5343,Z1031,Z1031⟩,⟨(R u109 Z1931 109),Z5814,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,Z7014,Z2674,Z2674⟩,⟨Z3585,Z7641,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R (R Z7677 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1105,(R (R Z5372 u29 29) u93 93),Z1105,Z1105⟩,⟨(R (R Z2022 u7 7) u47 47),Z5864,(R (R Z2022 u7 7) u47 47),(R (R Z2022 u7 7) u47 47)⟩,⟨Z2748,(R (R Z7066 u7 7) u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z231 65),Z4064,(R (R Z7847 u64 64) u128 128),(R u65 Z231 65)⟩,⟨(R Z1275 u29 29),(R Z5487 u102 102),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2212 43),(R Z6454 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u128 128),(R Z7253 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z4560 u102 102),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1421,(R (R Z5661 u29 29) u93 93),Z1421,Z1421⟩,⟨(R u109 Z2328 109),(R Z6796 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3075 u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z930,Z5001,Z930,Z930⟩,⟨(R Z1778 u102 102),Z5756,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2555 113),Z6944,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7512 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1133,(R Z5396 u102 102),Z1133,Z1133⟩,⟨Z2052,Z6072,Z2052,Z2052⟩,⟨(R Z2783 u102 102),(R Z7146 u7 7),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4338 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1321,Z5596,Z1321,Z1321⟩,⟨(R u107 Z2235 107),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R Z7295 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z596,(R Z4632 u102 102),Z596,Z596⟩,⟨Z1438,Z5700,Z1438,Z1438⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3139 109),Z7399,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z990,Z5017,Z990,Z990⟩,⟨Z1847,Z5773,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z6973 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3454,(R Z7579 u30 30),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨(R u23 Z1150 23),Z5434,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u8 Z2068 8),(R Z6234 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2830,(R Z7186 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z4468,(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨(R Z1355 u92 92),Z5612,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2988,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z4942,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u15 Z1591 15),(R (R Z5722 u29 29) u93 93),(R u15 Z1591 15),(R u15 Z1591 15)⟩,⟨(R u49 Z2496 49),Z6904,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3203,Z7429,Z3203,Z3203⟩⟩,⟨⟨Z1006,Z5045,Z1006,Z1006⟩,⟨Z1879,(R Z5789 u102 102),Z1879,Z1879⟩,⟨Z2660,(R Z6997 u92 92),Z2660,Z2660⟩,⟨Z3498,Z7610,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z175,Z3866,(R (R (R Z7793 u30 30) u64 64) u128 128),Z175⟩,⟨(R u8 Z1213 8),(R (R Z5454 u29 29) u93 93),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6302,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),Z7225,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z488,(R (R Z4532 u29 29) u93 93),Z488,Z488⟩,⟨Z1399,Z5634,Z1399,Z1399⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6757,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u43 Z3018 43),(R Z7340 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4979,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5740 u29 29) u93 93),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6924 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3252,(R Z7453 u30 30),Z3252,Z3252⟩⟩,⟨⟨Z1038,Z5350,Z1038,Z1038⟩,⟨Z1955,(R Z5821 u102 102),Z1955,Z1955⟩,⟨Z2678,Z7023,Z2678,Z2678⟩,⟨Z3620,(R Z7647 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R (R Z7681 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1114,Z5377,Z1114,Z1114⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨Z2756,(R (R Z7097 u7 7) u92 92),Z2756,Z2756⟩⟩,⟨⟨Z244,(R (R Z4080 u29 29) u93 93),(R (R Z7852 u64 64) u128 128),Z244⟩,⟨(R Z1301 u93 93),Z5496,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2222 43),Z6486,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7258 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4570,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1425,Z5665,Z1425,Z1425⟩,⟨(R u45 Z2332 45),(R Z6819 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3092,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z934,(R (R Z5005 u29 29) u93 93),Z934,Z934⟩,⟨(R Z1782 u102 102),Z5760,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2575,(R (R Z6958 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3394,(R Z7526 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R (R Z7711 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1137,Z5405,Z1137,Z1137⟩,⟨(R u8 Z2056 8),Z6094,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2787,(R (R (R Z7166 u7 7) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4364,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1333 u30 30),(R (R (R Z5600 u29 29) u93 93) u102 102),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2239 107),(R Z6594 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2972,(R Z7300 u16 16),Z2972,Z2972⟩⟩,⟨⟨Z609,Z4680,Z609,Z609⟩,⟨Z1563,(R (R Z5708 u29 29) u93 93),Z1563,Z1563⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6883 u64 64) u128 128),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3158,(R (R Z7410 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z994,(R Z5021 u102 102),Z994,Z994⟩,⟨Z1856,Z5777,Z1856,Z1856⟩,⟨Z2643,Z6978,Z2643,Z2643⟩,⟨Z3460,Z7584,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R Z7772 u30 30),(R u65 Z125 65)⟩,⟨(R u23 Z1161 23),Z5438,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2083,(R Z6252 u16 16),Z2083,Z2083⟩,⟨(R Z2838 u87 87),(R Z7192 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4474,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,Z5616,Z1360,Z1360⟩,⟨(R u107 Z2271 107),(R Z6713 u7 7),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2992,(R (R Z7323 u16 16) u30 30),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),Z4949,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z5727 u29 29) u93 93) u102 102),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2508 113),(R Z6908 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3207 u128 128),(R Z7434 u92 92),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1016,Z5052,Z1016,Z1016⟩,⟨Z1885,(R Z5794 u102 102),Z1885,Z1885⟩,⟨Z2665,(R Z7002 u30 30),Z2665,Z2665⟩,⟨Z3553,(R (R Z7626 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z187,Z3875,(R (R Z7814 u64 64) u128 128),Z187⟩,⟨(R u8 Z1220 8),(R (R Z5458 u29 29) u93 93),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2175,Z6320,Z2175,Z2175⟩,⟨(R Z2866 u64 64),(R Z7229 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z501,(R (R Z4538 u29 29) u93 93),Z501,Z501⟩,⟨(R Z1407 u92 92),Z5643,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6767 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3035 107),(R Z7347 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4983 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5744 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6928 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u23 Z1045 23),Z5360,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1964,(R Z5829 u102 102),Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z7032,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3637,(R Z7653 u30 30),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R (R Z7687 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1125,Z5381,Z1125,Z1125⟩,⟨Z2043,Z6034,Z2043,Z2043⟩,⟨Z2764,(R (R Z7109 u7 7) u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4094,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R Z1306 u93 93),Z5506,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2226 107),Z6510,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2934 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,Z4580,Z579,Z579⟩,⟨Z1429,Z5669,Z1429,Z1429⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6831,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3102 u92 92),(R Z7388 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z971,(R (R Z5009 u29 29) u93 93),Z971,Z971⟩,⟨(R u107 Z1815 107),(R Z5765 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2602 113),(R Z6962 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3417,Z7567,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R (R Z7733 u30 30) u92 92),(R u65 Z66 65)⟩,⟨Z1141,Z5411,Z1141,Z1141⟩,⟨Z2060,(R Z6140 u7 7),Z2060,Z2060⟩,⟨(R u23 Z2807 23),(R Z7175 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4428 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1341,(R (R Z5604 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u43 Z2243 43),Z6616,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z615 u92 92),Z4704,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5712 u29 29) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2476,(R Z6889 u7 7),Z2476,Z2476⟩,⟨(R (R Z3182 u30 30) u64 64),Z7415,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z998,Z5028,Z998,Z998⟩,⟨Z1862,Z5781,Z1862,Z1862⟩,⟨Z2648,Z6984,Z2648,Z2648⟩,⟨Z3465,(R Z7593 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R Z7777 u30 30),(R u65 Z130 65)⟩,⟨Z1201,(R (R Z5443 u29 29) u93 93),Z1201,Z1201⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6266 u16 16),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2844,(R Z7205 u92 92),Z2844,Z2844⟩⟩,⟨⟨Z459,Z4508,Z459,Z459⟩,⟨Z1365,Z5622,Z1365,Z1365⟩,⟨(R u107 Z2275 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2996,(R Z7330 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u79 79),Z4954,(R (R (R Z825 u72 72) u78 78) u79 79),(R (R (R Z825 u72 72) u78 78) u79 79)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z5731 u29 29) u93 93) u102 102),(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,Z7442,Z3211,Z3211⟩⟩,⟨⟨Z1022,Z5056,Z1022,Z1022⟩,⟨Z1889,Z5801,Z1889,Z1889⟩,⟨Z2669,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2669,Z2669⟩,⟨Z3575,(R Z7633 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z191,Z3880,(R (R Z7832 u64 64) u128 128),Z191⟩,⟨Z1245,(R (R Z5462 u29 29) u93 93),Z1245,Z1245⟩,⟨Z2180,Z6334,Z2180,Z2180⟩,⟨Z2872,(R (R Z7237 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4546 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1411 u92 92),Z5650,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3044 107),(R (R Z7354 u16 16) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z905,Z4989,Z905,Z905⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5748 u29 29) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z6933,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,(R (R Z7478 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R Z1093 u93 93),(R (R Z5364 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1968,(R Z5834 u102 102),Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R (R Z7037 u7 7) u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3652,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34207 ok34207)
