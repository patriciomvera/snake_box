import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s16969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550948364346) (lf 57349) (lf 57349)) (lf 1400875) (lf 1008921229322190992) (lf 9445881521099733975230)) (node (node (lf 2885787659) (lf 1310768) (lf 2885787659) (lf 2885787659)) (lf 133603213598867) (lf 761941) (lf 3350935)) (node (node (lf 114909770817679) (lf 127556503011396) (lf 114909770817679) (lf 114909770817679)) (lf 69823350956063) (lf 7047274535) (lf 98965710602256)) (node (lf 105563922088080) (lf 7969930299079227113608) (lf 9224480056519836713138) (lf 1671244))) (node (node (node (lf 2483200005) (lf 2097235) (lf 2483200005) (lf 2483200005)) (lf 59926672416811) (lf 9002984002601856041108) (lf 3350935)) (node (node (lf 5167751181) (lf 11006246948) (lf 5167751181) (lf 5167751181)) (lf 11363716797751741530132) (lf 2089183) (lf 3359067)) (node (lf 5704425491) (lf 35738356228145) (lf 128108541542600) (lf 109960827043856)) (node (lf 125905692565637) (lf 100344237589254090412032012) (lf 1135041812513980628) (lf 6862945487022662680606))) (node (node (node (lf 2617434119) (lf 114358336749576) (lf 2617434119) (lf 2617434119)) (lf 129753983254668) (lf 6510288981) (lf 3359007)) (node (node (lf 9961593089371192508422) (lf 8560226090190170095654) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 4228325415) (lf 876647) (lf 3228009)) (node (lf 253979) (lf 11953940565910847266820) (lf 15772246187) (lf 1376296)) (node (lf 31338833174565) (lf 8707854109071898083468) (lf 8523833451) (lf 138549069316126))) (node (node (node (lf 9740205152083120300038) (lf 17181032462) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 35737416605737) (lf 1827019) (lf 3244331)) (node (node (lf 26939175854093) (lf 140753863868464) (lf 26939175854093) (lf 26939175854093)) (lf 11585104751532957909018) (lf 7852564549) (lf 3219847)) (node (lf 10551960965571011592206) (lf 1035941177416278150) (lf 1135037413527748780) (lf 116560715481146)) (node (lf 57727649128457) (lf 44535523123217) (lf 141304224719085) (lf 138549740404776)))) (node (node (node (node (lf 1106053) (lf 113262583201856) (lf 1106053) (lf 1106053)) (lf 1342130966965346314) (lf 1745107) (lf 141304359002337)) (node (node (lf 11476770955) (lf 12751994942) (lf 11476770955) (lf 11476770955)) (lf 133053390676114) (lf 15101305045) (lf 3506497)) (node (node (lf 114909770817673) (lf 134154378182736) (lf 114909770817673) (lf 114909770817673)) (lf 8523341855) (lf 16577798375) (lf 112159850332176)) (node (lf 123158188531856) (lf 8560262142083443753096) (lf 8389566549) (lf 138552290541646))) (node (node (node (lf 11074084997) (lf 87970057420808) (lf 11074084997) (lf 11074084997)) (lf 26941055082509) (lf 12617996333166321254422) (lf 3293449)) (node (node (lf 95117487743109) (lf 8560118002699601379364) (lf 95117487743109) (lf 95117487743109)) (lf 99517816152213) (lf 1585320401457348696) (lf 3408225)) (node (lf 117110136283269) (lf 175926222979120) (lf 128108407095464) (lf 92369580261406)) (node (lf 1026915284316102788) (lf 130305886871749) (lf 1135041811574325428) (lf 9371702681051725103134))) (node (node (node (lf 13355786375) (lf 10738565132) (lf 13355786375) (lf 13355786375)) (lf 12819193999) (lf 729161) (lf 3522847)) (node (node (lf 9731956871) (lf 17181261866) (lf 9731956871) (lf 9731956871)) (lf 1396149973103722518) (lf 1990885) (lf 3195245)) (node (lf 10671579275) (lf 125908377247941) (lf 13429720636300764741676) (lf 1409068)) (node (lf 26940786663433) (lf 131405666967755) (lf 16980599019) (lf 8264979106917989695528))) (node (node (node (lf 110512261111943) (lf 140747420860436) (lf 110512261111943) (lf 110512261111943)) (lf 11215908654132547092496) (lf 2056403) (lf 3211569)) (node (node (lf 26939175837705) (lf 134152364916786) (lf 26939175837705) (lf 26939175837705)) (lf 138001528610987) (lf 16443580645) (lf 3441021)) (node (lf 88521357582479) (lf 44535120437257) (lf 140203773485263) (lf 139650460008506)) (node (lf 101716168335497) (lf 53331750395921) (lf 1153060609606910172) (lf 105564659515436)))) (node (node (node (node (lf 1204359) (lf 112163608428616) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 64327135043605) (lf 141304291885280)) (node (node (lf 13624270987) (lf 16375873652) (lf 13624270987) (lf 13624270987)) (lf 64325255864371) (lf 16980353237) (lf 3342661)) (node (node (lf 936836693155233928) (lf 17181802604) (lf 936836693155233928) (lf 936836693155233928)) (lf 12953575583) (lf 16040911015) (lf 139647641436176)) (node (lf 10773348927599370608644) (lf 13758980235) (lf 68727329169461) (lf 138552693194836))) (node (node (node (lf 13221601413) (lf 738665108900970504) (lf 13221601413) (lf 13221601413)) (lf 11068532857727317475340) (lf 2023641) (lf 3244303)) (node (node (lf 918813498284261508) (lf 17181212708) (lf 918813498284261508) (lf 918813498284261508)) (lf 134702591025317) (lf 141302345375905) (lf 3539297)) (node (lf 116560313360516) (lf 141300197695649) (lf 16040960235) (lf 105563719991326)) (node (lf 6912548903) (lf 130306960662733) (lf 206715971502168) (lf 9371756724247253647390))) (node (node (node (lf 11208417415) (lf 101164465455116) (lf 11208417415) (lf 11208417415)) (lf 16040583335) (lf 1007709) (lf 3309861)) (node (node (lf 13892722831) (lf 13959299120) (lf 13892722831) (lf 13892722831)) (lf 532537) (lf 133056612319460) (lf 3252619)) (node (lf 837756402512576650) (lf 1026932878649892996) (lf 139104127590605) (lf 112162266251316)) (node (lf 31339370061861) (lf 8781650092566125297806) (lf 17114816699) (lf 7822320299542938452008))) (node (node (node (lf 110512261177481) (lf 134150351650836) (lf 110512261177481) (lf 110512261177481)) (lf 1369129474381381648) (lf 2056347) (lf 3227955)) (node (node (lf 10035389073414974177288) (lf 114361557975096) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1126004372998078618) (lf 15906676933) (lf 3383707)) (node (lf 8191210140627843104918) (lf 128107132035269) (lf 17114718415) (lf 123158187999296)) (node (lf 128105521160357) (lf 114912858316945) (lf 1720444884832075870) (lf 102266661453876)))) (node (node (node (node (lf 872488965) (lf 123158993305676) (lf 872488965) (lf 872488965)) (lf 1053944578930204810) (lf 134704470204565) (lf 3227907)) (node (node (lf 1140957195) (lf 6789149506826970382372) (lf 1140957195) (lf 1140957195)) (lf 31339638464533) (lf 1040479) (lf 3424597)) (node (node (lf 12013707411) (lf 1153055658985029712) (lf 12013707411) (lf 12013707411)) (lf 17114325179) (lf 7047028777) (lf 8264898028930557345808)) (node (lf 99517145063557) (lf 59928820162635) (lf 139104664461525) (lf 139653010145376))) (node (node (node (lf 7231862348606289805445) (lf 1044909887320358920) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739076749) (lf 1630359) (lf 3391773)) (node (node (lf 918828891648401540) (lf 101166210285606) (lf 918828891648401540) (lf 918828891648401540)) (lf 1098979476296319140) (lf 9445746397716005126304) (lf 3309923)) (node (lf 10671546515) (lf 140750441873568) (lf 16846282987) (lf 138549069316126)) (node (lf 15503515783) (lf 8707854109071898132676) (lf 8523849851) (lf 105563719991326))) (node (node (node (lf 40134926016521) (lf 129751768203276) (lf 40134926016521) (lf 40134926016521)) (lf 130854635782310) (lf 104576584825608356753915930) (lf 3309863)) (node (node (lf 13892837519) (lf 1044942872669356080) (lf 13892837519) (lf 13892837519)) (lf 106115288703145) (lf 7047258149) (lf 3449251)) (node (lf 156136825372684) (lf 13893181639) (lf 1135037413930598604) (lf 139650057355316)) (node (lf 57728185999397) (lf 44535523156041) (lf 2072701) (lf 116559507521576))) (node (node (node (lf 900812293645844612) (lf 882795697656070180) (lf 900812293645844612) (lf 900812293645844612)) (lf 3557187603) (lf 8389402717) (lf 3424567)) (node (node (lf 88520417992845) (lf 8560226100085774745656) (lf 88520417992845) (lf 88520417992845)) (lf 4362592315) (lf 15369543845) (lf 3506559)) (node (lf 106113677910161) (lf 119311039013001) (lf 16577896691) (lf 123158724870216)) (node (lf 1044936279962468516) (lf 123709085556881) (lf 141304358985967) (lf 105565599039546))))) (node (node (node (node (node (lf 90117) (lf 139650460008506) (lf 90117) (lf 90117)) (lf 1342104577746755594) (lf 1008921229322158224) (lf 9445881521099197104318)) (node (node (lf 2885804043) (lf 127554087092272) (lf 2885804043) (lf 2885804043)) (lf 102266662445202) (lf 8389369933) (lf 3375425)) (node (node (lf 88520417976457) (lf 129755526299716) (lf 88520417976457) (lf 88520417976457)) (lf 4228341791) (lf 7449927719) (lf 102264245534736)) (node (lf 123156108132496) (lf 8560226109437932765320) (lf 2007157) (lf 138552156323916))) (node (node (node (lf 4630814725) (lf 2097363) (lf 4630814725) (lf 4630814725)) (lf 24741897609229) (lf 9003002017000365523092) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 1044925280483147812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 101716973740197) (lf 1826975) (lf 3391835)) (node (lf 5704425477) (lf 1441187619047669808) (lf 128108541542568) (lf 112159850332176)) (node (lf 125906229436549) (lf 100344827939109294114947084) (lf 1135041812513980596) (lf 7527028273677414498334))) (node (node (node (lf 9597689991) (lf 17180983304) (lf 9597689991) (lf 9597689991)) (lf 12819194023) (lf 729173) (lf 3408159)) (node (node (lf 87420906365067) (lf 11408900138) (lf 87420906365067) (lf 87420906365067)) (lf 4228276263) (lf 1594336947366314084) (lf 3309929)) (node (lf 483355) (lf 117111747322053) (lf 1941613) (lf 138549740404776)) (node (lf 22542605918217) (lf 1695823) (lf 8523833403) (lf 139648580960286))) (node (node (node (lf 9740205152083120300036) (lf 738678309751390228) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26941055115281) (lf 2056415) (lf 3326251)) (node (node (lf 26939175854089) (lf 101167015591986) (lf 26939175854089) (lf 26939175854089)) (lf 11585104751532957843482) (lf 7852564517) (lf 3375485)) (node (lf 10551960982613777399830) (lf 1646665) (lf 1957999) (lf 123157785346106)) (node (lf 101716168335525) (lf 53331750412305) (lf 9445872513900345131228) (lf 139649252048936)))) (node (node (node (node (lf 1138821) (lf 123158187999296) (lf 1138821) (lf 1138821)) (lf 12550774955) (lf 1990867) (lf 141304359002305)) (node (node (lf 13624254603) (lf 13959954512) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 15101305037) (lf 3522881)) (node (node (lf 720655664502898824) (lf 17181573200) (lf 720655664502898824) (lf 720655664502898824)) (lf 12953575611) (lf 15638257863) (lf 123154966773776)) (node (lf 10773132750418941878276) (lf 5302231115) (lf 8389566517) (lf 139651802185806))) (node (node (node (lf 13221568645) (lf 10738532360) (lf 13221568645) (lf 13221568645)) (lf 59926672416805) (lf 1777875) (lf 3326217)) (node (node (lf 112711552868493) (lf 127554355527716) (lf 112711552868493) (lf 112711552868493)) (lf 134702322573477) (lf 1585320401457348688) (lf 3440993)) (node (lf 98966046916740) (lf 106115691389089) (lf 7449976939) (lf 94568603549726)) (node (lf 1026919682362613892) (lf 112713566560397) (lf 17114783987) (lf 6862999530218191224862))) (node (node (node (lf 10134610055) (lf 90169349013516) (lf 10134610055) (lf 10134610055)) (lf 16040583339) (lf 15101272277) (lf 3178789)) (node (node (lf 113809185431687) (lf 12348489776) (lf 113809185431687) (lf 113809185431687)) (lf 1515577) (lf 1925351) (lf 3342701)) (node (lf 12550660251) (lf 117111747289221) (lf 139104127639757) (lf 139649520484396)) (node (lf 57727649128487) (lf 131405666967695) (lf 16980598971) (lf 102265856147496))) (node (node (node (lf 92918464454789) (lf 97866467393556) (lf 92918464454789) (lf 92918464454789)) (lf 1369129474381414440) (lf 1728667) (lf 3244337)) (node (node (lf 44531361882121) (lf 17181327410) (lf 44531361882121) (lf 44531361882121)) (lf 102816351084699) (lf 15638241477) (lf 3506557)) (node (lf 105014166282383) (lf 57730333745221) (lf 17114718443) (lf 109964048269376)) (node (lf 128105521160359) (lf 53331750363153) (lf 1139548161054703836) (lf 109962706092076)))) (node (node (node (node (lf 1204363) (lf 113263120072776) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 102762974726248130400632900) (lf 141304291885248)) (node (node (lf 13624500363) (lf 2097312) (lf 13624500363) (lf 13624500363)) (lf 29140480991253) (lf 16980353229) (lf 3391821)) (node (node (lf 3422724115) (lf 17181818990) (lf 3422724115) (lf 3422724115)) (lf 17114341567) (lf 16577781927) (lf 6198817656675055681552)) (node (lf 99517413531813) (lf 15772278987) (lf 139104664576213) (lf 139652204838996))) (node (node (node (lf 11074183301) (lf 8560027915313891016712) (lf 11074183301) (lf 11074183301)) (lf 95119232770189) (lf 1777815) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 8560226089090658467876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 134702591025301) (lf 9445746397716005191888) (lf 3162467)) (node (lf 1237015) (lf 106115624272032) (lf 16846266603) (lf 116558836432926)) (node (lf 1324114368224616454) (lf 130306155323533) (lf 206715971371064) (lf 7822257243650597011486))) (node (node (node (lf 13356032135) (lf 1153022669072302092) (lf 13356032135) (lf 13356032135)) (lf 16040386703) (lf 761883) (lf 3326245)) (node (node (lf 10671480971) (lf 15570108464) (lf 10671480971) (lf 10671480971)) (lf 466985) (lf 1876069) (lf 3375481)) (node (lf 156132396138508) (lf 1026937276696404100) (lf 139104127590573) (lf 123157382692916)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 16846315707) (lf 109962437656616))) (node (node (node (lf 756683911430455428) (lf 17181081620) (lf 756683911430455428) (lf 756683911430455428)) (lf 11215908654132547092496) (lf 9224371956932425629850) (lf 3277107)) (node (node (lf 10035389090457605750796) (lf 129754720993336) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1126004372998013082) (lf 15906676901) (lf 3408255)) (node (lf 8191210140627843104910) (lf 114912455598217) (lf 1144045712696983758) (lf 1572928)) (node (lf 128104447385737) (lf 123709085573321) (lf 1720444884831944766) (lf 123157382692916)))) (node (node (node (node (lf 2483101701) (lf 123159127523406) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 9003002018649834406084) (lf 3252619)) (node (node (lf 3020038157) (lf 8560036937906308562980) (lf 3020038157) (lf 3020038157)) (lf 64325255864357) (lf 778271) (lf 3490133)) (node (lf 12013723795) (lf 140200551866527) (lf 13282128667113555558440) (lf 92368640737296)) (node (lf 125906229469349) (lf 59928820162629) (lf 139104664461493) (lf 2064508))) (node (node (node (lf 1006706695) (lf 101164197019656) (lf 1006706695) (lf 1006706695)) (lf 95119165653132) (lf 2023575) (lf 3440925)) (node (node (lf 1171471) (lf 8560118003799113007142) (lf 1171471) (lf 1171471)) (lf 1098979476296319124) (lf 9445746397715736690848) (lf 3342691)) (node (lf 10671546503) (lf 1613893) (lf 16040943819) (lf 139648580960286)) (node (lf 126455112851590) (lf 8117504253868195217548) (lf 8389615731) (lf 123155906297886))) (node (node (node (lf 9740061023700435124228) (lf 17181016076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 130853293572238) (lf 1810635) (lf 3326247)) (node (node (lf 7600770206283894702214) (lf 140750642249776) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12886417588) (lf 7852630117) (lf 3506553)) (node (lf 1279072873453092876) (lf 15503794375) (lf 1135037413930598572) (lf 105565599039546)) (node (lf 57727112224777) (lf 53331750412365) (lf 14020088513050675347548) (lf 123156577386536))) (node (node (node (lf 900812294115631238) (lf 1098968479770247204) (lf 900812294115631238) (lf 900812294115631238)) (lf 11289920815357093109778) (lf 794717) (lf 3506487)) (node (node (lf 114908697059469) (lf 114361960628286) (lf 114908697059469) (lf 114908697059469)) (lf 69823350956091) (lf 9003074085041038983332) (lf 3539327)) (node (lf 123705863954577) (lf 128107132035209) (lf 16846332147) (lf 1638472)) (node (lf 1044928033423917192) (lf 123709085524113) (lf 141304358985919) (lf 8265096210403906191418))))) (node (node (node (node (node (lf 90119) (lf 109964048269376) (lf 90119) (lf 90119)) (lf 1342130966965354539) (lf 1008921229187940496) (lf 9445881518900173848766)) (node (node (lf 9597722763) (lf 11946688562) (lf 9597722763) (lf 9597722763)) (lf 133053390684339) (lf 761933) (lf 3408193)) (node (node (lf 114908697043081) (lf 17181474884) (lf 114908697043081) (lf 114908697043081)) (lf 8523341883) (lf 6912794663) (lf 105562780467216)) (node (lf 123158188531870) (lf 8560262138234951729288) (lf 8389566579) (lf 139651667968076))) (node (node (node (lf 9463472261) (lf 2097247) (lf 9463472261) (lf 9463472261)) (lf 59926403964965) (lf 729111) (lf 3211529)) (node (node (lf 95117487743115) (lf 97867541135396) (lf 95117487743115) (lf 95117487743115)) (lf 101716973740181) (lf 1843297) (lf 3318163)) (node (lf 5704687637) (lf 175926223028280) (lf 1049465172316979368) (lf 113259361976336)) (node (lf 810742502202318980) (lf 130306155323595) (lf 1135041812513849524) (lf 8264898036627138740254))) (node (node (node (lf 10134560903) (lf 8560145008904202862600) (lf 10134560903) (lf 10134560903)) (lf 11476983951) (lf 6510288969) (lf 3440927)) (node (node (lf 9731956875) (lf 127554758180906) (lf 9731956875) (lf 9731956875)) (lf 1396149973103820822) (lf 1892581) (lf 3342697)) (node (lf 3959676955) (lf 125908377215173) (lf 68726792233005) (lf 139649252048936)) (node (lf 57727112241189) (lf 61028331806735) (lf 17114833147) (lf 94569274638376))) (node (node (node (lf 92918464454791) (lf 90169885884436) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605713) (lf 1826971) (lf 3391789)) (node (node (lf 44531361898505) (lf 104465550524466) (lf 44531361898505) (lf 44531361898505)) (lf 11585104749883086422042) (lf 6778560549) (lf 3391869)) (node (lf 86441664369572064459407374) (lf 57729259987013) (lf 1648386740300103782) (lf 1523770)) (node (lf 92919941079177) (lf 53331750395977) (lf 1153060609606975724) (lf 8264952087519248678956)))) (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (lf 11611234443) (lf 1728659) (lf 141304358772929)) (node (node (lf 10403045515) (lf 15570567272) (lf 10403045515) (lf 10403045515)) (lf 31339638579237) (lf 16980386013) (lf 3547567)) (node (node (lf 936828446616682632) (lf 134155988795496) (lf 936828446616682632) (lf 936828446616682632)) (lf 106115691405471) (lf 15638257831) (lf 1179664)) (node (lf 10773348923201055662084) (lf 13893214411) (lf 7852564565) (lf 123159530176596))) (node (node (node (lf 10000375941) (lf 1044923083607834632) (lf 10000375941) (lf 10000375941)) (lf 59926672416781) (lf 1827033) (lf 3195149)) (node (node (lf 112711552835717) (lf 129753378816036) (lf 112711552835717) (lf 112711552835717)) (lf 134702322573461) (lf 141302345474209) (lf 3490145)) (node (lf 116558232961156) (lf 141300197744825) (lf 7315742763) (lf 98966650126366)) (node (lf 1026919682631049348) (lf 130306155323589) (lf 17114783975) (lf 8264952079822667284510))) (node (node (node (lf 11208351879) (lf 93467883945996) (lf 11208351879) (lf 11208351879)) (lf 16040419471) (lf 14564368585) (lf 3195173)) (node (node (lf 10671497359) (lf 1044936275599491120) (lf 10671497359) (lf 10671497359)) (lf 4362543157) (lf 1990887) (lf 3162479)) (node (lf 12550627475) (lf 1026937276964864197) (lf 139104127639725) (lf 102266661453876)) (node (lf 57728185999399) (lf 131405532717199) (lf 17114816755) (lf 9371783751342576058408))) (node (node (node (lf 110510650499205) (lf 101165002326036) (lf 110510650499205) (lf 110510650499205)) (lf 1369121227708629008) (lf 2056395) (lf 3309873)) (node (node (lf 44533509398541) (lf 104465953177656) (lf 44533509398541) (lf 44533509398541)) (lf 855786745484361882) (lf 15638241445) (lf 3539325)) (node (lf 105014032031887) (lf 57729259970569) (lf 140203773452495) (lf 112163071557696)) (node (lf 128104447402121) (lf 114912858317001) (lf 1153060609204256988) (lf 9371954890327439704108)))) (node (node (node (node (lf 80273610948740) (lf 123158724870216) (lf 80273610948740) (lf 80273610948740)) (lf 12550758539) (lf 102762974726248130400632852) (lf 141304157438144)) (node (node (lf 7453250302387237781643) (lf 1044942876427747396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 64324987412517) (lf 794719) (lf 3457359)) (node (node (lf 10134659219) (lf 17181868148) (lf 10134659219) (lf 10134659219)) (lf 140200686117023) (lf 15503777959) (lf 6641584550441164013584)) (node (lf 95119098552453) (lf 1053955576194228362) (lf 139104664576181) (lf 1835104))) (node (node (node (lf 13221666949) (lf 747672308155727880) (lf 13221666949) (lf 13221666949)) (lf 130303739125925) (lf 2023635) (lf 3522833)) (node (node (lf 918828891648401546) (lf 828753594659766310) (lf 918828891648401546) (lf 918828891648401546)) (lf 134702322458773) (lf 8302034753247350751392) (lf 3228003)) (node (lf 253975) (lf 140750441922744) (lf 15906726091) (lf 123155906297886)) (node (lf 11342766215) (lf 130306960629957) (lf 206715166064696) (lf 8264979101420431556638))) (node (node (node (lf 7305658333200028598407) (lf 114358605185036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583311) (lf 1007699) (lf 3162407)) (node (node (lf 10671480967) (lf 15838576688) (lf 10671480967) (lf 10671480967)) (lf 4362543157) (lf 7315726437) (lf 3408249)) (node (lf 1279072873453092876) (lf 1026937276964839556) (lf 130307497500845) (lf 1474612)) (node (lf 57727649128485) (lf 8781650092016033906830) (lf 16846250171) (lf 112161460944936))) (node (node (node (lf 900799099506311300) (lf 90170691289124) (lf 900799099506311300) (lf 900799099506311300)) (lf 1466419) (lf 6510321749) (lf 3506485)) (node (node (lf 10035389090457605734408) (lf 134152767569976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 9224227823600260169882) (lf 16443547845) (lf 3441023)) (node (lf 8191210140627843072142) (lf 128106595131529) (lf 1990771) (lf 138551351017536)) (node (lf 128105521160329) (lf 123709085573265) (lf 1720444884026638398) (lf 9371954894725486215220)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 26941055131685) (lf 8117540287063797563540) (lf 3285391)) (node (node (lf 5167521805) (lf 93469494558756) (lf 5167521805) (lf 5167521805)) (lf 64325255864341) (lf 1843423) (lf 3359063)) (node (lf 7748434236364146507923) (lf 17114325151) (lf 128108608430249) (lf 94567664025616)) (node (lf 99517413499013) (lf 59928820162573) (lf 139104664330421) (lf 2080894))) (node (node (node (lf 2617319431) (lf 8560117987306438590472) (lf 2617319431) (lf 2617319431)) (lf 129753983303844) (lf 9076798002143725928598) (lf 3490077)) (node (node (lf 43432789811215) (lf 127554489745446) (lf 43432789811215) (lf 43432789811215)) (lf 1098979476296204436) (lf 843877) (lf 3178857)) (node (lf 86871553228934) (lf 46734412161093) (lf 16040943787) (lf 102265856147496)) (node (lf 1384489) (lf 8707800064226900869260) (lf 8389615675) (lf 9298167906335885885470))) (node (node (node (lf 9740205138888510980100) (lf 101164599672846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 130854635782286) (lf 2056413) (lf 3162411)) (node (node (lf 1187857) (lf 1044949469739221040) (lf 1187857) (lf 1187857)) (lf 12416614568) (lf 7315693637) (lf 3539321)) (node (lf 156136825323532) (lf 13490512007) (lf 1067481769849749676) (lf 109963645616186)) (node (lf 31339370061833) (lf 44535523155985) (lf 1711436586065756252) (lf 9298167911833444024360))) (node (node (node (lf 900812294115631236) (lf 11141382182) (lf 900812294115631236) (lf 900812294115631236)) (lf 102816485367955) (lf 6241820749) (lf 3359035)) (node (node (lf 88520417992841) (lf 134153170223166) (lf 88520417992841) (lf 88520417992841)) (lf 4362592287) (lf 7449944167) (lf 86871082516496)) (node (lf 123708011454623) (lf 128107668906121) (lf 16443662515) (lf 138551887888456)) (node (lf 1044936279962468488) (lf 1008921229322191048) (lf 141304358953199) (lf 123157785346106))))) (node (node (node (node (node (lf 1161938600137375748) (lf 112163071557696) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 1342130966025822218) (lf 696403) (lf 9408965512754617893054)) (node (node (lf 10403029131) (lf 12349341752) (lf 10403029131) (lf 10403029131)) (lf 133052988022930) (lf 1024093) (lf 3440961)) (node (node (lf 114909770817677) (lf 129756331606096) (lf 114909770817677) (lf 114909770817677)) (lf 69823216705567) (lf 16040927463) (lf 109960827043856)) (node (lf 1008911880453079184) (lf 8560262142083443769480) (lf 8389566565) (lf 1687630))) (node (node (node (lf 10000343173) (lf 2097375) (lf 10000343173) (lf 10000343173)) (lf 59926403964941) (lf 581655) (lf 3227913)) (node (node (lf 112709673787531) (lf 101166076067876) (lf 112709673787531) (lf 112709673787531)) (lf 134702591025331) (lf 12986944728738600517712) (lf 3375457)) (node (lf 117110136283283) (lf 175926223028272) (lf 128108541313192) (lf 139647641436176)) (node (lf 1026919682631073957) (lf 114912724082829) (lf 1103514964915290292) (lf 92369580261406))) (node (node (node (lf 11208302727) (lf 828750301762093068) (lf 11208302727) (lf 11208302727)) (lf 16040419495) (lf 794713) (lf 3490079)) (node (node (lf 87420906365063) (lf 129753781469226) (lf 87420906365063) (lf 87420906365063)) (lf 1396146674166186006) (lf 1925349) (lf 3178861)) (node (lf 10671579283) (lf 117111478853765) (lf 13429788191944845590572) (lf 123156845821996)) (node (lf 31339370061863) (lf 100949364644900102929465414) (lf 16980599027) (lf 98967321215016))) (node (node (node (lf 110510650499207) (lf 1044916484390125588) (lf 110510650499207) (lf 110510650499207)) (lf 35737416572945) (lf 1728715) (lf 3178801)) (node (node (lf 44533509398543) (lf 114361155321906) (lf 44533509398543) (lf 44533509398543)) (lf 105015911211163) (lf 15906709733) (lf 3416479)) (node (lf 105014166282395) (lf 57729796874309) (lf 1648378493627318350) (lf 138550948364346)) (node (lf 128104447402149) (lf 44535388905489) (lf 1153060609606975708) (lf 98967589650476)))) (node (node (node (node (lf 1138823) (lf 139650862661696) (lf 1138823) (lf 1138823)) (lf 15772000427) (lf 1744981) (lf 141304224555201)) (node (node (lf 11476787339) (lf 15839002732) (lf 11476787339) (lf 11476787339)) (lf 31339638579221) (lf 14832804045) (lf 3195205)) (node (node (lf 936836693155233932) (lf 17181769832) (lf 936836693155233932) (lf 936836693155233932)) (lf 140200686117051) (lf 16577847527) (lf 138548129792016)) (node (lf 10773348927599102173188) (lf 15772262603) (lf 7852433461) (lf 1736788))) (node (node (node (lf 11074117765) (lf 6125057697579801018376) (lf 11074117765) (lf 11074117765)) (lf 59926403915789) (lf 1777863) (lf 3162383)) (node (node (lf 774698310208405636) (lf 134151425392676) (lf 774698310208405636) (lf 774698310208405636)) (lf 101716973625493) (lf 141302345441441) (lf 3514795)) (node (lf 116560313360530) (lf 141300197744801) (lf 7449960491) (lf 102265185058846)) (node (lf 1368103) (lf 114912724033677) (lf 139654554599654) (lf 98966650126366))) (node (node (node (lf 13355835527) (lf 9395634188) (lf 13355835527) (lf 13355835527)) (lf 12819161231) (lf 15101272265) (lf 3227941)) (node (node (lf 113810124972175) (lf 12751192112) (lf 113810124972175) (lf 113810124972175)) (lf 466997) (lf 1990891) (lf 3482023)) (node (lf 12550627467) (lf 954875284611965060) (lf 130307900154029) (lf 105565196386356)) (node (lf 57727112241161) (lf 8191291231262545068174) (lf 17114816747) (lf 105564391079976))) (node (node (node (lf 110512261111941) (lf 127553281785876) (lf 110512261111941) (lf 110512261111941)) (lf 1369129474381414416) (lf 1663131) (lf 3326257)) (node (node (lf 44533509398537) (lf 107764488110136) (lf 44533509398537) (lf 44533509398537)) (lf 1126004372998078634) (lf 16443613413) (lf 3359103)) (node (lf 8191075032088930599054) (lf 57729796874249) (lf 17114718439) (lf 116561118134336)) (node (lf 101716168319113) (lf 123709085573325) (lf 2089087) (lf 8264979113515059462196)))) (node (node (node (node (lf 1089541) (lf 113263388508236) (lf 1089541) (lf 1089541)) (lf 15772115115) (lf 121510330671253) (lf 3187075)) (node (node (lf 1155085) (lf 747687701318516772) (lf 1155085) (lf 1155085)) (lf 64324987412501) (lf 778319) (lf 3391829)) (node (node (lf 10403094675) (lf 1153049061915164752) (lf 10403094675) (lf 10403094675)) (lf 12819325087) (lf 1908841) (lf 6862945479326081286160)) (node (lf 125905692598437) (lf 1679437) (lf 134706483601589) (lf 138553498501216))) (node (node (node (lf 13221798021) (lf 8560036922513145774088) (lf 13221798021) (lf 13221798021)) (lf 130303739125901) (lf 2023623) (lf 3375389)) (node (node (lf 918828891447050372) (lf 1044926379994775590) (lf 918828891447050372) (lf 918828891447050372)) (lf 828761849185206420) (lf 9445746397716005191840) (lf 3260771)) (node (lf 188423) (lf 140750441922720) (lf 15906726059) (lf 1294366)) (node (lf 15503532199) (lf 130305886822541) (lf 2056315) (lf 102265185058846))) (node (node (node (lf 1122313) (lf 127552744914956) (lf 1122313) (lf 1122313)) (lf 104465014505614) (lf 1007643) (lf 3227943)) (node (node (lf 13892706439) (lf 2097200) (lf 13892706439) (lf 13892706439)) (lf 4362543145) (lf 7047258181) (lf 3424633)) (node (lf 156136825372692) (lf 5302198343) (lf 139104127393965) (lf 138550545711156)) (node (lf 31338833158153) (lf 1712209) (lf 9372081034555501134010) (lf 113260972589096))) (node (node (node (lf 7379454313395251101828) (lf 11007164452) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3959857203) (lf 6510321741) (lf 3359031)) (node (node (lf 79724190736521) (lf 17181376568) (lf 79724190736521) (lf 79724190736521)) (lf 1564735) (lf 16443547813) (lf 3473791)) (node (lf 8191210140077751713934) (lf 128107668971721) (lf 7852679219) (lf 139650862661696)) (node (lf 828755251310133384) (lf 123709085556937) (lf 141304358985975) (lf 139650057355316)))) (node (node (node (node (lf 2483134469) (lf 139654889193596) (lf 2483134469) (lf 2483134469)) (lf 26941055131661) (lf 9003002018649834406036) (lf 3293443)) (node (node (lf 42334217707533) (lf 828752495148138532) (lf 42334217707533) (lf 42334217707533)) (lf 64324987297813) (lf 1827023) (lf 3424599)) (node (lf 1220629) (lf 1581121) (lf 128108474212521) (lf 105562780467216)) (node (lf 125906229502117) (lf 59928551661581) (lf 134705544077493) (lf 139654889193596))) (node (node (node (lf 2617368583) (lf 104462731952136) (lf 2617368583) (lf 2617368583)) (lf 129753983303820) (lf 1777753) (lf 3522845)) (node (node (lf 9961376916589078724614) (lf 17181229094) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 3825623079) (lf 876645) (lf 3211625)) (node (lf 1269787) (lf 11953940561512800755716) (lf 16846250155) (lf 123156577386536)) (node (lf 26940786663461) (lf 8707854109071898132620) (lf 8523833459) (lf 9371954882630858309662))) (node (node (node (lf 79791760605864921497911300) (lf 104463134605326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130854635749518) (lf 1810587) (lf 3195179)) (node (node (lf 9346855575561) (lf 1099005860212703280) (lf 9346855575561) (lf 9346855575561)) (lf 34638576115755) (lf 7315693605) (lf 3187075)) (node (lf 1302559) (lf 13893165191) (lf 1135037413930401964) (lf 112162668904506)) (node (lf 57728186064937) (lf 53331750412361) (lf 1711436586065690716) (lf 9371954888128416448552))) (node (node (node (lf 1006739467) (lf 11409817642) (lf 1006739467) (lf 1006739467)) (lf 133603213615283) (lf 8389369941) (lf 3391803)) (node (node (lf 114908697059465) (lf 17181425726) (lf 114908697059465) (lf 114908697059465)) (lf 8523358271) (lf 7047274567) (lf 92368640737296)) (node (lf 123708011454609) (lf 8560262142083443769540) (lf 16846315699) (lf 139651399532616)) (node (lf 1044936279962452104) (lf 941365585509941392) (lf 9445881521099734106334) (lf 9371954898024021098554))))))
set_option maxRecDepth 524288 in
private def p16969 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ab4357868905ae0ca2529c5c90b8e1342346c45f08e217aa31fc68d0c7d29460a0891e940b127450246718da219c2377c6f10dde28062e18a0093a711ec2e18143060e274c21289369397170c18289ca8747025c1d14a4f888e293623d89ce949726c43424a498a62285a3f5c5190fd518ee092863a8c3f001c352861e923f126c184891e948f0b4c2d946398d521b9c31c8158948b1464521c2d30b69290608f809702a91a6e357869a8c6b1a3431a4a3f804a02ba51ec45708a2055a51dc29702ad28e62038443024a163c240841493cf10244f346238812188a38ec2ff0649099e133871c88370d1420d49ab893626aa51bc9a9146b16cc512ca250dc928ce1838937893224da50dca1b0b6528c62dc8a2c945f04a40938014945b162c4a24a2b892217aa514c38d08e5289e09284810b1e18ea512c6e70da9288e31e86af0dd528862de858b0bb924de49b8162942712843058a12943f117422f82f0943b101c2c484149437252c36a4945892a111c23c89448cff1b9c33f46778de219da50cc56b142d1b4e4e486d28d3b1bc434e8428942f16ac2d684d0942b179c2f4853109de15724e2c45713891bde2c185b28d9f0c64178468b8d1a1a2a34ac6f70d9e1a52509c5c50c0128462ce84910bcd24d624d83091269283e2c585b2924b0b3c49249ad85a226b2506c44708f612a2500c4991401273e24a85c3060a273a505c2f9064926de16882ff0932111c23d89b69413183c502492789460c6c4934a078c12281624684b69407171c2f34a01860a17ca4ffc4a313fd24d62dc8935123d27fe1868926938f1bc437789c693fb03340c4499d88122672324c68d0c9127ee18488fe8cf31b6433c49cd8de2273249ac935138927e62e189f293ef12344fac5cb0bcd26ae4d5816293e70bfc4e0c9c1138d2746250831502e211c4300464193a219024f8c5cf0b9a13424f7c02d0256004c05b49ed881617342c049eb8942174418d8606883f1024247841e93d3102420f49e78686106a4f2c4e70ab5278e204841a93c31abc35649a38a62268a4dbc9b7095101f60a1815680f701ec004807c93bf128418e860093bb19043788683064d276e28384e70a4927662b5856f09a118ee203863a93af16f42ee49d584ee23924e9c499139d274637886a6939b12644e649cf89521a9c37889cd8dde17ca4e5c27705dd26de19286ad0d5e1a2234bc9b70d2d272637886ee938f126417f85f2938b126418485f29387085c26849c18dde1bc43418324937f05142de82e1893604d413b830305c219fc373864302c526f637386e493771ba420a86998db21a624dcc6e5136f1b9c37949b5893216e44d486e50dce1bcc2f949b38632180231dc4150d321b6431d8156928b177425489450dc9191e357864693631b9c31c49af8d5a1abc36d49ad85fa248c4d5c3250c821bc434149a98b7217722b0c49d0ac11956011818c8c47123c1a1841c8a2b017c32a86df0c45144e28a85130879014e28a8052934f00b405b441989ea10642d449a58a1a26424d1c4e70ab91b2e29b8089046e086205cc2690d96193205ac0b5001602e24d0c4f50b45267e0418206933b122420f43ab88e6022c1d580b693370a9c4ccc57d050d265e26484cf0ab9265632686cb04d5264e226843c9323139c291498f837a148a029c0530375253e01a894e8d831b44360498d829e053400a462d8dc218b24c5c4930bcd26260708268930f053417849858caa1b7c4c1c66704d12606279855a8bdb25cc13843b5876e0d521d4c3b5075211ca2f2c5e508ba17b2027c04f087925fe029843c8a8f151c135897d8d961b2232ec52d0cb91b2e37086688cbb02041cf86178a921b1c30b865d040d188631086ca92f71b7c32a4979806e13e40d546578a0e148a30dc61b0cad25de33186bb8986188435d45358cba185c333826a8a671564299853508e525d613589738caa1b7c33349718afa13dc0d68673801a0a1a32fc6e10cbd187630e867292df00dc27c835092db00dc27c835292d71b7c32e43c18a6e15721dec3c108b60ef2327c03709f206a20c8c6d10c9d008626f802103211ad630d86b509851586244844b0969157e2af84c70ac125a601f81b292cf1bc4320472589d61482390c4f10bc50f9e2be82ab0b4d0f761ee83e70e460f6439243dd8e4220441ee881287cf0f9c1f0881692cb00f44b1c501036525863f085890fb1257e0fe81f709da14824aec09308e5256e2be84e90b41256636b86d90d0d14a624e844f07f612d2293c529098a149a4abc49d0812112c21e4955839606fc4194953893a0fbc1c683ce87a7127c1e949518baa174c2684389829200521c1c389085e0e0a4a7c41909ea0d5229cc53b0a7211ca1c9c39308e614e41ea494d8d52252e373869692931a6436c863a928f18e44a2c6e70d510e861c583a087db127c1ac838d07da0f3a4a1c5cb1283082c17943d386b20f4a49fc5d10c0524f624e83f7091612ca49dc5cb0bd524e612682f2926f17cc49ac6470d5e1be2177c14305c10bb6177847105d924ce27e852f0acd24c609c814702ed24be2748520925b0b54192492b8a96154426849238936050449149298a9a154c2684927829605c2492c27705890a8613b82a092470bf448f4921892a110423a84a8923f04d40b1408b810e022c239491d82320a1a48dc02d0161) (q (ReplayFast.packedGroup 6 0x50c2de82e10e6629fc37989d114021e4a47ecb1705b223f4580873313fe10cc50485a515e22242580c2cb162e28362c78481024a283257dc1250902110c1658b00941b110c50648fd962e0b641658b1f065a183430785a515e223f42218481024a2bea47ec793061223f258fc78f162e04942408443163e0b2c5064b1f8b0627dc57849d18c1a274258ec5c50bcd2a4e18880cd02e9274654984b7086210cc4e84a9388be117418a8a93062a180250dc589143512ee22783fb09752c6e1fc84b8963302742428158962f0b643aa4a1b9436104a492c13512492c561ca84728cf7191c33d4b138b162952492c30312492c4610c824d0b9e181a33ac5450bbd0a8633a82a0946b162c51a4b0b96162c4c58888c296270874114884c9623088c4274b0b91422c2c44e4b0f843a08ac4634b0d844a2352585c21f10952c2608a813c960f111c221878c8a17142c284843c8ef3111c224877895c313a45704b05922a23ac14a88b0826304c425341ad89e608e40d64b03865a224a580c58f14192bfe52d89a88da716e4369849a95fb16cc4d7c9af094d2bee5068afb0b1e1d5a57dc58914192be6041820295ef114c228893695eb0c2c4a0469b841608ea109c21309a119d634d867495e7113c25b4af18b1e162c3c84a35946a288232fc65f0cd12bbe3698a0095d72bac36a8aed8b12110c2d94aeb937a16243784a598286121c0ac49cd88f6296230bc6210a91136e29684db0c2d26e62dc83070de226e424d4131939a1a9a097c131001a04ba574c0d907d92b762408add12412b9e2c485dc942b1a841b286bd0a35152e2e2832b142a284c2f385e90a9613bc50b4ae58de226f43214ad195a218da571c02f015d2b8627385e495bf16e44d949818a6e260256ec6a91362296256dc9c50d4d298e0238a6295b30b640fe4acb959612a256bc30b06692b56320892095a70c4c3014a158b8a0cac50a860295a3259c5504acf887605da566c92115970c0c0a286a712ce2992564c31314252b1e33d86790c8e247e37a891e958b06d40fb4ac389de169a560c5d105e12afe10b82f282c302f40b048db8d22194a434c8db082221a22b4c56d0ad2134255ec4f106a12aee0a0816286c30d8421e4ab9824a21ca519c13514652ade20a894b0d1116462c88ab5824a21c2559c4290de9035e1af80d712a52ac6274892f155f13342d146498c921b72556c94709512aae2bd85a2955302140574aa78ba2181a552c2cf0b650efe1c58458869f00c41a7435386a613c41df4aa382ee034e06980d50029256e15b895b05792a86181814514c92a7e1ac8400953b14c42ae4a9b808e07e254cc43707a92a5e01883508d2b15fc48e43c7878e1a542f84a958d9a07fa549c43b02e1277e2e289de9523010c03a4a8f802204aa546c31d151717443004a89805600941de4a87805a02ba542ca390b1e286a541c21505e527164b389c9123f271448f46c988961b22540c6f314ff26f43784a7d8a56135428d85490d661afa53dc5b90be129e60a5817694ef009c03a4a75802604aa539c4e9125e13342d04a718b86126a1e6c539079a0e52537c02b069d29864f3834314c1253623a8589124225342094a6d88f612a40a086a712ce0582535c6a9094d29a609c801494cf16e424d45a989ea0d422d2c5a909921692506ca1b0829259605c818c92ab04e408e469f884625bc15e461f8c3e1a7a38ec4eb06a11bc624389d68dcf022405b46e18cda09a229ec53d04311b7e01b84f903591b662e286008daf17142ff46d1806a0d42366c02700561072364c48909651b16168871c8d73111c4e7465d844e19721c9c49f0725099e13082668cab139432a46b7892a2832357c1c912a917ce0e78964882b101c20a4413880e104a255c4950955126e24c85f282cb126c0b24161893605822f8c4990be10f1e24b83c68c7b1abc31e40078da2001a313c6d10c4d1a3e370868e8c9b1b8432646b38dc21b22214c6d908511a9636c86d68c331b9c30c46938dce1a4a332c6e70cc9116637884588cfb1bc433e46818d021b12348c6810d2118ce35286328c531a9431446a18dbe1a82351c6df0d9918be36f862e89871adc26146a18d66130a34fc6b90985116635084588c331a8c22c44298d3e10a2003c619000d28ce2e181451465299609a81638936058a253c495094d279e226848f13cd17d624c85f48837124420d4a078942281a504c49d14110f9e27b83e692e30aac4b8493f894224fa2c0c40b0b010476206811c8973127425c44b7893a12da25ac49d096912ce24e84b288471024211441d88121072210c40908410f3e24f83ce8977127425d43d1893e0f421eac49f07a9181e25086068bff12842ff46038942180a0bac4a302e905be251816e82e3128c0b84173894605ca300c4a10c011816250860494bb113c52e49ed8b5627b249ec44f127924c6251893082ef128c0bb46d38da616ca531c02500e529862f083bc883710242cc841a94bf0a7414f88a6936716444d94a5d893a122c1fb84b480fb121c03e463b8b2218ea49ac141126926ce20384871365296e34d86ea94b305040ab4a5789da14924ddc5b9090e17724d9c5dd024a26ea063c4a10ba226ca061c0c3018e005231dc4870c7512a624a84a894ab16f44a246e58b72121c2c586ad8b661b5437386e50bb91a2636a85b085af) (ReplayFast.packedGroup 6 0x5cc219845f0969115624c89c90d3a115424d4b7187ea12d42178433079e11bc0b74835839620d2588c47b15b50b860a282e0811f023c58848b385b22dc240bc21f102d22ae0e988aa853b0a744594b0d843a2c324a6c44112992646283899087df122c1f74b75808a2c221d0c08907412db62258b6c93a305f44e8441b889a106a17dc5c305f6126a4c9c27f13d90f362048992812311cc04883cc958b2b1415e463b8c76115c4d948f98296128c2e5849308e52376307815c91830c4c113483786160cca417c44b0912278a357c8f911ba071c46041c3905e070c357889b03a620da173c2e708e52dce2e585e8838720bc41c88a3038622da5b8c19303fd2dbe11588ca96db122420e4b6b8416067c11d4b69857a13bc562c2b70afa1682365c30b0d950ed601884f1076901960328ac496cf09440fe4831807e20c25b2c04700e502be08280ae96c300bc5b04b6389da2d6601781a88aef15dc13d4b5383aa08a43e24a85805206a20f6c1ed15091196265855c8103087c040446388ca118c4a04b51841e08340dc84d0968714440dd41b983720052570c50d0a45197626e865c950b143453fc04703752926295854880b7037c01d805a87fb0e5c1fe490d807a243250cc3b31509284e297820692e713f428d4963807e243628181b290af14bc42b49018a5e22f246fc54f09a1236601f896282ab050423d815491ab18e425548d38366231e28d86810cb522f6041885790ae09a2459c299115d22ae10e886780360632040c08110cd007e00f818c90df0dcc4b748678a5e09b442bc65f040d20d601f8501106309b44b981b28d2312f426085488c571a4431548178102081a409c31102f229fa3ecc02501ee2d0a3e8c7d110220f7c40b47d187b60f9440947938a6215623bcc045118d169e42788a1045e2352015c02b09d60dd41a8454b8a6e13cc11a855c874308cc01780b6834f08d40d342278c16292411383a10b362d5a1d0c60b0b8a089c50c8603066a0cdc2a5848d0ae2284c2d585ad14921e4457084f50ef20ff41d085a70f26179449487d107ba02d446e88c11166215c5a847d1866a1e4419b87491156215c0818089016e00b43ec88b71146236446f88671072237420881c306d21f423ecc8bd1202243443786af08221f623bcc43708621de227ac4f109ea17921d0c60b066a0cdc2a5848d0b8a180c2b882271432284c2d68a490f222b8421b843107421de61c2837f021210021d0c60b066a0cdc2a5848d0b8a180c2b88227143229243c88a130b5a16ac5ab859b0ef2179449487eb0ef614643ed87d70fb21f5405083e5074120be41881d50396078441748319062076c0e28834918b231446b483196a620c2462c8b10452216a2d3c5ab0b4e17942988b628b4f13dc15885a691572314455821d11a5215e45588570452234a524c5c50c1612445088a489433124c2a885e88fd71fac3e248c7804e01e2426c2bd02320a22113ca130c16171450c42238446089c42682251095089e1138b58844721644568223118d1e4e30585c50c0615ac50985ad0b56182c2e28603142e2d9449485e509ee1e4a5b2c60b0b8a284c21885990b5a180c19b83350f22091c0dd8009001e152c24980b716ca069415884f30bc92d96585874896c713cc50b4b6189e606a25afc2d906692d7616f88c896b718d435843ef87de12ca570cae10a452d66117889c96af0cd4561c79105b9292650984310c1617143018ac30bd216645244b55962e0b72390c2cf0ea9166624885990e42278a4d7c9af0b692d4e0e7889696a306fc3e244b781162cac05741a789e6069a229c4850142056a0aec489089612da0a9c15308a605725a7c5090b5d2d3638683e90f012d2e23c844709512d2630186050b5a27c2253c477094d2d1e18a80c2968b00c45a1c08501612d0604480b0967f00cc2114b3d806600dc20e4af7826a111c1848af715b72b6c2544b3588961224599857d123a2cd259dc4ef0b452cc64f18b3113d1152e1988a130b8a152c2d585ad167324a42f44b378296060a59ac5a309ea1072599c9e913c60464598c03502552cbe22e845f05e51fd6105823c8fdf1fd451987ee8c4711343114b2d889a0e1a595c02d00621072061c14701851a56179869505d92ca627381fa8187030c1c4c14702ea05cc09d8388964f285c3024b25818a032400a406b80d6019400a41ad805e06b256ac9f11527180450cca190c051e463c88b1694d705e45494475826a05041848ad502c50e8619e847507421a4c535435f829605ca065c35f01960f3a591c67b0ed12c0e1958b02964309340bb4147828e04e40b84b1f91b60cfa4aac14712a92c0609c89fe95e3082c11f4ab58926155c2f442a19472049415046c38c521b0a3c8c7910f1d2a161e58400944f00940584793848e08f23c8c791160e0b2c542479185b20b2c3c8832b066205f458b8793141a1cca4a5caf115691e4e3c98b010b4a2bc448a479382821e4c5288643129628e43c747938f2624962218a268cf7249433d8aa0963b082c1764b1b88da180a580c48d15852bee1768aef829a0a1a561ca130b8a16ac2f38ac30bd12b262bf828694d304ec5344a7f819a05ca47ec48b16351e4658b88fd15f61d843c8858315e212343078b1d0f26272e4e5867f0de628023c8c2cb14fe1e445048431087e2bbc564879294ff))) (q (q (ReplayFast.packedGroup 6 0x297e52f88f498670c3c113422f931a2e5a00fc4df045e007a618c30b16bd22061988880985f151442c4bc982862964171809717912b2e23d8aca85df16f41774acf82962b3a616c5b918570b444f94acf862e250a048c0910c0d282e1688a0a894f2b3c30343bf87b6129c1df86a693fb05c44fe817698530c2c10c445988b2108c4f483b7089a2a5a570c52d133d21fe21988ae85bf222416f887e91d313b457048af80a606ec028843c90fb0c2c58e4021853e0082435c877110206fc43e429385262194457829711490a4e149886b052a21c2149c29f052623a2613c00f001601ca1bbc3770a4d198e32d8663036600141034c2588e205da611c3fb089e12ca610c315044d05be1fa816e855b210c1b6890482a30ab448e4117822e054255bc443156d29b609a8a6c935f111c4d7415588f605545eac9b10d5212aa5adc58b17a92c860bd852881e72d6c079462b8636052c545893f08762c82030c4d706da0184315833e958f2e9411f81a482cb15f41424145828a04d4181816490970ad456342298452212a5ccc31b029617442508b98983f024456749398296174449c89ea8073113401c4bf98c7e1bb44d4453f8a7e0862146c8e9115e0a3447a487b890e26c44de807d10f6275a44fc6370dc601f4378887b823e2fe243cc60d02b9213e15885048b4f227c45481cb113108a642785a704522162427c22f0456213a425c8ad1096169a431c87b10c6104443c43618a260d8223bc5c5091a18242f343e988ee0fa425543bf892e11dc1df4b71892217142f14b55822e04aa1e7cb5505b505be0678b7102f6116c22f83cf087205ba60ec36d067d058e17e81350282058a320caa10c822d2a254c47b095111e623c84aa95872b0c16d4a058c1228125b8c17b16e1186607b8618896f102425b4a999532181260dc9c914e1306609a8936982f0c64553484b845a212a60ac331122110362dc85de881710342058286982715c41e84095842a02525c0c2d91701304627981930ab90fc60c8801e87a303441f8838d871a0f422f5c5570bd528a62c78aa4893f127c514434b86961072607c68f0d7d1aee2c286ba981b0c645494aad88f62ab40aa4c0b82822992604c50b0a452a0e4c68a830029301e4d68772980b0c0c3fc4c0393d2108c226896e947b0d2c21149c1938228f41924c0181562a5a27ac4f50ebd2ffe105825697fb11444e04a3d8d0a26c451e49ab828226aa5fdc59d1339176e18c8a070862176a5fcc58313392fde0ce823a921b07244864bf585b6221a515c59d1455185630a889297e72f5c35489b113992fc612e804d809a06ea5f7c4f109de278a5f6c02d02592fae31182b313cd156e265855a8db72fac36d46af8fd61abc3e2469794ce1a5c50e4beb93c22d2a52ac58914a90eee1a183ba944b110c23f8589179628944eb4a4588922912525c327149605620c7c01b031d2fa64fc876686a70d4c1dd4be78a1624ba5f2c3f90ac12f8e18c8bd096ff167c1a484228b03165c2c0426784ce2dfc38d4be186322c724eec09b02b10d1e59580b080730d1c3668b2b167a00e20b1c9dd02c5287623f8a1c97bf184c47e4bdd88fe275a5edc3fb0ac12f661a4882e97af11e42544bd588f22bf62238afc87c31dec3c383e10e19268620e89a113d1288e51181589123162c44844c38876130a5e8c20b165d2e665e884728b3708cc5cc45958b3616542684bd385aa27e21d1c23d0476150c1d14bd18ba2257417985418a820e524cec44b13392f3e0cf823c979b036c12b40cb87ea032a10ec21d11612f2e16885b288fb0e2c23e4675890619d228ac5f3007a14525e4c20104752abe2628aae978f229c471829310d92f1628981ba974313145d04bc38a16148244ac24303f11d8619e889489eb0cf43b0434d89ea0d325e0c2af158f00cc0d542c5958e0c241624bbf86f6149a426c84d05712ef654d806903fd2eee4b7882e977315e42d184c50b5d2ede225899d0b522db21a8c3730d9a0d425dac53704312ece18183090ffd2ec60c9823a8bd3182c2f44baf83fe07dc286892e975b0ce4199830f0c212eae0c982408e3b0dc438e4ba982320a941434ba782320bc250ec44314392e9627981aa974714dc2ac4ba1899615625cfc4c7099e168a5cec04300e52e6e221878e84f70e1c13d442d885a11ca22cc4ef09e2108a1c3c4c9099e15621aec35d070d0e661cc8458973302240594b9784220bca48fc543047d141627b81aa84f713bc2d04063858a0b2413d850500c51916322891e8bd317142f44b95841609625c9c30f127d2a6e54d81fe8ceb16f433a4b919166064c54dca9b00e929c61838a70971f0b641994b8d861e2a2a5c5c31306692a7e1ed8808870b0e1454f8382971326440e14b8789ee168a5c2c4730a722e124aec4a10ba225741794b858ae20e5234fc9e9089a1a7a5c1c19903ed2e060cd82bc91f7222425888fa96ff099c13287c48c3b18744434b7d84ca0ca236cc3011356115c4e0461d91e212c447b45db8c121b621c0ca250bb5029605280a900290d561c3838109d60d5230cc043004a01da261c615018d11f6203847d0c31018e30e84c280c301840008062936b162c4da4289857a0adc2be828896f70c5c1af4a05940a10c44ef4b798b8a180454984310b312dde2d58286896b16244da43f3889e0fcc25a417582ea) (ReplayFast.packedGroup 6 0x13a44f142c38b8a1e6a147c103066d001e2e88007063e0b4416d85fb05f21fc200bc28f10e5001e18f800705aa0b6c2fd401188962682003c2f70ba2173414289d50f6618ec16685d10b9a0a142e2831f08d2117425089a1000e278c16d8b3105860a3408a84f90a2627c2003c45d0b8a17343d9863b1342001c17e85d1050a106455785a3170e13a427787b7081e0b3417b831f05b60b0c47788a711e62dbc00b8011001a051c0dd817b037a2a6c1b18340802f04ac004802703fe06ea003c7b30c760bf42e885cd050a0bdc2e2831f08ba005c3fd893113420b6c08f80068ff70b3400b87fb05ee05a418f847113f90b0e47182c311711fee18f8bf4802f0bf42e880170b6e28b43da47b3859a17442e682850b8a0c7c09782db0b4a2294471463b859a0bf42e885cd050a0c7c238883b0c760b0c56188e28c7710cc23882f70f6605c40bb85d1063e005c17e883b086216dc42e84af087e18ec51687fa90bb1814428c253117d1ece23885d1063e005c17e883b087e16dc4d987b2907710cc17b844b13fa1cba170cc230301005e2e285d1002e20ec2db82e10ecd20ee2e287388bf723b42fd88f684f313cc59440df832e08ec11e85550161005e18e85d10b9a0a144ea85d10b8a2002003c2cd10ba238c43682790256005c016802710a220ec03f80df0076001a54cc12f157129be15e85e116d128a61b98a6e943709140fc45498a560e7c2a449ff839623624f2c0e1106907060fc81c10f8923d62c182bc90e300a40f7807290cb303c28d46e180be13de31486e0885b03f45ce41c589b20714280851a885700ec071805e85d310ac216429d92de13dc4f1429b91ea0a74432829b10e10b9e17482e681d70064075805e825b0464096499582962b0243fc43b10fd24e62e88c0c91370c6c49c434b82f22d1a030c01d00c1061623f889a8047008c1a5405b8032016a0afc15f03090d06011834093030884570495d846a26020c7c1d7031d234e0be89fe852f0cb44694113852e044a470c53113c922de07d8b448a8300a4622442784722d82049c0930a81018e2138062916b00245de489b8886286a162c135058922660a7895c912f110c514486995ca2a822d3c14113b913960128aa8815f009404480ae8697139458f8654834b00cc15781a483bf00c41da83b7165a2af20ecc48f0695073643488e0838307640e085a7038e073445141d983be22d40e881d9116d077e44c889703be226a0e0c1bf038a07023afc75f13961e124adc4df10cd249e4ca801e894f249c21d89ea87ab0c742b880d915320f542fb84a685af05ec1fc817484c3098416b45a18326256a20ec5a10b46317c5b643a387160e8a15ac9e3056a1072631c2a90556108a630c2290f89054658e8bd102a2107262fc2b30665317618b89fc96e70f8c5b94c5b861e183419a44bb82fe12ea5eec45d15e3117c57a4acb8156155c57848db888e2b2a098c5c302611ba65ee8c5b0dd10ca646d832898b71a945e54c598d0a282a62bc48700fa315631f86ed13ad314e46488d704422442628c2d315d504c618281308d1305ec5f24185894a061231cc5dd137a1a2214ac09b0c710a3614a828c989f1bbc31b4c4d8bc21562625cb2b1551122e24584b29893041c05a4c47891a12ca0c7c29b031d09261248334988b07bc427491b855e246c11d4a8194ce16245404c1d85a6221a29ec8eb057e23da265c31102f2128c0668c09102629ac29e846b029210cc21d88af0996144410c825c8a7b05e40668c091026095c12f81490a7926be16989ae940b05ec5024b0d82f630224ffcc39086627fa528c60f0671265e18c8b0c83830704466494785aa2702261c31b0296130c4fe43e9928e0fa24bfc5c318550d864bf8360928f251c58c498b94a23114321457d86f610120a8c57d02a1163e2e3898b132d0a862c782cf05412dc600e8c1c917716745b848b59176075445a4c4593622c62621c32b044d275617c89d491a71e44195815c875700c41d548c78d46159a1b6c1cf0a020db426e88c70be515de0228072807f140401f88d28227044c2bb47098142026c3844c418436157a429c09b10a523ee47d88fe92b3193c21048db92b22f2a46ac47b0286026c46a434189ca0d0446d8654967f00dc59f46d3888616243694c0585fa30125b9c47b0136099407946318926155c5b94007800e18c405f4c3f819a030c59586cd02150246493831b0ba210ec0488172987b05e41994b1b829611ca54ccb1b153130ee00780b08973183c25c4c3982fa282261bc49108e530d617682f3029a266216bc2d70d6d03ce07984aa8a7715c430143958a760e52604c0cd16f52d161d78b44909713b460444f789ee212a60ec4d718392e160a585d106360bca587c97b12d625a4260899e8873139c2ac43d5863a0364303846d08e20f5421c8176961b18245bc44b588fe12d248ec40b123a15fc2394a5b961608ec3f448c38c9e278a2e4c59d0922183c364882f0bca179c27883ad0b921572456c1ff03fa06640da8a82880710044f384028ab7021c058426784ce1fa43e782630e3d138e262855a831f138c0c748a1894217e45c243c98a720f241ca489d913a2c3c58688c2913b22844568221113928762c486f114b6287252fc3b3016923d652f886c914b23d414b886c852b0a54148829b11490a56453829511c5)) (q (ReplayFast.packedGroup 6 0x112c204849d006a01e4004800d0d9a2cac0858093010e173428980cd02790236120808d047504463f581d7107220f40e888328127122422580790d9a05fc5958bdb022a149c16188dd0386021e2e38087048202365f78ba2810f157c630407982fe2f6c1618bb7006a0454293887911ba158404381050ef201e4023804912ae15e45dc8ba10566090411481c0810f05fc5ed82c3176e00d42448115090615841fa887911ba112c204849d02920acc2cb859f05ce0ccc088808d0abe1e4c2ac85330a6e0bf4043811702da096a046c49d081205fc5ed844b10f215841fa811505862edc01a88dd090605242cb82b306660444293808d012504461b0831100a22c22049c1c102221b9c114408d82fe2f6c1618bb7006a237443c8483022a0524159833305ce165c11e82c302fe15841fa809310f223742448409093a083c18885d701190b9e0bf8bdb0586120c08a80350b5221e446e81490b2e167c185841c8293149c2258409093a2abc5dc88af03861f1a01ac99d0292049c225817f0ac20fd443c848905862f6c14884c5098e15cc26489e3006a04540ae8409093a16bc4578b2504b6097c04982e7065a21320a4c44b09120b0c0bf8bdb05222fbc26484c713c6267401a84830ac20fd443c88dd0812127423285d70fea1f9c4f78228822b120c244817f10f215841fa82c308962f6c204849d162e0454282857b0afe2674148812709920b34235806b03f20d845ba8149102515fe282859f06a22eba2bdc17f17b6112c24482c3022a14142418b1710f215841fa8409093a2db44178597175e0ccc2bd831116e915ee1b08be703f114164b782b4822b05fc5ed82c3089612242418b1711ba15ec2bf8bb710f215841fa8409093a14140fc85e706c20454095436186c2144c2d745e7889612242bf8bb70812127426484cf05222aac232450582fe15845ed82c3089612242418b1711ba15ec2bf8bb707ea102424e896f0a0a17ea241c17f10f2120c3ce457f967a2a52241c17f17b6120c224877a890705fc5ed82c30afe179c241858b0b720b3c35645e79022112417a45cf8a3218e22e6c1c310fe15e41b0457b8912112c55882cd0521141641784cf0af6119214ecb3d053a1414601457f82fe23743cd428389460a1c141840b0afe2c6a2e3cb0b04761f12088c1c3113a1f12087c111004a043a2bcc5790b5d005e00b88ea8b5b17b446c45a391ae087e10f88c88b230304319866c8acf12fc2b3421d9192087446b456f83e22d8a291c27d130d13d627a875c892f12442e385930bcd11f624b847c843f087c42d4515881230da229c12514722524229408d811a11ca277c0d3071113ae07d8a5e89d3183c47e446b962e07fa232c63b16aa2c5222ec4ed0a4510662b785ad182d103e1768ac905e5100e2e583dd892617aa17ec24104760ce42778537189901ee1458b1700f507762e58a8283af0bf40eb81dd11450bf646681d311510bd616786e485bf1e9c3e586410e7d023623581170116023408542c382fe2f92155c5d105e90a86097812d05710a4e21a8c1e852320bc368899c851b0c6c4ca42218556141210cc56106621b22106c4d903b606320d5c62701d505ce26284648033006428a417195aa15ca0b4c22101c6260432f826c823b11ec5ea815281ab167c4f440078586103c3aa800708e20f541508732800f0a843aa840f0586001c399408f887e268458340078832023c16185b7090e150c2ef86eb13c217142e68b3b05421d5400383130b9e174422e828501aa047417e8331051a13cc4ae8b3f09a209640db8ba4823b04bc2c88b0717ae1e3206ac5d10b9a0a142e28b3b0eaa001c189845d10ba181427984f108620a4c4f1812e811f1064003875506260b0c20785cd0b8a174422e8285011e21743028431023a050c243845d023e04bc0ab863f0dda275c2c189e309f22c12047c471000e0c4c22e80d502e2051c0b9843301a6023c1998ac3167a2cac120408f88e2001c18980d502e617dc2e885cd050a103c04782de81ab17dc2e885cd050a1064238800710260a843aa83130586103c2e785c508da117419880d502d205dc04781ab170e2274589874683570a3436f81ab0806278c1dc844d07ba23c4484829111cd06ae09784ea82d310cc0b4825d043218ec08ec9a10b4a13aa06ac28508ba0354219816904ba0834534811d170e1fc208ec28d04822cac2d240d5850a11c42db817701aa04740cb828d047a13a450d411d8286121c26885a3036e0a3412c819504022a8c2fc811c81ab0a1422e80d50b460a340d587f180662cfc275c5910f1d0356238817701aa050c24385b7098a06ec12c820109d617e608f81570c6e19f413b82e489d7047455181a1059e2f1a20cc007083217e4126840f062617342e882850fe110662388007062624c40bb84330b9a17e400382c3081e050c24385c508ba10644d08b31023e160c275441986262d5a150c00713a21d54161840f0286121c20c85cd0b8a117400882a090bb17342e789d9164d20ee0a1848714461bc23fdc44b16610b7e16f88848fe323fc5ae88ea8e6726fc5898734854326fc15087328f67002454746db850a23aa31dc00b14e917ee5c38bba89d731540ab4419823e055c31f86ed1441001e0038772881f17443b24341888e162c36d8aa485fb11c422e8171028e10cc59842cd89d6) (ReplayFast.packedGroup 6 0x1d241d383e7044504864d6813e80c70b444fc82ff0902110c3628c2b13821a0c342868708ae17042df8123024219dc4e489b10d4a17d40ac85b30b6a13f404c858d0c3e018c09b8454827f059c39c816702d62c340bd816f01021e3c09f85ef063e1e243b381430b860bec379847d17be1e0a0b5c2d102ce04fc5f48167027e1c3c40885f71855059e616813e82b7110c2c48414827f1e6c4d6816b02b604fc040870d0e6e0c740bd8b0d019a0b5c0ba83fb02cd05ae0ad813f0e221cec586816a82cf0b440c28aeb09e904fe4d6879b02b6059c2c4844305aa04fc374872e827f04e439685890902110c5e582b30daa09944d8813f0e550b5616a8a250ec90b562218589056609940b6874885670b44194416782b61cec40f816702d728943b441678902110c2c482d117961b5436e89bd0d1617745be85b70bd61d2a0adc0810f1d04e616a8081141a1e3a048ca5302710206168831f0122059c5fd811f01021cdc0ad87330f39056e3c686fc8103059c0488bfb0252047c244844b0b3a278c23b879d02d603740b78b210d1205ec3c38abd0ef61e0406183d906ae0e2c49d848505ee1d940a185c305f60f1c37986f50df626c433f86a50d160b440ad82e3148a0204191416b85a21c341598781090a02440b384770f3a27e40b58764856702440b384770f3a0acc16dc97f0ec90ace0a583a88427084c179416b959e0aca0b3c75501220c7c244816702d60b84304837e82d712240b38b2105b602440b5878b093d05ae3868091091205ac180879c82d7182408a41678eaa059c0b585ef06fd05ae0b380910e6e1e744cb867b0ec9059e3aa816702d605ec604829193961d920b5c091089605ec503879c82cf0b6c048844b091210241c786090b8a281c259859907fe0a442c985690bfe180c21b8a1702ce05ac1c9438f8f3a0244386849f06032b3c40842db85a20c7c225809105b60fe41c7872d06021d621c7c31f089602441fc837f8e6e1f9c3ce42db85b61a2438642db8122112c2448409093a0c7c06e82db14ba24f41fb841b0c46279c1a1818114c218ec2c985e107722cac1c78a6909a20d6c285837e85b7037418f82d105b60f840c0856107ae18721f0c2d1063e0b6c1f084b701221bb424f44b7889612242598091081223e431883a710a61d221f0c3e10122182424fc7550f3a2f4c3b243e181221224204814b0b96127c04885cb063e0b6c16880dd0896122424e83e1159e1d2404d84b70eba211a233c71113f21c0a1e4c4670791184e26a8a48841b006c10644e581ee1392274c17f09d1116e16c8b908793116c1e4458f8b1e17922d3c4fd14f90e4624385a681231e6c04887d882bb12242258241047a02241a34091863e1de40ae86130f26122424e840907220242045c08b068d0c96519873886030c0436c89c10dee0c92408c2ff05a22ff415947f1963a082c13e85f904b91df6224877c8fcf0c0416a8947125a26ac37bc11f0d0e10944ce86a50ded1de63bc879b0fb31d9443d8c588ef31de43cd8c2d0f391de618f87d903020e443bc47d982f61e4e4d6873688ef167423b478d8c121b242ce88bb075a20ba1d4c5cb081212742ce8a2b075220ba3bcc14b091210241ea8b988d9f167c5ec4391862e052c244844b081212742e886cf08e607641c88a691546049c3bc478b8c121bb2048c14b01211de613e89548d9f2cd42e886ce859b0b3429041d9825207623aec4b110a91cce18089c087f3281c30483f903011bf62ce882f17f604a4246860911760b8455e46ed863a2de2373c85d152504e64948a2a812b178c09c813b0866130c24880951662266414640958922052c1ea84090b3a02545cc45cd8416173236bc2ed15de0bca282c9930a091b464e58702883f1d8c4e58752812b107c04a8a2e8d5b10245f785328cbf0d1421042b38e92099415945f981922c94052819d0d350c9e17f8a4b0bf20c9a31fc7110f162dcc3a54639824a1d52319c24303ed17ee0c9869a85670bfc3a48327056617e63418457138d17de2db85eb82960c5c4a045e78312224a20acaff0829122e105814b019a0c5c2f1893104ae0bcc12e813b091614444a845e3829631722ebc55511bd04fe2e8831908322f84105827f05e604fc0ac809716d608ec4ec81930b9b2fc45ca432191fe0c8447b45af89e20e0a2d4c06f03f513be0a384ee86370c6c4f5454d8dae153450b457f863a097a2bdc6050c0610ec6124579951a0c6e18d843b14f11546100825885bf0b7c3ee453b92461bf21efc3df0ef5122e0528b6a87f30fe42454513872e1f62170c2e115e5021e2e5848d0c12021c49c85510bc514164ec8c16897329bc11e44a383262eac5a0823c89070c4c29d4009801230ea237c02d025911960c18892883b121c2d3858b17f10fd6236846f15e90d8615d8a41047d0bf604d8c4f14b10b5e06682d685cf0c4419942c38402247a159c09b04ca292a14ec14313b903161988888814f124c2ab85e8812b029c1c8814f018a0252149c5631729083e13182d31195075e2688555179d07460568bf68387216c6138a3e83830ebc120416d84162e120a4c179171d04f644088d6822b174404340938b7a2f22043c14b09460c6c5468293127d01e624684b8806b05fc5ed844b09120b0c08a80350a0a0a7201ac17f17b6122408a85270ac20fd443c82c311ba)))) (q (q (ReplayFast.packedGroup 6 0xdec13042d18a5a185c331426d81ce20c4136897d0d210afe12588fe80c303bc1cb83b7084e24140de8369057e018448742bf803a06f42b781e711ee22fc01e805f0c4a1a3c19f84e1122a0afc4b888ea859f09440b842c391ae0c8419a87e88567253c43942ab8202224a0e2c25310c1063626c8501038a1af435f897b0c9a06cc000818c8527284c001818c8167210c48282ad003a135c21586c312e501de0de80251046209c08280b3121e072c45f80470aee01dc1bc8bc4816704142be403f91ae0094488810510de241426e859b1192314c149836306f602cc4878861130200fc330896b117e1b04333804712e609ac438891304a20c82149c1050809008e1cd80228167244448784d5005e021407d80b3046623242968283117e094c489897309fa100435e83c3118d0a0e280851b0d02198a132c24d122503fe07f807684c3141c0f98a5684470914430421384360832102c4f1152d080e081889283bb156421c85ae82f7025c4888241073e05ea0d7c39d073e242c1b989048313244c0c2c24d10c106064bd896b15f2080c1028861000a130429781b310a2244a0bdc96f120905d636f890482b729fc4214125804a2e72090c12b16aa2e9a05ec0251535022e10d808a80231e543ce8011025e04840928755028202f40ad878f08a61e0205ec60f026e183c274848d08960fbc10d870d0f0e026c05e885b18962182092c1210eaa05040ba80350f36107438641218242183c092808f0e590496092812082b7183c10d80350e1202d442d4125824a1e3c3908a0c824b112c61c87368243048409241578f3615143c041258eaa1e3c240812502b61e6a090c1210436157c01a8709016a1e6c617878082431d5439b879b02fa29743bd84490e421b92045c22916162fbc1e04081814a1a6a008c0810116004409087ed0fca0c2416780c5818a055a090c08101160044090817b176603120bdc7ef17660b3c0ab40c5960603120b7c98d002a25445cb4157910e23dc19788ec8243020404580110ea61e6416782c504ea21f2040c081011700440908749025e022c0ab875914661d320abc60f026e00d459186d1164605040ab898b0ebd055e0a08ab50b6e02761848c188117183c0a085cb0c62022c3ac83cf0ea2262c380817f0671022e307848d093a04dc225803511ba1b2404583d710b605bc04e81570e2105be3c2815786120b3c47f832b0c39022e204808a825f018c3b9412180221e7409089350ead04860b7815702421e3c2d2812f1295048601a81210e1d055e0a089250f1e050449a813506120b3c4c58645138a0b1449b87830d4a18dc22881571476047c55286230ef905d6492878e82df04ec0318935101904861848120818b031447f416b92a2084a0b3c6110669058e04b82c2827f0c4461e4139892e1b6a008c01102721cd43a38acf027d04e609c87488277018c40741398272183c047813b0c1e123410585cb061627d41768af5066a051e0a6899a8273018c3988acf0271023e0be889280231d24008813f0022082c040830b05da09d404787ad0f7a1efc2c582f5059e26ec21286e30cee27241638a7b035e0a4a047c20b06160bb4597846307ea052c2f5891d0f321e5c3a985d3011e0bd2040c0630ee100460088163027602040b384870b72051c3c7844315ce2b7c37186ef0e99059e3b389cb0ead051e0be8311028e12243fd858313761b8c4e48a0105221d32040c17d0622051c3cf87690eb2121c0a185bd04ee048c1678081146a1e3c3718425089212243fd86770cfa0b1c3bf8aaf173e0b940d783f30ae615420b1c1390023082c00883f506162cbc17681630e5a2cd4091878e82c705f458082828023018c3988b0d062e052c38280630eea121c3bb874f05ea048c2c584490ede26a43b58489166a1bac178863d08da174c008811f02a612240318097013a1db41fb83ba827f107c3cc413b8e761cb44e5872e8273018c3ad874f13961dda09bca990f1d048e1678a0c8243121c4da41158926152a04acb25036a2ffa043c4110f1d02062438a2080c70c7c0318c070e6d018e03189b70241018e09180870102018c18f814b0f2a125422386b704c21aac35280cd062e178c4988133087604ec3ce83d50986025418d878f0e821e1c203889705a22f2c21487550b6a160c1ab850503ba145c3bd8b850336091c2d44087810e1d22040c081136e018c04387470e16026c13282d113e611441934081822a020435b86a70d62259c345853b010e0b444918b7d0e55020604380630e8e1c2c0408734822b021c090847b0d6e1aa44d881150e921c3414e8764822b018c18f81890bc62dec21d80bb01b2226c31f808782421adc358868b0d8a26b40908115010e2b3c39b4087810e048e08a812180c61e5208ac6b70d621a2c5058764818f04a42478a3c810f021c063811502da1cda08ac063063e122c39d408780c60c7c04384c30eb21e7c1a08798818f018c18f81890c29021e39a873906821cb2040c26502c5018e4d680870e6e0b6c58685ef018e018c168846680c702043c7813900c5031e38683010241021e39b8121010e28143ce4087810e1e743b287370242182418e89df0862311c1eb82f911f5021e09085cb091a020424e831f0f3a182418c84190bb6031c3018181086210d42d58087029604542bc8acf188e11cc12682ab1256) (q (ReplayFast.packedGroup 6 0x14000824700c622c448888d704561fa400280010047018c1228243041623fc3fc8c05060a008c3dc40219162244446b822b000a000401287c50482025c3ed847b11ae08ac3e284df048e244c2958063104220941358547041619ac33487cb03221acc0a185bd14b220ec0108a490c6e0e6408e40259162009446b40058002001401581bd00ba07940f18843066a021c127886080bb00ac0de80051222232403180011162089426f88d7016e0174489407783d601da05bc26b0cd6199c0c8896b0525017602e81e900ef094419a405d837a210c04381c4809f19ac0c888aa805723240318911000200ac46b8c5300ba08fc027825310c2260403b896b121e199c135826f03c203745318842809f000448888c90056235c629805d047e14b40318821122601dc48784d509fa013c3ed854704d619ac33386690d821ad435181810d66146c2dd89330286292422283be809f235c0f088430002080c0274077800223a4015405d8c9e1f14482805d00e72d8c5ac890f098a07840ad405d8cba216a015c91111920004458822511ae08f43e2802583a6075401540059192018c4888001004a235c62987e9047e00141298861130225ac333826b04de038c0738843121609840208076800b018c62987e9047e235c46489111226202c2f380dd015609bc403866b0cce189c4b58a131302000c002886101f603dc485884307ca0172015c1ed121d009648888c900c622c4112823d0fd1007e25082470626007c1708605000e2d24218843b033e2f1400782fe803f091c5694001800206f448888bf00c604bc46b8073004a216c116801f121e0c6c430802b01da062200fc91111ae216c0de801f10c200ac057c1f1049100ae48888d710b608b403189271161007e1168063037a262433581910c4e007c45881f300b6210a012c8d700c622fc48881bd0056243c0578861016e009401480f701f9009648788bf037a22c40fd80f7004a06341b18a90816f06f445f88d7121e02bc430821b04561394458884303fa0db416c8174815f018c2d6831b01c6039c10d8843015e242a015c91111ae06f40158861016e22c40b4884303ea092205bc02903e203e2039c8d700c6244400081bd1192314c296807310b614d440b407398a6232446b8063117e244400081bd00e6243c28084d5030a0c6c16888430a262182039c073047a22fc46b8c53025e018c00081bd03e607c44218335010e0b6c4308255122501ce62988d700c622fc00081bd016e243c0c2831b00e6210a05bcc531192235c45f8911000214b403181bd04d600ac33586670cd221840c8861b12d61acc2728085040e210c002895b036622c4348802f072e02da0c4c9e510c2018c07ec0fd1085061646b806318a60c02043c8d700c624444648c530a5a021a0b4c22b00c603f616d82648057018c0de802b116207cc0f8884311ee05a407188c904e219ac30d890d12260b0415f402b80c608ac26f826b0cd619a40c8861b0d66219c32a8969108624143488397005503b60f78248808717b4486403f961e260a014c08904662b8a011c57b101d000648888bf11ae008c48781cb030a06fc01480010f8a00fc42d823f01da2794430824d0086244c1b181af0b4d03b646b81cb10b6242c07688350e3603f4430403f91ae243c0e587c5122206140df87db09aa00fc119890b1192062429683630505000645f8023121e061446b81cb122206fc10d8c53045a193c42d8905007e0e844858397000106fe46b81cb1222018c458822b0f8a09040c6826b06c619ac30c861b13fe21820c2c8d70396018c2808843037e071c3e282db1226088442d823f01d220d40c2422183961f1448884d50a0200bc11982211192179448a852d0cc61aec3f041c79222086c327836d120906fe421891109aa235c03188b1063208ac00d82d51215008e01188be83131f4c30c83e504da2182043c0e31179008e48888d7062e021c3e288271046149c1b1818910862efc1ba837d121624141cd80230faa22c41de8a89015615dc42541898a4e0d8c48888d7062e021c3e2806303120bec16d89128313235c48888b1047a006c4ad864b0ca225ec314890d08560622043c1bf0392071c458884311ee13b42a08bc110e62454293837506fa24142108086807f010401f431b92ea27fa110c84f044214f218cc8431222135446b8063116208ac00d820d0f8a2594329824101c61a04430851b116e0ab218bc21b045a08ac42d8b6311610c064ba85f285ff2e4c29f86028497092c37342f583ca078c17a42fb89da195a17cca6902ed0bd65b3833481b7143c21e40bd817a07fa027c02916c9012e06d804b009d0b8621a84690bfd012e02580da85b725d448642d784860cd216ac0ef12c903e607c8338858713f44218397076e241415684d710ca2dc20f6c1ed1085039601d80e50181000628084d706ce146c35e86bf12f61a3c0d98001067d03f607e889281ff0934464407389ca2182020c911121e0e5c1d7804101fe135446b839700e622fc0e5850105a2232411982c303de1f12161c23304960b0a039c04703ca2d0a020c9051222243c46b8821104a244c03988bf01fe072c27e852b09aa169c309836b06ca1b1c310897b0d461a8433781b30aca16fc13582ff00822acc24d4073820a00a402381e500e503fe10d80af18a5010e02180fe84c3) (ReplayFast.packedGroup 6 0x20140868383076e077c4038359153d007600c890f11ae210c43080e3007606f400180630002007448980b309fa202c13884f1075a19ac333819112d618bc351801f119214bc04182090aca274c05f401d803a210c43082470a22000429888d701c600ec0de802109e600a41e182ce803b006448788d71086218407181bd00c616b445f401990c206f4001884300c600042738019122600940f380210a6e007448583c51012008c1c6855c803b0004010853709ce00741d982370ab90076458801b11ae038c01d806310b6231403f8989006e19ac33483c30c4e18b400e83fd0145009646b88611226210c0718063117e17b44b14019908621840de8019117e079c12380219162235c07180631192087445e8269097e013a00cc507000214c427388d710862184071803b037a008400c84d111c2268c2c7892f07da092c2b940218a0e000429888d700c6232401f80210436087401288e08043017c26088bc8033018c000821b046e08d402f826910b622c425e83f10cd5000e46b88430032243c0f080030e81007e02d80008007235c4218019121e000c00f802f121603bc010402f8002000c00f82531226235c4218019121e078401080dd01d2216c4498085058622dc02080b118920e1401788b3089a04dc235402191ae07840318245049e09c419a866b03c60644458821d0419007e46b88430032243c0f0800300c62184071801f122613f405982710cd6199c36086a30042242c1b783c50ace25ca010c8d701c6078403182710cd6064400084f1075a008402dc5370a96157410988b08043235c03188c90042020c42b81e30436087c6248338803f235c421886101c6006400f8002806f01fc2c889888053235c03180011192020c060862f0cce09a410f80370439007e46b890f03c2018c12382f5043a22c405c820c8033000c000850d09ce263c001850d11ae210c00c801f121603bc014804d00b6000a014c91312160004273850d10c20f1401487d707a6149200fc50d003e2184026805b83d6093c19a401f8032244c00084e70a1a235c03180e30052149400e86290cda09a410d801f0766109c2ae8537004100a60f381eb066a090c010c8d700c6232410e89008033000403b89a48007000c45f884300c6000446b81c9005200644898503121a010c32d890b0d02016c48782db0042134c27882ad12e5016e46b81c9007a018c00084e70042017c06e80e910b60ecc02e40218002086c275801f8002168c462895d022a008200cc8bf000600a442188d7039200f403180010032243c280801f00e6242c077836f00b501ce0e4803d00c6000402f80dd01d2286442d405f930a06ca00fc24d043a007c10f401991ae072401e80630002139c00c89db12160d8c077806100b713dc00080eb00be216c00d8427116100a642188d70392018c000886101c6016c48784e70052244c48680430cb225ec48586290cce00741348525043605cc27183b30762168c01088c480b7235c42180e30392018c2d6402993220002001c003037a210c45f803d00c6000446b827900b6242c077804312260184014890f03f60dbc00f827310b606ac335404381de010a014c0290001018646b80010436093454e821d00c2087a014c5070a62095401483370ae6034406c818280b7000446b8003037a22fc421806300b6243c0fd801f10b603a40398043122501ce46b885b01d2018c12685f30b46261202dc8d700020064489890d12f6199c03188d700b606f4000805d0766216c0748269118a02bc10f405d88020364232405b837a037407d810104d20ce40f888c4803314c41e58507005215ca001c063117e06f443088d71086038c00c890b0b5a243c0218913000209e407185310052141c2b9852107860d8c1f6855d043609a433586670c4e18bc215800301c900761b18371085600744824037876600da00cc861003222fc46b884301c6000413c81bd007a018c02d85310052141c290857306c60fb41b8855d120a086c00e86e080b7218445f88d70002244c12d825f121a1b2c32c885b0c52016a00cc8bf11ae210c07181bd0002243c0fd801f10b600fc00c854b075a0ab201fc0631192087c01f404187661012012c4f3035a00942684037982206b2015c7d1102a20641ec881a80530c4c27386e6804b16542c74021846a14dc0d381a9001630a45da8335056227d200fc1ad15b2109a002c5530a9900060008005048e0084000801f000a078c16b80210002007c0f3890f12262444295800509aa088c03181e7121e244c27e81e5108606f446b80e3016609c427c81b7048619ac5a488ff0d6a203c182857513861fe200fc001000a091c000800504460014000824312220004002802111ae244c03180250052086c119885b01c209bc3358671005624144bc8037003e23fc19a884f055e0a8c48a887311d6044c182879c8053235c03182450c9e2184482802b10b600a40448b6316b201cc48784c7016630a4147402b89ba08b4070854912fa09ba012c247004a08cc42d821b00c6244446b89130f9e091443080e104de19a435988e9121e07843098843072e06bc0bd402580c6244446b89130f9e09143f4826710c20c5c116890f10b607841d0884307a2010440483c5121500860128021116224440028001037a235c1158063048609ac19a866b03d206444ad8842804b))) (q (q (ReplayFast.packedGroup 6 0xbac10b821508321744250840908f6091c0dd804d182e011c2188a170b3e034c15e805113c60d141d58349011604343e287eb07ae26ba028c47b091e105c2af89a709f60434114851707ae26bc3e24043894a18442e885230832102459782ed113209fc021805104ae096406489d901660052028c4a50c221284204805303760134023805104ba17f44ec88af079a167c21f8527057a047c55680970b8e2c2c08840e38fe22f8413f820b17c610642b8856b13b2075c5b5859f033e1a7c04b810702061fd408f815503ba1f4206cc8c30571034e154895881a3034400087c111b62004068c09b0c821d92067c72d13961cea066c9350ed101960328a2e818f0c0c06240c38b962bd202dc02500b630cc3c7844108f6026c56d879c81832304588879c817f1eac4e787b08173082c36b40a38616059a038c4e70479009602d879b0f1e248435586a5004a01c4252800101ba060c41b40718f1e028c56e878f00e218e2057cb110f3d028e3c7812300e200043d740718e1a016c051878f12421aac352844100e20b643ce87411866291c2c4879a80e3016c051878f0136248435586a50d4e259c0a08441080e1254057813514ca0bdc3ce869d0ba230cc291879b0b1225342d8851706ca22b4038877a815f1e3c49086ab0d4a1e743a08c3305a62bb43cd40a38146026a02dc765015e016c460878f0002295439c405b80b6200c3c7847500b602de00087b680b71e3c566800100b61f0a057cacd0f1d028e23a878e8137000439b405b80b61e3a04cc315066501de18884ee8003018c000877280bf10c42d589a080af0cc40ff401f8422103a000c01f0002015c610807701321d5202bc00100be015c3aa830d0296250c05185cb05e6080400f847b0e4201dc3a486b702462bf404d86a90f1e160c08e866509220a7c49d85430461028e00f870c80bf017c05183410f3d028e02f8a310f35015e02b8c2100be028c1a087668147015c610879b1626017a02bc00100ad02663cd872116b501f61ef878680bf00043aa401f825e05e40008311003e2b0c19940578eaa0a443ce400180c600043b940438c9e318a00fc179062229ac0218812803716f424d86f3136219fc4de805e8003000418a82270f36000418a807d170a006c00f83310c55006e000807d02960a3413f8315003605b420c805709a2037403b874908f2026c354820f13621d040cd80ae80fb006c06e800108f61d9403b85bd08f2235435386a90e9219f44d889bd00fa296437885df0146047c04b85830a8609d4120823f13da25540ce819f16a2034c4ec857e8037000418a801b02da026200dc001016e0b2c05c87650e1a05e453588130696006c219845f15d61b343c740b980020c5404cc0990e1902de0008315187a1c32059c59f02520af2057c47b02b2054c22b811f11ea2512051c14314b216f42ef816305c902660a484ca803f129c00f8b8480031294000408986a228a2043c4610791020e07b812480ff0edc1024075890e2772039c19d057a00b411d40578baa2afa000c79d062211ec000844700ea1c3403b86b70d4e1aac358867713921a9431a8a010eca2b3c0a585cb0e920bcc178809b042a085c13a827d04fe015c0bb82f9026601fc3a082d900e501fe13182d3148603d40e782c680af02ec12280d301e603c413180570e820b645c14075862205e40668c0900ea1d941eb813080031e74188847b0f3601842dc870d0002086c027876504162c7413e807709561a9c35489c90d2617c42b1825d01b2034c3c3819d03a20e8c3c040778e1a01dc5a6400180c21c341888749013618445af81c3000101de1f583e30ef62ba43c34075821e030a039c19900e606dc12f850703f101ce0cc828b09a216545c08027150e11ac273822880c30c440bc805c80bf16e40a182ef1352103417182750b06150c100836080bb184419b405b88822932027c143090e0c142dc8a010de626c433f89bd1632296401789bb0bbe026426d404996221ee2021c45f086630fa020c487052a2d2a01fc5830b12031c3c7403d889a197a01dc48f16fd00765d7801c806f2b441c84029805201d2017c5c305c500a6022804912ad00961658aec80472a8443489670b12227c3c740219052220c0ed8874803f09341af401d905e07fc0fb83710a1a1c9200dc31d019a006c054838880370334085401988fe16242218a368003006446b80031086018c000890f03c21f3a000c01b00322694000401b9086006446b800300c622fc0e487ce8033235c00188430002006400d80dd01d203bc42d890b11260ecc0c380d90801006e00c801f048a006c00e890b11ae243c001806310860dbc402838306761c7c40580190002008440483db100e0edc1a1821f0f1e1fa44a685571019008603180cf0f72057c449401f8002006c00e890b11ae243c001806310860dbc402838309e200640de88bf03f6010c48980610fd2007c11a88c8803700640de802103ce07ac47b82451162235c001884300c6087452d80b90036000432a818b031e241414c8915076e0aca010c00109ce00744858019037a235c001884300c622fc021891300c21fa407f801f807a018c000826900be19ac33384bd098206444b588ab102e22c411c885a803b0064001806305561c7a00cc8d70006210c031800110c2038c00c890f003a242c1b7880b0e3e) (ReplayFast.packedGroup 6 0x2c5c02c80110c16310c44940598002060c02c8a4f0cf6224c305873a80b3111c00080c10e5d015601680390012015402c88c10021016602c80010f8e293c0a1867b07d21e8c05387a880b31f2400087a115ee23043e640558e2e1c6438a80010cf61c4a027c0d10f2900e6027803901020154386860f091a06f4023830514661cdc0be8c3900f22bcc1bb807b0ef6146402c83111089020600480550eca293c3ca4055809e23043ce404f8f360154016870d008e020404782cb0436013c041c0c70e75020602a802d00ba011c165832d01021e7419880190f1e01b4277408180461cdc18380c480ff0c14467402380461cea036c19d0016112c244806c80fb0334397406d83b2014202ec4a5002101563cd802d13a21cdc016860d037a0c4c19b82dd008e1c341818aa1119e190c4d8867f14b2024c07480e1033a20fc216885e808f00243b2402d805a1e5201cc1bd05b900b600480d080430c1406240098616002401085cb00f90086185800912861a340a68b1d0416172c0078021005a0b7413f82a30d3602a401c85f904ad00e60dc8928805702a409584588043011c0048021091a183c01589f480430c2c0048021008e30cc01682cb159e2c7401c827500b61e9416287de8043011c010802b854e21f2010c30b00122b3c0238039008e060c00485cb001e0f74016878f1286082c58e868d12360a8c11d83b5144e00844d2899117290026015830b07ea082c176806d005a00243a182cb005a0174004804700721e3c105830b05da0a8c11e854308fe0152004c30b04160bb41fa802b001201b60bf806d008e09f415185f90fe208ec11e8bff014a14c428880cb0ae5014e1c3867280130c2c10582ed005600b402e804704fa0a8c11d823d00120214041805304a62e22029c20b0b9a2e545d081d10371002612e82570a2214c40298b430ae6254c004405d8616082c015802d13a21744306841909062a2c301800f05ba16ac2b589d903ae01745b540558e8601543a2406d861e183419b4067875a070200fc14f0026007a015c02b0416019c18582ed05961e64008803905461e3c11e84810a8601543cb4067804a00e402340558b7216241c08aec808f00b416e40318fbe1e9449a87dc801f003c005822e805717442f580310f1e0c3c2e8802d0416106457a82ed029a011c3018a8b09060cdc03e856b0b562ddc0b88ba90546075c5b58183047a041c08183b5132207740158841039a245c48c81e112c1011e187820b05da174457a814d029e1064018878f005a0cc402a827f054e0a9415185cd13b208ec11e8571076a26442eb805d008e2ffc53f805b0e7e0086431802103aa074c416405d80122d0c5e64055958600c62e885eb0061011e0648b25014a068434d4031808e060c016803105b9011e01682dd061e011a016c30b005a015416c805d061e004202ec05505b200442e88af10ba2015403e85d1162e0b643c880650862112c5c6833111221e5a02acb1700ba0154187806700d901565ee805480cf2c5c165806680ab017458b806d00ba015458b82cb00ce174403ec20b15ea051c176405580ba2c5c02a806d80020d0439c40558282017423d8b1705b21e4416580670ba201942178433087e12a435489b100da078c0f7819504160bcc4c68055017629b2036c159012e1a6a033c44709521aac3528a0f015d0196599898716610176185802d8f2212442e582d900ba24ec1ee802d0a96010a016c5cb00ca0484016869a80cb124449d84590d3501762e58593017101461a3808c809b156c3564043965e06546018b550d2900f61058b2f007900ce3d981210066020201ec42312f2010a01cc30b041621f45e882a7054a0a8c4f48423047a08ec226807e8007129402d80d1000600040c1803d00620c2c5c781410e9200e45f585270082223438385190dfd00c618583f5041621f45e882a7054a0a8c211805d13d208ec11e80310ba20ba41db855a807b12940008003030600ee41b80d08007034418580028073157c0ab8c150099000e01c82d901a2016c252804700061d2401e803b066e040c46281a505620a8c3278a1f084500ee16c8527027a11ec02d84a506621844026888d182601f4255888b0d5204144d88849139a2d4c08f887700762a1201ec04705b2019c03680510c22017408188c5034a0ac401e81a880a317442918a828007129401c82d900a2149c001813d066220ac44681e10e81014602d80d10072011c252874900060cc45f5804d8abe055c447404790fa2f4415382a50546010e21189e90d361fd4278844d180100e6068805b094a0c2c56b83330c22010c01c8597132500e620c830b0072085410b84d10b3e066c0328b8080731744291841908122cbc44c806b115a00e412c81f70336276201cc1b503ce28bc00a82bd007224ba021c4a50c22038c2e88043042e011c50f804d154e16044ec859f05760ae408f864f01160ad2026c431142e167c06c4047894a18440718043008e0bac13f8217042a1744291841909a2167c02680b3057a0054592811f04be0144247834913c6022e21f8bf280a3129430884091142157c20b84fb0a4e019c028404d84fe106410b84d10b3e08542e88523028211ec154895d08ba034c0d1803b007a10bc2188433087e00545928aa700aa2f5c2b881090d521f444d886af11a205641168906808f)) (q (ReplayFast.packedGroup 6 0x47c50e86970ed100860108a81008e1cf2010c74518a21da200fc00b0036002400f401b8012003c308833505ee001c56b80d10f2e034400480550036207200fc17f106d003e007803b0f29003e003873700061e6a003c00b0012001c19c817f001e004400480a301a1003e0048b8b000f007c003800f01a21d4a007c00701a200b2003c611000e0c3c007820b1869003e308830f000e008400787f30012002c014829b032a2bd40a680951319003e010800b00122eb4308830f000e003c0128af50416106422f814d0dae019403584c9089a257c29081b50046015a014c1210152065434d40218c221e54005830f000e2bd40a68025006600f200ec16514060a1200ac3ef0f0d00365298b3880170054006817d00161cda00ac00d00b2060a005c00d0016230400a879d14661d9200ac00b0186020c3078b36801b01e400e8015001600343dd401d802a002400588c1106e0ccc18887c3149e1eda00ac00b002a0036307800c802b002419982f7026a2aec4b386a70d6e1e52009cc030535003600483388017021c0048051010e005401d807b010e008400a802900260074364800d02520024010833902fa1b24225840903261274005893d0d9e019c029882e801b1224225819300120a245b680d5001a019c38e8089116500760048087002a00a401081930026112c204849d00da002c367804b009a05f42b08a5d003a116c5e1804514ed013604380150052004c026858300421274225819300da002c367804b023e183462b807c80a7064c004845b17862dd45d7404d804201b40048193105e213404284cd0e4a116a025c4090326002415b82890c46046c5e1845a80270084043800900960cd4014833902fa1e3c00a803b009a004a013c193054201cc01386328027064c1448ac50b42004c006889501bd012e0438009009601460be82e68097021c00a878f0c1a012c026c11f143a01f2025c087002a00a400480210326183415e8b690b062eac04b883b00f900c60c984b90b422252014c087094a004401d8086803f183402e400b8912112c025800b00a1005e00b80c4802b021c00a80210326002400f803108961224036845b059a1424286802903ed00c60108193001200c445988b5017a29dc5b48baa8063064c2d08a7300622fb42fd401f8042064c227801f00da012c52e893d13ce0d0c19781508097122424e815d009a023200fc0211862064c004801f116601bc185820b163a04b425c401f801216841858b1d08de17ea00ac04f010e12740108009002a0c2c04183f504162c7400f84af095a12c42058b350096014c0cb819500d202c411f8533070e2bea034c96d077208e41a94053817a08ea025c49d0096065c038404b8a421334205828702362f0a00ac087009e05f4004802118b61274227830b01062c7400f84b10816012c0348053032e06540458015036e0d6c08d80db1729014e00f820b03f207fc11e823b036e289c2aa809280972c7459a801f0416147428f804b047a08ec04980530161024e2a780ad012615cc04581b51729012e28e8b1d0816007c105844f093a06540f981e701320d545ca825706b2012a04cc51f0a3a2c74205801f0416113c24e819503ce2e5412b804b0127035c045404b8ae6012c2678b4e80d301a41ae408b803e25444c6801505e20a040b540878f2a03440008183010d02160108193001221344f38387094500c615e81190571008e0cb819502dd008601180210e85008e0118021006205f43d38021010a24d43f14085807600c2041c00915ad0086018803b010a008c0be807b05a601f401080828077002401d4085804600c40be800918b60c2c58e827505a61cdc162879c806300c402cc0010f2900c60c1802380620024199831105ee013c02c807b00fa008c4e5801b0ea901ee3b383250f3d01660048031007718345c540318012021402c803b066601ec0048333061a00c201dc009007501660428009010e026402c408780122eb2042c009183901ee188805880f30c4400483328037121c00d404f801220da023c2d30da500be523864914c900b63b18797137e1cd2004c02f0f222c5c16c8009005a011c0008c210021011e3b282770272182c33d80ce807300e43b1402d801200b40178791006a013a017c741005a00bc01a878f008e05fc01a807b091a183c2748a0900f214a41a6837701031e043bd85190ec101ee165806195d61e6a017c795005e0004004805f807211ec35c879c8073111c4018b110f6d00be460802d001200e4017806100b3034416f402f805e00240688796805f00e4004802d0436018406880550596050c24387350f322ecc09a89b9183629c42c385850dc61bcc37a86f9081a19fc33c8647005e0b240a2852d036225dc4cf40558f6a24d43ff40398012034439f802d05ba00e418a8179102629ac1a584710876067405486070476091c4354039801203443fe82cb018e1eea016c02d001200e43c882d9162e0a5c22580550c1e089c61c8497050a016413b88e5060a0c0c39d40598ed227ec3974055805a00e43c88219052e0b64004805500b900e601c805900be0b2c010874480bf00b44e8805900720b2c063872880b3002401c87ca80ab1224204849d13a2183400386010c06017c31d811708e614e404383a5142e0e9c0cb8240805b00e401682d90e8100b6004802d00aa) (ReplayFast.packedGroup 5 0x30e6e00043ce812f13a20162001c12f000e1c3400480010f3a0014001860d006a05fc47e84bb0f1e1e0462081570ef6028419e8859069e240a001c0090f361e5400183410ea9001e09a80010f3a002c3ca812f0c1a0014004879b0282001c03a80370f0218dc3b28967171a05842188014801700243cd812f02820104002400980021e7403188c10ee500062f780010012002c57b879c8017000404d80088003018c09d800b0002111c02440078436001a002c0050e91001e06e80070e91002e09780098f2a0024006800f00161d543cd80050b92234c4fb878f0b06101c240879d0e6e12640a0809d026a0c243228b9b0b8216fc01786a50d3210a420985b109fe135c50a400b80161c343aa80050e921d94008879b0b921e3c240829d0c6e306c3ce4011801e023c39b400d80121d543ca800d00161c343ce8011126a1cda008c79d0b72002c00287490bb2001c243817d0eca1e041868a5d0ef611242778b8f007e173c3a0400d800a1d243ca800d0022004c01b87c28027001417e87488023002c386400d80121d543ca800d02fa00143a4800b0e4e0c1453386f300ee26f433a89bb007e1c8a006c311000a1d2400487550f2a05f45c787410f3a098c03f400b806a00343c8878f02fe002c50484e90c1e113c293834d010200d400687910e81002e3cd879d006a0034005878e801f183c3cd400d8f3a00d43c7817f06660bdc19c860f096a1e6a005c2cb003100261458010800f0e5c04f85450abe02d442c4005800e002400287948013002c004817f14a100160008005001a017a002c005000e17143058a1100b50016223800d000a003c000847b017e2c443fb400f800e0014610822705ee1adc353896718161cb2006c00700b612442e5800b001200342ce8a2b08061a7c2a98129024e030c185820b163a2c940a7825704fe06e4048400d800e016c24885cb00162b2c061830b0416053461a893b00561a6c0218b3f158d001600780050bde0034000828b019e02da006c005001e17bc00084a513a600e2002c05b000e004c00780010f3a002419a82f7092e124414584a10b8a029c2f4801d0aa6005c31d8117001a001428a856d0729004e00780070002182c3b4867b0e75003e0048ad7009e001c2e5805b0516002c004832f1596030c105814d186a172c248828b1276004c0158121167e1a6a003c00b001204fc005801b006a1e3c240800902fe0ccc0038339001e007c0108023032600c408f80270b062adc28b81f904862ec411e80ab04f5008e00580350f1e1d0c3b382d300c1008617b80210062)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16969 : (runProg 6 (evenMask 217) (s16969,get4 s16969 0) p16969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h27 h30 h56 h60 h64 h76 h78 h87 h88 h91 h94 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u14 := (R (R (R (R (R Z4917 u12 12) u56 56) u76 76) u78 78) u120 120)
  have good : Claims4 f s16969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5748 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1042,(R Z2099 u120 120),Z3260⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1299,(R u45 (R u14 Z2336 14) 45),Z3613⟩,⟨⟨Z388,(R (R Z7777 u30 30) u94 94),Z388,Z388⟩,Z1582,(R u49 Z2579 49),(R (R Z4738 u12 12) u76 76)⟩,⟨(R (R Z824 u76 76) u78 78),Z1885,Z2942,(R (R (R (R Z5032 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1099,Z2205,Z3328⟩,⟨⟨(R u14 Z267 14),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1330 u30 30),(R u109 (R u107 Z2420 107) 109),Z3733⟩,⟨(R u14 Z466 14),Z1630,(R (R Z2675 u120 120) u124 124),(R (R Z4872 u56 56) u120 120)⟩,⟨Z928,Z1965,(R Z2993 u124 124),Z5197⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6850 u30 30) u94 94),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1147 u88 88) u94 94),(R u43 Z2243 43),Z3460⟩,⟨⟨(R Z323 u23 23),Z7552,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u27 Z1365 27),(R u49 Z2495 49),Z3795⟩,⟨(R u45 (R u14 Z622 14) 45),(R Z1755 u33 33),(R u113 Z2726 113),(R (R (R (R Z4948 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z991,Z1995,(R u45 Z3119 45),(R (R Z5308 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z7144 u30 30) u64 64) u94 94),(R Z166 u12 12),(R Z166 u12 12)⟩,Z1212,(R u109 Z2319 109),Z3521⟩,⟨⟨Z356,(R (R Z7687 u64 64) u88 88),Z356,Z356⟩,(R Z1489 u30 30),(R u49 Z2530 49),Z3868⟩,⟨(R Z746 u16 16),(R Z1833 u97 97),(R Z2786 u120 120),(R (R Z5006 u12 12) u76 76)⟩,⟨Z1008,Z2056,Z3195,(R (R Z5413 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5770 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1068 u17 17) u23 23),(R u109 (R u107 Z2129 107) 109),Z3293⟩,⟨⟨(R u65 Z226 65),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1306 u81 81) u91 91),(R u109 Z2356 109),Z3618⟩,⟨⟨Z397,(R (R Z7785 u30 30) u94 94),Z397,Z397⟩,(R u27 Z1591 27),(R u113 Z2603 113),(R (R Z4743 u12 12) u76 76)⟩,⟨(R (R Z829 u76 76) u78 78),Z1889,(R u60 Z2958 60),(R (R Z5040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6767 u16 16) u88 88),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1107,(R (R u43 Z2225 43) u59 59),Z3357⟩,⟨⟨Z285,Z7448,Z285,Z285⟩,Z1341,(R (R Z2458 u16 16) u64 64),Z3759⟩,⟨Z505,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z4921 u12 12) u76 76)⟩,⟨(R Z932 u81 81),Z1975,(R Z2998 u124 124),Z5207⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u87 Z1188 87),(R u60 (R u43 Z2250 43) 60),Z3467⟩,⟨⟨(R u87 Z332 87),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u87 Z332 87),(R u87 Z332 87)⟩,(R (R u27 Z1385 27) u59 59),(R u113 Z2508 113),Z3811⟩,⟨(R u109 Z659 109),Z1774,(R Z2757 u56 56),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z995,Z2025,(R u109 Z3139 109),Z5368⟩⟩,⟨⟨⟨Z177,(R (R Z7237 u64 64) u88 88),Z177,Z177⟩,(R Z1222 u23 23),(R u109 Z2323 109),Z3546⟩,⟨⟨Z365,(R (R Z7703 u30 30) u94 94),Z365,Z365⟩,Z1507,(R u113 Z2550 113),Z3876⟩,⟨Z755,Z1850,Z2827,(R (R Z5011 u12 12) u76 76)⟩,⟨Z1023,Z2064,(R Z3208 u94 94),(R (R Z5469 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5792 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2175,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1311,(R u109 Z2361 109),Z3641⟩,⟨⟨(R Z404 u88 88),(R (R (R Z7793 u30 30) u64 64) u94 94),(R Z404 u88 88),(R Z404 u88 88)⟩,(R u87 Z1606 87),(R u113 Z2614 113),(R (R Z4750 u12 12) u76 76)⟩,⟨(R Z908 u17 17),(R u109 Z1925 109),Z2965,(R (R Z5045 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6781 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1120 u30 30),(R u107 Z2229 107),Z3385⟩,⟨⟨(R Z295 u78 78),(R (R (R Z7460 u30 30) u64 64) u94 94),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1348,Z2481,Z3764⟩,⟨(R (R Z511 u76 76) u78 78),Z1670,(R u113 Z2708 113),(R (R Z4927 u12 12) u76 76)⟩,⟨(R u27 Z945 27),Z1983,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z5246⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6992 u30 30) u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z1192 87),(R u45 Z2300 45),Z3495⟩,⟨⟨(R u87 Z336 87),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u60 (R u27 Z1420 27) 60),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3854⟩,⟨(R Z665 u78 78),(R Z1780 u97 97),Z2777,(R (R Z4983 u12 12) u76 76)⟩,⟨Z1000,Z2046,(R u109 Z3147 109),Z5384⟩⟩,⟨⟨⟨Z186,(R (R Z7263 u30 30) u94 94),Z186,Z186⟩,(R (R Z1226 u23 23) u56 56),(R u109 Z2327 109),Z3557⟩,⟨⟨(R Z375 u16 16),(R (R Z7735 u30 30) u94 94),(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z1515 u94 94),(R u113 Z2554 113),Z3881⟩,⟨Z773,Z1875,(R u87 Z2833 87),(R (R Z5016 u12 12) u76 76)⟩,⟨Z1030,Z2079,(R (R Z3232 u59 59) u64 64),(R (R Z5604 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5828 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1093 u81 81),Z2201,Z3321⟩,⟨⟨(R u14 Z249 14),Z7401,(R u14 Z249 14),(R u14 Z249 14)⟩,Z1321,(R u45 (R u43 Z2394 43) 45),Z3710⟩,⟨⟨(R u65 Z440 65),(R Z7842 u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u87 Z1613 87),(R u60 Z2648 60),Z4794⟩,⟨Z923,Z1946,Z2989,(R (R Z5050 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z6824 u88 88),Z87,Z87⟩,Z1140,(R u107 Z2239 107),Z3452⟩,⟨⟨(R Z299 u78 78),(R (R Z7522 u30 30) u94 94),(R Z299 u78 78),(R Z299 u78 78)⟩,(R Z1355 u94 94),Z2485,Z3773⟩,⟨(R u107 Z551 107),(R (R Z1677 u88 88) u94 94),(R u113 Z2718 113),(R (R Z4935 u12 12) u76 76)⟩,⟨(R u87 Z981 87),Z1990,(R u45 Z3108 45),(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,(R (R Z7005 u30 30) u94 94),Z160,Z160⟩,(R (R u87 Z1196 87) u88 88),(R u45 Z2312 45),Z3505⟩,⟨⟨(R u87 Z346 87),(R Z7668 u88 88),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1450,(R u49 Z2526 49),Z3861⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R u107 Z1815 107),(R Z2781 u120 120),(R (R Z4990 u12 12) u76 76)⟩,⟨Z1004,Z2050,Z3158,(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z7300 u16 16),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u27 Z1257 27),(R u45 Z2332 45),Z3575⟩,⟨⟨Z381,Z7754,Z381,Z381⟩,(R u27 Z1573 27),(R u113 Z2558 113),Z3885⟩,⟨Z811,Z1881,(R u113 Z2921 113),(R (R Z5024 u12 12) u76 76)⟩,⟨(R Z1037 u88 88),Z2090,Z3239,(R (R Z5713 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5749 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1063 u17 17) u23 23),(R Z2100 u120 120),Z3261⟩,⟨⟨(R u1 Z206 1),(R (R Z7338 u16 16) u88 88),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1301 u81 81) u91 91),(R u45 Z2337 45),Z3614⟩,⟨⟨Z390,(R (R Z7778 u30 30) u94 94),Z390,Z390⟩,(R u27 Z1584 27),(R u49 Z2588 49),(R (R Z4740 u12 12) u76 76)⟩,⟨(R (R Z825 u76 76) u78 78),Z1886,Z2946,(R (R Z5034 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1101,Z2206,Z3351⟩,⟨⟨Z270,(R Z7429 u88 88),Z270,Z270⟩,Z1335,(R u109 (R u107 Z2421 107) 109),Z3735⟩,⟨(R u14 Z477 14),(R (R Z1647 u30 30) u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z4879 u56 56) u120 120)⟩,⟨Z929,Z1967,(R Z2994 u124 124),Z5200⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1185 87),(R u60 (R u43 Z2245 43) 60),Z3462⟩,⟨⟨Z328,(R (R (R Z7569 u30 30) u88 88) u94 94),Z328,Z328⟩,(R u27 Z1371 27),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3799⟩,⟨(R u45 (R u14 Z628 14) 45),Z1768,Z2734,(R (R Z4950 u12 12) u76 76)⟩,⟨Z992,Z1996,(R u45 Z3121 45),(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z7173 u16 16),(R Z167 u12 12),(R Z167 u12 12)⟩,Z1213,(R u109 Z2320 109),Z3525⟩,⟨⟨Z359,(R (R Z7688 u30 30) u94 94),Z359,Z359⟩,(R Z1490 u30 30),(R u49 Z2531 49),Z3873⟩,⟨(R Z747 u16 16),Z1837,Z2787,(R (R Z5007 u12 12) u76 76)⟩,⟨Z1017,Z2058,Z3205,(R (R Z5414 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5779 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1070 87),(R u109 (R u107 Z2140 107) 109),Z3294⟩,⟨⟨(R u65 Z227 65),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1307,(R u109 Z2357 109),Z3619⟩,⟨⟨(R Z400 u88 88),(R (R (R Z7786 u30 30) u64 64) u94 94),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u87 Z1600 87),(R u113 Z2604 113),(R (R Z4746 u12 12) u76 76)⟩,⟨(R Z904 u17 17),(R u45 Z1892 45),(R u60 Z2959 60),(R (R Z5041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1108,(R u107 Z2226 107),Z3359⟩,⟨⟨Z289,(R (R Z7456 u30 30) u94 94),Z289,Z289⟩,Z1342,(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨(R (R Z506 u76 76) u78 78),Z1657,(R u49 Z2682 49),(R (R Z4922 u12 12) u76 76)⟩,⟨(R Z933 u81 81),Z1976,(R u107 Z3037 107),Z5236⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6937 u30 30) u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1189 87),(R u107 Z2269 107),Z3488⟩,⟨⟨Z333,(R (R (R Z7643 u30 30) u88 88) u94 94),Z333,Z333⟩,Z1413,(R u113 Z2511 113),Z3817⟩,⟨(R u109 Z660 109),Z1775,Z2768,(R (R Z4965 u12 12) u76 76)⟩,⟨Z996,Z2032,(R u109 Z3141 109),(R (R Z5369 u56 56) u120 120)⟩⟩,⟨⟨⟨Z179,(R (R Z7239 u30 30) u94 94),Z179,Z179⟩,(R (R Z1223 u23 23) u56 56),(R u109 Z2324 109),Z3547⟩,⟨⟨Z366,(R (R (R Z7704 u30 30) u64 64) u94 94),Z366,Z366⟩,Z1509,(R u113 Z2551 113),Z3878⟩,⟨Z758,Z1851,(R u87 Z2828 87),(R (R Z5012 u12 12) u76 76)⟩,⟨Z1024,Z2067,(R Z3209 u94 94),(R (R Z5477 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5798 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1077,Z2176,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1315,(R u109 Z2363 109),Z3672⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u87 Z1607 87),(R u113 Z2616 113),Z4768⟩,⟨Z920,(R u109 Z1930 109),Z2978,(R (R Z5046 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6788,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1127,(R u107 Z2230 107),Z3388⟩,⟨⟨Z296,Z7474,Z296,Z296⟩,Z1349,Z2482,Z3765⟩,⟨Z512,(R (R Z1672 u88 88) u94 94),(R u113 Z2712 113),(R (R Z4931 u12 12) u76 76)⟩,⟨(R (R Z959 u17 17) u23 23),Z1985,(R (R u60 (R Z3075 u59 59) 60) u64 64),Z5262⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7000 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1193 87),(R u45 Z2301 45),Z3496⟩,⟨⟨(R u87 Z340 87),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u60 (R u27 Z1422 27) 60),Z2522,Z3858⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z1781 u97 97),Z2778,(R (R Z4986 u12 12) u76 76)⟩,⟨Z1001,Z2047,(R u109 Z3150 109),(R (R Z5386 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z7264 u30 30) u64 64) u94 94),(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1227 u56 56),(R u109 Z2328 109),Z3559⟩,⟨⟨(R Z377 u16 16),(R (R Z7737 u30 30) u94 94),(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1516 u94 94),(R u113 Z2555 113),Z3882⟩,⟨Z774,Z1876,(R Z2834 u120 120),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z1031,Z2080,(R (R Z3234 u59 59) u64 64),(R (R Z5643 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5843 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1095,Z2202,Z3322⟩,⟨⟨(R u14 Z261 14),Z7406,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1322,(R u45 (R u43 Z2395 43) 45),Z3713⟩,⟨(R u65 Z446 65),Z1614,(R Z2651 u56 56),(R (R Z4795 u56 56) u120 120)⟩,⟨Z924,Z1955,Z2990,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6839 u30 30) u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1142 u88 88) u94 94),(R u107 Z2240 107),Z3454⟩,⟨⟨Z300,Z7526,Z300,Z300⟩,(R Z1356 u94 94),Z2486,Z3774⟩,⟨(R u107 Z556 107),Z1731,(R u113 Z2719 113),(R (R Z4936 u12 12) u76 76)⟩,⟨(R (R Z986 u81 81) u91 91),Z1991,(R u45 Z3111 45),(R (R Z5303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z7008 u30 30) u64 64) u94 94),(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R u87 Z1197 87) u88 88),(R u109 Z2315 109),Z3506⟩,⟨⟨Z348,(R (R Z7672 u64 64) u88 88),Z348,Z348⟩,(R (R (R Z1462 u76 76) u91 91) u124 124),(R u49 Z2527 49),Z3863⟩,⟨(R (R u14 Z696 14) u30 30),(R u107 Z1818 107),(R Z2782 u120 120),(R (R Z5002 u12 12) u76 76)⟩,⟨Z1005,Z2051,(R Z3179 u64 64),(R (R Z5408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z7305 u16 16),(R Z192 u76 76),(R Z192 u76 76)⟩,(R Z1279 u17 17),(R u45 (R u14 Z2333 14) 45),Z3578⟩,⟨⟨Z383,(R (R Z7770 u30 30) u94 94),Z383,Z383⟩,Z1576,Z2574,Z3886⟩,⟨Z812,Z1882,(R u113 Z2924 113),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z1038 u88 88),Z2093,Z3241,Z5738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5757 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1064 u17 17) u23 23),(R Z2101 u120 120),Z3262⟩,⟨⟨(R u65 Z221 65),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1302 u81 81) u91 91),(R u45 (R u14 Z2338 14) 45),Z3615⟩,⟨⟨Z392,(R (R (R Z7781 u30 30) u64 64) u94 94),Z392,Z392⟩,(R u27 Z1585 27),(R u49 Z2591 49),(R (R Z4741 u12 12) u76 76)⟩,⟨(R (R Z826 u76 76) u78 78),Z1887,(R u60 Z2947 60),(R (R Z5035 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1102,(R u43 Z2214 43),Z3352⟩,⟨⟨Z276,(R (R Z7435 u30 30) u94 94),Z276,Z276⟩,Z1336,Z2435,Z3756⟩,⟨(R u14 Z478 14),(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z2677 u120 120),(R (R Z4885 u56 56) u120 120)⟩,⟨(R Z930 u81 81),Z1972,(R Z2995 u124 124),Z5203⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6858,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u87 Z1186 87),(R u43 Z2247 43),Z3463⟩,⟨⟨(R u87 Z329 87),(R (R Z7600 u30 30) u94 94),(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R u27 Z1383 27) u59 59),(R u113 Z2506 113),Z3800⟩,⟨(R u45 Z634 45),Z1771,Z2754,(R (R Z4951 u12 12) u76 76)⟩,⟨Z993,Z2006,(R u109 Z3134 109),(R (R Z5323 u56 56) u120 120)⟩⟩,⟨⟨⟨Z173,(R (R Z7193 u30 30) u94 94),Z173,Z173⟩,Z1215,(R u109 Z2321 109),Z3528⟩,⟨⟨Z360,(R (R Z7697 u30 30) u94 94),Z360,Z360⟩,(R Z1491 u30 30),(R u49 Z2532 49),Z3874⟩,⟨Z750,Z1840,(R (R Z2809 u23 23) u56 56),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z1018,Z2060,(R Z3206 u94 94),Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5784 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1071 87),(R u109 (R u107 Z2141 107) 109),Z3300⟩,⟨⟨(R u65 Z231 65),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1309,(R u109 Z2358 109),Z3620⟩,⟨⟨(R Z402 u88 88),(R (R Z7789 u30 30) u94 94),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1601,(R u113 Z2605 113),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R Z906 u17 17),(R u109 Z1918 109),(R u60 Z2960 60),(R (R Z5042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6774 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1111,(R u107 Z2227 107),Z3373⟩,⟨⟨Z292,(R (R Z7457 u30 30) u94 94),Z292,Z292⟩,Z1343,Z2477,Z3762⟩,⟨(R (R Z507 u76 76) u78 78),Z1658,(R u49 Z2688 49),(R (R Z4924 u12 12) u76 76)⟩,⟨(R Z934 u81 81),Z1981,(R u107 Z3042 107),Z5242⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6962 u30 30) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1190 87),(R u107 Z2270 107),Z3489⟩,⟨⟨(R u87 Z334 87),(R Z7647 u88 88),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u27 Z1414 27),(R u113 Z2512 113),Z3818⟩,⟨(R u109 Z663 109),(R Z1778 u97 97),Z2769,(R (R Z4980 u12 12) u76 76)⟩,⟨Z998,Z2038,(R u109 Z3143 109),Z5372⟩⟩,⟨⟨⟨Z180,(R (R Z7248 u30 30) u94 94),Z180,Z180⟩,(R (R Z1224 u23 23) u56 56),(R u109 Z2325 109),Z3550⟩,⟨⟨Z369,(R (R Z7733 u30 30) u94 94),Z369,Z369⟩,(R Z1513 u94 94),(R u113 Z2552 113),Z3879⟩,⟨Z764,Z1853,Z2830,(R (R Z5013 u12 12) u76 76)⟩,⟨Z1025,Z2076,(R Z3210 u94 94),Z5502⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5807 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R u87 Z1082 87),Z2178,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z244,(R Z7378 u16 16),Z244,Z244⟩,Z1316,(R u45 (R u43 Z2383 43) 45),Z3684⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1608,(R u113 Z2617 113),Z4786⟩,⟨Z921,(R Z1939 u97 97),Z2979,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6794 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,(R u107 Z2233 107),Z3399⟩,⟨⟨(R Z297 u78 78),(R Z7502 u88 88),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1353,Z2483,Z3769⟩,⟨(R u43 (R u27 Z531 27) 43),(R (R Z1673 u88 88) u94 94),(R u113 Z2713 113),(R (R Z4932 u12 12) u76 76)⟩,⟨(R u87 Z968 87),Z1986,(R (R u60 (R Z3077 u59 59) 60) u64 64),Z5263⟩⟩,⟨⟨⟨Z139,(R (R Z7003 u30 30) u94 94),Z139,Z139⟩,(R u87 Z1194 87),(R u45 Z2307 45),Z3498⟩,⟨⟨(R u87 Z343 87),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u60 Z1426 60),(R u49 Z2523 49),Z3859⟩,⟨(R (R u14 Z693 14) u16 16),(R Z1782 u97 97),Z2779,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120)⟩,⟨Z1002,Z2048,(R u109 Z3151 109),(R (R Z5393 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z7295 u16 16) u88 88),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1254,(R u45 Z2330 45),Z3569⟩,⟨⟨(R Z379 u16 16),(R (R Z7739 u30 30) u94 94),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1518,(R u113 Z2556 113),Z3883⟩,⟨Z775,Z1879,Z2893,(R (R Z5019 u12 12) u76 76)⟩,⟨Z1035,Z2084,(R (R Z3236 u59 59) u64 64),Z5646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5865 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1096,Z2203,Z3324⟩,⟨⟨(R u14 Z262 14),(R (R Z7414 u30 30) u94 94),(R u14 Z262 14),(R u14 Z262 14)⟩,Z1323,(R u109 (R u107 Z2409 107) 109),Z3716⟩,⟨Z455,(R u87 Z1618 87),Z2664,(R (R Z4809 u56 56) u120 120)⟩,⟨Z926,Z1959,Z2991,(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6843,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1143 u88 88) u94 94),(R u107 Z2241 107),Z3456⟩,⟨⟨Z309,(R (R Z7534 u30 30) u94 94),Z309,Z309⟩,(R Z1359 u94 94),(R u49 Z2490 49),Z3793⟩,⟨(R (R Z559 u76 76) u91 91),Z1742,(R u113 Z2720 113),(R (R Z4941 u12 12) u76 76)⟩,⟨Z989,Z1992,(R u45 Z3115 45),Z5305⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z7128 u30 30) u94 94),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R u87 Z1198 87) u88 88),(R u109 Z2316 109),Z3517⟩,⟨⟨Z353,(R Z7673 u88 88),Z353,Z353⟩,(R (R (R Z1463 u76 76) u91 91) u124 124),(R u49 Z2528 49),Z3864⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R u107 Z1819 107),(R Z2783 u120 120),(R (R Z5003 u12 12) u76 76)⟩,⟨Z1006,Z2053,(R (R Z3181 u30 30) u64 64),Z5410⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1286,(R u45 Z2334 45),Z3589⟩,⟨⟨Z384,(R (R Z7774 u30 30) u94 94),Z384,Z384⟩,(R u27 Z1578 27),(R u49 Z2576 49),(R (R Z4734 u12 12) u76 76)⟩,⟨Z813,Z1883,(R u113 Z2928 113),(R (R Z5027 u12 12) u76 76)⟩,⟨(R Z1040 u88 88),(R Z2096 u120 120),Z3242,(R (R Z5743 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5764 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R (R Z1065 u17 17) u23 23),(R u45 (R u43 Z2103 43) 45),Z3263⟩,⟨⟨(R u65 Z225 65),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1304 u81 81) u91 91),(R u45 (R u14 Z2339 14) 45),Z3616⟩,⟨⟨Z394,(R (R Z7783 u30 30) u94 94),Z394,Z394⟩,Z1588,(R u113 Z2602 113),(R (R Z4742 u12 12) u76 76)⟩,⟨(R Z827 u78 78),Z1888,(R u60 Z2957 60),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1105,(R u43 Z2223 43),Z3353⟩,⟨⟨Z277,(R (R Z7444 u30 30) u94 94),Z277,Z277⟩,Z1337,(R Z2457 u16 16),Z3758⟩,⟨Z495,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z4900 u56 56) u120 120)⟩,⟨(R Z931 u81 81),Z1973,(R Z2996 u124 124),(R (R Z5204 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6922 u16 16),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z1187 87),(R u60 (R u43 Z2248 43) 60),Z3465⟩,⟨⟨Z331,(R (R Z7601 u30 30) u94 94),Z331,Z331⟩,(R (R u27 Z1384 27) u59 59),(R u113 Z2507 113),Z3810⟩,⟨(R u109 Z657 109),Z1772,(R Z2756 u56 56),(R (R Z4961 u12 12) u76 76)⟩,⟨Z994,Z2017,(R u109 Z3137 109),(R (R Z5348 u56 56) u120 120)⟩⟩,⟨⟨⟨Z174,(R Z7233 u88 88),Z174,Z174⟩,Z1218,(R u109 Z2322 109),Z3545⟩,⟨⟨Z363,(R (R Z7699 u30 30) u94 94),Z363,Z363⟩,Z1506,(R u113 Z2549 113),Z3875⟩,⟨Z753,Z1849,(R (R Z2810 u23 23) u56 56),(R (R Z5010 u12 12) u76 76)⟩,⟨Z1019,Z2062,(R Z3207 u94 94),(R (R Z5439 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5785 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u87 Z1072 87),Z2155,Z3306⟩,⟨⟨(R u65 Z232 65),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1310,(R u109 Z2360 109),Z3633⟩,⟨⟨(R Z403 u88 88),(R (R (R Z7790 u30 30) u64 64) u94 94),(R Z403 u88 88),(R Z403 u88 88)⟩,Z1602,(R u113 Z2612 113),(R (R Z4749 u12 12) u76 76)⟩,⟨(R Z907 u17 17),(R u109 Z1924 109),(R u60 Z2962 60),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6779,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1114,(R u107 Z2228 107),Z3382⟩,⟨⟨(R Z294 u78 78),(R (R Z7459 u30 30) u94 94),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1347,Z2480,Z3763⟩,⟨(R (R Z508 u76 76) u78 78),Z1661,(R u49 Z2694 49),(R (R Z4926 u12 12) u76 76)⟩,⟨Z936,Z1982,(R (R Z3047 u91 91) u124 124),(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z1191 87),(R u107 Z2273 107),Z3491⟩,⟨⟨Z335,(R (R (R Z7652 u30 30) u88 88) u94 94),Z335,Z335⟩,(R u60 (R u27 Z1417 27) 60),(R u113 Z2515 113),Z3830⟩,⟨(R u109 Z664 109),(R Z1779 u97 97),Z2770,(R (R Z4981 u12 12) u76 76)⟩,⟨Z999,Z2044,(R u109 Z3145 109),(R (R Z5378 u56 56) u120 120)⟩⟩,⟨⟨⟨Z183,(R (R Z7260 u30 30) u94 94),Z183,Z183⟩,(R (R Z1225 u23 23) u56 56),(R u109 Z2326 109),Z3551⟩,⟨⟨Z372,(R (R Z7734 u30 30) u94 94),Z372,Z372⟩,(R Z1514 u94 94),(R u113 Z2553 113),Z3880⟩,⟨Z772,Z1856,(R u87 Z2831 87),(R (R Z5015 u12 12) u76 76)⟩,⟨Z1029,Z2077,Z3211,Z5603⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5819 u56 56) u120 120),Z35,Z35⟩,(R u87 Z1083 87),Z2199,Z3318⟩,⟨⟨Z247,(R Z7399 u88 88),Z247,Z247⟩,Z1317,(R u45 (R u43 Z2393 43) 45),Z3708⟩,⟨⟨(R u65 Z437 65),(R Z7836 u64 64),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u87 Z1612 87),Z2628,Z4788⟩,⟨Z922,Z1943,Z2982,(R (R Z5049 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6801,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1131,(R u107 Z2238 107),Z3451⟩,⟨⟨(R Z298 u78 78),(R Z7507 u88 88),(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1354 u94 94),Z2484,Z3771⟩,⟨(R u43 (R u27 Z532 27) 43),(R (R Z1675 u88 88) u94 94),(R u113 Z2714 113),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120)⟩,⟨(R u87 Z969 87),Z1988,Z3105,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z7004 u30 30) u94 94),Z141,Z141⟩,(R (R u87 Z1195 87) u88 88),(R u45 Z2311 45),Z3501⟩,⟨⟨(R u87 Z345 87),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u87 Z345 87),(R u87 Z345 87)⟩,(R u60 Z1431 60),(R u49 Z2525 49),Z3860⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u43 Z1789 43),Z2780,(R (R Z4989 u12 12) u76 76)⟩,⟨Z1003,Z2049,Z3153,(R (R Z5399 u56 56) u120 120)⟩⟩,⟨⟨⟨Z190,(R (R (R Z7298 u16 16) u30 30) u94 94),Z190,Z190⟩,(R u27 Z1255 27),(R u45 Z2331 45),Z3572⟩,⟨⟨Z380,(R (R (R Z7740 u30 30) u64 64) u94 94),Z380,Z380⟩,Z1572,(R u113 Z2557 113),Z3884⟩,⟨Z776,Z1880,(R u49 Z2902 49),(R (R Z5020 u12 12) u76 76)⟩,⟨(R Z1036 u88 88),Z2086,Z3238,(R (R Z5649 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5871 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1098,Z2204,Z3325⟩,⟨⟨Z263,(R Z7424 u88 88),Z263,Z263⟩,Z1327,(R u109 (R u107 Z2419 107) 109),Z3719⟩,⟨Z459,Z1625,Z2670,(R (R Z4864 u56 56) u120 120)⟩,⟨Z927,Z1962,Z2992,(R (R Z5056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6848 u30 30) u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1145 u88 88) u94 94),Z2242,Z3458⟩,⟨⟨(R Z321 u23 23),(R (R (R Z7538 u30 30) u64 64) u94 94),(R Z321 u23 23),(R Z321 u23 23)⟩,(R u27 Z1362 27),(R u49 Z2491 49),Z3794⟩,⟨Z618,(R Z1754 u33 33),(R u113 Z2725 113),(R (R Z4947 u12 12) u76 76)⟩,⟨Z990,Z1993,(R u45 Z3117 45),Z5306⟩⟩,⟨⟨⟨Z164,(R (R Z7137 u30 30) u94 94),Z164,Z164⟩,(R (R u87 Z1199 87) u88 88),(R u109 Z2317 109),Z3519⟩,⟨⟨Z354,(R Z7680 u88 88),Z354,Z354⟩,Z1477,(R u49 Z2529 49),Z3866⟩,⟨Z724,(R u107 Z1828 107),(R Z2784 u120 120),(R (R Z5004 u12 12) u76 76)⟩,⟨Z1007,Z2054,(R (R Z3182 u30 30) u64 64),Z5411⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1287,(R u45 Z2335 45),Z3591⟩,⟨⟨Z386,(R (R (R Z7775 u30 30) u64 64) u94 94),Z386,Z386⟩,(R u27 Z1579 27),(R u49 Z2578 49),(R (R Z4735 u12 12) u76 76)⟩,⟨Z823,Z1884,(R u113 Z2937 113),(R (R Z5028 u12 12) u76 76)⟩,⟨(R Z1041 u88 88),(R Z2098 u120 120),Z3258,Z5746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16969 ok16969)
