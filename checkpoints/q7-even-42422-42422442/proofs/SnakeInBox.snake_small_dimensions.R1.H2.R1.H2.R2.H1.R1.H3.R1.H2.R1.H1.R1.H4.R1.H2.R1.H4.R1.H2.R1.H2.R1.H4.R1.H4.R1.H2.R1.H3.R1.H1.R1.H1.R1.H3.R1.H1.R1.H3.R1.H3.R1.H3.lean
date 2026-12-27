import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s37991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 792724804620124198) (lf 90117)) (node (lf 88859811120682653817520134) (lf 105560632983587) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1116979577060458526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1071972719187050508) (lf 16443547845) (lf 16443547845))) (node (node (lf 756683911430455428) (lf 3490127) (lf 97867541135396) (lf 756683911430455428)) (node (lf 59927477755949) (lf 105562780467216) (lf 59927477755949) (lf 59927477755949)) (node (lf 130305886871693) (lf 139649520484396) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 14161412144) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9346855575561) (lf 3441021) (lf 104465416306736) (lf 9346855575561)) (node (lf 62125695672337) (lf 954857684640038940) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777875) (lf 138551887888456) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 104462731952136) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378251) (lf 878307491728326696) (lf 1946378251) (lf 1946378251)) (node (lf 35738221912093) (lf 92369580261406) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389369885) (lf 9150503904843137646664) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 107761535320076) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3260715) (lf 1044931881311469616) (lf 1335443)) (node (lf 57727649128485) (lf 1117015865977405536) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 112161460944936) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 950349691261059092) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3318163) (lf 8707628905994274553894) (lf 13624254603)) (node (lf 97318390243469) (lf 9371810759746200797200) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9150539918246993887276) (lf 16040714443) (lf 16040714443)) (node (lf 1135037413930598572) (lf 12617244732) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10805715087) (lf 878301992559493136) (lf 8781695117560772362300) (lf 10805715087)) (node (lf 1378131176212152338) (lf 13825064988) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 8120901717) (lf 14227996756) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 765699906978791436) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960965571011592206) (lf 1135014320024813612) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956087) (lf 9150359766565317345310) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348696) (lf 9298276018015710412876) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555360443547838) (lf 7010528438015769264142) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3309885) (lf 1071964474192019524) (lf 13221568645)) (node (lf 97318121808009) (lf 927820693310242832) (lf 97318121808009) (lf 97318121808009)) (node (lf 15638012103) (lf 7527172394363048755240) (lf 15638012103) (lf 15638012103)) (node (lf 108807751488355205353373736) (lf 127557510103144) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017453136398098442) (lf 3228009) (lf 8560081977201117233194) (lf 81000834017453136398098442)) (node (lf 3288653839) (lf 1143993478645940240) (lf 3288653839) (lf 3288653839)) (node (lf 123159128408264) (lf 139650191573046) (lf 123159128408264) (lf 123159128408264)) (node (lf 140203773452495) (lf 15839420524) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82814444134824463330082835) (lf 548892) (lf 130857722298476) (lf 82814444134824463330082835)) (node (lf 2007189) (lf 918844280247222300) (lf 2007189) (lf 2007189)) (node (lf 761931) (lf 7822320312737077985344) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 6272640659568023879692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 123705863954577) (lf 13423370312) (lf 123705863954577) (lf 123705863954577)) (node (lf 1144019871287656606) (lf 113260301500446) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 9372063005305799114848) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 882793497827508244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 6494019616045590200356) (lf 11208351879)) (node (lf 128654337392778) (lf 7527028265980833103888) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302214667) (lf 7527091331768779194412) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 14161313828) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3277173) (lf 107763548586026) (lf 5301739535)) (node (lf 1450033) (lf 11274616860) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 9298276005921082507318) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1657386792527921200) (lf 6493992579054663139336) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 450583) (lf 774706000279396382) (lf 450583) (lf 450583)) (node (lf 16577388711) (lf 1117005965339246620) (lf 16577388711) (lf 16577388711)) (node (lf 2056415) (lf 9298086860234290741312) (lf 2056415) (lf 2056415)) (node (lf 8523833451) (lf 9002803818478277361676) (lf 8523833451) (lf 8523833451))) (node (node (lf 1466531) (lf 16643981379) (lf 1466531) (lf 1466531)) (node (lf 12953559201) (lf 7822320294045380313118) (lf 12953559201) (lf 12953559201)) (node (lf 7852597349) (lf 950362884595482632) (lf 7852597349) (lf 7852597349)) (node (lf 3391763) (lf 8560172037099036901396) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1044926383753330726) (lf 1106053)) (node (lf 1035927981128999074) (lf 1135014321366990912) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111478853765) (lf 9372062969021915398174) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 116009215311886) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812294115631238) (lf 3424597) (lf 103365099356196) (lf 900812294115631238)) (node (lf 59926403915789) (lf 116557896908816) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611405) (lf 9371846803936382615596) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 1062965522482430002) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035244958226898321416) (lf 3359103) (lf 127555160834096) (lf 10035244958226898321416)) (node (lf 62126769446929) (lf 1144008871808172060) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777815) (lf 123158993305676) (lf 1777815) (lf 1777815)) (node (lf 139104933028053) (lf 134149546344456) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671579275) (lf 107213658914856) (lf 10671579275) (lf 10671579275)) (node (lf 1423172670715166748) (lf 7600815249972386922526) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 14832804045) (lf 9371873840927309676616) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054572732) (lf 9003074034455920082956) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1044932980823097394) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 138546787516483) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8486430125394151096454) (lf 11275206696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 950362885400789012) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 3473761) (lf 8560090982201348735014) (lf 1155085)) (node (lf 130303739076749) (lf 918813496337596432) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 1144008871808729132) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413527748780) (lf 14161526846) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9731940489) (lf 13087408144) (lf 129754989428796) (lf 9731940489)) (node (lf 16308953267) (lf 16643981340) (lf 16308953267) (lf 16308953267)) (node (lf 794713) (lf 15033303136) (lf 794713) (lf 794713)) (node (lf 8523800679) (lf 1062937482385784844) (lf 8523800679) (lf 8523800679))) (node (node (lf 86441664369572064459407374) (lf 13087719478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 7084369466302363254814) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818520) (lf 9371900865823608832078) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162371) (lf 8560136005003482988558) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 1099005863165591656) (lf 11074183301)) (node (lf 128104447385737) (lf 1134986279256293392) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490495625) (lf 9298077839840896450600) (lf 13490495625) (lf 13490495625)) (node (lf 136904835899593) (lf 1826976) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95117487743109) (lf 3195245) (lf 6936777505910978658346) (lf 95117487743109)) (node (lf 7449485327) (lf 774706000279355420) (lf 7449485327) (lf 7449485327)) (node (lf 123158994157712) (lf 7822284278442500816950) (lf 123158994157712) (lf 123158994157712)) (node (lf 139654017663182) (lf 6936606350433440595976) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 5704425491) (lf 109964249595932) (lf 5704425491) (lf 5704425491)) (node (lf 1098981675118133396) (lf 1117002666804314140) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 680011) (lf 9298059838636526469184) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 6494019602851450667020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123156108132496) (lf 14227767363) (lf 123156108132496) (lf 123156108132496)) (node (lf 1441187619047702576) (lf 136350046027806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 1144052852273938544) (lf 1876131) (lf 1876131)) (node (lf 3391755) (lf 6493992585651732906004) (lf 3391755) (lf 3391755)))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 8560054952304818077732) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 9297915697060171284496) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 9150404810258172526636) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 1044951123167608870) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301854223) (lf 3375481) (lf 134151828045866) (lf 5301854223)) (node (lf 7583703085) (lf 927833887449874460) (lf 7583703085) (lf 7583703085)) (node (lf 9002984002601856041108) (lf 116561118134336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 90169080578056) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 1581239) (lf 1117009263874179100) (lf 1581239) (lf 1581239)) (node (lf 2056347) (lf 9150539929242110165056) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 97865930522636) (lf 17114816755) (lf 17114816755))) (node (node (lf 88255274378863047984037892) (lf 16912449603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 9371846796239801221150) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1044951121154342920) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 130851816718356) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 846770199171924010) (lf 1597573)) (node (lf 1384489) (lf 1008918479804039244) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 100066832859176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 950362884998135822) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3359063) (lf 8707908128071660404772) (lf 2885787659)) (node (lf 97318390292645) (lf 138548129792016) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 9150503889449974857772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 950363987596787772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 3473791) (lf 134152230699056) (lf 79724190736521)) (node (lf 106114751766673) (lf 918834384642424860) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827015) (lf 139651667968076) (lf 1827015) (lf 1827015)) (node (lf 16712114389) (lf 720657313635139596) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537050976269) (lf 1134999473396146216) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559213) (lf 6715389548831227346974) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 9298276015816687157320) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 855771899660582926) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3309875) (lf 1044938478381236284) (lf 2483134469)) (node (lf 128104447402149) (lf 711647907975233552) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 7379562412976084877352) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 1071972719723921428) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 15944059559941) (lf 3162467) (lf 103365233573926) (lf 15944059559941)) (node (lf 8707709976289488486540) (lf 9150512881256066826256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214353) (lf 109963377180726) (lf 13893214353) (lf 13893214353)) (node (lf 62129856897103) (lf 1098994320709419076) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 97317584773257) (lf 1135014318145765392) (lf 129755123646526) (lf 97317584773257)) (node (lf 1466517) (lf 918839882200645660) (lf 1466517) (lf 1466517)) (node (lf 15101272277) (lf 16643981424) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 6272631652368769122316) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014032031887) (lf 1008913531129298998) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372703) (lf 7822239229252087496734) (lf 106115691372703) (lf 106115691372703)) (node (lf 843877) (lf 9372062995410194464846) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 104463134605326) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3547567) (lf 15973220462) (lf 1105927)) (node (lf 8560081976655523119240) (lf 7084261372214724771856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14564270217) (lf 1008898683024703528) (lf 14564270217) (lf 14564270217)) (node (lf 1117020816129425608) (lf 950362886474530852) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918813498284261508) (lf 3285391) (lf 8560136020396645777450) (lf 918813498284261508)) (node (lf 4228210703) (lf 918821190502694940) (lf 4228210703) (lf 4228210703)) (node (lf 1728707) (lf 9371810780636921724982) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 765699906710355976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981046450943836164) (lf 116561319460892) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 954875276826345500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 614427) (lf 8265060184905422045248) (lf 614427) (lf 614427)) (node (lf 16712114409) (lf 7231889365801174908940) (lf 16712114409) (lf 16712114409))) (node (node (lf 123158188531856) (lf 15033172035) (lf 123158188531856) (lf 123158188531856)) (node (lf 175926223011888) (lf 7527136360068471586846) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892515) (lf 950340894362599432) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 93468420816916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1140924421) (lf 3440973) (lf 6936768495413189017636) (lf 1140924421)) (node (lf 59926403964965) (lf 774698308261478416) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 109962706092076) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 14161330214) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 3473785) (lf 8560136023695180660784) (lf 113810124972175)) (node (lf 4362477585) (lf 1116985074618007580) (lf 4362477585) (lf 4362477585)) (node (lf 974937) (lf 138551351017536) (lf 974937) (lf 974937)) (node (lf 68727597867109) (lf 8560054936911655288840) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 153933104447496) (lf 1008893184392585246) (lf 153933104447496) (lf 153933104447496)) (node (lf 16711688375) (lf 1117015860944044060) (lf 16711688375) (lf 16711688375)) (node (lf 6510321741) (lf 9371954901322555981888) (lf 6510321741) (lf 6510321741)) (node (lf 68727732084797) (lf 8707709956493916209164) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11342749829) (lf 17046683715) (lf 11342749829) (lf 11342749829)) (node (lf 1614019) (lf 9371864810638310735902) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1098994316682887176) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 801730904363253796) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1062942981286101034) (lf 1597575)) (node (lf 26940786663433) (lf 116561319690324) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 9150404808059149271080) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1071972719321268238) (lf 16040911047) (lf 16040911047))) (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 6494019617145101828134) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 7600923328666862616592) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322848423038629232654) (lf 9150512896649229615148) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127590573) (lf 1071972722408276028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 88520417992841) (lf 79169333723152) (lf 104466221613116) (lf 88520417992841)) (node (lf 105564995944592) (lf 1144014369366392860) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798002143725928598) (lf 136353267253326) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 8707529812508821061644) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020038606860) (lf 11544059948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138551351550124) (lf 7600833264370896437278) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827023) (lf 9298167931624653324364) (lf 1827023) (lf 1827023)) (node (lf 14093884494345342271550) (lf 90169483231246) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 12617777212) (lf 4630814725)) (node (lf 11342766217) (lf 9663905808) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527523827993837576) (lf 8265006128515753967656) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 108807751488355205487820872) (lf 116009618112550) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42334217805837) (lf 3309923) (lf 6567833617236861780010) (lf 42334217805837)) (node (lf 4228259883) (lf 9150593946049359642640) (lf 4228259883) (lf 4228259883)) (node (lf 15101173961) (lf 123157516910646) (lf 15101173961) (lf 15101173961)) (node (lf 8523735147) (lf 1099005866588143720) (lf 8523735147) (lf 8523735147))) (node (node (lf 6493974569610265067656) (lf 107213658325020) (lf 134153572876356) (lf 6493974569610265067656)) (node (lf 1548437) (lf 105560632983580) (lf 1548437) (lf 1548437)) (node (lf 16711950553) (lf 139654620758136) (lf 16711950553) (lf 16711950553)) (node (lf 17114783975) (lf 7010501415318493364236) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843104910) (lf 12885426211) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105565935550622) (lf 9371765731446508404766) (lf 105565935550622) (lf 105565935550622)) (node (lf 942187) (lf 1135023662652325972) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 747685509006147604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 6567788577942053109796) (lf 9597689991)) (node (lf 94569476931722) (lf 9371657637358869921808) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302231115) (lf 9298275998224501112872) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129196200) (lf 1044957720103157796) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891648401540) (lf 3457393) (lf 103365502009386) (lf 918828891648401540)) (node (lf 7449600039) (lf 1116979577059786780) (lf 7449600039) (lf 7449600039)) (node (lf 64327135043605) (lf 7822347328837284118582) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 1044923083607834632) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 138546787147804) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 1135019264605519900) (lf 12282388647) (lf 12282388647)) (node (lf 1810643) (lf 9371864829330008408128) (lf 1810643) (lf 1810643)) (node (lf 8523849851) (lf 6936768482219049484300) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 917571) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 864777997390446622) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 950350789967396872) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 96766955749396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899282953) (lf 3359055) (lf 96768029491236) (lf 4899282953)) (node (lf 33538393350181) (lf 100065222246416) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 123156845821996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930667) (lf 950367285326413872) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394321764490) (lf 3219847) (lf 103365904662576) (lf 927828394321764490)) (node (lf 26941055115281) (lf 11543085084) (lf 26941055115281) (lf 26941055115281)) (node (lf 974919) (lf 116561655005256) (lf 974919) (lf 974919)) (node (lf 13724936103172250681444) (lf 8560090965708674318344) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 153937533648904) (lf 878301994170105896) (lf 153937533648904) (lf 153937533648904)) (node (lf 2039977) (lf 1135043453861691420) (lf 2039977) (lf 2039977)) (node (lf 8389369941) (lf 9298276011418640646208) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 8560145011103226118156) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 954868679756480547) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9371900839435329765406) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 950356287794053132) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 1044925284241702948) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 801732003874881574) (lf 155653)) (node (lf 100616656707719) (lf 105560633008192) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 1134993975838375966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1098994316951322636) (lf 16443547813) (lf 16443547813))) (node (node (lf 900799099506311300) (lf 3539279) (lf 7010609514903689986084) (lf 900799099506311300)) (node (lf 59926672416781) (lf 109960827043856) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738501) (lf 8265042159511796252716) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930637) (lf 950362887414054962) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 3473789) (lf 8707746005082144538672) (lf 26939175854093)) (node (lf 35737416572945) (lf 94565516541980) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827033) (lf 139651399532616) (lf 1827033) (lf 1827033)) (node (lf 16712114419) (lf 8707745983091911983112) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080595987) (lf 900827139132686376) (lf 2080595987) (lf 2080595987)) (node (lf 68723839311917) (lf 7084306415907579953182) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305045) (lf 9298077857433082495048) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527037) (lf 8707908114877520871436) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3522861) (lf 1062946279820984368) (lf 1597587)) (node (lf 57727112224777) (lf 1135030264486920288) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 113260972589096) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 950350790772703252) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3375457) (lf 7010555472807673069606) (lf 11476787339)) (node (lf 130304007577765) (lf 9150485859658302554128) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 9150593961442522431532) (lf 16040714439) (lf 16040714439)) (node (lf 1067481769849749676) (lf 14966816828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11879456911) (lf 9663963152) (lf 127555966140476) (lf 11879456911)) (node (lf 1378164161762451490) (lf 14227767324) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 729173) (lf 136353669906516) (lf 729173) (lf 729173)) (node (lf 8121147495) (lf 792721504743063564) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960982613777399830) (lf 12214255651) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9297933719155262193694) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 9372062994310682837068) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 7010555459613533536270) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 13154648132) (lf 10000375941)) (node (lf 128104984289445) (lf 1008885487810871312) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512009) (lf 9150485872852442087464) (lf 13490512009) (lf 13490512009)) (node (lf 136904835915977) (lf 129756533358700) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 8707655929791062081578) (lf 81000834017453136196747268)) (node (lf 7449485351) (lf 9298275985030361579536) (lf 7449485351) (lf 7449485351)) (node (lf 113263389507728) (lf 7379562420672666271798) (lf 113263389507728) (lf 113263389507728)) (node (lf 1144045712696983758) (lf 1099009165123027054) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 1597468) (lf 134156257230956) (lf 10403094675)) (node (lf 16443220133) (lf 927851479636181020) (lf 16443220133) (lf 16443220133)) (node (lf 1007709) (lf 8265042170506912530496) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164312) (lf 6936723446222775697420) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123708011454623) (lf 13691805772) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 116558836432926) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 9372081019704308629600) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 1044923084413141012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 6567806592340562624548) (lf 13355835527)) (node (lf 1417261) (lf 8264898028930557345808) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 7600878308063751618604) (lf 13893214411) (lf 13893214411)) (node (lf 7449960523) (lf 950362886608748582) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789794827) (lf 3309941) (lf 127554758180906) (lf 43432789794827)) (node (lf 3288703017) (lf 864783491727163420) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406084) (lf 109964048269376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 6936714436824497684488) (lf 1990771) (lf 1990771))) (node (node (lf 3691241495) (lf 878301993499017246) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 1135020364117164060) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728715) (lf 9371873836529263165504) (lf 1728715) (lf 1728715)) (node (lf 17114833147) (lf 96766418878476) (lf 17114833147) (lf 17114833147))) (node (node (lf 1351717) (lf 16644595832) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 900806794409476126) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258181) (lf 950363984107126792) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 107762072190996) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 11141382182) (lf 1138821)) (node (lf 1035920284480454790) (lf 1144021520621748288) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125908377247941) (lf 9372080983420424912926) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 950349690858405902) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812294115631236) (lf 3473749) (lf 8560145024297365651492) (lf 900812294115631236)) (node (lf 59927477723149) (lf 123154966773776) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480269) (lf 7600977387255553949740) (lf 15906480269) (lf 15906480269)) (node (lf 110016824881924623630630956) (lf 1071972721737187378) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1225005488064806924) (lf 3383707) (lf 9003074054247129382960) (lf 1225005488064806924)) (node (lf 91882494649641645356941328) (lf 12214255644) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728711) (lf 13691125836) (lf 1728711) (lf 1728711)) (node (lf 16980582645) (lf 6051171644292049518604) (lf 16980582645) (lf 16980582645))) (node (node (lf 86871821664394) (lf 1116999921246863400) (lf 86871821664394) (lf 86871821664394)) (node (lf 1423205656265465900) (lf 756691606333358110) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16980353237) (lf 1117002666804641864) (lf 16980353237) (lf 16980353237)) (node (lf 1139548160517701820) (lf 129751768203276) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 11946688562) (lf 2483101701)) (node (lf 97318121824421) (lf 138551552344176) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 136350717116456) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 950367283447365652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944059559947) (lf 3490145) (lf 8560136018197622521894) (lf 15944059559947)) (node (lf 6936768500368374268044) (lf 9150503874056812068880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092016033906830) (lf 9372062976718496792620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1044951125180874820) (lf 1957999) (lf 1957999))) (node (node (lf 97317584773261) (lf 878307490117713936) (lf 130854501072956) (lf 97317584773261)) (node (lf 1089971177395601554) (lf 16912449564) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901705) (lf 136354475212896) (lf 8120901705) (lf 8120901705)) (node (lf 8523800631) (lf 1071944681640542220) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282395) (lf 878307492667850806) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341879) (lf 7379517371482252951582) (lf 8523341879) (lf 8523341879)) (node (lf 15101304993) (lf 1117005965339525198) (lf 15101304993) (lf 15101304993)) (node (lf 3227907) (lf 8781496933888400261134) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 15570567272) (lf 13221666949)) (node (lf 11879653513) (lf 1143993478645252112) (lf 11879653513) (lf 11879653513)) (node (lf 128107668906181) (lf 927833889731887144) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835899561) (lf 950350791846445092) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112709673787525) (lf 3244397) (lf 8707664936990316838954) (lf 112709673787525)) (node (lf 4228210727) (lf 10603446300) (lf 4228210727) (lf 4228210727)) (node (lf 696403) (lf 8265006136212335362102) (lf 696403) (lf 696403)) (node (lf 139654017630414) (lf 720657313366704136) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1946329093) (lf 112155286593564) (lf 1946329093) (lf 1946329093)) (node (lf 1499191) (lf 1135017065582231580) (lf 1499191) (lf 1499191)) (node (lf 1007699) (lf 9371846814931498893376) (lf 1007699) (lf 1007699)) (node (lf 1693419988264484952) (lf 6567806579146423091212) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 123158188531870) (lf 14228676692) (lf 123158188531870) (lf 123158188531870)) (node (lf 175926223028284) (lf 138549069316126) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 9372081032898448162936) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 91269397528596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3539273) (lf 8707628904894762926116) (lf 1122313)) (node (lf 59926672416811) (lf 6715389541134645952528) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634004080183119200394) (lf 9297978762848117375020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1062965521677123622) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370651179753903570950) (lf 3408249) (lf 8707664940288851722288) (lf 81605370651179753903570950)) (node (lf 4362477609) (lf 954855485616750620) (lf 4362477609) (lf 4362477609)) (node (lf 9003002017000365523092) (lf 123158187999296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867123) (lf 6494001586253917896712) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282224791) (lf 878307491057238046) (lf 12282224791) (lf 12282224791)) (node (lf 1499305) (lf 1135023662652096540) (lf 1499305) (lf 1499305)) (node (lf 9224371956932425629850) (lf 9298113881832055013440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 7010609501709550452748) (lf 17114816747) (lf 17114816747))) (node (node (lf 10773348921001831055364) (lf 16913031292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565315) (lf 918821192918990878) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1044957718224109576) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 134150351650836) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 855777398426681386) (lf 1138823)) (node (lf 26940786663461) (lf 112163273179212) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412634141899923931268) (lf 7084369471799921393704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 950363984509779982) (lf 16577798375) (lf 16577798375))) (node (node (lf 1812062219) (lf 3408215) (lf 127554355527716) (lf 1812062219)) (node (lf 97318390292621) (lf 139647641436176) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 9298077842039919706156) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 950367286131720252) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520417992845) (lf 3506559) (lf 103366038880306) (lf 88520417992845)) (node (lf 106114751733905) (lf 927841584031383580) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023623) (lf 116562057658446) (lf 2023623) (lf 2023623)) (node (lf 139104664461525) (lf 6272559594774731063308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478020865789331144716) (lf 1135014319756378152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 94568603549726) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 927853680941187148) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 1062937482520002574) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 1062952876890751036) (lf 4630618117)) (node (lf 11879653543) (lf 756683904920027152) (lf 11879653543) (lf 11879653543)) (node (lf 57729259970569) (lf 7527136365566029725736) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1098994317488193556) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957921293) (lf 3195235) (lf 8560172046994641551398) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 9371873810140984098832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101190345) (lf 112162400469046) (lf 15101190345) (lf 15101190345)) (node (lf 69826572574799) (lf 14161576004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 1144021517400522768) (lf 130854635290686) (lf 10805715081)) (node (lf 2007219) (lf 927847081589604380) (lf 2007219) (lf 2007219)) (node (lf 14564368585) (lf 16912449648) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 6493992581253686394892) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014031999119) (lf 107214598438966) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117047) (lf 8264961087021922041886) (lf 140200686117047) (lf 140200686117047)) (node (lf 876645) (lf 9372081009808703979598) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 127552879132686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 16375873652) (lf 1006706695)) (node (lf 1400875) (lf 7600770206279531741200) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 1116985074618597416) (lf 15638012041) (lf 15638012041)) (node (lf 1117020816129425576) (lf 950363985986175012) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 8707709972986590625834) (lf 7527046280383705464964)) (node (lf 7449600043) (lf 927828389891653660) (lf 7449600043) (lf 7449600043)) (node (lf 1990867) (lf 7822320307239519846454) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 792721504474628104) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408787) (lf 123158389325852) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 1008918473160097820) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007643) (lf 918839884616663104) (lf 1007643) (lf 1007643)) (node (lf 16712016089) (lf 8707628891700623392780) (lf 16712016089) (lf 16712016089))) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 12953575613) (lf 7600923336363444011038) (lf 12953575613) (lf 12953575613)) (node (lf 1990891) (lf 116009215262728) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 6936768486617095995412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4899020805) (lf 3457357) (lf 7010555471708161441828) (lf 4899020805)) (node (lf 33538124898317) (lf 9150359758868735950864) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 112161729380396) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 14161362986) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 3506553) (lf 8707709976285125509168) (lf 113810124955787)) (node (lf 7583834161) (lf 1134999473395925020) (lf 7583834161) (lf 7583834161)) (node (lf 729111) (lf 139650862661696) (lf 729111) (lf 729111)) (node (lf 68727597867093) (lf 6936768480020026228744) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261056275651919880) (lf 107212987826206) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16711606441) (lf 136347495825436) (lf 16711606441) (lf 16711606441)) (node (lf 8389402717) (lf 1116998268758130752) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366077) (lf 9002857861673805905932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11611185285) (lf 17047249022) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 7822347315643144585246) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 14161084424) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 846766900637040676) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204363) (lf 3457321) (lf 1098971778305130538) (lf 1204363)) (node (lf 57727649128487) (lf 1117009268907638868) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 9297978760649094119464) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 1098994317085540366) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3359067) (lf 6936741474914936373286) (lf 9597722763)) (node (lf 130303739125925) (lf 8265006115321614434320) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339945998) (lf 9298086849239174463532) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307497500845) (lf 1098994320172548156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 97316511015049) (lf 107212047613968) (lf 8707746011679214305340) (lf 97316511015049)) (node (lf 105564995911824) (lf 12885426204) (lf 105564995911824) (lf 105564995911824)) (node (lf 1777753) (lf 138552290541646) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513108) (lf 81373255860236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 7822194193255813709854) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 1117004865827897420) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 6936723447322287325198) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3178813) (lf 1044939577892864062) (lf 9463472261)) (node (lf 15637749927) (lf 864770297587531792) (lf 15637749927) (lf 15637749927)) (node (lf 12101532535098123534344) (lf 864783494948585512) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751488355205487820840) (lf 116010289201200) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 6936768498711723900970) (lf 80999653353768227677749252)) (node (lf 3288686607) (lf 9371954874934276915216) (lf 3288686607) (lf 3288686607)) (node (lf 13758963857) (lf 12214730806) (lf 13758963857) (lf 13758963857)) (node (lf 8523735143) (lf 15570985064) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 107214597963804) (lf 129757942218856) (lf 1204243)) (node (lf 2007229) (lf 1116998268757737500) (lf 2007229) (lf 2007229)) (node (lf 16711885001) (lf 139654889193596) (lf 16711885001) (lf 16711885001)) (node (lf 17114783927) (lf 8560027917512914272268) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140627843072142) (lf 12886237248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139650863194294) (lf 105563719991326) (lf 139650863194294) (lf 139650863194294)) (node (lf 876611) (lf 1144030862041284692) (lf 876611) (lf 876611)) (node (lf 3514795) (lf 765699907515662356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 8560036937906308562980) (lf 10134560903)) (node (lf 128654404575394) (lf 6715371526736136437776) (lf 128654404575394) (lf 128654404575394)) (node (lf 7181279307) (lf 9372080988917983051816) (lf 7181279307) (lf 7181279307)) (node (lf 1117020815994978472) (lf 1062965521542905892) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1171471) (lf 3482023) (lf 8560145027595900534826) (lf 1171471)) (node (lf 7449403407) (lf 1134993975837704220) (lf 7449403407) (lf 7449403407)) (node (lf 102762974726248130400632900) (lf 8265096208204882935862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 1071944681372106760) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 188435) (lf 138551552344092) (lf 188435) (lf 188435)) (node (lf 12819292327) (lf 1144026463994478620) (lf 12819292327) (lf 12819292327)) (node (lf 1810635) (lf 7822347334334842257472) (lf 1810635) (lf 1810635)) (node (lf 8389615731) (lf 7231916387398939181068) (lf 8389615731) (lf 8389615731))) (node (node (lf 1351843) (lf 1597552) (lf 1351843) (lf 1351843)) (node (lf 12953575585) (lf 9150449838557864919070) (lf 12953575585) (lf 12953575585)) (node (lf 8929278100447367282850) (lf 950356287525617672) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 8707709960891962720276) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 6936777502612443775012) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 7084369458605781860368) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153036) (lf 11543642156) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722712141) (lf 1044957720908464176) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 927828394321764486) (lf 3375485) (lf 8560145030894435418160) (lf 927828394321764486)) (node (lf 62125695672361) (lf 900814488306286620) (lf 62125695672361) (lf 62125695672361)) (node (lf 581655) (lf 123158724870216) (lf 581655) (lf 581655)) (node (lf 13724918087124272316500) (lf 8560136001704948105224) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 153937533632520) (lf 11274616867) (lf 153937533632520) (lf 153937533632520)) (node (lf 16711688361) (lf 1144050653250650140) (lf 16711688361) (lf 16711688361)) (node (lf 6241820701) (lf 9372062987713613070400) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050138345532) (lf 8707718963693170966540) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3691323431) (lf 954868679756505152) (lf 3691323431) (lf 3691323431)) (node (lf 55531042054213) (lf 1008893185466564638) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 950362884863918092) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1062939682751217700) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 846768000148668454) (lf 90119)) (node (lf 127004935774343) (lf 107215269527616) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 1144001175227334686) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 14161117196) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3375445) (lf 8560136017098110894116) (lf 7379454313395251101828)) (node (lf 33538124849165) (lf 112159850332176) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480325) (lf 900814490990870572) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 950367285460631602) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854089) (lf 3506557) (lf 107763951239216) (lf 26939175854089)) (node (lf 62126769446953) (lf 1116987273641295900) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777863) (lf 113263388508236) (lf 1777863) (lf 1777863)) (node (lf 16980549875) (lf 8707908112678497615880) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080595979) (lf 954870334661230632) (lf 2080595979) (lf 2080595979)) (node (lf 68723839311901) (lf 7379454321087469649950) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305037) (lf 927851481917931592) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 127552744914956) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1071953479075741744) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 136352529055856) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503843527) (lf 116559507521576) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 950356288330924052) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3408225) (lf 8560081975002093977638) (lf 11476885643)) (node (lf 130304812916909) (lf 9298059812248247402512) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165199) (lf 1116987273641852972) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930401964) (lf 1044951124778221630) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 88520417976457) (lf 10939924496) (lf 8781713131959281877052) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 15033171996) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288969) (lf 138552693194836) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 846764700271607820) (lf 8121147447) (lf 8121147447))) (node (node (lf 10551960982613777399822) (lf 12215148598) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 9371720695450234617886) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 9372081008709192351820) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148553160883421374) (lf 96766553096206) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 1062977066146562152) (lf 11074117765)) (node (lf 11342749833) (lf 79172353622032) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147913) (lf 9298059825442386935848) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 134154579869812) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81000834017453136398098436) (lf 3342697) (lf 9002803834970951778346) (lf 81000834017453136398098436)) (node (lf 4228259855) (lf 9372062961325334003728) (lf 4228259855) (lf 4228259855)) (node (lf 123159128408208) (lf 7527136373262611120182) (lf 123159128408208) (lf 123159128408208)) (node (lf 139654017663206) (lf 15973638254) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 105557613084700) (lf 134156391448686) (lf 1220629)) (node (lf 16443220117) (lf 954873077803057180) (lf 16443220117) (lf 16443220117)) (node (lf 761883) (lf 900825486107148352) (lf 761883) (lf 761883)) (node (lf 1693419988264583272) (lf 8560036924712169029644) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 123708011454609) (lf 13826023502) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356260913) (lf 123155906297886) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990885) (lf 1135043453861691504) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1062937482922655764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 6936741473815424745508) (lf 11208417415)) (node (lf 26941055131685) (lf 756683909751963664) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 7822239236948668891180) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 950363986120392742) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080497671) (lf 3342709) (lf 129753781469226) (lf 2080497671)) (node (lf 4362477613) (lf 900812289282998300) (lf 4362477613) (lf 4362477613)) (node (lf 8117540287063797563540) (lf 112163071557696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 8560027915313891016712) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175943) (lf 10603487262) (lf 3691175943) (lf 3691175943)) (node (lf 105015642742935) (lf 1144027563506122780) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056403) (lf 8265096213702441074752) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 6936777489418304241676) (lf 16980599027) (lf 16980599027))) (node (node (lf 10773096719422698307588) (lf 16912449571) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953460897) (lf 9150485867354883948574) (lf 12953460897) (lf 12953460897)) (node (lf 7047258149) (lf 950367282642059272) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 127553281785876) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 792727003643379754) (lf 1204357)) (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 94569274638376) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 950350790370050062) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 3490133) (lf 8707718976887310499876) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 9664593936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 7822338316140471222316) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1098994319501459506) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1225005488064806920) (lf 3408255) (lf 129754184122416) (lf 1225005488064806920)) (node (lf 106114751766697) (lf 864791188308672540) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023635) (lf 136353133035596) (lf 2023635) (lf 2023635)) (node (lf 136905641205973) (lf 6272532573176966791180) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 33537051025429) (lf 1134999473395925027) (lf 33537051025429) (lf 33537051025429)) (node (lf 1423205656064000028) (lf 9150341752166807830558) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 16980353229) (lf 1135017065582559304) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 134149814779916) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 855787294031331388) (lf 4630585349)) (node (lf 11342766245) (lf 139651063988336) (lf 11342766245) (lf 11342766245)) (node (lf 57729259987013) (lf 138549740404776) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 1044951121959649300) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 24740957888523) (lf 3514795) (lf 8707709970787567370278) (lf 24740957888523)) (node (lf 8707709976289488486564) (lf 9298077826646756917264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214409) (lf 9372080991117006307372) (lf 13893214409) (lf 13893214409)) (node (lf 69826572574827) (lf 1062965523690389572) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 918841536031588368) (lf 134153036005436) (lf 10805715085)) (node (lf 1548467) (lf 17046683676) (lf 1548467) (lf 1548467)) (node (lf 729161) (lf 138553498501216) (lf 729161) (lf 729161)) (node (lf 16712130803) (lf 1098966279404814348) (lf 16712130803) (lf 16712130803))) (node (node (lf 105014166282391) (lf 918841538581725238) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216672799) (lf 7527091324072197799966) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272225) (lf 1135020364117442638) (lf 15101272225) (lf 15101272225)) (node (lf 3252619) (lf 103363622961166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 1071986464424575084) (lf 13221798021)) (node (lf 15637815465) (lf 6346391609265000529936) (lf 15637815465) (lf 15637815465)) (node (lf 128106595131529) (lf 9298086847040151207976) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 1004399484933111844) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552868493) (lf 3309933) (lf 7010609518202224869418) (lf 112711552868493)) (node (lf 2886000655) (lf 864777994168942620) (lf 2886000655) (lf 2886000655)) (node (lf 679955) (lf 864791191529979958) (lf 679955) (lf 679955)) (node (lf 1144045712696983758) (lf 7231790284410349322248) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5704491029) (lf 112163272884252) (lf 5704491029) (lf 5704491029)) (node (lf 34638307680295) (lf 1144024264971190300) (lf 34638307680295) (lf 34638307680295)) (node (lf 679963) (lf 7600977398250670227520) (lf 679963) (lf 679963)) (node (lf 1693419988130267224) (lf 6936741460621285212172) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1008911880453079184) (lf 15033172003) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187619047702576) (lf 139648580960286) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 950336496316022792) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 6494019607249497178132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1140924423) (lf 3375437) (lf 93469494558756) (lf 1140924423)) (node (lf 33538124898341) (lf 94567664025616) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 9371765739143089799212) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1071972720931880998) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 3424633) (lf 7010609521500759752752) (lf 87420906365067)) (node (lf 3288670225) (lf 1008898681950502940) (lf 3288670225) (lf 3288670225)) (node (lf 778329) (lf 12885819456) (lf 778329) (lf 778329)) (node (lf 66528306159701) (lf 6567788562548890320904) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 954870333990141982) (lf 12282159239) (lf 12282159239)) (node (lf 2039991) (lf 1144030862041055260) (lf 2039991) (lf 2039991)) (node (lf 1810525) (lf 9371900858127027437632) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 10773348923200854310916) (lf 17046683683) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 9150503881753393463326) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1062965519663857672) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 765702107344224292) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 882798996190953514) (lf 1204359)) (node (lf 22542605918217) (lf 1135019269370642508) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 7379517376979811090472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 950367283044712462) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3424599) (lf 129753378816036) (lf 2885804043)) (node (lf 130304007577771) (lf 7379562399781945344016) (lf 130304007577771) (lf 130304007577771)) (node (lf 61028197523471) (lf 9371864818334892130348) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1044951124644003900) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015053) (lf 3539327) (lf 8560145037491505184828) (lf 97316511015053)) (node (lf 105564995944616) (lf 100063074762780) (lf 105564995944616) (lf 105564995944616)) (node (lf 1630359) (lf 123159127523406) (lf 1630359) (lf 1630359)) (node (lf 16980549861) (lf 6493920523659648335884) (lf 16980549861) (lf 16980549861))) (node (node (lf 10478164980977407000588) (lf 1144006675268616232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 139101174472877) (lf 7379472335485979164702) (lf 139101174472877) (lf 139101174472877)) (node (lf 778271) (lf 9150512914241415659596) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 10738581518) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 1071960076145508412) (lf 2483200005)) (node (lf 97318121824393) (lf 774698303697944592) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101532535098123534404) (lf 7600923341861002149928) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129453998121) (lf 14161182740) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42333143965709) (lf 3228003) (lf 127554489745446) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 9298113855443775946768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893181585) (lf 113261912113206) (lf 13893181585) (lf 13893181585)) (node (lf 8523751535) (lf 1062977069569114216) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456905) (lf 107212987154460) (lf 129755526299716) (lf 11879456905)) (node (lf 12685041829) (lf 954868679756480540) (lf 12685041829) (lf 12685041829)) (node (lf 16711885013) (lf 17046683760) (lf 16711885013) (lf 16711885013)) (node (lf 17114783987) (lf 6567779557548658819084) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191075032088930599054) (lf 1116999922186387510) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117023) (lf 9150404802561591132190) (lf 140200686117023) (lf 140200686117023)) (node (lf 942181) (lf 9150593983432754987092) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 129751902421006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 6272640672762163413028) (lf 2617319431)) (node (lf 7181000715) (lf 9150296708473952649232) (lf 7181000715) (lf 7181000715)) (node (lf 128107668906121) (lf 1134999473396514856) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 950367284521107492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891648401546) (lf 3408241) (lf 8781496949281563050026) (lf 918828891648401546)) (node (lf 7449436175) (lf 954849988058529820) (lf 7449436175) (lf 7449436175)) (node (lf 1728659) (lf 9150503894947532996662) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 846764700003172360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 13087146012) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 112157702848540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608356753915930) (lf 9150503900445091135552) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121531563521933528) (lf 9002776796880513089548) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 319523) (lf 917539) (lf 319523) (lf 319523)) (node (lf 106115691421873) (lf 7822284265248361283614) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 950349690455752712) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 8560081965106489327636) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2751602697) (lf 3490125) (lf 8560081973902582349860) (lf 2751602697)) (node (lf 59927477723179) (lf 9297933711458680799248) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124504285601153092) (lf 113261241024556) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15772246187) (lf 950357389721616432) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 3539321) (lf 8781496952580097933360) (lf 711647915559436422)) (node (lf 7583703057) (lf 1144006672784883740) (lf 7583703057) (lf 7583703057)) (node (lf 974931) (lf 112163608428616) (lf 974931) (lf 974931)) (node (lf 66528306045013) (lf 8560081958509419560968) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 153937533648916) (lf 819747494782369827) (lf 153937533648916) (lf 153937533648916)) (node (lf 1581225) (lf 138546787516444) (lf 1581225) (lf 1581225)) (node (lf 6510321693) (lf 1135012667536048192) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 103363488743436) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15369347237) (lf 900827140743299136) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 9150512888952648220702) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 950340894631034892) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 855774099891798052) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 11409817642) (lf 1335435)) (node (lf 57727112241161) (lf 1135023667417153620) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 105564391079976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 14161133582) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3391835) (lf 7231889380094826070054) (lf 10403029131)) (node (lf 130304812884139) (lf 864770300809052176) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 9371873825534146887724) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127393965) (lf 12617146428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956873) (lf 756683904920084496) (lf 107764756545596) (lf 9731956873)) (node (lf 864788446778294416) (lf 13422362652) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510288981) (lf 139651802185806) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 738678309214519308) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038557708) (lf 918841537910636588) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362592311) (lf 8264916051025648255006) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 1135019264605814860) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 7010510423617259749390) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000343173) (lf 3244349) (lf 1071961175657136190) (lf 10000343173)) (node (lf 128104447402121) (lf 900799095143366672) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098123517960) (lf 9298023796645367906344) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807456308923179341512744) (lf 116011094507580) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000833945388945089052676) (lf 3178857) (lf 7010555475006696325162) (lf 81000833945388945089052676)) (node (lf 7449485355) (lf 1116971880479064080) (lf 7449485355) (lf 7449485355)) (node (lf 15101173905) (lf 136351656640566) (lf 15101173905) (lf 15101173905)) (node (lf 8523735119) (lf 1071986467847127148) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422724115) (lf 286748) (lf 130857453863016) (lf 3422724115)) (node (lf 1351829) (lf 1135012667535654940) (lf 1351829) (lf 1351829)) (node (lf 1117015867454554312) (lf 7527172407557188288576) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16577781943) (lf 8707601870102859120652) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287656606) (lf 109961766567966) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942147) (lf 1135030259722092640) (lf 942147) (lf 942147)) (node (lf 3547567) (lf 792721505279934484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8707610890496253411364) (lf 11208302727)) (node (lf 1053936882281627786) (lf 92368640737296) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5167996939) (lf 100067101294636) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 1071972720797663268) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080514063) (lf 3506545) (lf 8707718980185845383210) (lf 2080514063)) (node (lf 7449600015) (lf 1144001175226662940) (lf 7449600015) (lf 7449600015)) (node (lf 102762089264516544363790356) (lf 9371900852629469298742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171696) (lf 10738532360) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 253975) (lf 139648916504604) (lf 253975) (lf 253975)) (node (lf 12819292311) (lf 954876376337989660) (lf 12819292311) (lf 12819292311)) (node (lf 2056413) (lf 927847083871420480) (lf 2056413) (lf 2056413)) (node (lf 8389615723) (lf 8560081960708442816524) (lf 8389615723) (lf 8389615723))) (node (node (lf 1368227) (lf 16643981347) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 9298023791147809767454) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1004399483054063624) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 103364025614356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261111943) (lf 3440975) (lf 7010564478907416199204) (lf 110512261111943)) (node (lf 59926672416805) (lf 9297978747454954586128) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285601103884) (lf 136350985551916) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792478797) (lf 1062965522348212272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 927828394254614662) (lf 3391869) (lf 8707718983484380266544) (lf 927828394254614662)) (node (lf 35737416605713) (lf 918828887084204060) (lf 35737416605713) (lf 35737416605713)) (node (lf 974871) (lf 13422690376) (lf 974871) (lf 974871)) (node (lf 13724936101522781798484) (lf 8707709954294892953608) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 11275624488) (lf 1269787) (lf 1269787)) (node (lf 136352328237224) (lf 1144052852273938460) (lf 136352328237224) (lf 136352328237224)) (node (lf 8389369933) (lf 9372081002112122585152) (lf 8389369933) (lf 8389369933)) (node (lf 14020088509751603462204) (lf 104463000387596) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3691307015) (lf 954870336271843392) (lf 3691307015) (lf 3691307015)) (node (lf 46734143692805) (lf 9150593953745941037086) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676933) (lf 950367282910494732) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1098968479770247204) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 855775199403425830) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 1116999922857476160) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377215173) (lf 9298275992726942973982) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 950340894765252622) (lf 1892455) (lf 1892455))) (node (node (lf 900812293645844612) (lf 3391829) (lf 8707709969688055742500) (lf 900812293645844612)) (node (lf 59927477723173) (lf 113259361976336) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758931085) (lf 9150485875051465343020) (lf 13758931085) (lf 13758931085)) (node (lf 62129722466349) (lf 1044951123972915250) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175837705) (lf 3539325) (lf 8707908134668730171440) (lf 26939175837705)) (node (lf 62125695639569) (lf 1135001672419213340) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023641) (lf 116561923440716) (lf 2023641) (lf 2023641)) (node (lf 139104933028069) (lf 129751499767816) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671579283) (lf 1008913530189774888) (lf 10671579283) (lf 10671579283)) (node (lf 68723570745373) (lf 7527028273677414498334) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980386013) (lf 9150512912042392404040) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 8781713105571002810380) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 872488965) (lf 3522863) (lf 11812470832) (lf 872488965)) (node (lf 10920940892388331929608) (lf 138546787516451) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13893165191) (lf 123156577386536) (lf 13893165191) (lf 13893165191)) (node (lf 62129454243913) (lf 950357387842568212) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624500363) (lf 3440993) (lf 96768163708966) (lf 13624500363)) (node (lf 130304007577741) (lf 9371846788543219826704) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714383) (lf 1135001672419770412) (lf 16040714383) (lf 16040714383)) (node (lf 9298226494919463764140) (lf 1062965523287736382) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97316510998665) (lf 9664225296) (lf 9003074060844199149628) (lf 97316510998665)) (node (lf 1378164161560985618) (lf 917532) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8120967257) (lf 139652204838996) (lf 8120967257) (lf 8120967257)) (node (lf 8523800691) (lf 882793497290637324) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960982613777367054) (lf 12214362166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 100066161770526) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818524) (lf 954876378217087054) (lf 193520556818524) (lf 193520556818524)) (node (lf 9408965512754617893054) (lf 7231970431693979353102) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 1071984265401319528) (lf 13221601413)) (node (lf 15637749925) (lf 1116971880478375952) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 918826690477129768) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 1728672) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112709673787531) (lf 3178861) (lf 96768432144426) (lf 112709673787531)) (node (lf 7449600049) (lf 9372080975723843518480) (lf 7449600049) (lf 7449600049)) (node (lf 123159128375440) (lf 7600923349557583544374) (lf 123159128375440) (lf 123159128375440)) (node (lf 131407344877774) (lf 16376291444) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1946329107) (lf 107215269134364) (lf 1946329107) (lf 1946329107)) (node (lf 16443023509) (lf 109958679560220) (lf 16443023509) (lf 16443023509)) (node (lf 778315) (lf 9150485886046581620800) (lf 778315) (lf 778315)) (node (lf 1693419988264583256) (lf 8707610877302113878028) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 105563922088080) (lf 14228414548) (lf 105563922088080) (lf 105563922088080)) (node (lf 1441187619047702576) (lf 10604118046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 1144050653250650224) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 10738630676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 7010528450110397169700) (lf 13356032135)) (node (lf 33538393350187) (lf 9150341744470226436112) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980235) (lf 8264961094718503436332) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 950367284655325222) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 3252619) (lf 130853293113386) (lf 43432789794823)) (node (lf 3288702993) (lf 918826688060915740) (lf 3288702993) (lf 3288702993)) (node (lf 9003002018649834406036) (lf 113262583201856) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8707601867903835865096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 10603749406) (lf 10671546515) (lf 10671546515)) (node (lf 9076653868811560468630) (lf 116555749425180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 954868681635692608) (lf 2056395) (lf 2056395)) (node (lf 16980599019) (lf 8707664920497642422284) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348923201055662114) (lf 16912769148) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 869299194305052832) (lf 9298059819944828796958) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 1044909887320645640) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 129752305074196) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 801734202898137130) (lf 1335429)) (node (lf 1035927981061849222) (lf 1144024269602144328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172896167502018) (lf 9150359772062875484200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 950356287928270862) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3539285) (lf 104464611000356) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 136349106503696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629901) (lf 918828889500385324) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 14161428530) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1225005488064790536) (lf 3441023) (lf 130853695766576) (lf 1225005488064790536)) (node (lf 97318390276241) (lf 900819985864507420) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728663) (lf 138552156323916) (lf 1728663) (lf 1728663)) (node (lf 16712114405) (lf 6936615359831718608908) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025421) (lf 1134999476013858856) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900736126696652828) (lf 9371702681051725103134) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 794719) (lf 1144024264971518024) (lf 794719) (lf 794719)) (node (lf 1139544861982818492) (lf 792721504877281294) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 882808891795603516) (lf 1409392645)) (node (lf 92919941079177) (lf 1144052852273938467) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 139649252048936) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1062965520469164052) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143932939) (lf 3539297) (lf 8781496947082539794470) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 9371864802941729341456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101190349) (lf 105565330604086) (lf 15101190349) (lf 15101190349)) (node (lf 62129856929871) (lf 1071972722945146948) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 107212048302096) (lf 8560172060188781084734) (lf 11879456909)) (node (lf 1466533) (lf 900825483422728220) (lf 1466533) (lf 1466533)) (node (lf 991321) (lf 139653010145376) (lf 991321) (lf 991321)) (node (lf 17114800375) (lf 10738565132) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014166282383) (lf 954870335600754742) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 7600878300367170224158) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764448) (lf 9298276019115222040654) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260675) (lf 8781505941087655018510) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 15839002732) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 86871082516496) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638143177) (lf 954855487496159272) (lf 15638143177) (lf 15638143177)) (node (lf 136904835670185) (lf 950357388916310052) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 774698310208405636) (lf 3342701) (lf 7231970447087142141994) (lf 774698310208405636)) (node (lf 7449436199) (lf 900806791724777500) (lf 7449436199) (lf 7449436199)) (node (lf 1745107) (lf 9298023804341949300790) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 8559955857719852957704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 116559171977244) (lf 5704425477) (lf 5704425477)) (node (lf 30239992635415) (lf 927853678659469340) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007691) (lf 7822338327135587500096) (lf 1007691) (lf 1007691)) (node (lf 16712130793) (lf 7010528436916257636364) (lf 16712130793) (lf 16712130793))) (node (node (lf 1008911880453079184) (lf 15033720928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028272) (lf 7379562407478526738462) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 950337595827666952) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 6936741465019331723284) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899020807) (lf 3391821) (lf 6567833613938326896676) (lf 4899020807)) (node (lf 24741897609229) (lf 7527046280379342618640) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 105564659515436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1098994318696153126) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365063) (lf 3449251) (lf 7231970450385677025328) (lf 87420906365063)) (node (lf 7583703081) (lf 92366493253660) (lf 7583703081) (lf 7583703081)) (node (lf 729159) (lf 136352327729216) (lf 729159) (lf 729159)) (node (lf 68727329415253) (lf 8560036922513145774088) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 819742003734659206) (lf 1008893184392323102) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953510057) (lf 123152819290140) (lf 12953510057) (lf 12953510057)) (node (lf 6510321749) (lf 1008911877164236864) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084845) (lf 8560136003903971360780) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11611218085) (lf 17046986878) (lf 11611218085) (lf 11611218085)) (node (lf 614467) (lf 9298077834343338311710) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1071972718918615048) (lf 7852564517) (lf 7852564517)) (node (lf 3473689) (lf 792723705108496420) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1044928582776586282) (lf 1335431)) (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 8264961092519480180776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1062965520066510862) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033287691) (lf 3473751) (lf 130852890460196) (lf 5033287691)) (node (lf 103915460059301) (lf 7527136352371890192400) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920488879339946054) (lf 927836088755142700) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590605) (lf 1062965523153518652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956877) (lf 1597475) (lf 8707718990081450033212) (lf 9731956877)) (node (lf 97318323159184) (lf 1135007169977434140) (lf 97318323159184) (lf 97318323159184)) (node (lf 2023575) (lf 13825343566) (lf 2023575) (lf 2023575)) (node (lf 16980549845) (lf 6936642381429482881036) (lf 16980549845) (lf 16980549845))) (node (node (lf 10478164998020038606868) (lf 11543085091) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 7527046288075924013086) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 9298086866831360507980) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 6936714440123032567822) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1098981673909780540) (lf 4630683653)) (node (lf 128104984289447) (lf 819734300642738192) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101460469257547055112) (lf 7822284270745919422504) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66527500509225) (lf 116009483894820) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217707533) (lf 3260771) (lf 129753513033766) (lf 42334217707533)) (node (lf 3288686631) (lf 1008885488885170192) (lf 3288686631) (lf 3288686631)) (node (lf 15101190289) (lf 116560447045686) (lf 15101190289) (lf 15101190289)) (node (lf 7584211023) (lf 1071984268823871592) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 92361661374492) (lf 130855037943876) (lf 11879587985)) (node (lf 1548453) (lf 1008911876090232860) (lf 1548453) (lf 1548453)) (node (lf 15101272265) (lf 138555109113976) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 6936714439023520940044) (lf 16577880247) (lf 16577880247))) (node (node (lf 8191210140627843104918) (lf 1144021519950659638) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 9297978755151535980574) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 9371954912317672259668) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 738678309751390228) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 6494001601647080685604) (lf 4764803079)) (node (lf 10994736873683535806474) (lf 9297870661063897497616) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 1144006672785473576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 1044951123033391140) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828891447050372) (lf 3441009) (lf 9002857878166480322602) (lf 918828891447050372)) (node (lf 4228177935) (lf 86868935032860) (lf 4228177935) (lf 4228177935)) (node (lf 1744981) (lf 9371864823832450269238) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 855771899257929736) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 116558232961156) (lf 136352529055772) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292339) (lf 1117004865827602460) (lf 12819292339) (lf 12819292339)) (node (lf 1827037) (lf 9298077853035035983936) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 93467883945996) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 1335408) (lf 352291) (lf 352291)) (node (lf 106115691421857) (lf 8265006123018195828766) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925283) (lf 1004392885984198664) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 8707655917696434176020) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899086345) (lf 3539277) (lf 8707655926492527198244) (lf 4899086345)) (node (lf 59926403964941) (lf 9371720687753653223440) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249052438445024641036) (lf 116559775957036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 950362887279837232) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 3187075) (lf 9002857881465015205936) (lf 927820697673220230)) (node (lf 35737416605737) (lf 819749693805658140) (lf 35737416605737) (lf 35737416605737)) (node (lf 778263) (lf 113263120072776) (lf 778263) (lf 778263)) (node (lf 68727329300565) (lf 8707655911099364409352) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1261056275651919880) (lf 819747495654899752) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2040001) (lf 139646433361948) (lf 2040001) (lf 2040001)) (node (lf 6241820749) (lf 1144019866925006912) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347516) (lf 7231979437793722482700) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412490009117514285188) (lf 918841539252813888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 954849989938020382) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 116009215295500) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 882795697656070180) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 846773497706807344) (lf 1597579)) (node (lf 26940786647049) (lf 123158389456992) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 109962437656616) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 116009215361044) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3440987) (lf 8560054953404329705510) (lf 11476770955)) (node (lf 130303739125901) (lf 9298023783451228373008) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 8265096202707324796972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598604) (lf 14161510460) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97317584773263) (lf 756683906732064784) (lf 8707908141265799938108) (lf 97317584773263)) (node (lf 1466419) (lf 13690830876) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 123159530176596) (lf 5973385289) (lf 5973385289)) (node (lf 8121147507) (lf 747685508469276684) (lf 8121147507) (lf 8121147507))) (node (node (lf 1302559) (lf 107213927350316) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 774706004842872862) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1144026463994773580) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 6936741461720796839950) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074084997) (lf 3277117) (lf 12751994942) (lf 11074084997)) (node (lf 11879653541) (lf 918813493921284112) (lf 11879653541) (lf 11879653541)) (node (lf 128106595147973) (lf 9371810772940340330536) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487591464) (lf 116011631378500) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 7231916403891613597738) (lf 81000834017446539126980612)) (node (lf 4228259879) (lf 1134986279256981520) (lf 4228259879) (lf 4228259879)) (node (lf 15101141137) (lf 138550679928886) (lf 15101141137) (lf 15101141137)) (node (lf 140203773485263) (lf 1099008065611399276) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422773267) (lf 1335324) (lf 134155988795496) (lf 3422773267)) (node (lf 2007205) (lf 1144019866924613660) (lf 2007205) (lf 2007205)) (node (lf 778333) (lf 7600959383852160712768) (lf 778333) (lf 778333)) (node (lf 2039929) (lf 90169349013516) (lf 2039929) (lf 2039929))) (node (node (lf 106113677910161) (lf 13087801408) (lf 106113677910161) (lf 106113677910161)) (node (lf 139650863194270) (lf 112160789856286) (lf 139650863194270) (lf 139650863194270)) (node (lf 106994141370981130044981282) (lf 1144037459111051360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 846764700808478740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 91270471270436) (lf 13355786375)) (node (lf 1053936882281627786) (lf 7084306408210998558736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7181295691) (lf 7379517379178834346028) (lf 7181295691) (lf 7181295691)) (node (lf 8255283307) (lf 1098994318561935396) (lf 8255283307) (lf 8255283307))) (node (node (lf 43432789811215) (lf 3178869) (lf 104465013653546) (lf 43432789811215)) (node (lf 11142328850567661928462) (lf 819747494782369820) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 102762974726248130400632852) (lf 9371954895824997842998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138928) (lf 6125057697579801018376) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 188423) (lf 139651063988252) (lf 188423) (lf 188423)) (node (lf 12282290327) (lf 113257214492700) (lf 12282290327) (lf 12282290327)) (node (lf 1810587) (lf 9150512907644345892928) (lf 1810587) (lf 1810587)) (node (lf 8523833459) (lf 8707655913298387664908) (lf 8523833459) (lf 8523833459))) (node (node (lf 1400995) (lf 16644333688) (lf 1400995) (lf 1400995)) (node (lf 12953559217) (lf 9371810767442782191646) (lf 12953559217) (lf 12953559217)) (node (lf 7315726437) (lf 950357387037261832) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 8560145015501272629268) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261177481) (lf 3457359) (lf 8707664933691781955620) (lf 110512261177481)) (node (lf 33538393350157) (lf 9371765723749927010320) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980293) (lf 138550008840236) (lf 13758980293) (lf 13758980293)) (node (lf 68726792478765) (lf 1098994319367241776) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1187857) (lf 3416479) (lf 8781505959779352690736) (lf 1187857)) (node (lf 62126769446957) (lf 927836086473162780) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038938879508502) (lf 136352864600136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724936103172250566740) (lf 103363220307976) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2080612379) (lf 13087604776) (lf 2080612379) (lf 2080612379)) (node (lf 1548349) (lf 6715371534432717832222) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 918844282663174216) (lf 6241755165) (lf 6241755165)) (node (lf 139105067180221) (lf 8707745985290935238668) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6912663591) (lf 1008913531800387648) (lf 6912663591) (lf 6912663591)) (node (lf 97926681079912863791333380) (lf 9298167906335885885470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1062965519932293132) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 11007164452) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p37991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185c32a52c589f210ea961c07702e54ae62c9872b25714aa63ac92a922a9168e29285a289cf162c27352c19216242492e52bf8aea168295ec6b50dbd47ae26791eaa57716840ae88af0346202e428880aa5730eac3ca52b78ad21e2295ac8ef106d4ace2ba85290b4205d4958c8a7255f23bc3f652ad8d06450a955c7310e5a176a954d16b24b1487e90f81a2a54f23fc47e877aa54b1d641c29254a5472114426890b115a200445581a30a8a169292ac3a124aa497290dd21b12114a8642283c8a53f0bc4813529d8b360ed40db85690f4149ce9398800a537129c36347698ed61da42ed52998036035a94bc4d30ed21b9a933c58f0b452026404926707994a56267858909cd4a4e26784e6a5231014271528f8ae6169e2c788a30b4d4a3617983d0a517133c2715289915a22aa943c66523f14a160cb92838fee1faa8b7c17f02ba484c0d1408ba2de05d2044c0890012022a940c5870f1149fe308927d8be6195293dc2f1078d49e62ca80dd034d49de06a80b51ee91c3e1b683b88e071c0c38785daa4eb0bcc1e75233829a132c91952739216228a938c59d076249be0b581b6a473160491c526d831203b40da523d8a46132c91e526b879649a64559267915a2132932c8a324c7242c48452618202065292fc385242d49762c9872b07421e5292dc8a322ad49662c9872b075a1e5291cc3a72471495e3ca92559212242c42283caa4a71ad43cb52358b2e48d2928c2f30799493e8b98778a49b23fc47e524b914a455a924c0b50d063ca2923c43d248b221c921c8ff10c522264778888a483132c28e84df22fe455a91fc5930eb2485c3ca88fd11fe243291ec4df02ea48ee44388ff0fd548e62c98759242e23f447f8803121a068c27e8794a46f221c47f8802a46b14e4912523389be48c644488ef0ff2065a917c6110f3d48b63bc85a522e745cc47e522b81be0432914c6e90ef11c1e38087070bb5489e45688088fef23fc3fb52258b0e16ba911c8ab115a23ca910c39f0a7e487e1e5921d9002486e4858844a433166c39787a0a42f1d643bc521585e6409a909c1972423200448587f4a41f06240db41e9807207a2906c589080a1392905c52f02f1187e04f86a88c3b187c30e8518a41319c436252078e761e82472c1dd0c3e2392902c5d70b960174105520391e6480645687f0a3ff027c06751fd905620328fdc5f30ca547e62f986a2a3ef0454067425f8cd6027c14f825e905320a440747838f0617ec35351cb814a15aa06cc5fb0f11035606a800b01b120468e58810a3eb14ec28c51a38c3619c48d1820ea3e719ac12d51f18be6185c11b8652a3df185c11b91b0a3db067c1dc483f91a220fa8f5c58309cd47a6051825ca3cf0fac239840290b7228442d51e581ae1206240848f0ad5478e149809f04b14786330868ea3bf0f6418d51dd8526097a8e0c6cf2381476e04880c2a3b30fac26c8400a3af023c08180baa3ab14cc28c48e580ce08323dcc7b911c9230647388c0a3a7199435047cd91f21f328e8c3b30d891ea63d48006a39f018412e85cb041d47362ff86a0a397239c41e51c98da618ea8e3c8e71195105e1f8848d082d47161f585ed09b2100a8e1c53309cd20ae47b882a8fe705e43dec7bd0fe5238e37e81510f6a238a8e0c65d0c1246ce34588c78b7e231c47b88b08f1f46cc41547878f0e15743c751bf87e2105a8dec0670a3146ee3088654a373184432951b787d6100c37e91b590b2238646888e0a36723dc41d51b180c2082a414c8f9105146be10382090026172c13048198b7e206447c88b2919f1ee446748bb918e1a32254c5bf0f7222ea031c3f300c612a430c8428a35b1a7c334c6670cd215aa8d2c22b03b646ac0fb85c10b8646928d5c0090016082c2e5825ca35319ac12e482f827a0c823d8c7b1105d469e1f8804d0c0a104a3f3c3f1009a181420a47b58f6a1f9a40ec8f71039469610591a3802609723e8c8a10fa146863e7919f91ce215a8cec1db009a18140fb519b919646664738810a32f17ac01a81ec916b19d4053825e8f5b1eb445a85be8d5319c412e46a58d4a170c35451958fae4646485880081f717f43c240f981f2004c07d4c87a32244fa607cc0f0c6a321a8c9cc5518a61bcc6275191a2861b3c8a2518f814619ac130518d8e421d2c8c5c3cf17cb23b447788488cb7196c5c28be50c662f8a5c6c8db10cd196e32d8b8d0c622e2a32dc6350c6e300232cc65b0b8219628c4c597099e14c428c4ee58436084c77251878b2e14e42d7444b813e0a4c067443f889610fc28c51858ce21b1a8c1c67304b919b633686c2a2cf459c0de918183120092336c66f0cda15aa8bfc8a50c8323fc443463f8c8216c431f517d8af613748bdc19522f3222447787f8a2ef15d40ca85a322eb1fdc8b9c8ff1149220622c84768f771eec44044f789fa13dc3ca46cb8ce20982364c6cb0b961b228b8c17922df200448587e8a2db1e548b5c809115a244a8b4c0a504bd459e0b38187037945962fa86508d231a448b1c6970bb54586592838118f1457e184915d816a042a29fc59502fe14fa8adc6930d32176a8acc52f0e8d14fe1cf915489db132c276853f09bd455e2c7851d0ade16928aac1630345454e2b88476a2a3163c29485a8a29f15c48a6c58f0b4314a42d0514b813a02842b5514983a607a28a3c04301a1) (ReplayFast.packedGroup 6 0x97e0ef825ea3df07748f748b583be22d28d2c291234906f62ce81bc8843108428c53d98342154424c53d78d06413a9eac45908e94f4e0b093d18a5216862c78179256216829e7c03b01014f360998088a79717d438d85cd0ca54f260b08354a65b133c389932ca45f1ce491753c78ec6481a21cc63708714f162cc841f0a314f0e1d59264a76f07ec802526d8b3a49b2998c4d91cfd471e2c7933090af1a348e38856a55305fc954536b8dbe21969b58864a57f241443ac8ad10e949164468904a487106c44084371157490c43748678bf219523f8d24508691fb62c785a11156229c45688ef11e61fb49c944e38b1e4afa21cc4cf00f214bc9db84fd09f205e43f787f111b622b443388f308721d341fb86e909c54f0646d84f910ce10ea977c52f0de64bd4077d2ef0e9103b607680ef00494bd6297858125e94e4e29780790c6e4e4a9dfc683204520064858801259d4ef60bf92cea7771c943a353b991fa1de29dbc4cf0a5e18dc9d9874b09f623c447988db115a219c3f8843902e20fdc0a284e4a76b0ebc8b653b38a5e01e431b92e182f24636901874a91b323ac3a144e7a5c22364273853918f1139e8c6876311b248641cd92e118de303463d830509cd4e7e25e81c6a6531d543c286230cee1b6a273cc7909ce161c99483c7109223bc3f693b2a6530dfc385878891b34b848c68c6f11b23032972c59502ba068a46cc76318fa31ec63c8633060a14bc2c388d9133626643b1859b07a20f3c1bf839b0f121e2c3d087a30e0a1c5433292e491b3166c424884b11de236c47688d90e961b7c38e86ab0f3d4b868c6876318de303499492190736163c63d830525c14ca62c787630b3631f463d85270b4a0c1431988ab263622b41cd88f311ba1d2c38e86df0d561e9a8c6cc6f181a46349cf8c6f265230329d7c14502e14ca6994918d18f6320463c83050b0e4ebc1e8884911de1fb427393b382e201d403c8a6d276312fc63853af86fe1c2c1b6878918ba1d5c9d6c3a1275749749d4d21b079d4e9e0a29292a31b31f463d8c81060a18cc8c653a58ece1d942ed53a38abe15a43c6539f8a6a14ec29c939f18f14e864778864a73f163c6388c7700f2053495f939da56205c29cdc3c7268205e2994c58f265232029ccc52d02f14e5e3f688ef10920f2a273c145029a139c63b47ff90a21ffa9cac37f0f114e4e9bc8178a7230e741e7538f8e9623a4484c90b0b2624243ca538d8b2e4892416c8e710594e2e911874aa7134abc0b852538b26494a9c3c7250e954e160fd9000a40f16741db920689bb132c26e5383816a06629c0d34307a14dfe2bd937d829a48f2978c59525e14dee2ca83cf108a212448588ef100223b40d1937989fa1d2a9bbc7f7108d20de40288ef106e4c729bac63322114dce319863719094dc61bf8196a6df21e43eb53038afe4c0a9b6c6e111da4dae47788d6a6d314d4273536787f210d298fc55f0f194c061d387210b2a0574297931f26011ece00388a10f654d962ba817f2577165495d46a983be1aa29b1c5f30bb54d860ae8174a66f0e8c99b535f80ea05e29aeca77016a32529adca6b016a31829acc145032d45562ca83ad22a94b3e2ca92cea6af1fdc3ec535588764d4e5c687eea31b14bc1d2918ca66b1d2c359933511e12236456888ca6a3196482547df90a21f7a9a7d2af0fb521e64858878a6970c141818a70a353164c390934a82f7077c8d4417182f613cc0b8534d87564c729a5c6b50dbe1e649a4d26311a54d1e41a8844a68b154c2a18196a68705d49a0d2af1091139e26784e6a523133c948520d899e483299fc41b08754cf6457933b909e0f4299cc39d078d4cde175931aa66b1b7c999c8db11b14cc60b092b2a65f16343c2531b8b1e4c6a996c40709c5470e267858b0e2e470a995c2eb074a0f3a273c70909cd4ca617583a525c14c9e41a88a2a64b21141e752d38a464b4a970d2e1257d4c8e2c6878a904f2144413532185d60f4298fc90b108a23a43f483cf0e9608940bc531d83f60d5298dd2e10b494c6617583cea62f05841a9821d02f14c560a68196a62705741d1921f8b2a487a988c7210eb20e9492b52fd8e8e23f697e88fca61f4934423516d8b2645b297fc52f25fd4c3629785810996053437984df26174bbc3a352578b26495a984c6e90f114bd6265814d25e9054e0aa815300494c1e318843aa60b162c3c65303816a0652932c58f0ae61d649325301900224240d185530f29221e2bc8886a5ff05d49018746a5fb23fc47552fb8ffa22b448248878eb21c8426585210de6221a962d2c50e8545b68b681a2a5f31cec96dc59b25b54bde26592f58de6137a979c5810a5e1bcc91952f18346487690e83cea4df129c07c490da4360f322abc55f0aae49ba443c4df110e223447f88ad11d6243448287430f261b3c3ba52ef8c8223aa91fc721247d48b62c785270ae648b2976c4cb07f2136a41ac90b10694bae4758746a5d3498c47448919216224427f52e78e6a4b9639c85daa5c7154c92e52e1a4d20f3a92cc55324b1213e428884ea5bf244443fc8db10fd4b760a686f324794b6e3b187a0a5b301dc0bc52d78e2e162c3c452d5873a0f2a969c14d02e94b4605a8f2ea55316541d692a8a59f0ea48aa45a58a4e15d42d252658f2a49942d252cd8a564b2e318874aa593164c1d79252a58f)) (q (ReplayFast.packedGroup 6 0x1e62a55c6110d8d491e1fc8577248e1372a54d30b09bd529e0238412a94b164c0b0872b0f92244c3c954a3892e4b7c3c954a182ba037c0b9949fa55e515aa4ec517036d526e20d80df292e515aa4cd3f309bd525e9d0843aa92b153c3ba5493907e1ebaa48c52d0dd213ac1fb9453a8a610daa47c5670921523639d83b70f4d522e06e81a0a91311eca43c8730ff5516ea2d92d2a90b016404154838eb251ce3909472a2ef037c8bb547f8d0651faa40c0e11f4951fe05a8f8aa8fb1e843cf839b0d56069c24d947b90fe201aa3cd3a50ad551de3ac8792a8eb13f43a354738d661e4a9cad395032d51c62bf87f710de065439bc55108ed1b9e91d817086531cdc19486e6a8df153c3c9546d8aa61e52a35d19124c6496692c9154a8d313fc5c6843aa8cf19742ef863d0d1a519644e88bea8c71d643a1c7210f2510b62168742a8c303741d781a722d61e52a2fd44b24064e1aa2ec03d0105516e3de89148b9b17d48b285cd0e35516605186a8a8af201443e9176a8ab512c90193e0a8a713ec0bc54518a6a4da43848145251605cc1fb944f89f610daa26c7210f294e9e37493a6a2ff0fe48bf544b82c205e2a24c72124c9511e20d8498a88b010420854438de64b1631892c4a8830bd4086543f8bf61a82a1ec09b01ad489e91381a6a86b50d4442517b8b0205348bd92f4a8770ebc9b2543982ba05fc0d0517f8ade1bcc8ab917f09b550de2ba926702fe228ca1ad191034150ce90881a0a8630fe426e8475285f21cc445542d893a4b7c3cb542b89ba1904a14c8a524cd1fc62bb83f90fe21372a13c6b7284b125c36b87bb8f762372455c435115611d2a11c41b260d5086390941f8eb21e52a0ed3450ef1506e34186dc9f830fe47e0541992021de2a0bc7e1085e1372a0ac41b0939504e35b849ca5d7148c379857909be48f432084fd25d520a6392852309961bcc2bc93e111d223ac4488641085e136a185d14910520c2aa08c5510931503e933917f09bd50364488884a817186c1075355a6aa05e2a04c6770f0d501e3b187a2a47315fc0a692d307f248e2a02c7570f11500e3d98896a80347f419253ffa5ca489c48993fd8d6a1e629fdc73b0f414fe62fb8412a7ef1b3c24b5379a55e226c297937925a54fd6297814d25ea4fce91d8172a7db4fb43a153eb8d061b5a9ecc89b27b24fac1fb86e909d51f8e3d487e2a7e31bcc9f053e9a55e4fa29f7d2230b514fb627c8434a7d718c43a653e9914e16a29f3d19127cb228c2d453d9a742226c318843509f21d2a9a6c7630f3d4d2e22c8496a5934a2c949815508254ace2a7877aa547012c209525f8d6a1e4a920c6b507561e6291cd23b09b948ce3598496a3e71d6496451e78f561f3a8eec5830b5d473e01e804109c9017e02f8518a36f1c4494551af8d6e1b728d5c6e92347051427451978d0645f623a849710f221b28bbc59127b145be2c792b2a2cf163c9514ee58b2a45ba485c57b246523fe2f691b691f316748b348f7899645f2477c58f22ed23b6395934c91cf15bc92048db870a48e217bc2f7269507a62f881e891a3160492f45a58b1e1692464c1dd23e523160ef91ae9173077c8e748b783be47ca459c1df23b922c62f491e6915b077c8d148a184323b92417c1d9105d227e0ef91aa90a3074c8cb41a58b2a06922d4c58f0b510c960ec832486470764191432783b20c9a190c1d90641095e0eb825687ff0fac1ff440187d61002201c3eb0805138626584e083cf074c0f341ed83a607b224cc5910931137e26584de89b7132c26d47958b261e520d4c595035106862ca81a0834f16540d347978b261e5a3c9c5930f251e6e2c9879a893f164424f449d8b22127224bc591092d126e2c8849a83d7074c0f541e583a60792411c85110451f2645687c88ffb22b43fe4869915a21a23d5c8e70f551f0e47387c2912b23e444a485591f22152407c8f9101d227647c88c890e7236c43947dd91b61f7240dc8db10351f8647787e0913723bc476485f91fe217a0a0c8ff0281026647f809890df23fc43748939216224a412c90b1049210e42188c490bb210c42e441d914210723e2c8a10f891f9646887e4913323dc44c47a991ee1ea23eac8f70fa916fe45b85be913322c42df4897917216fa44ac8b30b7d155644f85549127226c2aa485f913a155227fc89709fd1f8644a84fe8f93226427f47b7912613fa20ec85f083905063f0814081331f2404c40078f6e001a3d7c7af000d1eae3d580068403075410045a38b1e168a9f1c163034716540d152918a66162494847998b261e629f0c72522b14cb62c5932ca45f166c917520f8b3a483a912c59b2449471601b91c4a3d3077c8f451b183ba46c230fc1df0c3d463e0ef918ea7bf186c8c2518383be460a365c1df0d95103e1f8840e882b0fc420a46e789a61b9a8b4c1df22d107de0ed81f6841b0774106420f83ba083a12cc1df04b116be2cb85ae84170774105420983ba0822103c1dd040d13ae26784ea89cb133c27244e9899e13a2235c3f508d510461f8841088270fc4209442987e610a2130c1df04c1096e0ef825a84bb077c12e44ab8b3212aa3d3c59b0f4d1e7e2cd879e8f47166c3d1432b83c20caa0ddc59d037506d62ce81b4836f16740db41b98b3a06e23d0c59b0f411e962cd87a4a7bb1d8c90c53db87664be294bc735252d) (q (ReplayFast.packedGroup 6 0x52762af855d076a52741da87a0ab03141c3d0530b8de64c2a977c72525dd51a62c8841b28d103be29080ef09bd55fe318904aa6fb15ec0b0937caafb05fc972557b8a5e55e603b944aa6174c2c26d540d88365032abbc5d30d4506a60749547035150be2bb83f9285d022e0b1808b27c5528620d94a0a9271c94a4955758ed61e9aab9d1990f9d55c6344877aaadf14242d75569aad255c4ab790bb050a3d22ab8c26504f609e47a6556f84da09bc7ac5569aad241c4799827320c155a6ab48f3104fe4192ab6c26504fa09e4869556b84da09c4879556984d2099c79b50c5a1ee3d8413990c4aacf1ad4899474987520eac5e6442d899610b4442888f0c8222443de88eb02ee10c43a444ed82ba022c97244e180ee4f42217c79925d21d2a216c4cb09da138421781770fd21ef444888f5085910be2178433112223a43a454a180ee528230ac54324cd110622784410a31184e30a86130a3136d6291852f0a5236d2ab2c86f08f555862fa9560aac709b413c90c69023079c408838eaabf1c843928a7eaab705840ba555987f21372aabd245242d53cea798746aa9314bc44d92af0e9613f40ba552b80160972a94c15d1769546604f9528a93315142a1916ca92714843798579295151fe0b092fea86b14dc2d754338e4a4c32057c151015e1ecaa04c57502fe53ac13f8194a72b0e7c0b1916707954d7638a8786a613058ca95445d88ba31ea930d2af25a5496603a8170a4971fdc9254c9f816a23ba644c6f30e8d117622e8c7692c31c841d793fe88bb31bc22e8af906d225825d1c15d02fe148c0a6857b2932137c442888f23221ffc93081a092c325845d14c5f8dd250224cbc51f286125860e189611726161c62e815d02fe148c0a6857b0e5645541d6880322da3b94320875706fe4c2426f496183862e4c0a685870af607144cb935d12c21d8c636956324b21fa24b0c15d02fe148c0a685870af64e544b08c5f00ee327ca4c496182ba05fc4b084b3032a322463153958a4605342bd94b10e4a52a43f586e90fee4e529aec52314d629dc39294a90ec6327e37483930f11265e64f899718f9322606f9432932f05740bf8523029a15ec0e29533132e4d7464a819511ee0fe43fa8c89232212cca8c81a0993f0714539953314ed31ae9268778974705340e181c5193e51fc63592eb174531ae0ae943518d65524a58543582ba05fc8bd92f527ea0404a1a547fa5d629d29add47f172d25869ad84b918be12bc03b896118c5327e1bb8c7c932f12e464484af00ee32744b0c41b2941117663b8c7918de2be464f955f2ab24f6c22e81bf0eda25842bd814d22ae229432084df09ba17b43769157114a229c95787f7114605348b7817126f213f40ad815f005a18941f592630af6320453689972aae065c0ca838b0156524aaabc55303021e4c3d99556800f02d405583ff10ba001a4b0d55b18f91ab602280ce88bb2be4aac955f2ab6327c0e48c79029a31bc9ed857b22ae229432084df09ba17b463e86ed07d6455c45392af114621e407f814d22de05c49bc84fb02b6057c0ae802d0c6218cc3128961174a2e5403d87bf096a12ec3d4889917322e5c22e86ad092d557eaaf8af8a57b0bd495e48b9814622e2ab1d4b118d955862f98786aab72be4aad955f98f2554c62e555995f2556463b8c7922ae229463f954d8c825532aaec14d25d5556e1b88c6eaab30ddc63755578d5a225aaaac89910a5554e0a691c690032004451555182ba553e0a6916eaa9b4bd463e51cd8cd64732aa5c17f259e464445184e2aa931fa48c8952aaa8f51ec24e5545813e0972aa1d46b1145550641a87e8a79f01749e7527982ba49e2a9fc3f50ad554f607481a0aa774fc49119156aa7322bc3ef810caa6f0ebc93c553581c212728b5d16b0f3154ce1ed93dca8c305743ac872128c151563799454a7871cac9e155318c461b7aa97c6110ed14ae63ac92b8aa5b01dc318945ea4b3498c8c89259190154ae1d49278844f01d411355298b860972326c6470c9a176aa93c5fb2a4b19942ed5523912e216c1ff552180ea5474479920102f147ce93191f2aa3f1dac363551d8c661d32a64c0df2992126aa8dc55108f5497e3ac925eaa33037c64e551781be0682a8ac68315f9327e2918529193d544e03a93d2aa23217440b550fa20a13647ec550d8d821afc2ed550b8bfa104aa84c7250e9145560bf9154aa0f05fc0d1442988521462a17c4db285e11f2a82c577110250bc26d550381de136aa80c89b0e9553fe3e488f2a99b53340d054fda2ba1b4423d54fb81ba0692a7cc601081d53de40588f4a9eb45d493354f391e653c69449266a9df026c067541d8fee4934a0e54ed8a9e11eaa4ac683292a11d2a75c17f032d53a6944914ca9cf011c20854e5808e538e3008414a9c3106c9a554df80c2083a8bbc41b22ed53760708498a9b7523c3c648bb913222eaa6cd27324cd535e3b194d58e5e1e7aa21d3a11136510aa09c41b2825534e30291bea9a31aac3d254cf90fe22a2a66c4fb0931532e359849d093613eca64c5510341531e20f84c4a98b0e6c3d054c38736530635587a6a97f1994351524387f2490a8eec53123b952f61fb86e9251552eea5987eaa9731b2479554b78fee0652a5ac585230d52ce05a9470a91705740bf948aa963058496954af876e06daa56c87f1222) (ReplayFast.packedGroup 6 0x20fc1c9898b2bd21e1c1898a0d12f20cfc846908304ea419a506cc0d042e0cfc847498b907e000496d87630f461994506898b06263de4606821707ca3fd2506c7630f46000441f86652bd2404c96d898b06263de4847498b907e00047ef4989944218c450649838c46006400883f11312262c04084570c62260a809c83f000225e47efc375062d25e61c98979219a09bc7b5812b205925e6142826d1e9e04ac809483fa5b600041c9837507861d8c1f389790f46199441f8f798bfe578c0fb483f872620fc6069101211e09e488c49798f161e1c2c5833f08ba20464088979211a0a04841497984f209f488b4811a0e643f414390ec869f00fc001c5ff03ed00061c992db0e721cd438e87630f464f749ed876d0786098caf3878b0f12199434c869d0dd21c5caf191bf067e0dd48fd800103be0a5414f915b0682000c1c5834d069e204441f898526fe24e241fc217043641ca408d0fb1fbe422c88a912f1ef2084c2f8819110210e2e4bc89b3135e26d44d686330aee03bc0a6893a80074f6c96d87350e720e4c3b195e70f160dd4b0593dd23f61e2419f86990d3a1c5c3d186652bc646fc131876d0786000c85990ab20b600e42f896050715000e3b183932bce1e243c58001052a0d0496d87390e6a0a7c9ed83752c160cfc131876d0786417c0018813107e0e2c85840038bca07b40f380350062088478a4001a7b64b6c39a873907261d8caf3878b06ea582c9ee91fb0f120cfc34c869d0e2e1e8c33295e3237e098c3b683c30002000c84f909b20aa581c84e40038f16584c86f400187264f6c96d87350e721d8caf3878b06ea582c9ee91fb0f120cfc34c869d0e2e1e8c33295e3237e098c3b683c30006584c000883d907a422a000c2630eda585400095e52c215856b0991188007000c858905f000317940004003a16642ac001905a907b445489780038be200061c58003107a20ec8cc881d03da000412b5613869a58464d289a922b5582e0ee820d0032456a001c5b90b660e2c41e9199105a07b40018326ac0f0e2c2f280392c0b20f48cc81ecabcf0c7c1c992db0e721cd4b0395e72c0a456c19f8786ac0b579c0f792db0b0e15b438e93dd12fe276c4f190cb13a5579e2c5831f07261d8c3d192db2c1619943c086992bc6579cb02560b87260c7cb03858d0b0e4b6c39a87630f461e1c38a960b0022578ca868671055a0c44262560b87261d8c3d1960b055a0ad4ac2c6712b09583e4bc89b3219626d2b05c3930f0e1c5418f96070ec61e8c96d83112c160acc33886cb2c1b007c973560ba5b60e4c3c387150b1a161c39a87630f46034400f9609aa1a1312b03c58d0b16007400781db03be581c3c082ad05660c44068560783b60084007960582ae0d22b01c7df115d580668f8d2121963092affc0b5021d57f62ba90caa3cb098c1f39569037e452c0c591e4abf73dd413790d8abeb57d405c80b3150957e6ab08652abef3c841368f1cabeb28e405b8b1eabe70a2483240fb8b161c4c07d928aabe31fac3fb8192abdf45d40cc55eda0f23cfc1419094abd722d43389169a2d215aaaf4c67104b55796847834d20bd43ae1749026a0af087482b50cb8a4e18cc85cd38b24cd41fe1d48cbc9ecf42e483f827104de3d9a83fd07f04ee3cd285cd0cb20c60a247a5506fa17241bc875826520fd41be135827120dd42e686590b904fa418a240c6650902033c0c595e50375579e010802325cd579607886c6abc7003c00892e6a9bf15fc05c819a833b186ca6f4193832615140ce55e18a4e499aaefc49b0a82499aaeec1452b4d576e3d187a50e721da2aecc3b501d9575e2b89266abab011cae9c09b01a1574629480770b524ac4a2555cf918618f2ae6c049009a1392ae5c5cf0baa1b1aae4c5c30d8d571e10787390c361e9aae2c1630e4a149c1d69499a932550eaa192668fc700a497281a70a9a05fc0c2818300a61f840a883ed0fc5570e0968f62ab571e84a3fc39b26c94fbe44d92af2b554b2e29393ef259548362999291241a1ba40a2947eab8307540ec8352ab7f4ccc36e5565aaca2292adec387033156ee31480aeab73152424b55b78ae6499aadac7e502a156ce297863100ee05e49a9843ca96f52dc40155b18a5e05d2a96c52f2a5956ae29795ab27c156be2a78496ab5b226c96655aba74e05d2a3fc72528fd56a61f085aea2d70eb48b59154ab4f14cc90655a58b9619420b3c043008e1392076c16701da46060b381bb037205a48c055a3813603da22dc54908b2116c448889700ae1072200c47b08fa116caaa8400ab4315cc8a6559f8ee611ea057c5730a52163c9e88175005210c4037843311221524266847708ea19f444b87b5015d567631e959b9086205aa14c3f90ade22044379428ab33028c3655597a3224ef2acac5090a2a115a911d3e12446138a932c72b24c9059e0c38167036d503e2b7940eaa2354441ff48fd8e8e23f43be55938752022a8b1c66522c5317e2c6869d0f1502c628e857b016a499c47788a50aa221bc320847b18be137a003c0b1000d564631e807b2b1f1f14461558d914a138aac5c4a70989562622c849aab0f0ad4ac2c09f04c14bfe37492feaa53037417a810aa8630584a94523388b2106c91953f788b24fdca18408b829a148c0bf808a9b531adc6d45583a93a16bc94ec5070a124a72a7fd4ff0e95)))) (q (q (ReplayFast.packedGroup 6 0x7c2e3801900021ce439a85130a0e4f749ed832b0d460cfc1ba820d23f6062c79a831107ca260a79ac3e7037e034413082aa8257008400a85d5003e1a7412e812a936726c44a9937d142d120650c89b326fa2552095c76307261e2419f869d0ec6166c010801507ea4b6c286856b0022008c00f87390a2e1e8c0958f350901260e7b2898320513cd606781bf031504ae1c98021002a4b6c01180010e6a4f6c095832b1e693d2e25786c69ddb149c4cd85a89dbf4ccc454499bab7e22a2095c02113360052010c1df03b60e4c76f802106220aac09683e6804326640ef839303c2175c0ed8021001e00742e4800125b61ce428685170ec61e8c2cd8f351dda1e2c35191e502561202776c00f003a163406b4edf87264b6c39c93dd1dbe57e40ef839303c2076c0008eed1dd63cd44cc4edf86ea3b7a776c1df03b6003c00e8393061a0ab4155869d01a13bae007801d019d3b7e00081df03c2076c0ee897d1dbe418c83e82cb20b13b7e00781dd03c2005c0408eec941b17f4300878693172d1c3198ae4907b2bbc3188ae481e703cc110821b044a3b7a079cfdf0446085c77540158ec60e4c7ae883d0b861e8c96d87350e72005450683751e960f9c28b87150f121e1c2af858722b61b1c4c580f31ed6187c7b3cf671ef243e27efd0571dc13de683c82851ec53d9e7b3908904f63dd27b3c27904fe3cfa079c1c920ba06f4079825c9ebb4b6c3b187a30726005450683751e96000497386650ce21e1c156898b066641ba7a5c7390e6a0cfc3c3866522b63de277ccef921a2421413290f09df33be4133827920d13be683a826d21813b6676c90851ede09ec8784ed99db23d7413c8f3a9db30a1413f9074941b0e4c4bcc76325ad00561c992db0e721cd44bc801522b64d7200ac0151fbd20f62c686970f15005641e89791e961d8c3d192db0e72170c28380fb141a0e4c36383132ac2000439a93dd27b61c543c385ff096a303c6068ef90656005400680871db2402410a8ff8981f30349b98c0f19493be660683491e823d9c8408eed9df2088c10b8eec9df342a410a8ef89ecf00f40434f659fe2400c10b90289e9725e496d87390e6a1d8c3d182631ece458c839812f01a93cd679a8f6521920a147a54f6584da09bc7b24f35a0c641ec1398f34a0e70e4c7b385ff20e6420e841906d1eae0a1486c5083a10609cc1368f3ea10757ec84450738ec6098caf487a2a0ab3cbc1428ffe9ecf0e4c9ae497980020e4c96d87350e3a1d8c3d193dd25ce543433286710f161e1c2b685870b1a0dd419989789e8f3d1c7b38f4d04e23cda7b3c2772be53d1e7b8908704de434a7a2cf4504e60a148354f459ea609b479e4a0d87860c4422e4979867e1ba44bc84c5062241524bcc2631ece4174095902a907b4b6c39c93db06ea0822408c5ff0f0d000696d93db06ea20f440887630f460004af44811a7ba4b6c39c8a0d06ea47ec408897912fe278c83989da92f30e4c9ee87630f464b6c39c8a0d06ea47ec00086651ef225e440892d70e3a4f6c7a387890b0e163482e8f6b07ca52748418f451a462ca45e495931979420e6088c2515c2554c613505d81aa0c5cab44f458ada3dac1f2949d2c0204bc82e86332156427c1398f44a0bb2c9c65d9593178d3dae1f3812d2ad13d1e9ee87630f464b6c39c8a0d06ea47ec33288110e2a4b9c4be89df20e6275a7a1c00b0036055a7a0c009002a055a4bcc3930ec61e8c0008a0d0cca4b5c96d87390e6a1c749ee897918fa31cc63b8c7b0d4615dc38a87890b0e0dd463c90cb18192836408876307264b5c00092db0e6a1e8c9ee93db0f161e1c2b685870b1a1c545068f411332266cb044f4180020e4c3b1878b0b1a4f6c9ee92db0f464b5c40887870ada161c38a8a0d2bea00041c987630f1616349ed93dd25b61e8c96b88110f0e15b42c38715141a03547b58f4106ea20f27a0cf471e8209d47a14a0d9ed61ba439c87350e3a144c2838375107a4154506865320ba1a1c6108d0d20e718cc85a4a0da1422834856505d9a16348459389db13ae34c469485210172543468b94292a0a33f41fb8457026a04cc1f3505598fa31e4816c52729e5283613a826d067e417241ec739041120463b1839300024b6c3d193dd27b6204441e87870e2a3dac39c834d06ea194c6088cbd197618cc16590e2907f26944d492e6907b4b6c39c93dd107a0dd48fd483d86ea4b6c00087630f4619947bc8811069a0e4c9ee93db2bd220f462e912321c609b4849483d869a304465e86331975204641f8811107a1d8c3d1866500020e4c96d873927ba57a450695e320a92836ab085ff205920f63b187a3072600043b683c32bd22834ab085ff0bfa20f486d4a0da5b61d8c3d1866500021ce439a86a312f326644cd9162902320fc00083930ec64f6c3c5858b1022262c5068313181a07ec62e4811a5b61d8c3d1800107261e2c3c387151ed6163439c93dd12f20354408905586ea57e40fb902c90230e4c4bc92db0e724f740228811062657e4816d0db211609b488a5013803e004406b4f6b83be19c4b06825c941b00041c987630f161634506498b878611741f3483f80020e4c3b187a313161e2c2c695e9107e03544bc8a0d81aa3df45368af9016a31ca4bcc979141a43741398f7a941b09d41458f4e92f3445c86682771ed520fe3b187a30002) (ReplayFast.packedGroup 6 0x32c403b8a788f5f56d43d7566d87360002a63d4c708ad59ae255841f099159a603b9490accf4aec3ca56658aa60692b31c305061229a2b30d3331095597e1cf8cc0a1a343445e6565d874a4ea4a10565b8d6e59543dd86dcacb30bcc39086b5074a57eab2bc6b72caa1eeca0d56558d6e5622987d30f0799594e06e83a3243a069ab28c2f705fa30329b6d36d0e95593e18282ff18194d1e1e7934706a1593698783d0ac8746449319642ac970e9c90f855324ad58b60f781610e4a226c95a962d27c20d440a286e9063e0d22a76d4ed0ef5592646988d524c621bc3ca94ed8a8653b2b23c73d084a4622484c721074e0f3c97888450aa62422b22c6830eed590e1d39641a89a154c97248958d0219ec44a563f8d0e1a24699563d8a5e1d2a94dc52f253558ee83b956b218558e6392872119a143de73e8eb50da63af2877c3f309a214624c5c6870db920f64c5863710793d868fd85f31cb13c567b084d91e293f4e87790f709b23f4a034c42300d158de02c803b01092546265857710bd253e4a7895100494cd639093348b7f1ec42df47458e8a13c43a656358e421acc3cc92df2b1155be0dc81bb0abe55bab19c6830c62116420d9424a9831d5ca6056318b26498c448854b289958be2bb9558ac5b0584392852f11364abc95a94eb02ee0d54311806b03f258ae0f7825083cf08840f350578512415a41fc73b107d58a62ba9542ac4f1c9486553838afe4e0ab12c52f26bd45fe292917eaa3b14bca8e545f8a5e517a923c51f248d1fc628f87f0aa1314bca84560d8cd65832860c3a1218149063959240aad70994ab554eb8a5e4e1aa25c52f289513362ba94ea828313340a0441d87da107246dc17f11b5588e3ac925c9bbb08d46ee56218c2247ea010c09f0041587e0518258a95f05aca5741e983a607a2464c2951191478e0ef91e2ac3b0a5445b48b1806622c2443c593110d50ae28e856f285558162989604ab07070cac1532d8a664cb2252d189094a186436352dd8b024b72a99d5332469586e35995af0f2d58662d188a926661b828eac4cf23a9585e20d8496a2fb11648be519788b215f48cb544780ee510250ac459288d284e25584c093431c2c3c3499f933a268450a8687145526764ce86830d12267a4ceca130d0a2672b0ac5310b064a2a922d2450eed416e36284aa9deb09040fb4eef81b601ac09c49899312287a450c0f31dea228482d821f1ddd584e27e81a2aacb078c7a382871e8942962b884592aca455a77ac0f31dea41d410a90a4ac23090cadf560f8a6a1392b06c2950d45582e4fb83f913f922ce04f88b2ac134cfc432c8650dc1581e7bc869f0cce1e7a9fbc41b0afe14b41fc814d09ba1fc4442887927ed58162c184e4ac0302cc05a8b969217148c485477d860258023bbc7770a861df2b00c6850db94aee2a185532575375eac38dd6882f011c2fe8416a79f096412d800b2bc547f68fe83269bbb049c9e74dd79bae3772afdc3cf24361e62af9d167079d579e0ef825d0baa0092af2c00f01ad000e0228002abc7170c0fb55d3813e0962adfc5f92b3b01140fb55878c2e0822a82c6e5064d53ce30b835b041152b68fe81eaa8f317e4124942f807e07da9aec23d26b943363e288149cb3172c3514deb89b22daa6ebcdd71bd6087c72c4dd78442375a73dc4530109393686681ec9bbb39346ee82231cf550a630b820ca8032f541fc8bcea6e71b9409e8324a6bb185c02e820ca5c31b9409e940103d94a6e0ae92e09baf08946eb51e5a3fa07b28e0cdc90d7a36b28b1c61b04110e3e1c780bb10831f44420512f80c2081a88bc65d0d19445602e820aa1fb017410350fb80ba43b630b820aa1b7014c03d5073832241ca868c3a707422e9a724c5971c9216740e550cdaae602ea864c7d1017543061d68bbaa16710ac26050ad8cc2024412b50ab846a42a602e90a18c36082a84fc70b0f194276245958a83cf179436986092b3a079a84dc6d3211f182431e508b80ba009283ecb8120fa30ba840c5990b361b2234ac6950bb541f61d68c10a0f705fc2ba8194a0e71dcc579506f8c3646c2834c03103c9418e01983ff234202f282ec02b22914166335829523d1415e2f590032053466c34650258c121794ace9002a013199430d929aa00700c48a445b78892469a2d8c5b10b6e1a327fcc85d0f8d3fc635e87969fbf00ec08895d29ef3199434f4f6b823a13227b2c5350b161c249454f5d8b1a51e279ac44d0bee010420a4a1b8a3e50ba4dac5f30bf61d524d9c5250b5126c62ef91c0930f0184ae3498582d60ec40df81ba93072444489887f2512125c27792668f031acc919872b29591cd693592668a273d64838828921e51206ac3825a871719ac2ff829b0d4504ae82690250daa411a010c299008a035a00ac9550c622522000d2db27ba0e4c0008787004200543b1878b0b161ba42c685870ada1c749ed83750a260e2c24087351365000609580010b16008400a85870ada006496d87390e3a4f749ed83e506ea08348fd85130f02287c4d889870c660bbc0fd90a48f03583c39a8a192aa6255239ad0cb130a554c49c4513936a286c4ab9553144104ae000858b00420054011801102ae1e042c685d50b8e0e4c96d873527b60f9c35182a306560d22000c12b0ec60e4c3c4859b004200541fa92db0a1a15ac00885d50046)) (q (ReplayFast.packedGroup 6 0x38c2bc86f325d6414c0a7814906760ccc19f903920563ffc1c181e5101a2054415885b0b6a20ba071c0e30a5e1d34adb88a3114e46440ae92af241656c42978595161624f43f1474d8786067cb6683b9207d0cae39f834b0656135c379905325d6053c1b5833b06660cfc9e5903920563ffc82583830e9a20ba195c34b0276038c1b58b15164e14bc5918b2515c215ccadb87ed0c66229c1958b1c962b14bc1e183852e7620a681c839904c647922dac3270e4a51542da930b10520ffa190c385207248841e1873f0a5e5cec1be833b065a0cdc0a581470422414c8158fff06421bc4a5648138bca07b23f2c1452a910caeaee954882771cfc09d84d70de6414cb3c904f06562c7c3418b26865705fc1c292f282775c949f68b1f0e7e0f0c071857d162a1a0c82786a52d06098c0ae852f164a0df4adb821103de229c9e88fff255e00ac0f295b110261f940a8813b027a0cac81547e38e4a0e7c3f153edae4a2c7cb928b270d06413cb4e93ed0e76581c2f9904b0c6658b61b58ae0962b0f0c39f8b6f162a149cadb839f02c65c8445396d722ce0f3c1bf837d16060b84b165457a3f65b029f6c73f06d647ecb608af4a3cb0cec196833720a640ac7ff86f1105e00d48f251cf96ce0c145754f95a44232ea3bac30907991d362f291e485ef0bdcb28964f14c91c8eb3086e087f70c9c2da81ec81c7038c8e740e781f23e52071d1dd0a5e12f4b7496eb25d605240a786f30af2132c0ae8595095e594c318920327da1d344918927150e0fec47588f31136106c92687c928ae1c8c38f80e701c6500c3ae86790ee9594e0ae84b92ca62a0ab75c4b919f25bac54457398d6e5ce2b75d6eb095e344aba4d34107a1573617f83d0a39f473cb928b1ea39f5c945938683164e14bc0ae91cf2ca628e28e7c4b7097e2c8458e84590c621adca12416782ce0342027c409239e059cae6804eae8f0bccba2c809034553b63418581016a06643fd87ff10e6241ca76531382fe4c4aba1c7570ef55cee9b092832e754aee29383a70e420574b2192bb11465cf48b657418a4e56dab9dc17f070a5cea97bc57925ed311e29586310836132ca7f4c41988235fc31b8c46988318cc3188c40abe70bccaf9573f88165852b9ec54524cd5cee2c08196ae731b7c3dd849cae6f0e8c17992f0add70574b75533ba67623d2a3ac4f328e95c06b9683092e01509e22c841b0c62509ab9ac3a303495cce2be877b0a9e11d2b98d33312055bd61fb96f4ae5f4ddc1e8572d8c6214ac44d94bd09f24b32b95c17f0746068ab94c30507a15c9e99987faa0931cfc32c883d20915c960bf83852625522605a948927055c8e39090caae43149c9ca536d8c621c949b6571f875a32bab8bc3f92e2d5c763ef888eae3715dc1fc863127d95c6660f863319f95c5e290857709b5108639e8420ae2b17f420753ed8a564fb2b89c76307721e8238ac7150e0a176aa81c5212a055c4617f898aadf302dcb7c96e6ae1f1a1c794570d85ca0f229f6c4db111619045c688eb27d9462e8c58746ae1719d4235570986120f42b2ec2f12cb922ae20d88aaae0f18c4a7557058d061a1c53a57038b821b1ab80c84907a147ae29891eaadff13e49a556fd83de0df2b7dc4310fc15be608587df10ed5bde3eb810caab315dc31895590fe2190427c88eb25995bd60a29604ac971c84b2555898d665624441887f101624440d085530e855bce1fc95b2ade31f343e054bd91364e843a694bd08695bbe1fc8d24acc7598c62a56ed90920f3ab75c07701be106ca4f920aa8db14bc39083a728d95ba60ae965315195b9e05b868708f54f068ca810aa5374a6c9e087eeadcb1cec3cf56e387ee1ba4b0a52038a5e01dc318817924061d12b70c26521115b7e2f98650adbb0bcc88056db85d60bcc62856d98de61de2b6bc57d07061a24953c3cb243e211c2a992a6adab0ebca10565385e2594ab20d19124c65902b69c879093d5b4631886deaa0303a4b2a54258dae509446b84f92a015b3e67583a71a5d5b361cf8cb8ad970e8c67556c9841e109430d84aaad3b1704b4e56c78b8e173c328505b8b9e0fcc2ea83f520b552a629094a8ad8b0904b4956c380b203d2b60c633209546a631891a8ad7f498c3cc54d3809a534ab5ec2ed204d5aee0448edcad73283420755f9a45e57e2b5bd34f021951b63a388e92322498ca3692e4ad6b01d494d56b388a61962b58c09b01e95abe2e485d70d455ab6103820900ca1872b55c687060202dc7af51a9875e46a2b54c8e92d4f498c9205577814e09822e2c5c52aed5a9613c9094ad47076c0ef82aa88fb1a1c827447988f2150423e56a180ea517e319945ea5d34ba496653f9888e4fe297bc52125ed5a7e352904ead3b172c34f569b8cd60982b4cc72102ba4eca211c42300fa115ab4bca93075a29e2b4ac0590101174e2e185d30e355a4e30182a12b391e3e3c7838886c70d8c195569185461a92b47c2932cfd59e6b419678ad1b0574a8b568b8eb234d2b44c73b0f49140e281856aad0f17ec2fe84eaad0b141c3d356838b8a174c34f568188b251f2b3fc09f01a5599e39083af2ccd59f633b82b0acf719dc15a56798bf61c6a2dfc35106aa0c9c30785beacef4364863827920d959d621384aaace71d8c3c556718b32107c8ea55cf8e424eca20ec41d2b9d59be17190f8ab6b) (q (ReplayFast.packedGroup 6 0x1ef463781a102e60c3c7775355886a14bc0bf815d09c6228c8c881a101b6229c95788a50fee4d549fd55cf886a33ac0bf815d09c6228c8c881a101b6229c95788a50fee20a4297843527f64d941cd95cea7f705740b9806b27f5573e38b858b0ec60514ac092928a7b138c453815d22de051429e8ceca2ff30e4b90843522fe33ac0ae817f09c6228c45291910fee068406d8ce300fe4d549fdd07b015204e41878c6f017233929aac14d19d145fe21a8ceb086a05740bf882909c64d9445188a523221fdc0d08ced19c601fc06d85750b161d8c0bf87172386051483d819701520dfc09c878d05c219dc16e8eec98730574b90843522fe4d5421596990afe4fec61c95cf1ae14feeb90843526ca1fb41d78c3ea6ab45fcb908435105214bc6719355028a05348e18ce8a6ab05740bf916f2d9e13b28bfc8292e4210d48bf852f02ba4fec31896cb18724ecc03c84f926a95b2e2ba94aca7f735bc3b193fb26c945fe21a972110525b2c8bf8cea92a311bc4a856cb8a5e05fcba68d432d96470aba6c15d2e9a338a9fdc39b27f65ceaba6d16f2e9705148e1573b8e7e0df2b95d2330d66116420d887d2946152c3f055bba4c656eab20c2e92c81530e38e94c2ad33356469e969918655b2e0a296cb09d95c96b8f8cf2ae4310d458d56fb84e240428f6d25725760f2a8b2d22f2dbe45943c24435886a0e8c8f6903e886b0dac21a55ab8ec656aa29ec52b0a79597e57c82ff164d590e372813d09b200dc47154f7a9ee4b329c7c6ab2da14cde20d89b322db228c43c934aa16753c442650498e424e3a3a6c3a7165910d63a6843502ba4124859817f0e3e5cdc62b50b3a09210d43a68af50e42590c47492cd15dd41260ae874d086a14ac980807902f24abc42496eb1a691c7e0ae852b0b2a1c84b2183a722da23a43f492e50a961d2c90596fb100910d63a6852b085620a439f8435200e19648ee839b0e3e05fc82586310c6e313c76bc14d09d91c7e215873f0cb2412c215883c886b10d43a688290e3e0574b6d96cb2e491c7e29585a5114e4cdc614863102ba4de48b78c25028a14f62c593d8886b1d3421a8829164a1c7c2c68ae108721fb42b78ed6886b20a439f874d085614f438b84d70eda20f48248b25086a12c438fcae10fda15c458f4435a16611b429589b3114e226c9d0874b09f21c7c21a843b005a23fa30ac5270c294d669ac92928c2b21144269263251218520f0c1e103ba0d9a9bdc13901b6126295dc8470fee4d128b3d157164540f61d3965e9daf149c6128d2105de18ccb7583a326f621342a294f08e9b0e8c0cf874d10523b5c25f873f033e401c1dc836b0cb25c64825503b8e2e47aa803d2250a0e4b6a7fac6e923d53e461b5819c9daf459cb6592bb02ba5c947c8916104c65b2c07f819f2db601fc0f7836b07723b5a7c8c15d2e42487a76bc2111fea3b5c01581e5102a1f1403d805500a6401c7c8823b033a40ec0f3903cae4b4bc4b90c17f164901a61018068addf18cc18286dea37f28348df516782ba149c1d1916707465bac9b28b26ab9b0e04ae653058e2e4c12b75c3a324e94aee67d8829163a169445191910a7e32c495d93651a060e6c97c56e982ba5caab6bc55d0f41200629388012b6d5b363198725270e23a441a931c886f106c21b56c18c6222ae22c88aaa63b058c1d4931cad3b17f42fd928a906f058c1d48837259d590620d80e92e7105de0bb9353267d505eb2092e50fd22214402941702e55a0e0218156905320a40718cf0a84f220c40581a09053509c0ae92dd01c620a4674567990f25402414d1dd1051509e41484bd01c620a459c84bf096e509c598565383de0c3c15a54278d062cbca138b32aca31a1481954ff8a5e1c94a7f49fb8b0227eaaeed5a706824a42414c0e3105233aa9dac721276927ee1c38689065627e697d877a9053038c67880e32ca227e40bf857509c622943fb89fb02ba228c8c892cf105156eeb338cf290533cbc8b78191105127ee05480cd13f54f561d78d4a93f3038cb2889f922ff0574aa78ce893f359440718ce502ba45bc0a289f90a66149cadb88a510de038c6768683209e5a749ea84b506d645fcb2983f728af1ba427453d599da1cfca2b8c1ca2ff15cc6768ce70d064f524fdc199070e31ba4fcc5730a4e038cadd917f2b6e228c45288a710de226c957967902ba1fb4aa78c371a9e27e44fd836b19921c94aee9222acf355446a0517f96622cd48bf8b2eaca3038c58d55bb89ae038c671965106d656ecb29cb1b244632baaddcce32ca20dac37886eb163626f44dc8ce5195e0574271872511462294453886f11364abcadd94eaaca315cca56564f8b961a82af1c5d70d4145c60ae917103415776a7586eb0de256eaa56c7ed1839525602c80249913148464454558de65c6a9f6c57d29294f2e1e6937703312ad668096ef1a1d2a9655a8aa507f22ab230ac61528994f0617882f3157d4bae2a08198a3cb0e7c0b192f0962b20cc3dc86fc8b6b226446f432b8afe02e40cc40e3865605fc2da80e30a5e0e8c276814d23ba34922dac0e30b6a34b23f1c045013e0a64af1825c8e9b0efc81f45b5829e0caa205d3c103490cae59580e381c61e441d3903f0786067c1df432183f6402a0a7c3a326c904ee38c840b09d5038e1e1873f0b2a04ec236832b02ba14bc190837d0422) (ReplayFast.packedGroup 6 0x5e1e1318258af0b110432c4fb98a120d7c10643fb903e466441683fa91cb0a1c428420d91ca083403285189f6f004c00580849e3f3c7c7de8fb704263ee278fcf1f1fe6064478e4f1faf0a064479182131e3d5e1680f821320093d1e009800b01013d161c28c7e9e633d1c7a2828b04ea3cc2bc1c6d1222d3f8e01a80391fc5113e3a9844f0cb10c963728324a19b00b4866807a83d717940f5575b82d65d6cb5dc56903793b961d38ee48caf17dc32b52d98a5a4b62919c0ff00ee5aea43dc3ab0f01217e1da800089eb1a0c22c85810d661d642c9841b2466528c43d84f510de493442f847b031e1dea373c6e72aed4d5643c919102fe4d528f0c27123c123fe26c86e511fd5e0677f843322395dfe00f801101a511a623484aaaefb067430d80f92b961b2436392070b861da2bbdc2ab2d360ad25a8c56f0ae215d45a857798c663092bbbc17f0e4a20da866d0cd03d136662bf85811b3142e629390b8a90f11eca43819aaeeb1fdc452914c9baf375cb565773a29e580eb01810aa45348a48f5577185de428abb7c2f127215db60298027020201ea799c24b0101144e051826089e7144c799443b89e613ec21d4169ab8e261c0b481bc809f14cc027415183220542bb5c87924c657ea7fac1451fe95bfeb7f8792aed3004c1054ffd805e064405d4f3d8442400a79bc19115f9144e79b851304f209ec7b845139e6e3d7c14285129e6f0a1c144827d1eb13cce79e8f371e660a2c2894f3785023cda79ed0771e7a09fc8434ff79ffa3edc26c8ff68853187421452818ec64a02bb3c72b06a94636339825a93430e5c4d044ef90f246448c6449791a6237443c9289229a16a42a084ef092d5d9622c80e1093645769b7915caec7162c3b18784aec30e949fe575f878614f2baec39d24e95d6e39d87a6abf7127424d84f928dd53f639d82610ce61e7aa13c6bd074a0bc4afd52df9146498c457884f106a1c840b083a106aa1e6424fc2c3079d06960d381a509f613f42a88553093e4b7c3cd41a188b2037c2bf80b502fe0684a138803100e21bc3ee94fcaeb30d6cbaa575788660ffabaac22d040d53a6a749240aea70e844869622aea30c2499e914cae9f19ac8f4574d8aea499ab9ec14d1dc958de1dc93dcac5f19243218768a823069c0d284f32e79502643c9191281141ee403907b10fe13bc24e53fb81be464443c941107361e9435593faa07b40f486855778a3e58ba33ac1112c6d151e33a957688b7151c22d54518b165142216c52d085954862979520a887147ca2152398a4648e2ba1c70925215c963278456ae43228c27bc3af09ed599603a8c1eac27186c90444f7a32213dc06e9664a84f037ca13849a8b4f51ac2d34c6b98d6211aa9bd19124c61e5c3cc85532c254a3e931928e89ef498c8c883af09ee54da79bc2831e6d49ce939914cad9f4ac40b956cb87ea0fc42484c438eb21dea37bca6700ee310a357c3eb07fa585c3d986b10d5e1bda2dac5b50df1586e3cc84f92c35489e9138ff0a72b14a49ca5227922603a491354cfa99e1262b3ac4632ce95266294815d075a1caca4c56bf8d0a1deab4cc535252953a6a748912a7a701e49e946f78dde1bdc44b541190f2464406f81a7034a13eca08567982ba069aaf9c3a32be559a62ff81ef0d453c060808f00aca71a2423d563982ba5cdaa9fc4d12a7d586613990c6ab9f569c68055bbad7e228aad5c6772e85562634e878ca9eb0574ad854cda2e61deaa65c2fd06063032a64d669245952b606f94caa88f022432c88a0a5ff569c948814525fd4f6629386310b52229c3f293d8a82f215445f446588ca0972a04c0df27f54ffe180898a88031a0c23c83eb08014b1603b92c4a7f7532427d849ca7ab0374a2346e18d0a0c04370537b941a4e929aac459231b037ca664545834253242a288790b4d41ee403919110fe228caef4d718c625862665c57529ea41ea212c4250a3130e6b3c88a292c318cc9c348298e4a4c722cac6b3166514f64b084bd0a7a20a4b90817f086a30e46658d651ae215ec0a683af0e42132c297815d0b2a505a665cccb187133360a684de999720a4b90843526ca5c9421a97210aea0daca5648298a7a5c8421a918d1052332c6b24829886a20a44b09721187214f48c6973b1a9e31bc2ba84e3114a229c3fb889b255e333431894eb19920534266907b28120a2cb0c4ccd999a52c46b3518d90525c8421a873b2b5633aa29ec43519d610d441497210a7a30e2777c0a926f5353e34e80cd072e594a665d593199530e64b084350976338a4b0cc392e4205fc21a8d4f1dde35644b08d529ddf5c8461c8eef086a12fc6a7918d19d233b49fb84b719cd46360bf8d4b1a8a1c846a593d527fd45fe2978633231a4b4a777c43519ca3bbc61c9721096e353c297815d086a16546768ce722fe58e4b958cf2a2ff10d4414815d1a9e165429784b70a62161c21c836b187e30ec61a87212e553bbe61c84b72e42353c0ae84bf086a352c6a28d3d1a7e03a4ac44d4f82ba20a425f817f086a1d8c912900723ba141c1cd84b70f3e4b943558803100a201c32092af10fe3bbc9698d4e9ddf14bc77794e11ab60534b174eef9a8a540469f4c39ae4230e421a8ceb09c6228c21a95ba987330e4297815d2e4205fc21a917f2b9e4d546a88d65029a0fe4b1788f7110a223c05480b92322))))) (q (q (q (ReplayFast.packedGroup 6 0x4502c1ac15d03413bbe21b806b1ddd551e20d86b301be551ca8b5355a6aa4c0ac19c1c707861172961c52d258523de1fc852302fe05349fb88f7193202d425b8a72b0630e8c76b5689876e5a22c17c891110a5c5aa4fc0df08360574a4f92d8b05b057491c57038cca5c0ca5f549b8a5a01dca4d582b973e2e843188b94a37b15ec98a515d81c24572214d1bd08515c760a680772aee5c74aff440b82fe0374205582982fe242ac13d6150bee111c32a5825a2ea4e0ac11c23d21f54a0e9418172b04305844765763a5064b4a288c02d0a21102e17a80b508154dbe38b976282df0064011816f21dd043603b841b01c204349b7849cafd70584bf592d8aa5f1cbc8fe952f0f414e6603c9398b03f018c0de581d8b36458cb56856529a9606e1ad91628d2f535c3b1872f0d2e12e4385981a8d2f161ca6b87630e5e60743a8922f0f0a606c34b8654b03b14e4397870b0ea9606e2c385390f0a4a1c3aa4ed782fe148c76b58198a52605e0b0935eb02b08248b1873926994606104912f040e173c0049180aa7f007c011818b2a7d604e3749280b02301e40a69246b01f01e4a3457fd87b60002b9ec1c31725502606f94092ded577e294807505da038408687d70fba21e445495dead6f15ecb9e558f8f160cec3c251d982fe13b28aec0772d6e4b6280bc6bd29194046070915ca01f4b5c19c903aa01b17cc350463f80a610cc03d958f0c7d238624393f88cdb15ac3b1866c812b075c04a80530f51216642c833711c13fb61ad912e9da3049c06a48e1affa3ffa42cc85904ea40e242cd7fd0cee098c7f688e108563b4480a900f1e424044140900d047e216419e8fbaa01f5ff419b8fec90b300dc42c4fb7806e4762768d7fd1fda098c8ce823f30212386bfe8fed302608fcbfe8fed0cee098c47090172b7e603a470d7fd1fda0cf47db8ed12ffa3fb4131919d202a10cc01698130cee3eec42c980e84030154305821d040121668ce90150bd25a4c80d84d923b22164470833720221dcc37e86e5065e403ac09d7fd30223fb27dbd7fd1fda3edcc08d00d05020cdc8084fb7affa3fb4131803f0cee09047db980f866e3c827dbc1271f6d603602d8080b017020cc04c013019d3ede7db80ceb00f08dc9635505827a54128fbc09b23ed5ff6138901c9e435ff47928f2104ea3ca2c02cfed1ff609d47f956fbb00a0a1cb7d5805a03209b48194ef5807e3bd2c01c0412a15600680e826f1ffd5ffebff8fed050a4042bffc27304de3fcabfed7fd203209cc81957fd851609dc8084f1daffa3c841328f1caffb09ec1348fecaff75fdcbfccf2f204e09a480e57f784c60352471c13d0dca238a975c6b720a14a6e0ae852f0c6201dc94d92d889df1f5c3ec84ef0fee4baabfad72f03255fce03b8631079e5fc642493a1255e5fbe21d92d8afdb05849f757eba6820f1aa9bc3a72a6d57ee4058915100e21fc06f86b32bf55f6603080f688e311c4085548dafb255daa16d4af0ad25232777c41b08b23bbc44048838d7a50b2413c82711055f9e87b97e72fd31b4436a8eb6afcf39dc3b98e7e86531d9419455718b020e1cab857e58b461af4451887924c651bea379616ae1b0e04b8657e3829a1372bf0c1cb0a795f7e17283d0ab7756ec27157dd80a6057c0b957db8de6503abecc88510f25382bebc1c5230d5f562c185310e225854bdd92c8afa707148ee52bfa57e1deabe8c1452f9133362bd8ccca83322242a99418af9f4d040b857cd870a0f42027c155009d5f2e05587a910a6100abe4c7112d315f1e2bd814d03295f16181810caf87070c9c65491a75e5242be0c58b0ad55efe8ad89a0a67b4cf42d257bd8c261952aded60322994d569aa87f4a9f702ccade4909874653ea084c0db021119be0ae890888d719bc23556eda55e5bb2bddc5f70ea9536e2c6869d29b55d5e24395d4adaf129c36445158e5e5b5c8c345118bc65d5a222c5110a0a14542858613049e111432a515d88b2457424c57b98e421e62217c3a50d7a1c84217579d8d6a5e74b7557b7a2564364bdac2cf216148fe2bc86f3247d5ece17786b705bd4e769ce9266a2d322d43359168af630e4c38b858b2c2a1e1c3c485fd090a1d9c35157af86f2139a935d26b09c55eb60a291eaa3cb05fc8f24017802e007407b573981c25ce2bd5c2f1157925ce4b980e314495ea662980e317155e9e17b8c6f05f30be461d830114bd0be617c82fb15395ad61d1839d174d593e8d080c29e473c8c7f74e4d851217ac726556b8b82593a791d00d04de3c8aa1fc5d3287d325e35a86bd192d47d631996b4a10f4634af4879ea0e31954329873323e94196832956d2ad642ea832d071210e09ac83257a581e22612afcc7632bf15a5608d9694af4717ac1449002adff21e493196fead7f16041c396beaf430e1c19541a9883606a21e9c3d307be4402929c75924a55a9eb5388a2a51b22bc427928ca893149ca24579fa1660f3239ac5730a521cd2ba2c3a302fe0e14ba2579daa6e21128f6c72b074247b2bcdc06704155e664579797909e5d72bcac6b52a6d5e4e3909256af2344a4844827121b14a861d395372541548e1f59522a3fb1cbc3d245b38b6616e48fe81ecaf1f5a1c2759293091a14cca53578d8c2e46c237fc5ed0dfd5e2e223840ea36b098c35146ff89b247648da86feaf1313648ec91b50df5) (ReplayFast.packedGroup 6 0x5852a34c3b72eb5379e6f3946891b31de492688d8a9b30edc903816b2d75532e03b94cb0a7627d2a65c3f107e601ac03b972513e9526e38892909e6355947985481a9b2541a9f9d48112a616042bd93f2a90315cc2ba856f27dd4ec639793b122dd4fce1f88a231eca285a9f7c3f10022008c00f8019129e3d944ad53b3876e4f729d8d3dd035a48d2992c3f10e225852980c3a5289943be29a873321dd4ba629a929f8e2213a2932c5272fb548ceac192278ec654fa8cbc1c30b5d45be2cb853921dd4596b7d9804a0931ccc7d9c59d02d643ba2b0c5650ac21462777d60324cd32a635b8d62994b162c9454ca182ba526a648c12d01a931962f084331f6d318e3b6839898c314e43aa4c0f88360fe48cb4b8d8aea432c27e916e960b06bcb614afb85223bd24ccc51f27e655da430c33d228e0aaa3dbd5b709e2507a27fc5910836132c2bb83f90f6e224427f886f10c221fc77748ed8a524992408c33f102207da190cc0d11da0d2c4cc81bf23020c82476cc0d076a32040b088ed256a243c9208c7a90f75aa44b0449f87421cacadd84e302c2127a251c2f3121906a663f84a30352139c0e084b70b0e4e34283887b0ec61e7c25e97032b1d21ee25b81c1034212f463d8c75190221ec6394705922221fca7044e78352128c63f8af915f60684273870518fa05845c6470589ce1c1257fc63120912bee27381c30e0b31bc5368c7d15fe31dc38b8aff18ee14c40b0858727de2124382928b15f656c41fb837f0fd61e1ca59848518e52bfe2c3937d29621ba43f492af24c6212457d837f25021e24640875724b92beeb848c7a91ef2124bae478182c22e6a34bd6610db9139e91a81c318de139c2598781146a2c0c57f830915ee2c249ee81af1609139e91a81c318de05841bc84e7146a2beca658b9b0d2e0e845844781a46a070cbd741a983523172251cc7f11ee1e040e284a28f0323dc3c08c7b038e31bc09084b7026e321457f82f301d23e925cdc0770a5a2e66b768178960b0c64a404af786120e8464d932494d70c647b147818f0223dcb9e81c68f031e0425f8b948f0323dc0d48b91038a05845648c7f08561e045d28a6b17421cbc25e8b972faa48e45cd4a6b973e1d8c5c88725259a23cc90094b1201e2e6a3c0cc6f173e0e8425e84b7172e1e045cc48f7835231fc0d09235085629ac47b8ba117222e7cc15852b0e4a12f45cb8af7174a164c0d084b702c25cac5cc4af7a46a161c64b904a91ef2bdc25e9235194a068464891dd194223dc5824af7834214f425b91dd097a2bdc0b18b8d8e4a4ecc5d14af79976318c6328c6127ee2bda535cc7f03522e342c381a1085648d46078ca917263ecc535837524653ece63f91dd246a0684a3587e91f664594a588a88a2cb068463f938d0a3651ac85ac7e92af13ece582957b1469303e64b904b06ea303a5c6cc6f171a323a654ccab18da29dca968ca8991f0ef481e903e971b489421ac5072e2506a663f81a9171a320463d93db0ec6481c5c98c6f0e7e161c1798c8f085618c464b91091f6610d418c4fb3a7b631bc17985870ec6481c97c8c8f0c621cfc2158c9722121cec84390e3038e047c7d982cd06b642d264bc76322c9323e0d093b1038d32160bf9638971b0db463e48f188361accad787428e0b05140a691eb18ed13de03b8631259a23c44798b8d24025fba251c1c72f6260ca194c705065106a663f84a320a206a427b83c3038e596425f8b9f160632140bf871e89ef31fc82881a90f2213dc64784b7026e325c364910ea2673334bf185b58bda16d2647c2eb05e630341b98ca489ef128c64781a98946068491a9133035229cc17884f6835348d42519133174205740d083a5194a1ad425b8c99244e154c0d4513383420e941e184a3253e14f45cf86b522654a7e25192e9253e293498094b986d63032974c3c3063113de5d08a7301ba13dc03b96f6a0a30da463744a398f6414497484a318dd4ba60e183b12add128e35a82f32cb2128c91a8c7c89470f0c0b587910b2e070418c8c7d0a721ccc8878e810a32128c36451338e424ba4bdc50518d6a1e448288c6f074a0bcca5c81af2dae44caa5cd02702460c62828c1c32dae41429a5c1c323b94a66c12914ea2eb02d48a791750325496ea9b925a995b0374a1b47bb88360bcc35b96d10f764d2a24fc8a3115e20d4427849f06a9329e38891ea9937498c43c86b32c35323e1e181c6960f0e9c0d24a75adfe23ea0d2c6b32bf6037c0d241a1834231c2486c90d0f2d0686a1a8c8f0342161c5838c9b14e9324e021929902ad29d625c8c93097e03549688a74993731bc58384b90b0e1a942c18385209e40e43418c8d029a0ce47e34b078972161c3528b0727ae2bf2647cb030972323c25f8c9a834306846384c9b81aa4b4453841a1834231ea5d1c375181906865d181a1194e5a7c25f95830a6e4e3465684b901aa29d405a84b319361acca5c569f994e1a0c29b938d09725a7ab00c6b528c5329e25c8c72834306845d1c4b915fa14dc9c68b0709721a949eb8b02834314dc9c684b903425804b8241a18a6e4e34b8284b901fe03540ae81a123ba3cbc05a8c8d17461bcc1bb8c90834314dc9c684b919265c142598ca70342326ab82c4b9097e1a945388a6f2e0a413a9dac17f02ba4ed2443c14d110d580607f80d52c023cbac1bc6b30d06)) (q (ReplayFast.packedGroup 6 0x442ec80230b8e27ac1fe89cb0e36055c2abc6f3029a3faa1fec0fd12d201bc4e9854113e6250c29783f10a6258542c186e907fa465c4df454192860fc42a089eb2aba02bc4e54541928616741fa84d10b0e55943b19207139615ac4d4857b029a05f4a58937d0fd61ba43fb9371250113968a288ef226d02beb0283412c2901ce43e890f11e101be4b4806f01fa271403989c1015e13944d487252ba224a420d855710be27ccbf286bd0a8615022abc9eb0ae65f94ad789f289cb02bc03989c101fa250c27188a310f2155c39084e48aaf271403989c11286138c45188790aea02bcbf284e593e656bc4d740af81fa149c4e589430c52053405744978e4a05844484347a5160d1c27243e989b23c6a039c0fd0a4e27140398557092e0fa44e54629829a503a24bc9eb0baa171c299894309c6488c45189a924c63ecc41f849713e5155e2ab956f1395155e29383e98ee2503a039c0fd138a01cc4e58771015f272c8ab88a7255e03f437989eb0726149caad89a90dd20fa495b83b102d6007c00c80af24e10fa61d8816b003e00642af8557015f06f40df80f680e71ba429383f10a6655bc94884e92516250c4f589c3028a157c2b684e308b22294453886f11364abc36689a924e206fc49491751262567a037c96901fa149c4e283f107e601bc039806b015e499c45383e90dd218a44e5853308ae13a431187e48c53271407e806f07d2149c0579267114e4abc45192630de627ac4a192d3296213f44d493c7137e24cc4f943e981fa149c0579267114e226c2ce83f327764564a3a89a90e3a05ac8ea89cb26fe250a057c575128501ce4a1852707e215d42d2939d114e05140a6889b255e272c905853328ae51d2037c9c1137e1e4c4d988a7255e226c9c9897f0a4e01bc9dd807280df250c2ba89b3114a19042938c3908665f8c4e588a7255e226c9c9897f07e21ba403784eb028a556c039c36b135101be3a0857513662294320852708665f8c4e5806f00e618bc31488a7255e493443788a310f2245c1f4858b0b1227ac4e183850dd65ccc22c8a1508ee02bc33e808f02b6500a3c9c9431366229c44d83f126f21d14aa489cb0dd205143c984ea987326cc45392af11364e84905817128ea05344e594910f27162c2c489eb138611643c949af938a007c00c892901ee0384a0a946892671af41d2879891df13647f44793915e213c4518879070a49acbe682c7058a126a366d3e12356556a24bc6bd28c50ff639092fd11a10e7e1d2923e81fb0ff44b480fd0f26278a07ec9e306da03f20b7c1c7246903f64d480190b9e083c00f83fd01fa0e7c1e189e311de14e42cb89c50baa03a41dc82611f3a3e841678faf0d9a1cbc0b743fd87fa125c4e9492d90b2408a24bc9db13c64c9429c9049125a125c4e285d50b9e24cc36189f30d6626bc4908a8912360e84395816128b61e624d7c6b30022008c0ab8fe915ee24ec0a689ae92674c9439793b122de24a44f58943139605641848c392f9924c64a180b5138524b624b89e3138a17542e785c711de14e44df81c32b065f0c8c386c30b0a1a7c8b6892d126624c4c1b892ea2db26fc008801f0386461c2c280d113864b444a148ef87fa274a24bc49707fa23bc4f14c39a4c22122477c9d3138615162c281c1230d125e1fe89e3138a274c99289db097e250c4e593f713810ff64f183fd092e270c2a288ee930714a4bae92692bad23be4e289f311de26fc1da95cb23f923be294857124ce22bc42788ef138214ec82489db2eba26a2477c5290ae2499c457884f266e1aaca6b89eb11de0f2c1cd91fc91df0e144a14545938a278c1fe849713861e4c35e857108b2260c2a28799074226a4824853b266e27023c9c377137d15162b884f109f245b4933449787fa270c4ed89c50ae225a461c914c88bf4ccca9840b1816202d41bf819287fb278c1fe89c51252276c24b89c108be229c957879312d21adc2a247938a5214ec1f883f3209226a40b0981912fe193c22b806b02e60514b0789cb0ee305344a146af8d661cac3c946278ee24d1224bc59f0856131a22fc3f12b42117a1fec3fd097627021fec3fd1285117e8ab89eb1eca272a1fec9c50d5e276c35b8529122e03fc23683e90022008c2ba84e32e0a125c45188a502ae272c43c87f70c8249340a68ccd2fc650ac2f683fd13d61bbcb0b85510a9e117c23088ef032e5afc05f87730f9e1b5c31387aca857276c4e285d50b9e163491389f30d86586a357c9c52e26250cb8289cb2a9e250c4df89db02ba25a4824853b1382138c45287f71146498c43c814d2856239c0ad815f09fa245ca3789f3076e4f744f58385262a15440c086aea8df1acca3757139352250c0b097052a9e272a99fc635267d5c161f891b78a6a16248db560f8b12583ab7fc14d2c355bee1c28c4291db0eac476553d82ba05fca9e56f7870a5aee1ce926aa82b1aaca0a569f80ea5f122a2c15d01be41ec2a253158aea4c52913c59b244d586e3598fe8a467161c2cb9232942f1bcc50b55af837e0fc4a4e929d25160d04272522790be489aab7c5331457162c1f8956e8a831504a514a1994321bcc515557986120f3a46cc6f311b155be38b928aa9ff0584a7f556587e21c5cb0a5099a1b243e413591288933116420d94e121321262a9fc6f313f9426616d82c905aa4262a9bd605068e) (q (ReplayFast.packedGroup 6 0xafe1c4827f03ea1ec41298e73071a475c3e7919920d20afc725438d857e383211cc3891042098c0fa87b104a639cc17080a904720a7433882bf1c963834735808f0206214440a87d10f8a02fc23684731cce0e340058260871b133c9fc84111cd210ac22482212186376215fc61b0d96004c107820a8473098c33881df09a613447288e63056a186c9d885db0b7a3a5440f85fd06923a6c40a8e9306b2216c6328209047237820fac2531ce60cdc15f87ab03ea398cacc8f9083eb094c73981f52b320e261608e1c82a3064413f84cf027a5414418882b0f6a20ec0a88389071a13641e187731c863ab40d794d30fce12ec0e341f5857e1eac1298e73066e0cfc711959903e91eae116981a871f1f4441841f5832200bc13f85650ab207d4af486cb1cde383414d81ef011a040c3c68e6b0ee62bcc175838e857f0cdc1298e732b3207d4a3a827f057e39947118e0d078a00bc0c887ab23ad51d6a3a8e1083eb19c40ef84d309a207d2a3ac2c11cc551be13195e883eb186c2ed81f52bd13e461608e10857f0afc1608e129d23186c105884180261b2a417ce2f08e638aa410c2532bd239ca12bc27b04fe3942129c253056e0ae475482571ce1207e40981ed0bde3ae23d8c031005e38821fdc5e50bc2397a1b1c5df0d19094e1298e8e84af134c26a836284a7095c1fd837f04d2024412982e10152064457c82ab03de2b8417682eb1ffa1eae420838887f70af471883fb056e388a1fdc3fb290116f626984d12a4d16ee11791148b7306bc0e545b38436395a12bc5b304ae16e419b82b71cc516e615b8e4a84af09a404881e30062095c09e85ba8b6716e413480910b7600bc09e82570576382c1fd82bd1cb90fee30d8f912361095e2d983fb04ad16ee13480911c52388419d80311c6617bc0f6880d28ea51ba2dcc5b9066e38a22dcc2690122075c017813d0b7220c43d8882104ae16ec15c87b300a25d5419b835b1d2116e609e802f04d202440eb8327105e16f42dc8257103e1eac116834b00a2081aa44c3371bc1520615d8e06a8eb20744158257057616e415b8323064e0d2c09e8e07033a388a646c0a90ab20fdc2b18491099e37b46468dd0a8df0af47185457857a39caa28c0ff0206021402c8e068b63216c46688c30b6218f2a15c46d29a550561e28cf08f1f1e3c417540f899e142c2808457090e534a9f0c5e5042e182c31e53b18c224ec2646c4d908e63232107c36b041d4ec626984d10be6549287dc6650d8d43ce01d81290101430e029810500f542ee11a90fa9ebf00ec26884d501365252281c5010a053d661338f709e933d7c85d8f4904ea3d6285dc28b04ee42ea7afcf5f218609cc879539384f60a0c72d53718b82170c36240f58032007c07a5355835e0f7408f81c6a5db147c9765337ae42455a985c89b255e4e4a97ec3cf24361e5a968c8cf0d1d3de62c285871ef13d6e17882f3156d3c5678a8f5a9e4716a42b994cc9e3b3c7479152c5854a0c62938c40f29f25eea934d50d29ad4986379971681fb0c0407e5253a4a6281417a892aa4a70bcc178892ea47f12ec53852338136045c25397d88dff00dc37f4fb98a2e3ee2726c0311c99482e0df95d882a300bc0a851e183ba5df250ac2f51429272e2bc89ca91df00e447746298a3a18a28e6c52f2ab546ae2c096fa960b028c58251978bda590a8b7c5232fc5421e39d90869e8b0e047a24f3382623cca8b6c5eb23c13cf613d8f3c880717c4201514585364732630c72f18c14036332900ca26f045cbab4ccd8a4633327dbc5ed1f6d366611d94f282db15d46cc406982da01a2071c76d01c5416e82d806ea22312dc037504585425842001c2a90005029e053970a9fd712bc03745bfa362172c8f4445b89f616fa200c57d08010fbe1f7845a9f6714aca5e4faf8a564b127d0c52d28a13e762c9972a82ef14b40bb400787d6001a61cc3012df1285e2909558942b0384b2b49f98e4258c24e5c5212615265e2be965280fb15dc4cb406980fa01a24e2c3a72e3d100e01c8402938315d4a4049af8afe26bc2a8854f13f24e0a4d7c57f016a11eca4488730aa6240c3bd496982fe53ea498c03b29dd24a63b988e2922f19840488853103a095a477c5f12a2207a23f2d13b212a088c78347938bd645223b8d50f22211d062f697888cfb170ca9541b9ac3e06e2336c5eb20b904ae095866d0da21b4c822466da0461b3c81041b98372062412c462f874a494a2abc2fd0a830e041e644e581d25cd21feca171445062e29084cb0b22106cc17410b8a0e4d3207ec0b3021501be4a180fd137e01bc0bf815d2e6e276a07ec06f01fa27140c5814509ca2704295854107fa528449443fd838a0ff22a0c0fd09ca2704295818b028a01bc4e989432e9a229c957936089cb250c0c5814500de27140bf84e5097212fc4e193551251139603780fd138a274c293974d11464644a9e418b81fa062c4e9852700de250cba688a3232254f44e243fd93b61cfc1fe418b8316250a1fec9c12d8e55fa0c5c3f12c0a272c07e873f0bb2171c0c589eb0e36155a0c5c01f004601bc0cf818b07e258144e5859713b627141fa84d10b9e161c919866d2dfe27ca037c0fd138a25a403789d30a8227cc390894307fa55944e5814d0af652a437480110046055c1f885d50b9e276c36186b309c90ff607e89430e7e) (ReplayFast.packedGroup 6 0x39ba20ace991d7a1dcc761438d83ea08b41c68e6d058238621c6c2c3059238321c4c27f06b30a0c74b434f84ae07d41298e730a1614341a1c607045a188219ac5ff0c0e07dc44f8620864b38bc75f84d91d59095e19b8e9f066a092412b87b504720c9441781911d66133c57583f908a62b92192d47904c6092401f80a90ab2095c2b187b5092208e40fa8325032238c47178e2b1c3e17a415f8033119623348cf87d107fe10aca288a61017e04640478e06866b02a42ac82570ac61ed4248823903ea0a5c13f83351ba237946f6819108e60c9219ac2570f6a0cd475984731d810cd613f80a90ab2095c2b187b5092208e40fa8325032238c471783351c5617a415f4335804e041c46687d1058602fc711808f0462185c8d88e06864b2b9c0f78afc852f3a5c6f08e291d323a4c1418107004e17a423982bf119623348cf87d111620534062425784ae094c739838b08da45143b6829b0cd617e40ef84d309a2133c74f8335068605ec00581f70c9a1f9c71a802f1d663b1c47f8e8e84af094c739829b047209fc1238c0c847307d41298e730a16143414b8325043208e412b860705361884a3c8df284af0c941098e608473095c1928219042607d417080a90ac6133c2ac834f1c4208e472e8dd51cb63cd42488e550bd211cc15f88cb233e471472f833b056a3cdc728434f869e0dfc12b8325043607540fa832f067e0d647168eb71d0e3ae40c8860d0dca16ca1acc0a90ab2158c3da84910aca0dfc3c68ec103aa0d647188e2b1c4e38cc306865d07d617a415f86e5118d0d660c8835905863b0a1acc1d50ee6179c4ac8b5908e63abc742860d0da2197437291b2869f0c9410d81d503ea0cdc7148e971d323a54197833f0cba18343da8e831d363a4c37285e709b20fac44b885b1161095e13f828304ae4e4c19b8e9684af09fc13183250432084c10882531ce6133c1a787b11c4208e46ea8257065a0cec7278e5f1e6a17cc3358e55071a23fc3b686a0869f0d3ca444325852e39c215fc6d10cba11cc3464297842207d41298e73099e0e24017829706b20c94bc68617057e4e4c20a821f0b764d7479a834b0df6214434588151c323abc3e8808f020611cc05f46fb9d5a0cb419d85f11d124b8475f468b899e3cd42f588510da2197440b88cf0d1a11cc22993cd1c7d16ee4168dee882b0844bc68e5d07f70b2470542bf83be134c26882be871b11b42398e5b0cd60a748fc432586b20a5c1c485bb071a09ec9c98e57065a0cec7278e5f07f604f4372868b064a20c4419885b0f721bec72a85fd08291a2e108868a8df73edc26c86370df510562678041089210521c6c2970b760d641c4802f042207d41c68221065a0cec743881f1d7204f4406882b064a1a2e1a590fc871b16ec1088e5d21fa0d6c1638e5286b30a5c1c48257071a185c34581910b7608441ac90fc8d1739441108e9486b30d2c3c7835906b6393c3458e528f1f0d2c110835906b63a1c752868b878a1e3a2ddc5bb0442087c6f445bb9baa089472b438d852e08440fa9115041216ec1ad838c8b7716ec1638e5c8b77087c1638dee871b394c10f8de2852f0e342dd868b04a639cc1c6860704220cfc4108de11bda37c414b8283233a32346f248218d160cfc1298e73071a181c1c48211044a0cdc0178e971d363a54197978d0f6a3a0c7088e9303b204f4047805307d613643d4885311611a2e1298e73071a0e2410881f50d16077cbb488211bde46c4416c2c91b9d208626884d5007e422a345c6070422089419f819104fe00bc3458eb9065e5e343da8e8d1c363ac40ec813d011e014c8eb83eb23cd1a2e2ac856506fe1e340c8868b2f1a1ed40c884cf065e20847448e850ee637aa410c191005e076409e882109b217b44948ec0904309fc7568e150ee6023c02991d712b2479a3dac4cf088e1f9a345ceb71d6a1b443b98b748c0f077c26984d10cd617fc2ed438d871208440fa82531ce6133c3038617071a089475b832f067e0cdc7438eb91d2a0764372827f032216cc14d919d1602136475545b39d2a3ae42b285590f1a3ad4368865d0ee6179c3458959118d0e3630b8389042207d41298e730aca15641c68def1bd252241bf827f03220cbc19f8ddf1be2076437285b3053637b43c6877312b226c22d9c4cf233a2c0426c8de4871b170410881f504a639cc0ef84d109aa00fc02e81f7004a0a6c051838d1d7a0b2470b438d8422094c73985c1007e07dc26884d503be017401288c501460a6c14b85650ab20e34708833f06b60da43c68e1b1c261dcca0a438d8422094c73985c1007e07dc26884d503be017401288c5052e0234131838903ea0d2c197833f071a0b2474c438d82063ff43e7882d05923a2c9b98ec2871307d41298e7303be134426a8e31071216cc30b8e2d044a374401f805d004a028c1c645b384a639cc1c481f51c6208442dd8dd1044a38b4bc6838d8592381a1c4c21103be134c26884cf0f62388413d8221043e38b46e8978d0c2e3cd47038e2b011e040c2f881ed102a1f4405f882f057f19ac9b141f59c6a094c739959903e908e610985b283eb07d411c837f04fe06441c482bf04220e347058e0d043e186c88a8dce871b07d43d882531ce60b8405491d70f9e46641c682b510410e3610881df27620e342de861b1c960884734438d8692207c725835922c5)))) (q (q (ReplayFast.packedGroup 6 0x3a3e35a82f325413a36a3189151d17213cbe64e8980ee5fc4be64e8781ba4f54742d195287131966328c589d073a0c742908505163cea742c28705123dba741cf8321220a1488f4e71aba613ca736c52b1f3939ae8d3834686bf0d841af842891070ebc07488828a93528c2a494a49cd314b403c933e9b671ad435b8db29ccb1adcb194e63890e5812111ceff2112088c8914e619eea44a413b90d88e0f1c1c3c34b5196a2499a72fc5292739397613195451c9d396e89790fd027139661ba80029caf002400980d69cab015430595909ca7384487c96191ec5384670890d904fe3d5a728d6771ca25b8487c4e51aac6099c83c4e4fa0ca393c7288267050241aa728d07704ea4182727d0652ada0a1cb1d4e4b848e56fa718c09f04be460c3c54e2daa5607da715c57725d9389e45b918d0f1538860bf815d2ec65f1a70ec01d2bc938666918ccd1651385e66692372af9384e8628e131ee609a486b4e1384fe099c7aa4e1184d2099c7ba4e0d9e92383470882691eb1384670690d304fe3d4a706c281050609ac7a64e0b899e5f026f7c14d1fee3ef41328fba9bd721646f68deb204537b642c90189bd709947fd4de9a49605fc98a44eb8b1613aa13dc26504f63d5a00dcde920f1003600d800d019d37a6863826f1ec5378e88682891ec5377e79f907904d241b23bfc77f22d11b0e17095ed04fa09ec7c5412b8d8604aa6ecd04f07c64432085c10b27193756a9c91509b9f580c8a84c8d8d563bb207bc0591e8e03da644c4b30d9131ae35b976498cb31543188c4498c72994530868314d126c62c69588932b24143fe8192869b30441d58c2e86670f64186836913620ccc83e903e86670f644d8830d06d20f7c608903f20720eac4ca918120160b2c1a6901d20560a5414983310666413c7978fc720a61e1c83949b187b240fc000830d06d20ddc60883a91702560ca4e929d184e30ac61691512a76229cbf68c2493230dd404448bb8bce22ea400cb81132230446138c2b15c205fc400499186ee30445708c27183a0e149ca4959896a1b1a23dc68308f524a62d288a9266615d418290cb2dde530c98d48ff838248d241dd2912b4e1ba40a2883a918f4d2436b48758af21d6439086f32772322239bc0b50ffa21d439b93828f6f0f34422884d24c64a243db48b985e20e749a348b18b0202d4341847b2705227e18283031579227699d874a912f0f54000485190a2225c83382771e71225e14482711e9d21467bd908d04de437241dc581283920beb0a92a323d520b6aad92af11ed20868bc9576903f0f8481347b98a5a4e8495794528f6b0164253811d01451ec636791168f1f17a401983fe8e1b1b3ca3340a3814603da37dc5e504464522345c5c11cb119f608a95a28ca717e412186548c9b17e412186528c7f08c4837447b8aa2154c95f847a8c7743e42facfad0b7f0b0485844d38a6a134a2ddc3a914f116ce129958c89a70f143868754882b0b2c80544118aba16ba1fdc0dd14710f162fb85f525150e36987877a8713072c81c434f85b642c21a1c1ad07710a762b481bd0242074214bcc6b2e11095e0ce90b084a716043ab855d0fee49340cb93a70ef108e625f81c682ef01e431a8176841f0b3416a90ae83eb104433e840e83cb318c0d441d9820e03120a8c23902a21ec40ec825703ca205c46781f505c202a414b8253056a083c6064253852e08e40a887b103b2095c1298e7303ca20543e88e9f1c6a06448eb918f1c390a5e1298e73052e0a7445b4297852e07d411c81510f62076412b81e5102e233c107cec106865fa42f582e1099e3aec76281e70cba0afc21590571d6611b42078411288a1704004820f04a10a5e11c81510f62076412b81e5102e233c0fa82531ce6303414e82970687133c7628ec10bd61b4432e82bf0d1a3acc23683358bee5e2a14bcebb1d8a1b4c614425782a239820ecc27b02a2094c739939304c607d472e974f07f505460fa82531ce60cdc0ec81ef02a209fc1c483431d3105460ec81ef02a20cdc12b823903ea094c73983351d320a5c1a1d74f0592384219ac1d904ae07d41298e730a1614341a1825703ea0b8419a97e921ed0cd60ec81ef02a208e40fa8335069e2c0a19ac2571d7507660a8833704ae08e40fa82531ce60764606829b052e0cd47168eb503225fa4577433583ea08e412b833702a2094c73981d9181a0a6c14b833515de0d3e0c88e311c5e0d3c30485df057e51948e4434f899e38c47178e2b0c12534c3f3846d0856519a19ac2e10daa43da14bc4cf1d2e3a6474a97e90cba18242ef863b117e227415f868d28563a4a0ecc50b0a1a098c13f8389233a38a474c8e950bfe181c749802f0da607dc310803f0b7e378470881070c7d054619b825703ea094c739850b0a1a05440ec8263066a0e220ecc151066e095c11c81f504a639cc1708c0d0536076474b8e2f21ee0d3a0ecc2531ce608e40a88c0d0536156419b825703ea1594bf4832f067e1e340ec82971d360d3e0c88aee852f1cfc267919283b338c47168e291c4e38cc0ec86e50ee626444d8415186d60cdc1a7838903de07c42ac825703ea094c73981df05c2159426884d5071a028c45c802500b20cbc19f83750f1a31bc63f97e7082a0a5c1e284d31d4e38bc74481511d7d0a5e1c484cf052e3784a6987e7020e48fa269c7730586) (q (ReplayFast.packedGroup 6 0x19e6314857b09c62294320916f0bda053429188a7255e556c3fb89a3134e4934451887901fe0e143778627262a064c3bd96bf0aa2060401986830cf232cc05f87cf096212ec3d68cb519621ac4b0b4bb79a520534291882d19712eb665c814d0a46556c957884916a12eae291814d10592c5631a86de9173138c45287f7076e05ac1c2931502fa52bc09081bc8e1f1c3c45c8b1496a30bcc99c4b15b0622c5425e8bbe962b60c41b68b1517f6554c65d4b15829a148c2bd8b1509c6228c45288a710f21fdc957955b176e2eb41c281970aa212ec2588bab175e1adcb0b4b15829a148c4168bb293f3161ca6b87630e1631843c2837924fd272617986de917322e4387d3dd07861c3a4d7d3972ab50e361798683071922e6c188bcb178e0e1417986832e5e0e140a6857b268a59343bd445b89c6229c957889b1146498c41a87210a5e0eac0b0922329d64734a26835113f21b942f081470ec2116a458c16107424e6a44ec3a10f011c562578d068d830e14692406d80da348211cc239286901b669186c116a201b43b687250a5e0584bae82f3073a2114424918b106a226c95783512c7a56c4a8286e50c562c52360cd2316a201b43608cb7278e1c52360cb510d8201b465b88b11a0e22e45448bc3113a60d42598d12917359641798d270ec64be425f96e507361aac1e7884510964644999957d2da22f82458c6c1097a2a2425c889d97864a6c67c46c19a422d4483b86c11306347a360cd2316a21b0438ad6591a4d1b065a88cb700da1d8c68f892906d6309235fc2f518d512a6355810a89371d8c1cb80f10d821afc0de915b0e2a4c7a036c06d1a4502661c2970926ee22c2036cd211a4a2d444d7889d09362a2465b83852e122124957944b00da47340a3814b113653ac312852f27761bac3788845106a1c940b095c12a5a211c45c89c919f2541425988311066344c3d984a901c2060404c44618e4a05842978460893703fc1c2852f093632da44ec58116a20e1444e8a892ea2347a44ec9af16a20e1407f889d19b74a34271489d870a14bc66d849b82c21c94230d75d05e60e7442288492316227441a92af0c6618c41aa8351239a512c0fe814b00f61efc12ac82b2a0902ae36e88d311aa21e492692b30935026623080ab04aa02627a9c5910e4a18c4966841b11d253fc43c95b896a33b1467449af9a4a348c4d78ec519d234844e3859f1b6a11b45a888a5070a493434191ab1e461d5c7628d27240e3d4a4d7cd231d8a26bc67492a12cb236e2950cec5135e33a41c29310a49701cc9d091e6a47f05748fcc2f32e894456a80947b2a7926be76291f919d234846928d1f1a4e1a0c1c29115135e2a2288ac683222a05ac1db81c1096e06ec68980db05e6596a8fccd071a46349468f8d27097a15847628ce9038e038c5e15115a22a58e45e151f38c66589427e963ca3cf14bc03b9422a3930dac18d45619e9a0edc0b5873b097216b490396890ad2607c2b051b39cd201e43f9c7f310d5465627c9496a3274a248a74e85a3e623ea6d4c2f50d6a0eacb2486dc9b4f36a435e86b51b4d36ee05a80dd1d0a54a26d4cda91b753b161bb8ec4a22f1cbc7acc9b52c0d3b161b48ec51512348c6908cb72d423d62762cec5038a12fc1ba86592096348cbbc8d20a22b05fc5e150f7816a5dca86ed2632571435ea2482c728c5434e92687f72f42154cab84ec586ee3b12862c683215d42ce255855b0ace1e22830d8172a826082762cd1f164641846928ec51a4e138c1b48cb72d4e3482762c85f27b62f0c7628cb6a15f0b1416e86dca0c3347c8308d070afa0da465b8d231a42589c7ac509f870e4eda846d2bd2692518a845c72b0a91418683e8d21211641841b48cb6a0c312e467c94b520c2348a845d07d1646070c5e181c515123a1c25c8cf8a0fb11b483bc9c71a3d41ce0598f2ea0d7574c7ba5067ad7e5cc43be506583264d5c08750618e4a4b3447992012af612f454443dda1f20f7488c502b8b025afc97d94faa03318c4805c41b1ffb0bd4b9c4f4d9e9a52ba7fbc0b305fa4f2a7dec6790951089e319822680d301a447c4f918b1a0e5434e96729ef74f9c9844f6f81d2504a7acc37518493d561d287b69e733d9c79bc25f1ca13cd6255806e98ef3cdc2d249c79646271c6838f3519d23d5469185a5115e213c63b8d252f9a0bcc6904c779a463d4c6748c77074a4f1c6934c778b4a22bc427931926365c3461282f11e7231da7a9cce91ea616927aac36d138d3d4e45191912dd22f0a7a7d62509fa432a7a6c569240d3d2635e976a9e6b0da44e3cf35138e349465b8b232dee33a24e3cd25164632dcaa58bc309c6229c95785292786349c1ba83b5196e271c612981903f62a240df918120153ceea7d85532d7d3cdeacb88a29e6b341c79a8f3716453ce66a78a889e6f32dc27188af109e16346748d212b9a31dc34e83971e6e59cc6934f379146498c96f925d1a461d5c84f454185fe1502757c3a10a520f2c75792549e6b32dc59184e31146498c7628bc310be349c9208d209d8b138c451919122aa4d94b368d269d875a9c2d44ebd8a8651ca75cc0b303253ade1d797949d6b0b9c7b14eaf8a8642ca755c2f32f993a9e1bc91de8c5b0e14b84884b0fba2124957830900ee3a2496c8171021e1ee4316815b02be052cbe54ea58d0a413a74cd5ad00e5) (ReplayFast.packedGroup 6 0x6343cb87950d721aec39384dc9043208452e4891873a3302410c2eb1ea91ede1d2927a8d630bc4486466385e20b9453b460f9042064a09fc5930a46132c9be816129621cac1d0923b0fd21fac957889107d617b441a92630c825d9cae0813f06a116d617887b6878302c433183c11a6a1db41b6860f19750f0633189e9016216d491a83c3038e0db41e096b5246a04dcb6e45b593d2198c47f80b10b6a1ac24f4c9e91d16554c8b543c98792486c499516b93d234a27fbc191021d3ae6395916a99370e9493a49f386da32e24f4c36d0162198c5d589e90eda32e48ab88a3114a498c320857b22de0fac29189a3267127a61b68cc0932b5ca41b98c2e8c1f0e843958593099627544ec852329624df40b087e90fd64abc91d883524c6224432085ed06a25d9c09fc60f027d249e64d88449247161c07f876d1fee0e841cb83cd0f1221143ab92c08b6b0db438585870a720c242da837f1b6a1e243c387670eca1a7434c89231d7226a44d28cb322b64aacb8e87550c8632c2491c6990d3a1c2c29c89f313de34448ad92ab2e3a1d543218d028b6b05342da899506da0de4608479b874229e2377c72b0d6645aa358c76d01622a4c4938923248e0db453c46638cc634cc33192a10d6202c4b458d35151a27544ec82f1029a0c9c1d2890d079a1bbc35d86b9108e1fdc9268193235602cc05a88ba8cc7198c0588d3b13ca27a4923836d197d1c3e9a2925c8cc74d0433146f9a54a29e2331c0b10cc61c3c1b986f88e1f0e142da8cc08df30e14617814d1329198e35880b11525155628c861d2f350c9e2bd870e827f1b9429185930af6132c89986f90ec2237c3cd882b0cc60c9c09f8554a48f164c26581610a461caca5887e911220e8441a97670c1e4df41a886e50fd61904931857b265249727fbc3a11b6a139c1e68ff7108a154c9604eb987422edeb7694b0932b01d4be79708921736d475c84e691cf02cc4ca96be8e1f242ca0c8ccc8b6b0534291929a89bb455c45286410a3a239c2da84dc8d63053438786b1248e34cc25b86b5097a12fc5db5247a54a4d04745c36d19751ac60588d3b016234d438780b1070a1ac45e684b703821b249758d1c8e1f3a2c923836d0e1d491e1c28759268234a48ab88a5249a46ac8ab88a50c821fdc45192630af605348b7819308e6342c1d28ff10962345a745c0b11a6a34ec05882f31a5e455c74588ae971f2e3c602523185e60e9497c92bb07992fc69189576971f2fc45c7924717d1137eaab84dea68f17ccc03523982c248e29a0c759070a4be299fd2f919754ce61d286b527fa1e5c394872726531d84899531fa4825e5c48a44a38d6a0e943ac84a2a61f053429189aea5f31ad41d284a2a48f18d49234c5385e60bac62952ed895e12e46d78f6f1b211a6e1c28d368d2b1a6c34a5237812a20340f54db587020e140d448b985e65eaa3f8c41b0fe1227e1ce8cbc816336d4058889f261e34dc97c839b25da22e405884d706fe4a045e486e92dd248dc70c530f870a227c058930f0fea4644b748bc8a61f05342bd8197261305fc5e4489f9b6a02c49e38d371b6a02c4984836b113d0cc60b583b70e760cc41b3489f829a2a3c44f97cd10924abc0b880751855227e184889f18a54c266da88b925f707047a652edad6e2f2281bc8990f7d36d645c80b11b6a32f40a685232ab64abc424839d078e0bc454784bf097a0534291955b0fd6343467f86412aed36d6058837f070a32f469b981326f922e697680b109ae36d41e1857b029a40dc9e38d2b24ce22943fb8d37070a065c0be94af1172074281bc0b1206e32f2976c0b11792554469552e183a23d3291dc57b25a648ec8b752df865a0d9a81bd5531a553efe7df902f09b240da95fce1121f14ae64c18d0c9da74004810821d1da54ace1118c0ca49f493cadb47698ed253528cdd19b22d94a8e1c28d2ca5430e14699467985d630a214bd22f0aca184a058c679052e02c2744c58729ae1d8c38589f90f121e1425c84b3072e5c0a55acc6106f20cec18d90f8905b556c957884926710a5e1b6814d0a460a5c65d955b255e2a34424976e852f14e439782970ec64f74a6b858707361aac416837f0e164a02416cab506121dd4423884b0c824ccc66686e926510a5e0a68523052e0e144168cbe852f0534291857b052e0e6c4d78ab50eea211c42487f7255e4d1465f838d196612e4ada8170956b148c0a689af14f10a5e0a685230af62ad494d83090e5e1e843b587570f4a26a47448cbf0c22318437482969d131cbc3d089a5197e1c0c63086232c5e3a24658529baab64d04b84528d870a2a4255ac14d0a4629e4aad92af06f22124b948a5c816319e41b680b1078607441dc96b5207d1ac61d196b681630f0c0e88f4d029a148c55a928d0ec64f74385839b2536138c45288a7115e1fdc957884f2ab6150453c8c5d01621ac4659529b87863d6c8138bad86f20c6a55ac14d0a4615ec55a928d175a138c45392af2ab65d4453c528d99760584aa78d28956b0e14387cd2d2aa632fa33cc70f0cf223fc0e084bf156932d6a6a8c6118d70de49178bfbab92195255ac4bd09ae053455a4bb79a363404a468d0e956b1cbc29c92711f8e410c19c9039070a2ad23d6c53b0ea91ac634e932e8cf30db4291814d176e138c45388af255e213caad8cbb0cf232fc9ee839b24e9))) (q (ReplayFast.packedGroup 6 0x1cd49fc87550e62403c19c937a89cf4da47b2804b0e12559429c85db06fe36d496b8a0d1a9e1d5c3b393f90eaa4aac27393ab1349176e9b48f650096051438495650a721cd49fc87550e621cb480783390eae1d9c50685db2356139e1d089a485ef4da43b6853905c20bf417b84e7003a077c1cb8d4f10c11cd67b293690e12121419c87868e1f02cc83246b1aaca14e4549879b124a0bdc358837f25ae29e43ab93aa8d634da40a286b085ef4da47b2804b0e120f0c38793f90eaa1cc439683792f7e0bda387cd4f06f25e9a358d1ed14f1150e1b68e891a4e2a2438585870a860dfc3c48d21196e1d5c18493ac8a8732dc69092550612150c491442982da0f04358842909a60db49e08d3b0e1e0e949508cbf27524902387ccbf24ae47b2214c3c10d6202c40b684d30e1e0db4214462d908e1eda214c3850c5a1d6417884288c5b1c44316470f89a60db437c44d3a64a134a2e8ca930eb24be454644d38b061cbc2699187099e14e42ce871106f23184c1385d10c2606b4a97462d93da34d44f880991a2218b49488d028df31be454946b1816234941b680b102da2a241e086c10d621cd438a46b1816205b4544870f0f221d641d28da70d611c3e058816d15120f041e187351a0e12e43878cbb19b233746698309156a188c80547358b0211ec690470f81620584690970910924abc96c8cf888535d4c99f43c182da02c41e084290e1e1cd49b481451eca0fdc1b68821238e138c45288a727424abca598cb32e8632c4ada8fa09043471c53c47358e1e2a244e3914f115e1f7c24f8cb705e257fc03a837318491c3e4f98a8b1a3e05849b48145074234a41848b9b27560f3c67d8553108e5d0c3fb93031a1110a61e0816d0e1e1cd424f836d197e0e1421447358e6a0dcc548928d10411cd6946899514fa1e6c39a4995a51a3aba387d21b078116d61d0870f079910a61d285b4878305b405883c119ae3a2c1b68429132a4da2745c4291a5d335e69383c303a24f7454482f11d4e409a4e6c0b5229e4a64452855110de454a1e0c16d1d1627348d683c1152627a48ba836d2266335a1e0c16d1d1627348d68a9313d245d41e04995828a26521e0c34b078234428d6ce8b1a5e27360b689cd07864b848d68cbb05e615d48a688af109e5f3465f52758a525e7a8d6d6bb25425e6427149cda35a05b47ad8d2d1a524a8c058858108f627444e68d092f9a18b4423883b19f546b60b68a8a9d1702c474591ad0d825aea8bac0b50a6a453c8ba88a5028a1fdc43793830aa2454c1fb929ea48f10242744c9b85e243da23dc0b508f653b20b6c0b102da326c0e088ff23ba491a92bc7112f59491e3608d2509463482387c845108e498c3fb870e993705b4923849f09c622bc427836d193632ea923c36d19724c7c694523b8abe05f49ac521b86da34b49528cb8a35b0db465b51aba4ae0f2c27e84f126853fc635e87051fe1080e69a86b71a3905b60b68203196b07048ee4891899e5a748d6420382da02c469381c1096e23fc25f91dd0d82461c2ae9039067632d20b6c0b102da080c6978d2726d205141b68994840705b4101836d13d2224493542039a5e05b610180b102da46ac214c7630b161c242149368a3574f741db8d07196e347c4c18d20a3470b3486c507d859a42c27aacd1529c233ea0b6c20302da3d5283bccbb03f631420b6c36d0e2214d40b6907d1e4641dc65d92a12d7541de4c18cbe9e47138c452924d10de1fdc29483851e4641da83ecd0f070a5aec659416d9a1234a469692a30e2214d40b6907d108e4a8c1bc91a2a0fb1fdc437924d20f9468eb948c26a0fb1a0c83e877a9e471a0c791907dae664d141fb91a2a0ef5aec65d4407880e13a27aac20301621b04683816d0e5e3a2c7aa83b709c62294454924d26663494690868305e61deca6086dc9eab1b04b5d8cb69d1702c468f42038a8a080a6a7c69d134126568e38cc0840702c4101907d26d25d0c0a28e8b1a5e138c29488a7115e4e84957884f1eaa34d46818fa1132a01e41c08c2f1a9e3202745d3690e1216343b1842986721e22101c20306da0f02101c46d20ee5c1429a84cf0e5e5f243888145252210a40be8189040646ac2ba852909c6229445387f7255e3a2a101c4cf0b3a05ac1db81e10662054c1018554885305143978429235614a427188a7115e4abc427955b197e3aac65d51ab828a32e48d583792db510a62ce816b076e0cc40de80f1085146ae951882d0a5a33ea83bc0b120ed0f06058846d078234bc899c52909c6229c95797d11eab556c6604e8b832e556c6dbc385197d2fc633486a08783271c6db418f8af62fc20c6c3a1197904fe0a28192816304fc1e080b1031a05340c78c2b06d63a2a0c7c0752f9e4caa084c17d031e04240de455781fe06a448593770aad3a2e1e08cbc827f04fc0584e198d6652320c6c3c1151e06341e084b7097e34646988cff27ee12f4686413fa54a04fa237d231197506360588f5506fe0e1474583c10d360e0463e89e113ba0e940c683a5078227744f09157114a19043fb88a30a3a164c2bd84d70996386437497c722de02a41fb94db1a1a11bc44987610ebe44cc39486bb2b7545ae2af92b69eab02c4745851d078215ec1d2979f05e634c2745c3c11a5502c605883c11a7127a61c28d3a89bb02d4307418da2ae228c931857b0aa6) (q (ReplayFast.packedGroup 6 0x160c29884cf0b2e1d8c9b7928101f60e5c35194bf0cd206ac3d14063831a1504273819702da018c44f87630eda40ec96b8145072e155a237d2d1102d0636237819709ce018c2a0816d1a1a34c438b903b031a02d41849615028a0f3c1fb9471108d11be34d816d09ce03fc2a081971172018c44f846f06fe36d465e8d390d3a18b2237c69b02da139c07f8541032e22e4031903b028a11bc69c469b8a82065c317c71726de1214b0a462da7561d5c982419782da34dc2c0816d0d3618b4273819702da3432316c16d0d36139c178816d0c5e34dc273816d02c25f344238849255e4b6441d8cfe8b6b1c64b9f43c981c20f2229fc6bd0e0a24ca0c6c18d1a71139e273816d151e32d42a044e780c605b42a085b50c5a0e8c31781610a7e201495a84e706fe25e435c8dc70e563ae41aa82c323c91ae60b6854100c616d4316862f02c205fcb9b44e78a7e46444228b5109cd18be03188208c5b0f0c2988bb518025d7442292632482302453e89f28b6b1e6c0b6817f0b6a0e14b1c8dc48b6b139c2da806302da50c48fc45b580c605b46709221180d139e031816d1f2a3002252c33909490f161e28650894b0cec8f5413f870a16047728ff511b5018e0b680630162348a031c73d02da34dc2528541027e1584031413f8a82018c25e846d070a04fc251880887931af41d282f10f6e0f24486884509f2153cb69413f82da1e4469c82f1070a16042a0816d074a1d643db890d108a211c35c86bb24c6493409f941f11a2310c4ee89e101661c9c45d44a58e7a05b42528c0702fe3714031854109ce2b0c484880710fe4bb2273c063097a1502252c79b247e16d2031c73d02da1a6c0b68d0d02da1cf469b857f02da018c0cbc47b1a61018e0cb816b0c5a15040b684a50e76462454783b702d6070425f942d00c606ea252ccb515890e360b5873b076e481cb4485690ed612940de41978e7a05b40cb8c0702fe371417983a309cd065e0b681971b3648fc5f641978a821e6c1d185b505e616041c683cd0aa6211c3fb924d032e3fd4b22462d8c5a1cf40b6869a8c5b18b439e816d0e6e1d6431792f91b351cde6038e8f1b8918be2bf816d074a1d641c68d308c5b1cf40b6869b0c5904fe2c0813e8c5b150439e816d074a47740e088b9079a211442692630e6e18b46d0862f1b351cde561862f157918b62bf85410c5a5bd439b413f8fee493409f92288e7b05b4058806d0a8214c40b683c30e7a277c5158d3914fb4e7c9124a2b93be1cf42a0816d078634e44f9c7172c2a40ec0aa858726de08e4a8549df82da1cf49e38d38885305fc214473d82da15044ef84bd11720e9439e837f1b6a1a749828d310eae1ad497e473d8a821cf481d49df93be05b41d28d3102da5e745e449df8a8240ec4ef81450a8214c42c3816d074a34c4918837f0f2212dc68c87172c2a12fc38b8d0d19fe3fc43ab92c90bfa4c124efc16d01fe22e40a2816b0a8214c451584cf0b2e05b4316837f1b6a27cc99684210652277c8ad93a5260927ce2a0814502da1c5cb0a8d0d19fe0fdc05a807728e21f64aff462d82da48c46cd80b50c5a064a4cdd47b1edd1cf60a2816d246234c2316c7f70c59039e24980e101cd10962cc873d0849265615d90d88b6b05b4698446f8b6a11ba492c3f307ea3cd2491d28f2c451e460b68a8e8a8315043c884e311464644b74879b82da2f222a1d775065515062a085430f22138c45188af24c6213c058816d00da2a3c6988d390f6e1ad41d2837f0d361e5c3ab92d68a871e441e1816d0a82074445c84e3115e213c2a18f4d1041150e1a5889f079d15063c8879b0a8602c40b6806d0e2e162c27188a3115e498c4278d311a720e942a08c7d0d6a0e5ca0287968a8705b43cd879109c622bc4278d3102da1a6c2a1880982da34e23cdc16d016201b440487630f361e4441096890d56248c1bf93051a6219dc27182f31335248e0b68cdb1a6121861cb915b260920860b68cbc90131e6c3c8857502da1a6c404816b0e765a241db92071e9a15a43b581bd01e2047c363861b06ce0dac1968c5321f1202665d889f05e649d23cdc7910f361d8c058816d00da20241bf8381260a34c463e869d257120260b6834b113e49aa3cdc16d0696227c34d926a8f2305b46954735adc65912377d1eb2c2a012c29c86ee8e630d74bde46efa3ba1bbc3aa46c1847e43e217bc6832e6505b617b86c102da1c448f581552c2a160c29c83c323ba08e40e384bd025a04cc09b93f91cd6542c1bc8339056a13cc6da92b28257585425b84bf097a20bca8593f90b82170c09546ef838e12f49fc46c186da02c40b682f70d82348439883c3246a071c25b8587047227e465b8d270dde344a398c3c3246a071c25e8d07096e161c11c8bb117ee2f845f981610a5a27e45fc872b1f391b06058816d0d822f0c0bf83a30e6236e40ae97468e6348fc69046b18e5e14e44da8f7885ef05b417b836d0786072c1e19637191d150e1d2925089cf202497244d380de1664877442982ba487a1e0c3bd207a446217bc2f702da0f040a7836d17961c4429a8f230e2214d45d391c7028a4a545df43c1878234b491f8d28878305b45e242f782da02c41b68cb71a3e15d45e192730a7d05b6058816d078210a42a1836d09a6559435882f709ce27bc2ed472d8966340a2edd3691eca012c38495650a72) (ReplayFast.packedGroup 6 0x1c3b18063149e481c53c937d0dd24a041bf84611519089e178804f02da01b400387630b0e1db41e181970dd24a043c28397258a06a40598f630672105c3b8420384062a4c3318db5000e1db40d4804f02da01b4059822684072a4c027816d00da0cc41148d1104065c743964229800e0e5c027816d00da1a743c386e9032d080e68e82032ec9089e0a697f4832f15ec0cb806283c71c948c5412b8a421bcc26f40078256001a0c6ccbb031a018a003c00700c65964699418da9621fa4957926310921062095c007070a018c027816d073e01b2003c12b306206340f18007071a4bec5e541e3871a32fc1c6812b175634ca003c38d000e2a420c6c38d1a7504261798bc6800f0bc4003817f074648744844007825606341c68bcb05e218bc231816b076e001c6da836b00c605341bf80ff078630b418d863324b201d49bc87ef10921fe43ed88d710364c64084822704525f1c16c81e3015259ec36c462fa542001e4f2800688c732fc20ec39d176d065e0a68196871b1c1409541958e4a06520c6c9e90319065e91e84fd2951065699d8746831b04ac3828a2f05e2001e031814d0af614849c083d109fa056c0af8847109252a43fb8641255e4de437a81930df205c421980068257013c0b6806c80d31acc36f88d310f2498c478404f80c60654b2c804f00d20f0c31780630a5e40ec0a287c9179901a60318195009e40ec0aa87172aca14c42c1818d032e01a425f81c12592172409580ed05c20e6c1c683ce80d3013c0c681971a2206542c185310e2e4a2c1fb903b02aa0514ab2841d1526018c05a947113de211c47587eb0fb255e4ad891cd23e6457c1cd8159198230bc06d8068883b013c0c681971a22160c298871725160fdc81d8145152620246814197809e063403181950a5e40ec0a287170eda4a4425e8197035236d417f95cd2702212427e889b083a4b345534197809e063425e8a93009e1a741cb93050ad2063438b9291097a065c2da8063032a559429884cf0b2e05ac4f78d0308c618c48058d1c832f330403181950e4a2a4c27b8d02832b1edc0cb8bc70f6e018c39088071a16065425f84b719fa14fc68b4195900e1edc685857f13ae018c39085830a62013c38b928b07ee40ec0a295650eda133c2cb8a8d016a202467e932d032a32ec0b5832908424e9443081a905fa10720cac0632fda1fe448792e30329202603b94bb02e1201e3db8063009e40ec0a287170eda4a4425e8cfd151a01dc0b887e90fd6498c3fb890b072e26c43ab93008f6f018c297804f207605141e187b70c5e30143e4c3a323b11ede027818d1a6918be31789f2831b18bc0c647b18c622fa2231c463084a3d721e5c3cb17ca45623a0c0370e811e6e2ef87b08f230f7c40f478f8246562a3a2d33d00c5143e2878fb88e7b4c6c03146fb80561bea39bc4730f1d1c6608889308e1b04645824705aaba018a37cc57b22dd1b3603097588d77179479e46b99d8a2cd2313c04711c117462d2806282db1cfc0b64557824649ba2a0c52f0d9913b63b697a889cf0cdc40844978a5e125a21cc1dd230110c618497f28853182438644278b0225a2027c04f23b90d16ad38345252110760318db507a2211c42487f71136242c7fa9158883349742a5872107421e641e781610b2614bc98c89330d760b0cbb38839106a48043e488e92896015cb1e91590862178420e433185e22a4a0cbc0630a5e05fca3683a70dd25eb4276413f874a34ea04ccfad058243e2027c0992542013c6998063262234d204cc04f0132018cb2c8d3a813304fc0cb80990662070437c4331870a018c81e842909cd065e25e84b9095e0e1403185830a62065c18497090aae2124bf68cc0827f0cc409f8099861202642ab8d10827f0e1409f81c10ba104fe03183850f220dac617813f17010cc61c280630b0614c425e84b9095e0cc418497090aae0e36424972d1a050cc6031819795262a0c0cb8a86809f013c6998063009e0f0c2a080ff038e160c298838d19765fb442482f12f99013e35c80630b0614c4027862d197d013e298858300c6150435c83c301fe071c1988d0f06121cec1db816b231210648088d1b2ce2109c6808627016a279c4f5830922be043c06d807711f2013c680433180c60cc465f952d241a3402198c5310b06165c267873b02d60dac616855508720cc4ae746b980c6150418483c301fe071c2c18531099e0264be68845109221e4bf687050c621ae46598cf50e7605ac8c493c50832341435b95348d73018c2a083092f9a212438286310a62160cbf683850f221c6460f836b196115062a087450e7a150635c873703822a4435c873703824a345428541108e3aaa2a0c6830b02150239bc73700c60e143cd931309cf160429785830a622efc5d386830e4a5fb447e87f91202139a3cdc063070a1e4491f836b17011e4631997290e0a212235cc6b90e7a1d160e08a8c8e7b4a849898bc68d731cf40e08a910e7a070438c86b915051cf61e1939e8e6f32145e54727add22f2a38cc405015d1c1644d95491fea1d1235cc0630b0614c4b9688491d551a6eb2c80628c5b5fb447b4627ae5a1f6a2abc0630e420e142c097cd1d1a211c424924d1136310c367963c832f065c03945418fee4934b2284e78ef61ba4bd68626832f160c058c5312e59018e03180b102da348a0c6c71723ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c209fc00719dd04260038cf2815b001c6754063800e33b2027c72b0d0602d46d44007800e053c09f4007832e0424031804f015a1d8c003873b036e531493540ad836e1744457884f02123d141e882e5036e04240b28006809f065c084804f00c70e045c9404f836e1744457884f032e0424935815f07a1001e0cb8109000e1744457884f009e0e045c8975d173d013e00385d1115e213c0cb810924d611841e8400783c2065c08480630a5e001c0b683c3173a25bc4b88bb307020b943928161073a4b544d7841d032a2114423814500da1ba441a87f7009e0d440568bff0b1610d494940ad8296051c1c085812a0a20c43d980ad030206620f0c197021206dc868926b07022e4424f8ba4836f10bc0cbc13f0ba222bc427838d032e1744457884f021206dc62e93c702121744457884f036e31740b2cf4502ca52e20dbc1092eba31ea0cbc5d1115e213c1c685d1115e213c0848c81093e4caca5c8c5c827f0cc4331800719720424003916100c604fc17283d11092226c42288350a5e05b41e1872502c20e7498789af27764e1c1a881450dd2178418f86e5032e1db437e825511bd065e1cc83490d820df20afc2e5074a2e9209fc229021307842e888a323225ba40f085d111524ccc4528641027e018c1528575072e06dc0ff816d04061d8c39d89b102121cf4194839b0cee1e9c4b38965178e2efc98286ab2da21a044e4806d12521894aa7814d032e1bb437c889502b6057c72f802d0f821a6c03d4109836e0422194c13f03c21d8c0ff873b0ba222a499981b70e7a0e6c3d38bc7053b1aac36e4203836e07fc101836b05d62e02101c1e1036e118c39e41e183c20e8c0f080630786001c0db81cb0a7a05740bf81ff25e20dac10141e1885e06de0db82f303fe06dc1b58678836f04fc00381ff03c20a941cb83c30f0e45ac2e888af109e05ac39e83d1073606dc0de81d10226047c8c78f630556064419e8fd883c307fc00381e106d65b6a0f0c16d03fe001c198968902d60edc39d81e1027e1d8c14e8329072e018c297836700da065c37489b11a52274c684849b1a2a11641cf93a3295e0e140de439f8d5619dca128633073d0e1606d8113023e5664b3e965a86cf07fc00383312d121aac0b583b70e76078409f8763053a0ca41cb859d0e2e26c44e98d0906ce126c43088d30c3221e48ea8f5486cf1d8c1cb93050cee1aac36e8d28853b07fc00383c303a23d6c8e49026827f0f2c14e813f0ba2228c8c88726827f07fc0b5829d000e0f0c1e58385073604fc39d87a50f423d342b4876b03a206f4289811f01e2044c363861b0c5a0d9c19782aa870b49ac39e82f325410a760b6800707860f2c2e888af109e07fcbe6829d03960dac17982eb09d90a760ff816b07960e14935839b000e0f0c14e806307961744457884f2f9a228c93190d705e634d21e5c1ff0796198e0038d29000e0f0c6428bc50c5f0edc0b5829da40e0a747a643cb80c6001c317838500c6001c1e5462d82d60edc39d92de87974c44697439f86d6309a152c16d0dd21c5c314806c83ff07fc1e58763072e098c031816d0c5a15d42e882a5114a229c4578cbb0c82213c17983cf0736268c4d3866300da553c0cb814d0dda1bd49bc86f902b6057c3748e5f171a188c3128631136201ac0168c1119661a6c0f7839f219a0c3c7e482511e82571a331ccbb0ec60e5c98286770d321a4c41f86628d370bcc03185d1115e213c1e788a9266614bc64f8c9b030242bc33d94028cc732343d2462d83fe001c65c800700c605b41ce8d2905e65d745db884900da226c2c597070c5a14cc67d43cb80c60cc4152866319810cc603180071a5e596469441ff866236dc0ff85d1115e213c1e8833105e632ea1aad58124750cc60ff82a5873a174445392af00c6512c035852f11364e1c31181610e4a228c41a816d07861cf41aa82e103f258ac1be41ff800e32e400392a3000e018c1988d2d03de0584392852f07864b541ce884510920f2c4d7883511364abc37486f10dd60514ae0835506a258f4a2581f903fe0c7ca82862300d60d244198251061e0a944e88d2903a23ef4827433182c21c9496a839d108a20d419883548cc7596465d462f9b8659646de4257a256095c7d64463874a2f32230c39d05ca2e42217c0071789106626c806c873f0e7453c438d87025f7a198c1fb184d08a60038c7884070bc41758a6283fb1d64b5f404f83fa013a0b2c2eb0e89013e0b28354800f05b40278007306201b20c6c8e90e95043e2bd857f1a0d001e101869b000e043c25f8cfc821f001c5468cfd00c61c84a1384b31a2d001e031965900c6001c25b804f02da01b42908d17031a10bc31b836b1851001e027816d00da018c0a68007151a18c450b9379150a01cc2578a86800f013c0b6806d00c6065c374814d0e42001c3b684f700ee05c437387eb0fde1fdc32087dd12161be41cb83f71a16536c05482f1021d01a63188068844f0ce478d420380c608a41138bc7000e161c10184bf02da325c027806d029a065c374928106620ce47f243318c622ef2114c2030382001c1138763240e042c0038587097e12dc0e084bd009e05b403683c304520df4ac79703061e4852114ccbb19fa48e46854227840612dc25f804f02da01b469a8d031a3a4fdc25e8d10831f05340c742038406089c027816d00da) (ReplayFast.packedGroup 6 0xaec30b823113bb46c47d648d980660a0c23987372342031245dcf7521f2041c01990891ece087c0f490cd102a0014864444181f2167c22091230df620543e8883b1f5a1e3c82c9039225643649aa88d888831e0407c859f1d3e3a8c2f9960d21b222ec05d87cf233241741088215216247c430b850f0e9e110245dc0ff020213147d684a723de22ea4e8d0891dfe00cc2398737051223bc42e8223042a1f4c858883b23de3eb24d7c11d0109269e84485f1006607b24d1cf75006643e407c859f21123d9c4d188150fa2475c7b58fac934707a435d82110426448c85885f3258d25e6099903892e308bc85448678c22092443342bf804e041c07c859f050617a423980c50f9e1f4c8cf88cf0a220afc891912b0982129c7d682c1058a42c46cc911892df41a48444969844a0af486c866b0866178c84d88bf1186203c3e286bb2eda42247d6829b23d1259e09a84c88f030244047878121b125962cf84c892bb17f4a53493385763eb4498c113207104c6098903892530b248954125824a40e2486c6a30cd63942485c12d2071242616a912a91fb2d3c0748ad091f304dc81c48f78dde4362386c70d058e4462478c0a922520ad4239880891c311cc46fc4492239236e86c88d985a64462468c2a3044522eebda912a91733bfc8448223042a17ccc0390b0913f28cc03b8ae4912b44ac3da8fac90ff43641208235056642c47ef8861859a3eb2420c2d9223120fe5228077168d20ee04781010175208616b8fac9013469c88e478ba0fa3eb227fc51f09fd1e0682c8fac8ecf129c8c24727a6aa40e2383cd511aca0fe46a145ad81a2027c4ca45ab9082502a102c2c3216103e607c8b25040a070481c45958b2a2cfa1d0cb1b165a0e8458544c384c60c72102c205164d1086858825785b644aa102d0390386202481c81c31d3e3a8c18c820509861c9c29b825702d6481cb4484212a3d095e0e184252232095c0d78fac84af109488c85ab1472095c0709129169e1a0c4198b628b5728ec0708b32884b20ec58d4205a072070c18d8205035e44641b5831b096620ec4104205a072070c18d83191f5a12cc102816b29b2416c21291190a8f2c6c1d2c3a5165910964108a390736095c58f91291d3e1a0c2d685ab084a2cac3c587570ece4be44ae8b4d0e0e10c45bd420589663eb481c81c306360c643c083bb22320b7416882d722564364858854724120814b6447818386208441d91190f0228e241dc39d16151e06170839b04ae44a43c088338b0e59ca3c0c8330d062c743c08b1684af095c41cc295070920ce58887811681208651d8b2f00ee092c77f4809a1f21f6617a82f314751c9e364912b0d6a2022339c6730a250f06108824d049608fc11991231dfe422485885e520ba566c9f043bf857a43621c4ca8300f229721c2c2d521b103e639380f90712161c11c8b1b0fb20f043a383852d7244741df881f95a22b3c1fc8ad48e8f2b2c3a3871f965a2ca458e97930aa61c7a3ecc58704723a7c75187630f16207c91a81c7026e048487c8fad0fb2265240fc587192e448c5938b290c622c7240dcad715b218c4567425787361dd4b30825687f74d547d642578cee0c2436e41a585aa3eb207cc72704ae2c9407c8acb06e2161cbeb81a509662cb451c8b0b163a51ac29690b4834b161cbeb81a5165903e63938b2504ae2b2c07c8b2d07f65f4c76296b9223a2c7c408c3f916390fee51c8b2716522c7417a91a881f312fc25980f907f63eb2404cb770d6e2d92403cb5b07f22d320d2ca39164e2c2c59083ad03491fae85590b084af1c9c74f8ea30ec62c942c396730fb24364000839b27b640e41ee82b705760af412b47d98cd6151c3a6d1cb04c11d1e3a68b1a877f2c6c3a683be8e4f1f643939039164a2cac5938b1f038a1a0c894874714722ca41b48b0b2d421f6e1ba8ae08fb32b2c58d8b1f164e057459587c98d0615f41d192a68f6f1bcc59147a7a7f621123a3c72f0a723d62393c72716360efc3a68aca8e8b15f4621473d97a21a0c5ee472d846e42c21dfc3bf22311c9e5928727038a40e2393d03907ca43e459382f514711c1635a8a4a8dfb1bf45818b550d122dd237ec6f503521a1c5ac46f58d0a5452377c2bd22551b9e34286891b3d1b667888f2709b23cb2360c7210eb22362357ccef0a7a2eea34dc0070afe16046ab4699a8022f420cdc57b25ee223c44487ff1202066c2a996d8801b0034b41422980ee14b49d092af04511a4e6748cef0de633c2340c859206519e613183188cc701dc77f803b3015174634287590ba21dea2f0c3dd2071174686e88fa8a931a1c7c544ed8eb25afc75b88fa89bb137434286871aad13766ba86891aa5127e6a283f91aa5126e00380b301722a5a231d213287111862598d1c886b001c671442f800e339a20ec0070972338a1e5d5fb0d66545ca5684fd10fe2444a3b439f84aa43e21c6c2bb1f590e1639987090ddd0e061c08a5f00f22a521c0c07700ea30c21bec4f709fa480a1b3c6b50d7a3572198c0b519c90ca60a2814d2d323b12172d59922550a96170879104ab0f9481c4229a89e4b0a101c14d09b907fe93186ae83c31d6469c41958a5a1cac0ca41b7800e33a20cbc52d0eb2001c35984f50836422c66241958d66106c2a4416d88f633920b2c90f2481057e3908e98829f070c1f3414b800e)) (q (ReplayFast.packedGroup 6 0x43648fb822b041e3eb20f5ceff211200ac002809501763dd409e842b14c644742f8844104de28bc86c85f320b2448c1118fad2eda1f0440781ea827b00144bc80f8817704bc15380d4800b3bfc87c813d1eea001404a80bb08560afc891822509820e2c95f880889833bfc87c8005027a3dd408380bb057e448c112842b012a130451a88b71c21130604a80f90b3e098c14d8a7d21b227cc7d642bf812a43e41c588c081773bfc87c813d1eea041c0138095000a17fc8d3911d057e448cbc085e30f861f3c05d94bf12d244aa05dc263053602ec04890d8857f43e404a80f90b3e0e2c26090d9057a44ac93f84a704621e2a09ed0f9000a008486c809505520114a1e838c800b3bfc09e82bf085603fc87c9089043e00ac04a85b71eea3d9c45d911d088e448c2f286bb0f8620543e780048b6f43e4844821f0056045c7d690c30f821f1c40788430b6e448c2f286fb2136098c5cd8e508b6f43e4844821f0c4e2d4488e826303d10afe04a813d057e3d9c7ba8eff21f2422410f802b126625ba15fc0ff1dfe43e4844821f12ba045c88e8fad00a60afc89197811756098c86642bfa1f22d4414f8994827b3bfc87c908901f2167c15f8f67142e10ac45d911d0856111c09e42bf9dfe025407c80d504c6285c215908921f2167c486813da2462c1437d4125823e40e204ac2bf024a3dd489480f90b3e025409a8ab52246177c09e9089048216dc88e803308e6252c044842b0e6e27a442d826304ee230c77a90d90c064694896878721622d6430586f50cfe18e43759522827b03e42cf82bf012a2ad489181251eea44a4144813d0856238422489e9223904f62cf8966812b0afc47c88f1024a3dd477f8027057e44a450b842b0d9a3eb40808919147e11cc88e844722461f34108919d04c60a4419e832f107643647ee91130f9604f404a47cd8bbe0404013976d14661f0411587cd216220ec3438e548d9b23c477f82bf01f2167c3c7912b13a2448c40e821d21621b348d288da903b0afc07c859f0f1e44ac4e891232252177c50b842b11e204947ba8a85117e215439b911d0c0a013440e884184c608fc0fb481d942e274415f80f90b3e1e3c89588f1224644a42ef842b150a22f440e82bf157a3034115903921624d544204abd857e04947ba9129052242b486c4a1792ca03e24e8c8f11dfe0afc0928f75225203e41218965088e44742398a3f00ea2b9a478c2bf01f223c44bcc8f912c923c615f81251eea44a42158a1713a244722fad5990be923661608fac857f23c415f89791dfd0afe47880ff024a3dd489490f905062af415f842b11b244742239123044a20264858a7d1f590afe0928f7522520afc4044abd9eea009c89490f90506422410f97a3126720543e8883b1f5a242e090903891e323c477f90f9024a3dd489480f90b3e242c15a85b7223a040c264490b91e23bfc0928f75225243e414180f90b3e2bf447084c891e304947ba912921f20a0c0838a3f146a11cc478911d088e448c36a8a44824b04940978125225203e42cf80d5054242242d68ac3157916b606a82a105264364170859f1dfe0d842d68fad05a240e41ee81d08b5b035413182a1211219b440b88430bd60a4c86c878f22560b3c26490b1085647bc5429122824b242c092890b1fbe3eb401d85ad21f1242e87c890b0042011486c893317692f0e1c6906f0ddd18fe31f8bb68ddf1bbc87c4bb5976a0342485c90b1dfe44a487c908904fa087c33688150f8a00ac07c859f01aa0ab404f80d1008e2f0c895958b09923eb421590c297873bfc13e821f0cda205c42185eb05860b248588fad1786448cbc08a84978708ecbc64bb7856e42c25d9d0f9007604a45d9967f01a643645dac09b07192ece2cf8129053e436415e912b2b160e325d8cedf2bad2eae84485e51dfe014c87c821f00564474bc090c3219a1f1c728884321362e6e30f912a96a317cc35194bf0cd60e148954b3586b64462582c5e5043e00ac40a88170f8a210c861909b1f5a562c895490da11243e42f98b0504c62432582c627223a17c42cf84c90856087c015905d102a1f148618fad2b1644ac15e825f21b12b0e55a9123042e37748584abd8076049cb4790d904e217ac55a912312ce10ac224911d13ca07a4895881710862a1255ac45312cd143e01d81291cf5107e2e0820a86c3422477f8e9f1d4608441118215216213142648617089e143c20f83610a312a16367908e86c30d84b564a7d804e20ecb7890c294c742247ba8eff004e17f45178441088e17948914a2fa11209bcb0690d89457085c9f0959b2f45285e77f8027085642241448a1721f2041c10f866d102a1f44002c7c50176001403d4a17a1120a2477f8027085603e42cf84472246088c37d88150fa220ec7d6878f22561b3c81249efa1b227bc7d6811d13e7562c37749ef85820af48588971225523064ef90d8820710ac47085e90e6e0a0c46c885b13c2040c46680911f5a230486c49eb8bfe0a8c77a49e98e6e216c46685e901f2167c4f0879b011e44ac3c78fac93cf0a44a2c461d8d76088440a88170fa2210c8eb909b1f5a44ac08e958a86cb3a7c75182cf21620b4c11a91b1225e44641b2861c93cb1e3c855878a93c300ccb2783fe9183114c3da91230f3644aa3e1c22511821f0c84d807b218644ac02a8fad201242c24efc2b72162) (q (ReplayFast.packedGroup 6 0x446201ec05d007a43e4002848b012a00fc2ff810304c638440fb822f216203040ad411d85b63eb2081c05d012a00f401f800509163dd4242911d21f211b4060912b01f2448c2f1810321b202444f0842b12e242c41608fad023a5212081c03d012a0304895805d0bfe00fc87c829b0f6a07dc7d6822f0b7d030602e80950bfe00f401f90f9057a436414d84c0812b0174002848b1eea121488e8f67012a1f3c8cc89a6812b0254895805d000a122c7b38f75090a4474019803d21f211b48eb80c31f5a02443da90d8812b0174002848b1ece3dd4242911d006600f487c846d134e20543e891d701863eb4048813c81271c647d6405da1f2024c01e805d225625c404a90b080bb44a4002803d012607641108f75020643e4141912308da1e6c46687d1040a00fc002846d00ba08bc0f580851f5a03fc04780c0820700f487c810311bd088611090f912e242c415b90d90532187a110d0f922560814094803f00ba08bc04041d9a1f200f404982490bf200fc22981d9216223640f5c059135d076622992c681f3114c4334093a25243e4844827d000a11b40498f75056a00c407c90b103b2448c36a82210d76415c40a865d0cc21f4489590d90186023435440f9806243e413e85eb007a001423682130f26205440b87d1119e0adc07c41d9b04600f207cd1d72f06225486c4093a25243e4844827d0bd600f4002846d0076121c094911d0072024c89186d504421e4c47788170856233c3cd868d2256198486c87b51f5a0b04858805d0105024e8448039225243e413e85eb012642c41098793102e233cbc1912b012b025c3da88d88127017411e850e807b43e477f803d012603e404a40bd804e023cbb696f10179074e161815ba256516446c40f984c600142368485091644747ba8e11005a041c0ad912b28b23eb404780bd0f9e467c288912301f216fa0adc00509163dd4242911d12d2448c102861704625da40bd4095812600f477f809521f103e63088665046249fc062c4ad0d8d0256002846d090a122c88e8f75005a041c06287cf233e1444891809521620b0c89580f911810256242911d03b611b430b823124fa47ec21584ad07fe01bc2f689df225a43643358702812700f477f90f9000a11b489480931eea009c1418107018a1f4c467815b012a43620adc2830cc2277c89186d506c502562368283012a44ac0ad85f483470b04acc8fac82b756647d682c50f56446207cc6110ece3eb42df86110bf24f7c11884ad0ca90256bc182c30f3617a42f390b12246447489686170462013422386570e22538a049d129007a43e40498263012a4262075d61f1f5902560028487173644742f48eff000a11b404a9123044a0366bc08511282e2a1204ad5bf04620812049d129007a3bfc87c800508da121c88e85e9012a024c89186d5044a5e042d88510812743e48948093225656fc11890b10c3e025e15b90d8812b0014243911d0bd200f477f90f908da0a6486c8661012a448c36a88570a21025601e829921b2001406690f91dfe024c89585f9012a291404b8211060a46e41bb8a3a812f00f487c8a3304622eda04ad0f9007a3bfc082863f1f59024e243911d0bd211b4bc188cb233e0b0c28890b12246185c11895bf0532436415d89dc807b3bfc87c800508da4224015821f007a122c7ba8f67020e03143e7919920d100f677f90f92112087c015800508da44a413e8793102a1f4401e81d91ee900f6002846d21f244a484485eb04fa3bfc015821f0f26205c4679783225600f40498fad0576187c86c4093a1f251649198053976e436201ec00508da43e489490890bd609f4015821f0f26205c46797832256205442d8487223a1444891861107fe10ac20183eb03a60ab406681df0ce21d9c7d6810500a600f47a58a42807b246c002846d102e233cbc1912b0c22135c74e8ea10b3e15bc8ab84c71146124c8c8803d012e024c44987570cbe317c347876f225a1c0c2e6403d901a1f5440a87b301d6056c16281830345001604a800503d627ac8448095000a07ac2208f7505c203e42cf813512ce131422185b70d4a00f45228a3f146a09bc86c90592c1a17ec9968a8922ae22a4999898b0d5642ca01ec1eb012a42242db86a5000a03e42cf8967089244742208f7501b209bc05b90d92c1a17ec996912d1a0e40e426c8fdd007a3d0479940d98b6e001407c859f03d602544b38451088604d426282e10cee2c0c57e80d90d561b748c988dc81b31a948958365095611a42ad856701b21a8a1b2d05906ca43622dbc00501f2167c0f5809512ce114414a90d913ca44ac1b281a488830a9c76841eb800a07ac01f80950bfe43e42db94bf03ee110489545b7800a07ac04a90f901f2167c14d89ee898307dc220c22f040907ae84490f9000a025407c859f17663dd47b3803103d610ac22991230bca18720f5c0f9000a02545d998031346447209ed0d90e1a40e2002c095000a07ac2ff82a32d221a8c333820f11f204f2107d2d729a504f6002809503d617fc15194bf01f2167c09e96910d160afc89594c70a0e4d34220820f0e0a2912107c095000a07ac1078f750bfe0a8ca5f912b016e2d5435a8b5a888300140f580950bfe0a8ca5f912b16061ad458442bf8eda090c329864d03ee4674215873f0e16012488e912d0dfe3f72107c5ff054652fc01080450006) (ReplayFast.packedGroup 6 0x7b47d6409380b2025401e80051d3e3a8c0ef829520b2097c0bd88b51f5a3dd400f80a5020617cc3088f5d20190236035803d00b2025430d90fb000a122c80484ad1eea3eb49a3810280b3025401e80c11dfe42ac8588059011a084404940f7a3463eb2060c08d0422016401e80950182448c10e90b120de46943d58fad017b4364051c2d12231023602c803d012a023477f90ab21620904049c13501263eb48d18291062d024e09a84a701ed023604690b1007a025402c80931f5a0b3486c82912bd1024e01e8095000a44a4060912300a23dd4013805908da3a7c75185572dae279c86c823d0f9e467c28882cb223a446423f848303621e742b5408d800a00f404a91290182448c0288f75004e01642ef846d045600b48379163234a098c7d690d9020220ec33080bd0fa6233c346836d0c6223e453340598182448c04a803d2112016411182170fd50166002803d012a44a4060912300a23dd4018828908da5e8c40a87d103aa030c86c808d0d9501462ef846d01d643640eb866100b24224150805104225a4c8ce912d223a0fac0498eff215642c430580a2812708448ce911d0a22214c19e832f10563f74a82911280a3016484482a101d643640288eff215642c4166809280a3016484482a1008a11b401690b101d6436416691f71f5900b6035861b0456082c8ce8051223a5e04288802d10ba1f1c0d2807a80b303ac86c827102363bfc85590b101d643641668fad00b2129c33e411b88da1bec40a885b0a22121c88e40c1a252025401e80c1216208147ba822102360d3c01e8095042217e415e90d90c22194c215864d000a11b474f8ea3004e08f43e7874f233e1cdc166911d1f5a0b2c21f911906ee0db40d983b882370884108803d012a030485882052112085477f813d21b20acc1668fad02360c5a09ec0c1216208848448005007a02541028f75006244a414482110c2211b48c287671f5a12b40478655018617dc3e7813d2239088601e8095018242c41028f750c2244a411090890bf2090c32982bd21b208bc1a7c0f91dfd08be002846d004e08bc3e7823c857b0a443388e2c847b024413b80c2845f10ac8cf8737088e4472110c005007a025406090b1040a3dd4308912908da0a2401897a3102a1f440ea80c321b2023c8c284a71f5904f601c813c840b03ac86c886101d643640f6d03926aa0766165911881d719c445940c1812a184401e8e9f1d4608dc8b1820b00ce019483893710e76113c2aa4095807a44ac04a80c121620b6c7d690592f6d03060759123007a025406089eb05460014236822b000646747ba911d2f021e042f19063034b03fc18b40c1812a00f40029089018206947d6905903b1069621090890182025400281a503b34364137848b1ee9069604a88c90079040e891800508da3bfc1118101017a1214bc040eb812a00f407597b7007a025407590b12256416408e40eba25647bc7d688c9070903068448095000a11b407591230bca030486c81032162085c2458f7503aa55cc8014103812a040c77f912b007a08d416a8fad05a62cd48974103800a11b437d88150fa2216c0ea85110349030684480eb0182040c04a41a5a23a12347ba4103a112448c002846d04be05ec7ba808d0062030c3e79199102503ae08190d92f6e00f4075912a820700f404a912b20b23eb408190bb069d04f68cc85f103d9040e04a9089018200f482c8fad22563bfc0818215119242c2081cc0d05b61cb2060c095225600f4002846d04c60a9c14a8f7521b207543e7919905aa5edc1698fad223247bc89185e50df6400c77f82110236477a04ad12b007a001423691290cba025413180c1020643640eb827704e23dd484490452d8a090477a9123225a46742ee8609223a0fac051410384c6040c77a91a50b8642c48f4811c81470cf419780a31fb9040e8949089051204f47ba40c1812a098c89591290cba00f4002846d1dfe040c06090d903ae09dc7ba90452246177c30481a5223a5e0406c802d2a460844b49912d065e1b9488941a5a33a08acbda40c1807a46940604103a2520254844827121b20a24131906a81b33bfc06c911c812b44ac894803d000a11b404a91230f36232c8cf8103034a3bfc0ec97b715f6180c302912d223a471419e8fdc83b300fc12091a521b20b54b4a8fac834b040c895800508da1e6c46687d11196467c01e8511223a069485882db2f6e3eb4148961e834b00f4002846d045646948ce90d905423dd404880270185040e895800508da1e6c46687d11196466401e90890df63bfc08190d905aa3eb40ea8f75034a5ed20eac03123b5069611a80590cfa12b433a4103800a11b43cd88cb2332422437d8eff007a040c85882172f460b6c7ba8fad05261c62081d0890df63bfc01e8235240a22cc7ba8031102502568948095007a44ac002846d0206090c2fc865d234a0a4485881f7233a07543068049223a3f741f585e9067e0cbc89680a3a22647143729554812b44ac01e8103000a00f48959129012a3bfc85d90b1023a093c08d8059014612b4044413d824e00ec2254095a25602547ba81a5027a42c20d2c03d05b60b647d6815b8e4e446209ed089007a47bc7d6808f0202393204ad12b007a0254081d0d92f6e03ae8f781a4812b00f41498095018342c416d80ea812b00f402ed1ef046e3eb4ac3835b05ba)))) (q (q (ReplayFast.packedGroup 6 0x192051c0532252436433080a30222422413880310dde084c1b7819d1f5900c61088005046a0c341898eff14e200c423692768223044486c8053178643e20d7c5f90237017cac3411184aa028a081c33305a60f72051d0d9000a001c02980a3020608ac84c8c6f04260ac47d692330ddd040e051912921b200140038053211209c463782b3055a08dc11a830f22463bfc6b7811b0b59028e86c805300ce43e4051906f0719028e03388f721f1019e86c805300ce41bc7d6981b0145019e86c912b20720b4c16a83fb2231019603081af2d61017e30b90ed00ce019202ac0093011014e858805521f2017c02940f784c60972029c05500a643e202ac0f7216244a402a82e10206448c07c90d902221b3c89595991f5a0b5c2f0411184220c3418980d91eea0b84088908903a6279c89582d90bc1074e7d682db2bd244aa088c00505125e8c5158a71102e10ac05a88cf20721e6c26383dd2256129c41040d98bbe187c06a844b225611b4023803b01b103e607c90b080a3014406a40f985c20b2c2f040f7800a001c858912901ee43e407c8f75050631bc02f82b081f303e407b90f921620b047d68111045d03e60f580f721f242c402a8251040a0a640e940f780aa092c02a8eff047e03dc7ba81eb22460014003912900aa084484482892f4631bc40b830f0566233c0158fad2b3244ac367879b016a016a07bc1eb22460014003912900aa03dc09382410076112c84490d904e231bc43f80512f6d03de85880f7054201148fb80f881ef448c8589089042a1b3c89580eb00a21e3c07b4215842a4364075829322560b6c7d681150631085677f8005000e09c41668c6f0782046c7d6830f2baa5e02109c99521f107ae0028007020643e489481eb1eea0a0c02a8c6f048e0ad20f5c10321f242c41608fad03d6081449880be840b025c87c41eba25242c487c82c11f5a0014003908904fa31bc15695990345047688c85b9207100aebd188150f8a1f44144802b012503e607c8fac8207093402a40f9840a095a05fc09f05321ab2052c56b014a1b2a049c08f02025db405f842b08da1322043c76318bd016e5228007153901560499129216243e402a91230436016c043803f01f230340818f7505620b047d687b503d644ac21588e10851040e87c91230436303410a808681f3024c85880552246016c87c9129010e00fc1319099050607dca8c8f74810f43e410d9129211209f460682ad00bf0b0416182e51f59016e87c821b0c16016c0438c0d058644ac02f821b0425021e87c912904c642641418f752a32567202dd12921f21b5410e4055812642c487c9129000a001c02d808700aa3bfc08180f906ee30ea07cc6d101f244aa02ac00521f2016c8948103058644ac110842b088e447408e8f75020e01547fc8736823b047402d8213842a3032081d12921f20474002805b181a0ab4161912b0c221d9c46c4087810e5acc77f40878cb210ac89490f9023a001402d8c0d010e040c0d1c2c32255021e87c912921120ab4015866d102a1f1416190c322563eb4308876680b7084c10c90891dfe0cfc19e832f225a3f7488986e5010e1cfc02d842b089a1d0488e40879fba44b432c844d08aa4474274841880bf068c158405b9d463a7c109821921123bfc01f87530e9e021c02d805e843b3bfc89485df21f20014003908904fa00ac37d8c0d0616205c15a810510863eb431e91372f01085614c8096823b098c141827d1eea56fc844409391f2085408e8f75216244a4002829505c2024c14890d9063608741994093981a467405980b914ca298434281d9264629a202ac05501250a5610a811d1eea44a48448289181a0c6c1f28332843b0b2c1ee4215a1620a5410a821d2112448c2fc9039054e047c7d682db22560af48d142bf87ca0c6a14aceff02620a52153c25506350a5681c83e503a1021601f80f908a6131c04281eb2ce907662ae948e823b076407590b122560474149831683b3076485890d9022a218212dcc3b000e2bba11ecd6f000e2dba0ecd0b121b2477c0ec422f83a240e208ec115023901960329070844317e48dd421780c219f2104c09113c107b610482070b8200240fb41e9a31a1e7a0ebd18d0f45075623989e0836712dc5fd402d8fb200b20d8c0130016021a053c0a70e9906960d282f105d628ca0d2cae305da28ea09ec26304b5040e2fc91b8818b421c45640c1a93e2b5a04ac50d0aca1e7a049c02700f501660a88dfa807b3a6c74984d91c5100e613e911e806317ac814866c805b29141788b38800b00f404a80590cca00c44f582a30bfe3bfc350809322460014108821d03ee42c400490a0800b01640028485000a11b401e809500b200c415189eb1dfe17fc33286a10126448c01690b100723dd43c0961d21b20b8488e97810bc6418c16580ff0bc20c62049c611057d00e611f80028063025401e8059000a11b474f8ea3211200c4108808d1dfe42ac8588217224617cc222927f2c4210ac22a844d0e9e447428c8093007217c41ff90d910ba1f4c0608f7504de0752060c03b024e6032046c66500d6088c45c8611018900c68448059012a00f4002846d011a3bfc04990d901823dd4018826f03aa1f3c8cc914903d2179488e9123049e113493f40c1a15642c443082a70e31024e02c961d0079023601e806b011a42c404990d9059a) (q (ReplayFast.packedGroup 6 0x355a169cc931e510b2e31886c0859318c465042c78c6a4dac73442c3884e5c9c37042b7a76a2f1a153cd691a8e357c1028d54853f170cad2429986ce32a214ac079133108de4e28236846308c459842938b22311a138d24525e9095e318964084ab1adc7a9424b82ba05fc2bd814d250a4b4a11dc161046508de8608ba8846b32bc671819519cd08ce0a695f125a508c674281ae845f02e40978f86845b2cc459f84b70d061d143ac8b330b2a29d210ac21f000e085458f42258e4a4f22111c0071651087e0038aca843b00b41e841eb800e0dfc423924d16522c7cb2281eb0f6d086e00382ff061228d210ac15d0f91084e0038b2c8347001c1e183a11472001c18487752ea6211c0d18b10841b0dfc25141eb8d06493439a81ea840b1adc60741eb90de4934b9941e782c25d2496c41d38d661df20d7c6830e89068e341924d0e89067600383a48337001c58f415b8f762d8a092c3192ff5047617f8007163a01a4590411b800e2c9a08acb7707922d7a089c0071471044600383c30e8d040e2bb924281f315f468340d98eb24954062c007161502f629086f30af2137a055c00716fa2b6c0ae964a814705340cd409980da1ae204bc5792db1024e0038a4b149221d4544408d8de60c9a009c07500f22a8a002c027000a024c01881250635001677f80271f5a025c0498031000a001c009808d01320c744688a5e811b3bfc01380131f5a025c0498031011a44ac04c88390639026647c8026811b024c01380311dfe0014003801301b20c7452f82a3011a0d82049c0992246009c0098eff0126025c7d6905921b203fc0188005000e02ec7ba80b3016a31bc81c82a326aa422488c86fb102a216c288911d090a562c169912a8133093401340978226004a049c0270026024c82c90d9012e402489582d302b5025e85880270026024c82c90d9006200140038123153615d404b82cf2255025e0918a9d01b60b8433b86ab094e1e3c18c8a990d3a02ac54f4093804e024c11990b081273eb40f5802780623bfc00990f9004e024c07f8107020a5e9c7ba8fad053e427447b4093804e43e40188eff000a001c0498097216241bc8958099224608943698c3a8133024c01380972f1a42c204bc031004e3bfc87c821901260014003890b14bd024e01390f900623bfc00280071f5a18ec0499123044a30ec369912b1d222652049c027002617cc31d8e9f1d46046a013c0270026024c804912b21f200c4163811c8127009c87c80132162024c128819d012d024e8588013004e068c87c4027a1f23eb4494863b0132448c87c8eff1f5a084474f80130426584c9ef825f018a12847ba82630536009c84482c50d76446440a835b01461f443e2940b0912024cbb68009096a542cbc04099813208ec858403180620b8407c8013035e587486c80bd20de47bc0e9912b2112088c0888103062d044608a83111eea09bc60640bd802600c4b0e90d91f5a24240d780f9002619947488111017906be07c82330061044e08080bb1ee9017e14d919c806343e407c8eff000a004c0189123044a0dd402f80db20de06bc89586d318a2081453281071eea122c0018c9102264224131842b03cd08160df8b8b02630574294943680bf43e47d6892921f23eb407c80130cca186c16282bb0d8a04c488c403181f2017c895803121f2004c8c783be806344ac0188fac80bf3a8c74f80130476017a098d0d9076616aa02fc5f300be04c205dc48b017503e6102820d0026416407c90d8841b081485890f900260adc8c790d88347068c33284a729550816858863b1f5a07ae009961d2345074e11582a306d207b20d7cfed07cd067614d974e80a7456c0294131a852006430b91fb0be6195429d81dd0cca4ec484092ab0419044e24584c88223186c8e8916281d73e7c1378f9681b31994308895924fd02966b9800716e5028e2cd879d0149019e39787ac80b3016473b40659e2e3db426c8f7280a73bac34880d480a35ffc79240138026014c116805300a23a44029801300a244ac0328fad2362172c2894065a34a00c616490f8805719c4240401380260dd40154013a11244a400990f904fa0144002800718de0ad404f86cb002600140039089225243e413e8c6f056a014c89582c7059244647d68065207100ae00990f900a2014c748912b058e0b2488c8fed1f59004e844805100a6004c018861b00560c340629208805744a4028803101d63dd41448053046a3bfc1088005000e31bc187959900563eb2018c053046e448c1088051225244ac32e86cf014600c4186831300cd028e0298237224644a489586cf0cba08440288005000e35bc0518f750512415c8128c6f08da10ac187896481470a4c09780d88027014c0288e9104aa004a033c0d900bb0a247ba4013a256014c0288005000e44a402e80670d9e1ad48918c3f21da561c00994fc80cf00140038c3a80bb014c895805d044604c418d4051a2523a8c74f80530146014403390f90daa448c11881ae80cf01440298255045623e418d4051814643648948053211209c402890f9055a1b54891823b000a001c6378c0d043e3bfc9ae83712d65014684480a32252014c0338211046e08d48918eff0d9e44ac088830d062601447ba802b1f5a129c8f04111a112019c86c912904e200140038c6f061e08ba051c053022208b405140658226) (ReplayFast.packedGroup 6 0x89e0a6822682db00d402d837f19e22c6c0b68cec859700d4164c05b19c900d611182c906fe016c0cd876d072e06a405b82fd01fe035400383d1108e212419d8339065a0cdc4378f8d1e363da479f85ef232e00d4471857711020b2c1e080770f710b2e00384b316410b261bf836f000e4c4459642c381f620ba07ec00716b22d5c5ad88751a0d037e06f817f016613bc07e42578b2210b211ad6b71775016e25e805a843b01b4591421b83822b2a0f3cb79000e35e20e9cb63000e35820afcbdd000e2b6a08ac33b18c1030603b852d07fd016e2c280c10a7256a402d8327095e12e46718ced19ce043617a86b70219016e19380c100b6161429c85af038e158425784b906fe04541e08309000e079c5854115800e10645a3405b822a1db40608d4f03520db425784b906fe016c031832709720db43b68d4f035204ac0b080b3000e0dfc21a8077043a0d94674412b800e32ba02dc3a100b62c6c10d832702562d34bf58b188257057c44e8775124e2c4a02dc05b16722d1c5bb883f19760bf429688b0822b030408a814b097212bc003806306da33cc003875904690456257812b06fe045451d8a4b0946291208ac4b9018212bc095837f022a0db40e98b3f169a0f7458c41d386fe1d640af81d309462c320e9d255032a2cca08ac4af06fe045459c415f965e2d0c57b8b0e82570dfc59e8a4916c60f245be40c1895e074c54780c1056e074c060812b2b06057c762814d09720dfc98491bd0ff24abc12b8d8717ea0574961425786fe095a0e9c0c103a60ade1f091dc83a70304095958302be0dfc76281d3056e00041cd96b7149d0ade060815f0256074c762958306fe02341258a5683a70e4c0e98ec506fe023468d41d39d8a0534ac184b906fe02341c881a90166064c3fc87fb27421f7469991e701fa037c5f3412b81820e4c095815f0182074c6d88daf15621d6415b91dd038636ac5fa817f20560e4463e42b782be04ac0e98ab10972361c03b80c106fe3b140a682b717ea070c1c882c2856f05fc0ae835a83a704ac0af80c109720adc54791dd03860b241c8930903a63024655842724225a320e9c1d31a610b266c88c071b8a372c0bf815d2a8d0ade0958a8f02be030409584b91d8a05341bf8391056e0b0e7e38f4128ba3b7403b8d911b1606840f088e6856f070c12bd309237a1fd48c8968d179104ae060839302be095c543815f04ae030409591dd038612e41c88d1b19ee345c5e08c750c620b0a095cec506fe346c0a6857b0256347212bc0c109720adc541841b059247740e1839105962b0452c825714ed0b2e54887591106293a164c4b901820adc541837f1d8a05345498721017a3a6455f42b7818212e4165949f05923b148ee81c3056e492c8f38c0b10c64e843fb88d705ca0e445d242b7a3ba070c6028c030eb20ada164c07708360dfc16487f910fa46f42a894dc859712e467e83911a02340c359875920ce31c2164c14d2711057e0af8b28852718d4767415f81820e4c06083eb02be28e425c8b212b06527c56d8ad71036479c9d088d70dc20e44564415f81820fac25c8385052629140af8a4085270dfc1498b21164e18c49258ca115b90a4e29781c323ba3b142bc829316be0b2c5b242938526492c596429390ea2dda060c4af064e0304149813e843b001c1bf821c85270304003829300c640646734293883a030210ec397207631bc0a283010e1d03061fd84b901822ccc5978a3b16762ce416491e700ee492c4358b3f0f7a4f1ca258b0c818308740e391dd07f6161425c80c1148a0c64523830b14822a240ae86310526412c3908c97149503060e380c1169202945b08ad900ee0c24583940909522dea060d38d0a0e0dfc1a7900707360e3421880c116bd0e365a38acf16861e9cb84434f86fe046c184838d0cde0d3a10ec3c70a62161425c837f08062914523830b148218c420d8fb310920872201c3c707f60dfc59484b9078214c42c28403278e5c0420ccb5f19760584016915c880712e420183c0878f12e41e38a45148e0c2c5208a890c62164420d84cb29fe28dc2b0815f82be292a1e3c3fb09720dfc1f58b2908064f1c212802d08620f1c5af8b67197621142c8841b0996125a201c11b0806492c1c6440396be2d9439084f687f712bc1fd42c9965e28ec59d8b3316720b2456643fb87f633bc1bf83fb080633c404684a50131100e25c8b2f14762cec599901916710fee0038b29000e28e41bf852f07f601dc08d83ffae1213dc318919510910fee00383eb89722c721eec30903cd0f2e3558f528783001c58e43bf8b2a2ce204bc09716750ece0b08364871b001c5a68b7b14962d945bb91e710d6213cb84438596ea2de45be8b4b1492492c5b1436f800e2caa07cc57901f10d9e3cb87990eb21cac65f4097967e1d6435c809711f6498c2a3942086630cc454043658a460534941819286c714c4bf642718de609c2116cacd0a8a08b21b0c523029a05ca1adc523237a0534941434f95ba2b4c0348ace82db001c2c0816c86672f540038ad4864f044c540431994a2001c518430d979e001c567430b952a001c51e42d3829a0b4c7e242eb8a564c1a172c4270f621b820e9d30905ca2a3c0fe8903266624143fe842703a62fd2172cba114e60f2c64c407d8afa55dc03e88890a9e24043bd42d99afa35ac6a48d611c32))) (q (ReplayFast.packedGroup 6 0x584392818a805b086c01a805b005a161c3b1839701f6044608a94d70e164a1c3c240fb805a0e4c0e3876d072e06a41c9816d006a016c1bf93c702222cec4a28a3b161a058459c80fb0d72052459984b32de62cba0a4c57709961a1c1808161016e14bc2c8845918725b9c436887110ee21bc24b92af1046235424a944b2b62605c146828f0db601c40a4923682230e5c02d80d507260c9c0b683930eda0e5c08881a881f71d8c2c38597099e14c49b780fb297e1a8ca0381ab0cd1063e34b83d0827f14c438b82c2805b044c0c7802d07c22b32016c035094a045429c816d00b6560c59e911716721a0c51d86b9066a04fc597807707f23c0c0168089049e440a09fca3b0c9e114c57181a5063604fa0c7c113078600d408a816d06fe2cac1938623164e0c2434187232e11044e0898acb006a560c58d41139656044c08d805b06fe07acb84416f9022272a09fc0751ded03e62bf80b9035d03660bf818e812705fc231407d8d6a450201ac07d06ee00d203ec093000e33cc01a807d246a05bc096819701b2024c003805b06fe0db41cb84a5077a08dc637813f01f202e47bb869902fe0cac3fa919125c903e607c8d0682df036401a816f00f906be3439486832f036403e85870471036601a807d01260364003805b06fe0e5c2528c6f11fe0db424d8197000e07846744197800e2a5c6838d3d198a01dc1d940d9812600d403e84b311fe001c02d837f06da0e5c2528c6f021e126c0af8ce9064e001c0a681930ff621cc06c823b198d036600384592dce33b203ec093000e01f42528d6d0126001c03e8d7700b6356406c84b7097e358c9fb8d4a81b3024c003807d006a016c6ac837f154202d41b6823b19a101f604980d900fa001c0cb84a5066635ac9548cc8832f024c06c807d06fe001c11b823481f3001c6628bd1075a5ada03ec0d90126016c1bf8227096e12fc0e091dd000e065c03e8d5b1a8235ac27a8d6680fb065c003814d01f21d641168683035e01f447d8cc303fe34fa116c5230996164c0038cbb093e35146ae872b02c2503437c4197800e354c69e8d57032e3532113c05b01261a6c003837f044e12946838d6b151211ec6b3422781b2024c1bf8227045a001c05a8a80845b0534003819304661ffc0b08907199e06bc65d4227812607d600382c883cb333444787ff029a001c1bf8331032503661b68034815737340a88dda812700d40559235012604dc09688ff06da0e5c1de83a103ca161c2cb8ea91efa4404141826922621dfc86f40ab8156036401a809306fe2cf459c822d00b608c20d1c6a50dfa413a06cc37f006a0db406c413fae2a04fa05ec3f900f202f209fd4d303ea2142081c51f0205024e58d8093064d044605b82fd14d5024e01a809302da1db402d839701aa06a405b82fd1ec60de418e40bd8a5a1fcc21b40ab84262cfa049cb2d1636024c1bf9255006a016c1bf836d162e068c65d40938eb22caa01ac1110726044401a813f012612fc055837f07225f4c7628cff18fa0534abb8889120202f42a995711a6d04fe02d80ab1a1900d60558035151d0446049813f01570dfc04980ab072e1db40d48393006a016c088815f023a12fc05c81e1829a001c3078ce282bf001c672411187260c9a05ec3f9021102ae1bf809300b6044405580bd07225f4c7628d3b1a22320434482708213053437c917929bd02f60558109012502ae088837f01565f4c762887500b6024c08880ab06fe0e440d497d31d8a12fc68780b9029a183c68040ab86fe024c05580bd023b129403640bd829a02f2055c7210222024c003805b1aae04746b591dd097e12dc0e08d491aea074c055815e823b024c088805b000e355c003814d096e12fc0e990171a91044601a8a93006a04441bf8875006a2a42088c4a5151103f620d917c81f30b646ba40ab82ba39b2049cb29006a016c1bf80fd01260e4c5958a39097e5f4c59683c30d721bcc29080f9242e23ec4829263111a136cb6a881e812702ac07e805b012647740e384b7097e044459883bf16722cccb198b2e82230dfc08840ab81fa0dfc0558b1b165a161c11c8acb074e1c7a055c0ab167903f601a80fd23ba07040e1822681fb016c08e80f901260f0c1c886b9038600d402d837f01fa12fc0f08b2d0de6485c482888d24c22c720f0c87516b503f602d80d5146a025eafa8f2e812704743b6803500b60dfc07e8093012e2cb425b84bf0e4221d45a2853f16b9024e0498a3a81fb03f4598411d823a0e4c595411d806a05b40f083970352016c11384bf096e14bc08e8b6d16ee2d345b28577100e1a1cb60411d897e12dc58d811d0235089e0898a3a83c30dbc59e4035806a0adc01a82e500b6089c07f839101aa343405a8f2f059600d4172805b044e0e4468683c308ba07840e1930913f50b961138b288597089c01a83931a6d089e01a839305960b9405a806d006a016c07f839101aa089a165c0351d8a0c64172803501fe016c1c88b7d01aa2c2437982ca863300d476282e5006a15dc1e180ff00b60dfc1c880d506321d643798779120a223493082cb08ba0682165c05b016e0b2a18cc0ff01aa06a405b86a50dfa3e2a172c035072605b402d8d0700b60dfc0468d0e85971a247c68f8b0ba61e0a06cc0d9165505b602d8b1e806b05b41cb80350596129404c8c6f016e016c07f80d51636) (q (ReplayFast.packedGroup 6 0x46c1bf808d1d8a0e44813811d022a0ed40dc903f0572407208ec52926ca0574162943682370dfc0468ec50a520e441f183d7037e052408a936502ba50dc16282d1218d0456ba088a521a62f1c5df83450b124f645de4109872200b408a846d0d121a940848d28822b00b41bf8d291a56342434282711d8a00b46958d29068a33ec318868507220ba46ec956b2dbe412c1f1910882130ba46ec4035872200d423680d5021229b405a8f2f07c60f5c7b18f7d02920ae47ab4113805a31e2084c035021234dc54780b9005a0dfc695914f114a1fdc43793830aa2265a084c03502122a440168a8b2e82434c4524109817211b41c880d51e5e0f8c75a40f98a66101a02dc589027500d61c8803500b631fc63d839114da0e4463e839101f24544453837f011a3b141a28589014631c207cc391005a0dfc651808d1d8a0d14641952d06d2319a051c07711364e8495780f880b700d40848a8d1a66016c69880938b0202cc1bf80a32e823b1445288a7068a16240494109821200d2087c4e3114a1fdc9268f3a82130424548837f0d0a043c27188a5249a1ddc54786f31d8a0d142c493d91505043e0168a8a82130c043c840f9a9223eba06cc02d1a59024e3fb93a1255e53ec0c98cfd0aa60514a64405b805a34a201ac39107c2343c35280d518e63a948398aa8805b00b41bb80f8805b03e41c980f9005a024cbe98ec5038a00d4ac1805b06fe0e44087811301b2042406c86a5022903665d080d90341045605c82d28227043c07c8391005a024c02d803506fe1a94be98ec5097e560c0b68113022a300c06c8d8c822b1bccc148bc68227071423e410f80b6343407c802d01265f4c76280352b06016c1bf81251a1d024e01a80f900b6165c04985870ec60e541f08897022616bc08585012bd65fea084c6890d0e371206fc3f91b19024e07c82b701f200b476280352b06016c1bf839101be04240a68093022a080c30780b91499024e0bf810f01b2053404991bd0ff212cc44486f901ba2a940468aa28213037c01680f91d8a00d4ac1837f02122f1c08a820327ee294a08ac0df00b600b407c839101aa1a9401a9583178e04540d080b92e1d0456016803501f2560c7628bc701be016c1c880d50d4a001c1bf83e308ba5aac05c8a5701462952084c02d01f2042476240df81f200b4762805b006a560c1bf811501be12cc08e40df81f200b4762805b07220dfc01a9583023604540bf91bd0fea464406f816e823b05fc087814d012646f43fc88890df2037455292f31555037e0bf91bd0ff2222406f8aab25ea2ab206fc17f01be02cc6cb917b1b29046e6ce808d1b3504565f6808d17dd04460038bd906662f4c9fb830c81f300b400380f9022a33bc1cb80350ec6161c02d8110822b045401684a5036d04560168109023603e4016811d027e129408a8332827f001c5ed8cb500d9047608d80f9005a001c01a805b09ae047429c872f222e04fc938811517b21a6439e9134827f12fc08d411d9ae6079c25f84b7054d04560e0811482370c9c08e811b027e016c016869b06fe11ea09fc14b00590476031802c81f300b439f811d005a03e4084c37f049503e639f802d023a00b400380f9177612fc01a92fb038212dc016800700b60dfc0ad876d0b0e1d8c1cb9225021606a4284970324da1e1423586e90a0605f409f80b902121a1c50d8ce28213001c24f8108827f001c6628d4d027e34f20adc15f02b6062c34182708317001c0e993f71a91056e0038d75197635746a286f3027f0534392816104ad03e60168007177600b4003803500b60dfc0ad876d072e4f1c0d4849b01f208ec53d40f9831600b41bf80f9096604fa07cc15b006a4f1c0c5805b005a1db41cb81a9093600d43b185870af60dfc0a681e503261ba43fd878510e619dca8d832b0ff24abc003814d296232ec663845901f1056e39f815a831700b4003803500b60dfc0f286f31aae0e5c9e381a9198a126c11d416f972e322cb468a6e82db135c003845d034203645c9415b89ae00b4003805b0d26079209fc0070406338a092c6f330522efa08dc1f50059044e3b68395035100b60b6803500b6165c016811323ba046c3b68587246a1d8c1c9938d072e042ca1a850103521aacaf58125096e04fc343815b02de03f45b4975f013105be599975f16c103f61fc857701f9056e597975f169104fe29e8b728237016c08d83910346044e0b6803500b6056c3b6876307260e5c0d48113097e27e409f816f16722cec35c8b2f0d0e14bc2bb863107f212dc4558b3282df00d40ad858702261d8c1cb876d035205b42cb812d026e2c9c34382ff02de1aac04a910d22d20bfc19b801a82df0dfc0c7415b8226071408dcb1b165600b40cf805b06fe085408d4149abd2075a089c02d033e0f840e3402d806a00b40898149096e0e5c085876d035205b402d970308fa2c9a0a4c02d02264e3428080350ec60e5c2cb8587021657ac1c9805b0eda04940d44115896e12fc01a81150e5e461c2ae8c6b0f3d044e089802d00b614e401a911702da2cac9eb8b26822700b48ee816d006a044c25f814915aa2b6c56c8ad728aa2b3a0a4c4bf23ba560c7a6814916762cf435c8b3928aa2cba0a4c4b70292056c5b48b49014a08145b0415b896e05240ad8b5d16ce1eec5a2415b82de1c94585414996f22dd40ad8b4a81f7) (ReplayFast.packedGroup 6 0x1d0cb688553268a338c98a815b828a04e68e1806c80cf15d4033842b006a0e4c09c8cf327ba0edc1bc814680cf00d43858393072e31bc671813919da33cc17484e329ae019c45486ab08bd04e601a839319da138c451926306da04569208cae81b3254c00389fe814b587c12c95d3036204e2049cadd000e2f7a00dc263003622dc3618de32bd9006e00d827b1bbd015e2b984e310b2036201ac02d00ae34b402b8035005a34bc02b80a500ae00b469483910126015c0168b2518f213b45e240a5805a02b408a40938126015c052802d166e083411e40a5805a015c056809380ae00b469483910b3a1d6402b802d06fe2c9463c85810d0a024c545830111ce11ec8158dd9028a0534684817d1d8a1624267968717e1024e016839118f207f447d9263248232e4bd28d1506ee520c69540578126015c0a580571655024e02b8d33006a0ddc02b8d3b1a6e2cac2d288a9266622943fb88a324c60e4463f837f0d6a0ba43a196d10aa6340498a832b1d8a0d146874057814a015c046c063164d015e052808d0eb2015c2b9837f07222c9c63d84e30a52229409f87f7249a434c3748c431a16024c546815b28762f1a0adc16b076206fc0ad4093872231ec1bf80b30126064c1948d3082b706ecb0f8858814b015c1b680a481b345cc62140a5811a08343ac857306fe02941c8816901b248b434286830de631cc76283450b124f6463840a58eb215cc1bf8cef01b248b434186f3013233941a2858927b2338a046c08d006a34d2046c035042600d40b6808d02b60dfc052415b806a33ca046c16d06fe056c5968d391902138c452808d21a63b1468883450b124f64681415b86fe2cfc6bd8c6f09c6229404690d31ada056c6ac416d872233ca0adc3450b124f646a5405780ae056c00389231615056e01a821300af00d402b816d07220dfc052815b11da32ea0adc3910ae60dfc0ad8b0b0ba22be20adc39111da056c62e416fa512138a052c573165a34d4640868509c622943fb924d21a61dec3bb8d11014a4d120b6c03502d904260bf914d114a1fdc8de8109099905b667988ed195d04260a297c9138d0296374832880af00d402b80a51a6232ec59389d9006a275422d8d34814b0e442b9837f014a1d640b4816d021231720b6c7590a520e442b9837f0e5621d4762816d0d0a310ca78890482db15cc1bf80d925961a0c638834518e505a65948c7d02b7138c8b981fc814b0e446608d39165a3204392930d09c64b2c76288a51a06434c1a28d1080af32bc01a8057014a35dc5018a0108b62ce202bccf30e561d642b9837f19de2c6c4438099259603646718683068a339201ac035000e045402b8035000e0dfc59585730a52499c457884f26420de45704057806a001c02b8b2882773f5c88184d9221500d609d8377006904fe2b9924e827704ec02b836d19dd04ee0168ceb027e04ec397815b0e2214d43aa415b96360526657955319d1051e6578c1d27a6338a09fc13b06fe1d4c19c833b163632bc67884e3238e22940a68ced10de493467497c909d233941fb82f68277015c6774115805a2c9202bc115005a015c0038b24822b1cfc01a8057005a33aa02bc11500ae0dba08ac73f006a33c402bd741115e213c02b837f25aa001c58593212c59015e39f803516361cfc01a80572e82228c8c8873f005a072c5dd86af29162a0202bc73f006a2c6c39f80350b360dfc0468ce900ae32bc0b5862d0e760dac2678573183a15543f6853319c5015e39f8035022a31bc27188a7255e226c451883506fe023467489b9137a163c1a58725244653aca258161239a1ba4311806b0052051c0a48a8102b607bc187825103f208941a9839b2a0a20c409d854d0302125c02b87b2827707bc187825109c6229492687f70ae60dfc09f813b2b56261a0adc34b2e75052627188a7255e47340a2889b2af6338c29995a70a820fdc4e68ce4827f15cc1bf813f037a142428b85b30f4104fe1bf856906a904ee3fb8199015207bc1878251055e04ec0b482530a1219cc0de413b8ad2062491d86cb2d0904962b880b71ddd045613180350731016e3ae805a821f067cbf0407b8b02043a01ac03500f60e4457c407b806a2cac03d8035022a2b2a08ec533248d04565938685165200b459285730b1e24f44a0837f2e82036445188a5114e152c2a7875b0eba21bc926889b255e1ddc37986f11d8a045451c805b037e3d345854115805a2c9418096e71ae22c7c089c345163901ee01a8b2b006a00b45928b292e82228c8c8883506d22c2c1d4822507a60b04b3c405bac4e53acb83944b239a125c312802900ae40dc03d40358722016c01a8115022631f41c884e3114e31fc1bf808d1d8a2e4c0df949d1e9a4a74bf68c5c8227016c08941158722016c01a8c7d0722044c294815d286e138c454933326ca31ec16e80e9058a31d4b6884b518e1044e1c8811282131a1406cd4cd2e81016e02d80d907c204241ea83b521d6300a084c391021205241ef833b06720cdc08a40d987c203641bf8de91d8a51fc084c39102920f7c084411b90b2413a084c39106760ce419b8deb1e3a1a94247978e80b700d402d8108822b37ac78e8ec5082e37ba02dc1150b020e441bf8d310d0a0ba42718dd9114a1a943fb924d0ef61ddc2a98757268a1ba498a81451d8a4a5402d85070d4219943cf411587be))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee02d814b00b6001c637831500f503ce6bb8c3f05f643e203dc59f006a0e1c0039119000a43e481c82f902320b147d64071870e001c0fe966f1875019e6168cbf20c22a4202dc057076a000402d8d3300ce016c1ba83691976138c45392af303230a2033c05b06ee019c1b4837500ae32ec0b0852909c6229c44d92af02f201ac546826319760ed40df8109087234c44ed89d7185253ac90581f301e5019e02d8a8d00b60da465d8375006a0c841c38c2905c60e7a02dc057076a000402d837700ce03fc2ba859f06ea0da429484e31146229445388af10de226c95787df02260584c0c817902ea4b4c2708c59132626344c7814500da3114a758725244614ccad3862b0c4a1ba4bf68541189203e42ad83f7016a11dc23c888107de1b542388c4d0dc6036ca86966a80cf0dd41b4805b06ee00d4ad088a50c82019c61592f500da01c417a839e80e35684452864125ea229c957889b10de25ec608944b2a5a473491194eb00e2307c0c886f10dd6189490684011841019ead088a7255e15d403d405b86ea015c02d811d0aea0ddc1b48067151d047627188a7255e226c2ba837506ee05b40f0962729624734911970700da0514374897d12fe047460f41e186ea0da41bb816d03c230420b6c3b5037e0ddc1b4837508720c440b68c2b03af0bbc9c2416d86ee05b2033c06714f1016e1ba837709c6229c957889b114a49344518057076a00042ba858f03ae0da454781e514b629a4606891d123e488cb5f86f10dd6152c02d41e5ac4e29e20ebc37709c6229c44d88a500ae0ed40008035037e0da421c81d703c230346168c112a76434c0b087252e0e01b461092ff183d078627188a7113615d45c69627261654740a2814d134a26a465886e900da047608e920a83af30ac63e8cbd213e34da0dccc1f18563044a5891cd2e96309202bc59f00ad06c62338464835f147c9b341ab888e469a0d1cec50665066601a92d6832f00d41a44193891a25720c7c02d2501062e29691b2830309dc48b416f890a534a09fc13f1a71044e6708f4f183501eec0c8f4f1979019eb138a5c80af015c1bb8369197634d427188a70e56163c0b085291146498c1d587950a961f841f689d508b634c202bc05700ce01ec08983690315044e1b48375030101ee03d83771a7101ee1bb816e80cf015c2ba836900f6169445188a70226019a03dc37709c6228c03d8d388317138c453806791364abc6609707239a52c40338d028303138c45192630d6a1d0c3af87610eae154c2ba8721219649044549333114a19043fb803514b625dc4ba82f5257a5b4477686250c5619dc44c930510a63b1437c87372f8d05be27188a324c649040b6c369197904fe6609627185d044e931872127fa432c1ba834d130a5e9406d8f49184501ee9319241197a2614bd280db1e923462033c14523863b1202bc0571a6601ec02bc05700ce0dd41778c2c80cf015c033811305ea2a4a089c3690a520bbc17a93c306ea296a033c2e106d200d40df83e706ea0e6c177811300ce30ba089c16f1225015e02b8d3300ae01ee69a852906d201ea084c31106260c8203dd3c31975015e02b807b18fe042427188a92666229c957857506ee0dd40898dcb158e3d3c62d4113952234dc6168633257904260df8311204d01ee01a807b06ee138c45493331146498c0898a9306ea15d409f800508f601ac0448dd501c2042209fc4e3115e1f7c69c8c2f171a01d47fb41138d6a518ca0d8a8f1a1a0dd461592bd2bbe18d468c84ad19fd042668884ad1a3901ee02b8375037e0da4813831106423172033c6b506cd015e02b82e900f606fc03382e7157d019e02b82e900f606fc01a8387000a138c03588a7255e0da465d944b00ce34c203dc05705d234cc01a83872071015e01a837700ae0da465d839f070e37146e48a29144e116a02bc37700ae14a403d84e3152222a408993331a6e34ec95e80e10d6a18c468d93ff1a0212b4687406780ce04fc2ba807b021104fe69984e3114a1fdc29483872d16434c09f86e9151a02cc0c983291a1501ee27188a5249a01ec0fe8a92822715d40598eee821353a469d4067997629e403d8cbe80af0dd401a836900ae06fc271903911460e1c41a8c2d304234ea02bc1bf006a32ec1318cbf19820e1c02b86850d6a22dcaf49124806b00b40338b25005a019c01a83930159019e01a839300ce001c0848425072e06041bf83cd109a4a240c5816d0446149cbcf8571163e26cc089418ba2ae001c591416d806a0ce49b441098212019c1b682230a4e001c5658b2702ba57ca084c109006a0e5c0338181000e0dfc1d283cd02da062c5949369028a0db4003818f1d5e2c2a0c7c007163214a4416418b800e0e941e6861516590606003965e82db2134944916680cf00d41c98067163505a61f7847482134f1c01a406780ce15d401a8393072e31bc1bf810917760c9c0bf80b32bde138a084c0670aea00d41c9839718de0dfc5dd817f0212150c672410988da019c01a8393177615d4016837f039604243574067806a0e4c27188a92666229c44d816919e633b4033839718de0ba40be816d19c505f66778ced2e0e5b4465786ab2d1105b6957803502da01b419c91c282db00d43b183932962481c657416980ce00d41c9839718de0dfc27188a3114a22a493187f7266633b467786b505d2) (ReplayFast.packedGroup 6 0xddc547836901ba14bc546887b14f10376033805701ba0ddc69c813900ce015c0ad80dd06d20e540be4199838650d44c88edc82fb01d469a8cc1060e18cca2587ef0f7a1f7447a95090dd21e1c34e95ff1a21056e06e858706ee0da41088ac514fe2b040b0852f2abe18cc0ad8a5903865f0c8ee9435089e3b144c88aa700f2379cc088ab3095e2aba0add69723b2022c0a2903b1d8904e61bb836902722ca45938b0b0a5e21ea09cc06700ae2cb406ec58706ee0da410880012ffa60540c783d9286a0cfca234057840a0ddc1b48067072a03740be82030e42015c0fe8075004e15d409c815a80af080c0f58057151505f60338395040a03741bb8369033201d40f280270aea04e40be41e59b82337ca2f8dbe83332aec0ff8ac481bb0ddc1b4821110be00043b197fd2bf260541ec8199006607948008ed3204241dc7a396c30c663e3c5fe80dd157108161b48204842b14a42978b70840b2c9451c8b0b0a524fa4c0c414184220502101cd39197a34ac01385750b4e2f220ffcac12abe57f20adc15b178d07ae5458a9314f25714527415b8a4e18cc9c585a880cf08440ff820502b60f948ee8ec504060da40f595831a76148c0334203840a07fc0ad83e523ba3b141b483770436560c112814d00ea08540b881610fd24fd441a98211a71056e1bb83690406056c1088d371a7614bc0334227829a0a52101c3690405053e016814e8407056c0ff822504060f6cb5e4203805a0f9c0e18203197a3304a308ba684071d241088202844b29e454981c9151d056e1b481ff2b0608140ad81eb95222f2c65f817f075208b20adc1ff040a560c2cb821104363b14267853123ba5ab41ed822702fe08940ad822d03d632ea116d3e3100a4abcc0b84f1106d056e53c815b1519089e5e48a4f174e5a845e3422582fe16ec1d48cbd01ba14bc03a917084370854ac9943317910856aae8cbc840b0ddc0ff820506d20832102d58306d20812106cb2916562cb40e48b0a840b2ca451c8b0b164e2b2c39291f4829f0ec40a741ff840a0ddc1b481fe840b044c1068371040908360898369165228e45958b0b30324ac4ba0420594722cac585852930324ac4adb420385da07ec10141f983f2429a101d0a3118a458c89790bd21fe0b547d141ff951607f66948cb92d4234aa0fcc8c522c644bc863910f05aa3e920fac1c507cd07ae177910083cf2fa403c8b8e83cb0bb41778ab683c33b7ca0d41c9b0420eac95a890f2841065e993882882fb2ee4a898a5882f314bc8304175a1fa375a0b6d04b07ca44220adc3a903f65dc207ac0f520b504e6294815d0b410456294815d2d9e4532089c11306ee34dc0138bcb0b4a228c8c881148227009c09c837717925d04453889b06d22e9c5e38527004e2584089413989c604e41b4815b11524ccc451919126ca50e486293bd1975056e27188a323224ef4659413f827e34d20a4d3eb1dbe56820a0c6372e3104e609c83770282051e294815d195905060138139006616245e48bc709c6229c0518bbd241a0da45d3411582fe0da408a4139827200cc2d288a7113605046998369197e4834b838d00828304e42d288a7113600cc1b48141151a29e490697071505050601385750b3e12ec0a387ed0281051e01385750b3e32c467e962702830dd4400413986ee009c5e4936506d241fa08ec1c91e5d046663495431955023e0478ec50a3a009c2ba9267114a19041bb814d1796009c97b8bc8822b4b3c65f40338066023eaa88ec480673b140139157114e4abc019814d06ee2f2493291cd17964f6c5d34033822a0ddc7628119011e34d44f689f1023a10ac8ab88a7255e229432087f7114646440bf851d029a18a40ae94392f8e1be48e68b8d0065047669a8ec522ae229c681863126f1023ea1d811480671bb40b997dd011e5db401987bf10561ea419181408233455c4518d391d6e34c208ac377004e2f340138bc9178e1c8401385752196044e1ba8b8082134e3cb4440f99ca238c47b340f38756559a02dc0071839009e013805b000e03cc07c8caf19de14a427181610e4a488c45188a7238e553c374883511364abc0a2806d29d6512c311806b02120c7c1a88353262e07e460e81ef19da0944b8382e1061e338c540920d05ae43dc6724109adfa065a07cc0f900b603cc0038cef19e615d4676972306d6307207cc05b0b3e18ba079c02700b603cc1b68007195e33b427188a324c64904679807b134233a433b814d29ae1aac27188a92666001c1bc91c7182632ec17786dc81e7016c003836d19da33c402d84e311524ccc07983790e22001c6578575028e307494882ef2a263394193941b096a1adc67340f3800e0522038c00729623312013c00700b633b403880f901e6001c02d8c6f004e0ba427188a92666229c957889b000e33bc0be8caf19c652c40ad91cc804f0dac01340f9800e016c676805b000e138c4519263004e33cc1b5811480e300d42cf805b000e31bc0388005207204cc0e840f386f2009a038c007070e33c2013c071004e001c02d857519da32bc0b094e92a9e33cc674807b8ec60662038c05b004e001c2ba8ced183a0db46778b8d0fda05140a6813919c5009e003805b19e2016c18a852900f6001c6378035070e56dc452924d00e203cc1db859f006a138c45392af000e31bc2948387025605840bc806b004d)) (q (ReplayFast.packedGroup 6 0x1dc0b08999095e2532051c06f07e20044011801f0032028c99284af0966055c4a7894d1f822522051c37700de0fc406c93f30a52453445392af2ab624ec11689490a76028a116c011004601dc9618ecb02b2134c0ab40a3895a028a112c28720f1088e000820d07aa080a10dc5d50b8e00d43538202842b0974106c03503fd075e0eb8680840b1a84b6542038baa007c12e81a083ff38341588056835307fc84c90c704ea44320d0c2b31e62015a08cc8492721028e32794c680af2be40038c6f06ee2be40038c6f0342015c0518ca3004e00cc2ba8ba1035201ec29481188147015c05181a100ae080c6338af9000e31bc5ce817f0e4a20dc5d1420395f2080c0138c771725080e57c80270b4a228c931800718de00cc0d08b91035201ecb338c6c8353001c0898c6e80af2be463e81a118ba015c0d482032a9a23aa101c1a927e2015a0d0caf9000e414209cc5292ed64f92051caf9004e31e202bc20300ae081463797d314d9015e0518057034204e40e18b95173e2b240d4876d09721a94648935a80af04e402b80a32b062e4a051c20518dd015e09c8057174a4d2c10640578272015c5cf81a9269659746374057827206a42c180570146243cb008ba50386083663780071611015e0d4820d00ae03fc06a876d0d4a2c249248c9480af18c402b81a8841b06a42c184af2032327439080a3121e497a09cc20518de0da41028c6f0b062be462e83a9027108160038af884073b146378007160107fe84c8267050243920fed79103fa425413a906c83fb09b414390e480b7016c57041fb9aa2001c5a941f9800e2d3a0f9c22319dd07ae003802719d5079e1338f1309b23d420f2c27f04e63f3426c90be83af24b41338dec83ab075413c8287204507567f782811ff50726145910c837313cc8ff8e4e833339c47274197a33a0d1a0beced92ba63be2028d7ff2bee01420bcc685060235c20b6cfff209e0a24797416985de2c520b1c6410fee5f1c4a886f882b705fca5b957c82a718d4c0840df81be36720a0c5e903a904feab098068273058ca838ed7100a0d8c76240ed8c6a3642064cec71d66136471a408b83f6595441397b280af1ad4846400186ea0ddc0004009970e2e1432d87f117110006004805700025f4c7628ae1029a12fc25e8c1f184260b45c09583096e30bc80b8c2280cf33546d18d9b1b0236540b0872b0c6a603a004c05700025f4c762831106d200240338cbd029a058425e84bf1a1a0a5467f406786d20714016831100ce07d49c684bf0736113c0a0808b029a3b5c06483411f8503262c384b700de07149c6844f0a12141c282802d062207d41cd84bf097a1e1c8b587890eae1d9406481b50d9244bc08b86212d46456a064c521178e079c57f8bbc8117063c1a0814d1f85019e1b48067011632ec6608887197d022e0a6872502c2524c8bf8d3280cf0da40e2802d0622560c25f83e70736050476b8bcb25de2e9a004d7d31d8a07145948b0b0e4a058425e84bf096e2c7c58e84ff164100061bb8009184e00246958001001234bc69487210c6614bc3a588e924c60da49208cb880130ddc0458c2b00ce00241bb808b0b4a229c95780330b1630a49ec83690371022e0338001004e022c1b48d391792526465e408b80ce000401383690aea04fcaf087211146432c8c88bc722aa32ea000c067019200cc762800900020e6c9ed885f1972022c5e240c980f60022033cae1164a015c03380c906e22cb45938b29042a1c84319874b11d223cc93192892bae2c7c2588b211d7a432a064cae11616015c1888b2703f60bbc0fc406780124f6cc0a97fd00ae0c445708b0b03ae2c9a004c0670226309c03381131a5a0024033811306d20ddc6958d2f039232e2004c0670226309c03381131a5a019c1bb81131a56015c01a80ed037e0da403381130622273c4e98cb924161c949868009001607cc0648ec502a60aac4628f1e81db019c089836906ee34ac65c9777178903760898d2c80cf2cac5928ae106d20ddc106837716520da45858035128624fc02b831100ce06fc1da80ed001607cc064977a80cf2b2c0cb974080af0dd4033805706d23042033c37500ce04e406e805714ba056c6178377185614bc0b68ec50a6240ecbe1814502d105b60ad8c2f02c24b4c3f49263248230a20b4cb81075a47620adc85f00023e445c0839b1842102c6144139869603740338057185a04e4617816106ee30ac96e8ec50a62160cbf6890f069a508209cc37700ae019c06e9583170205fc52e816318564b7476280af07ee30a42c1853102c656ccbf68c1f100a12ccb468c2281bb0dd406e406786ea019c02b813915c20da41bb8c19182e296c65d852f0b4a009c01988a716fe162c95780a326c25d2c60a413980ce015c06e8a5d184e0584019857509c2471c0a291c3183d037602b8ae080cf015c033811306ea309a033c05706ea0da41bb8a33126e2bcc5768aef15be2bc410a97410ae60584392953b1146229481690b927a254b4762886f0de21bac311883d0c4a01acaee8533298e2b9c1fb868302d1015e1bb836902da32f40338057027203740ad807502f205b42c3819906ee2f220bcc3ad22aa3b5c4028ec5255e4ebc81d416d82b6019c02b80dd06ee0da410887210a5e05e465d83070c6647d40b693350cb214dc25997c3175d05e606e817902b7) (q (ReplayFast.packedGroup 6 0x39e49988e2481eb1dc407a82691f1a0fa47c040f5a1d23f4426c90e081e3105481f40d99f0a424c13790e281ab0a84115959c81a30044ab586a10bae19943b4405d80ba422479f828b21290176068805d2251034614380d081a73ffc136901c81a30a147c540cfac7e342c3428d0e816f001c49f40a381a20682047c1df03b65a8cab4805681070ab4727805680df0ebc0ad406b8b825722011c2071cb607b472b848b1c9d007e00088b6803311b405b86890d4a03547b84015825e0682008c943002200541f88019028a1c5c2754019802a0044ab7808300320da40b185270b16489c011974d003e229c5168a0f136e00ce44d970680470064013808306d2471c4b1401f810600641b481630a4e000402b806f199658a405980b9124212c44d64019802200644e9401182e226fc008806b0002015c2ea85c70d4e404c00f8a2312a6284434480b91f15007e00a83f1005a54dc1014011800201bc008801f0066008a035c36902c6149c0008113127601ac011894d12aa575c453889b12c20dd449c4023802a17542e3802280d701bc008801f202600ce25880ce804716241024019aaca005601180070bb201ac2e380330e36173c06c89570032194400a913e80330064259806e8047006403784b7004600cc5048001003217542e386a11fd6267c05140238046023c000805702661a142ea85c700661a8400c806f096e00647f5800101475dfc098408f804601aca9f8a068047028c01185d900d6171c019871b0baa27dc34f808e81473fac00c402388da006403780a30966008a051c5c70066175434f85d900d61c6c047c001133a450a011c06b140e27f44fa945514090066019808f003228240358a0713fa1bcc07a89f70bb2171c38d85d50d3e4ab4502401981a6058c293800701ea00643558023129a25541798bb12835008e00380a28033001c019895b124a01ac04780330b8e03d42ea869f02c6176438d806f0b9e006407884b5024219444b9853d190e1bcc4b6401980d600cc04780d30292058c2e380f50baa1a7c00385d90e360044011801f0032494c4a783f10de644e48a189c3124a036c34184732b7a24ba0b1c06b13c503d623680d300d600cc04785d90b8e1c6c0b18171128e28244fe802701ea414c9328035039a04b489681911f1905c6003894282c701ac4ab8007140d0526019856f0ae6287207ac0d3011e00cc0358007138e28243798a0681b300cc03580110046007c00c895b12ae1bcc4a740d381b2023e0478953011e000402b80f501a61a144aa40d381a600042ea85c700661a8400080570baa007c098812f006a09740d44133806601ac50c8a2481a7000407a808f00ae034c2b9806b00de12b44ab8955123605e44a440d3800217542e380330d42007c00880d301ea2674098c00100ae175400f8f8b006a44a4139825d21c903d604780a38066256a047c0350002015c019808f14460e1c0358a2107fa17642e3871b225900ce03581330292001c0518a210066281a051c149000e04cc09880a301ea03644b58a0b0b4a228c75b8a0481eb052409981310146000402b803301ea287c035806f0baa173c2e384b1096a284435190130ca2262434380b91f0505260998131014601ac0088023003e00644af8957129e24d44a9814906d2571449d4149a66e246c0358957128e14f492d86ab02422492099c0a3222203d4098c1311286009c4e941318106000402b806f00221754011801f0b8e00640e195e7095e1a8c08d40838106250a08ac2f32da1028e4a18083244e00cc2c389d28107001c4df406b8106000400f85d50b8e028c3519013042a045404180010146404c2ea85c70d4601ac008801f04ba083418981f70436088c9ee40a380d612c4037408380d601bc258806b00de0fc4051876d0262020c0038955129a4fbc179910507f212d44a4408387e2028c7b2808302660362098c3f101463d9404180d9026204ce502894713fa009c8ab896b114646440998eb7141504ce013896b27ba0e6cabe413180d601bc3b6800712aa25349f7915711524ccc08a872f269a1aac4e4971100ae0c3c25a89390c6a252208ac06b0246416a051c0a3010603649f9806b00de12d409980db024603c408a896b0262251a099c0d900de0fd41f984ab0d5604cc1708163000e25544a4894d0292256a0b1ca0513ee27d4504814983c2168a099c5c70baa1a7c08a8a0513ee27d44a38a090d0614b401390231f2625ac162815d138104562e385d50d3e001c4aa894d12b60bcc9df40a38b8e175434f808301b201ac03783f107ea0fcc0e584b501e2009c255894712aa25244a6895b0d5604cc09b82f30d06052477b84332205020e888806a8103058c401406b86ee02040358943028a0fc4003814d25d227f2040c91b000e24aa035c37700de004401185cf0b8e006403580810106255449c807502e24abc45380a3264a12cc0ab89490caa0a4a051c0d927e64532041c019002201ac0408377000e260403a811480d70ddc0378599002213441f98019014601ac041853b096603649f9852924ce229c957817302b2058428c87331276001c4d540a386ee028c00394cb022b08b406c93f3004e04544b5422d86ee01bc1f8801100464c94259815713ea3b34257960a81470ddc03780110046007c00c80a303a2071c9928539096641244a789491276) (ReplayFast.packedGroup 6 0x4e2040c17f010255f2153c00707860a9c15140ed81da3192155c48101050a3e1ce828e83bb05849cc41b183620002030c1dd00c1054e0168152827b04f4000424981ee0002042c24901090aa67298170854f0fe45ae417389e605ca151cd3f000e2d0a070c0e119cd09ae739826b04ce09d473e426b9cee09ac74b42a19696001c6a4429b9dfe3c243b98f0684f309e4150829b1dc10a8613e82811dc509e677b8ee704f23bf214dc2871de5018604d806100450a5e797904f0506409a149c21106350a4691587d7232221e48bb428f875633ca078c0f12039037e2cd835706ba4a5c14b80de851b0b3c82f41e183c233aa056c0ad16490a261ba8064801b2c9c046800d004e2f1c046800d06d232eca4c8d3484c7098caa241b984c6474a068c26301a105261318148832f098c0cb405784c606e2000c00100ad03e613180f880ab098c02a41e984c607a213dc263285d09de131959c810f021c02b41b184c606c2138c263297d037e06f805684df098c5f8425d84c638b212cc2631c39095e1318e5684a7098c725425184c6389a127c2630d15092e13195d282f7098c0bd423d84c65c0a11dc26323ed08de131943e846b098c8c6423384c622da118c2630b8908be13196ae845b098c7b0422384c656fa10dc263279d085613194ee840f098c30f420584c64672101c263116907de131918283eb0aa402b41ef8546015a0f6c2a100ad079e14d805683cb0a4402b41e184c645820e6c1ef00ad072e13181f68333098c18a417d84c60c5a0bcc2630d49035e13180d682e70ad402b41718556015a0b1c2630d41056e4d88056819f1a7402b40cd805a2834389961480df2d9c0038d668033033402b400d964e34a400c8009151a000402b80b3001234cc69a83772f6201b40a6806f178e070c797800d1f8d01be0a6857b0002015c059806e803334a40048a8d0002015c1c385810eda002469a815b003205fc21387f50ffe46444838c43019e5a342578d16803300b40008057070e1db400c80b317d612e47ba866317c5056e0e1800100ae0e1c0ad41538b0e1e32009c0130ded053e76281338266054c13f82811efe3e2426c8f1880cb000419e919d067e13ac01a805702c6002c022878702f63b1403283e51f7e1b6413990151f76136480d40659c26053c7e9806504d23f3c26c90ce82c70004273415382760a2c78a414f83ca079c78a41339fa601941418fdb22361364893405383aa40cc7f9827d203d0046008805282070044aed40fd80221da206fc0110d290296008926880fb0044a974073802258ba033c0112749009600892e6804700440124009805a00241898023096e12fc03380a500e63614625807900fa19646d58637026a3bea03ec1c5005a000402b94b5025e04d46c980b91d9101ce052800900ce12fc18981c5005a000402b80731b1e315c03c807d246a52d409a8dc90d4a1b9c77e40738d7a01ca052c07300ce12dc01181c50002015c1c380a5246a4702052c4b700ce345c03ec0232fa63b14004806700e6053425f83130d7a363c62b8dc70c6e12f43f88d9e80e7019c25f8009096e1b2401197d31d8a0714000805700e60e1c03e83130cb2000402b83872fa6071401680a5097a5ae40978135208e410476d8f2b086602e46bf40a58cb23154076904680fb48d4a5a8d8d1b5a36740a6948c80e712dc364802d038a40d2033c4bf001212dc364802306265f4c0e2802d00ce48d425e96b9025e04d403992350cb2000402b904720823b6c7958433017231046c040739dba5ae49a8904308661ad435b8d8880cf000403384bd0d49019e25e8073004612fc00484b70d920b840e2802d0002015c03e8db300ce41343438da11b0601a46cb4073804612fc00484b70d920c4c0e2802d0002015ca5a813500e601f61c3965080e736cc82686871b06312403c8eda80cf36946d98687045d008e25b84bd00ce12fc011800906265f4c76281c5005a000402b86c900fa48d432c8133025e3e14891913d05161ad4039407d8d9212f425f80232fa63b1400086fd0d4a01f4039cb4716aa2d7c35e80fc80cf12f4011800906262bbc35a84bf15ca5f4c762800100ae2b9c34380fd00cd008e25f97d31d8a148c0048b7706262bd4170800100ae2d3403c8635097a2d6c403868710ca10f2004c009165a0ddc004837500462bc425f8ae50e422bbc966889b00e6019e25b8ae8804712fc0048133038a0dd432c817120410026000805700120b8c01680df03ea0e6cbe98ec5038a48d425e938d0a6e0dd432c84b700123b5c0a6851b0002015c0118067014a31047ea833d02f90296762814d06d232ec0b0829519f9019e6cd8d8b1b5602e403c810280473b1426593750046054c67f402380ce053c5f64009805a037c0fa839b2fa607149c68537097a12dc91a83751d8a000402b814d1dae00240a780a50046308460f9577110a21e424c8c2281bf0dd40b18c2d097e00b4be98ec5029a12f40b1837506ee037a0b8c00105c6015a06fc0010d4a015c32c80ed007205c48ce833d05f6037c7f040ed81da371431b8d8c81db18cc07641718002015c7ea833d0071058e0008057070e07140adc02d207105262e495e280730524842803921e105260a48279050e441a0a4d091050241d2099c211107a2dcc31a8b48826300040cc805682432f440038ad08227)))) (q (q (ReplayFast.packedGroup 6 0x503c03a8036805f008c26794d3090e073419f832f067a00f4267802329a611b402c80b90ee601fc7128e7d1bf239d4017805f032239cc04880c3071e541203fc33f067a02e401e80590ee6008c26794d302a212146ff40618046081400084cf00c2534a03ac07f004500f601a833f0046013426794d30c0a1594164803d048e08140ad814b165500f6011804d0c0a0b2426794d3007a081412284bb281e03c425c81d0807b008c26794d30aca056c2248023009a181416484cf29a6503c25d84b9007a0cf40e88e1f1ba637dc71e819115e601d4524403d8046133ca6984bb090a503c11f8ebb1d823a046f98e050daa041c55f4037806e00f402c407f8466133c739826b082e0352030c4bb0635008e19e8022807f001c5ac403d9bfe0a046fc4037806e0d6473b403784fe0a2c73e4023867e021401e8037004604b47224023807a00dc042813d1ce639fc01a8e9b04ce07d475f85650ab21e340e68045004600fc6f88e731d36099c00084d50576386c0308e6f0432318c60e8309185100fe01e8037010a04f47398e7f03b63d7c01f403d810a008c2858501208a07b422b81272fed00de042813d006a008c215803d0226389473c8fb7006e21743e3809704d65fdc00180ff042201fc08b8ddb21b6383a04bc001006a39dc2b284cf0ab207d43c68e7d0ee6050201ec085027a39cc022803503b615942ac803d1d26099c00081f5039a1e347568773012e05bc15d8e1509aa3d7c0308de503ca399a01ec085006a041401e80c9025a38f2064c4cf15120b9c2678001039a0322082c085027a39cc02280350046076c2b2855904ce00040fa81cd012e1e3419284d90ee605bc0828f5f2901041626a8dd10302041470380611c46079610c9663187906066318a9f060a2afa0b7c12d057104f60118020812f021401a85650ab207d40e6878d0002133c0648a89025a025c0038e430ee635aa064c0c906060c1c6b340c9986e0c246274085806a008c0ed850b0a02032422b813d010a02e40c08df902de4ec41c594571c01060602c84cf02a238940c88b228173380c0a88e7e810b008c267813d1a0e140428580c908ae17e401a80851d62380c74d847304123afa042c13d099e00d476285010a16032422b8243004610ac0f28181017202120c0c2430bf25a440f782090eda08b471481811d2507961218df51bfa05bcb4881ef0eda08b40c0c73f0dfd05be26785591d8a15943c68dff030205065b580071ad504f6280850b0192115c2fc8023085605bc0a080230a02142c06484570bf204f40898243006a00f410480b9000202160f2808482df04f40898035007a380c10480b902de0c92104d60d03de09cc739413d85c20822064c0c913d604f410a8113041308240a88e02842b133c591413d819227ac011801f006a133c09e8209036d016601a80588413044c0a88140819300d40118565099e15643c680b900020324003813d041206046b58d57028215942ac80350f1a133c0038d6b02a2044c05a8135153d060626781810ee600f468342099bfe3a5c0c88e2e8193008c01a85650ab21e3426780c91a0e2dac7608181830211cc75887731d2506066fd87731c0505be7588e030e6e05440c0811303ca39ca05cc5650ab21e3405c8209007a0c940b7828b1c0508262678d0716d61ae434483831d2d02e62b285590f1a133c09e816f1d8a02e4683416f807a0c9414581419bea13646fe40b9899e001c05c8d6b070e37ea09ece331c06064474d4097a39e1ae2042ce73010a04dc18d4085885637dc7218e3f1c7a387c0488191028100fe15d8e1a8047021425c84bb0856158c28585590a0200d40118491012e115c4f580d51ce619ac09e803e812f00d40b7824309860abc04b8e7304e638120b7c5ff01aa39cc303866b0c8e0972011c035010a12ec24580230446090c05f826a8047122c0228035010a12ec0ed84d50a16140422b820904d6027c0b78022841309040f3c05521e505be21187e281ab03546fd82671bf1035613982691ced021600084b909760744723403f83a238fc0ed84cf09aa00fc04281571c82387c2f180d502de02fc0f68f5f1ce638ec15d8e0882df38fc23685630ab212446fb803503ce38f473981910411035606a803501e3133c6fb8e3d051609cc13f8e431ce638ec2ff816f15f641646e98e09020203c412184c281e3374c71f850b0a02390422b8433061503560788045017e0b2c10a8e730bfe382401a8e3d04ce38ec06a82cd1c7103c601a828701e209b471e4287850e0b2e05f88591c8503c612f8e72812f000401889eb2105007e04b83e1000203c400f8e5307ca025e00f8096859300041ba81ca858b0a241544097800200d40788e53000200d40bc80f121060194189809684af3964728420b806a3942078c0f10002396401a8f3681e3000412797f704ae0f641f2831304be082c07842c3afee0002143ce431c6e0a1c71e42759e0a3bec13a8ef085833c8400042b99c7e387c26c8e44855f01948a240eb81d60aba136c26d1c6d0ade2ff804903950ad6097817c85671e943d18507082108f6000802d038a00240988179021612dc11e42b180ba092c0fe42af9e1a3c2c1368f0e81ef002c07b4197800214c42c18375032d0ab613a8f8a8407080c11a91cb2f0d072624597f682ff43e40e48f6281a7034c81c41398d7a) (q (ReplayFast.packedGroup 6 0x5fdcafa801f001a152458f4051806a1e1a01ec03d050609fc021c035225100f67c58281007700d47ba4039891605e2012c665004900b64638798802700041ba8013056a000400983e507b20acc028802d007600e43388f20807700041ba817d002500e601c800106ea004c1f283d9056612dc035825d00a200b400983e50581004e0008039032e0cf400994d3067e0144016814f0072004c028807d0b860b0c01681c500ea000201cc051005a04c40288001005a0f641f282b306ea00ec0d0803d0e72461425b817c80270144ac1800f00e6017c03e8043002600e2021c07300be01f401dc051000200b41f291e322c900e625e807300be01f40288001005a015a009c0a90972000401680cb0076010c13c8e631d8a0dd432c8013007220f4710865a80fb0114164407389721614028802d00e605cc0ff81970fce06c424840738b0a0144000802d07b20f9415985af28de0dd428381a10f4208140ec405f897a161402880150002003c016859b00be0f948f185af06ea140428385092f0a459425c837501120004016833f00b201ba02fc05100e6017a03ac26303ad01ce00084bd005a02fc0d4405f8b860144000802d1cb90146016805107ca01cc2ff8001003e122c7b34051803e000403a818f0b0a00b42d785010a0e122c02f85ff00fa1e94a37805080fb00042cd83d904060aa203ac01f0002003c2fd807323ba122c11b85850b5e141c1ba84bd000200b496d825123be0b12039c0012ffa0f6c0a481b9020501be14d80ed04e90186139901c80bf058c0dc876b0f3d00f6000946f03d100de18997f6805704bcbfb400f8056003c01b800106f605f201bc02b175a003e007802d00de00f4007802d00de020c0b9809f29aa1dac1304015805a20ca007c00f006e14e42458e89222d003e29c872f136a005400784af222e1c0405240378a7200540398061005a017c037817100fa12e43a8803700560de403a800701121d441b6981d1142096c5728a33021a2ba203ec66b0b36445c3b180a680eb166c044807511420d7c0ba4075987630c452f810d186901ce2ae86b129a901be19f801480c3005419f80950a72005400785bd005615648c3861b276200dc030870b222d018625c837906824f3405588a10702001c44f405f8a721cbc4da80150e16034201bc72f0a720004a998037136a034201bc015005a0cfc098402b802a12f4015805f006e0cfc11e405f8e22005201bc539097a3a2488b802b002a00b401b81c1230e1574a6a833f007b017c1554037896e00dc25e803d024212fc088403d807a0e6c25e80150dd201fc0308e171a0d0186003803d073601ca01bc03d073600da01ec539097a3a2488b802b002a00b490c876b067e0aaa01bce890a7212f439784bf24e201848c3855d29aa00f4355806f02ba410c01b80752cf22d545a0899b169d01d6b4082a680df2b4c0908acf15ae2b6c60781a280c314e425e8e89222e00ac00a802d025a0cfc0b9402b8a7212f40159117026e48d2015c02d1066005425b8137230e1574a6a91dd0ab2145425f8135025e0b843978539005a166c1ec833f0342461430c851902b20de400a833f0ea21aac25e86e90056001c030806f04b62d545a380bd16bd0186003806115ce2d041638b4e80c3001c03a806116ba0b1c5754075800e0a8457286830fc901861fc8e2b110a222c444887910e62404a7093ed03a500ae25e802b165e2cc459e8b390d72303c599402b897a00ac6a9806f1876089c6a2402b897a00ac6838c331a7a35340a68176805706dc0a6802b05460a5461a402ba7ee338a00ac00f0a7200b40c78c61002a12f488b806100561574a6a922f097e06ca039ced7222a356a01ecacd16622ccc0ae845901d251f2015c02b002a04dc8c3402b805a003c63080150a72063c25e911700c21cbc2cd802b0f4a535404a839b0aba1d5c03991872fae5f540e0812d096e05cc2fc86550c26056401e807519ce338c03e8bd900ff3b5c037407d8b22062c6198b83010230da03acb2f16722b8c0c58b32807b001c593800715c22c740c58b20805700b40078c61002a14e40c784bd222e01840158083097e0882015cc610c2200b400780150a72063c25e911700c200ac01e8220805700b429c818f002a12f488b802a80c3091c12686450c9605cc041958501f900561bc801480bf19c43328082802b017c00a8c6100fe017c00a8c61005a1dac03085390aba461c3b585690aca017c00a8c61031e003c016859b0f3a0f6c042807500f902161ed859b222e17cc137927d01be0d0c309407f805a53548dd927f0442170c155407d85560ee42fc873080eb166c0d682ab0c2617e407e4061a3fa49fc11082aa80bf3184126805f0aba0afc8c3405fa3be486202cc38900ee599200acc61001e1924327807d23be31843248643001e01f407e803d0c9e0e6cc138539031e12e488b802d010606ac19e8377002900f62599184802b0db42598015000e06945958b23163e2c9c341813a802b33b41938c1d19ca32bc67380e10115003e29c802d002a12e474484bf001d00560ef81db0a7200b44fc8015011e020c2459116801f077c0ed800f003a445c051401593f200b429c81df03b600f425e9117002900f61bb8bac806f001c47e881f01d20a9a017c2430331008e011823f00c1008e011833d006a00bc1028245048e) (ReplayFast.packedGroup 6 0x6060008cf282ff00046784177800233b20bac001064d050e0a1968280c3018479740698e2e014202ac00100aa01a40684173800210bc59041718e7605ac9e240e9874603a435b907b034e1394a0884fb0aa2533a08ac4b901a1042e0008cee8213042409b95c28213409c0978f2e81f719dc10640ad800214f203dc001163501a638383f900d1017e00080fb00be001c03d80d11656042419380010a56001c178810b015a4f1c00a8b27161619dc9b6410b85e2001c4d988af109e4e449e38b0a8213000403d80fb000e2cac02f80d1021602b459392cb13660bcc39288a916164ccc084410b800e070425b93c702162c8459383cb161503ee000807b01a204545408cf11636009c056800f038212dc9e3818f03e6477425e8ce7195e1ba404c80fb19c9045603d80d1000233c458d8027015a003c9e3818f03e632bc374957b19da1ef431888f52a1101ee00080d100f6045419380ad001e07cc0b88ced2a5a32bc1db873b29a205ba0b8c00100f602b408a832702e20342060c631061214ac03b80c106fa1dccb0441718002001c00781f300ee2c9c27b84fd09f24b649a982ea82df01dc31882f50dbe237446b920110d2226ca218faf0132160ca484115800201ec06880ad022a05bc97d8cae82df000400781f3022a33b425b825519cd045600084b7000e2c8400781f303822c9c08a942d04aa2c2a08ac001096e001c590800f03e61aacb1984bd163d01ee00080d1004e14942b98b1b164e017c2d18631114e22a444d9333270e2c2cb4486ab0229017e00380d100be04cc1bc805b00f615cc1b693d31615017e02f807b026700040f9407b8002003c056405f800207cc003836f00f64ecc591805f1615041e1d1927881eb00041dd40d187820342066c0cd0a6232940288485105d03460008ce28197000433c40ab80020742037c2f3235d016e000805a80cb02f4083803a80b300040cc405580022cc401381fa803f0004056401382b208cc047400983c2000600f800100260022005c0cb0061000602c83e50016000400d805907ca002c000803104be015202cc05500160004119824b02d90156005800101a2082a018c05900620154055403180625a9202cc0bd00624432005c37700020dd4032801f0016000c13b8223017e5fdc0f3860309720164037400b803e00041ba82052a6e3b14032800b02e2081410682b7046e03d2005c01f00020dd4102953700ca45140be8ec500020814005813300923d0c0e585c302dd002e03280010c06174c0e5800b02dd05c6000837502f905be124820c81d708cc0ac403d807a3d8a01ac03501d5058e01a91be80df00d40374133806a04ca07cc03501f1021e01a808682b700d41074159806a394a0a8c0351d05053e01a8172829700d477c4149806a0aa20a0c0351d2904fe01a8fa6827b00d4817413b806a3a4a098c0350f19049e01a90f4823700d48904113806a44aa088c0351f55041601a81a0810700d40414103806a378207ec03521e103c601a8ec881db00d479240df806a3e6a06ec0352009035601a8ed481a700d4779407f806a3ea203ac03521a901ce01a8f9e80af00d47d6405584fa010a01bc035207100c61408224803f00d400f8001006206a4125807e8063007c03a80d50062015c03a801f00020354048806501a600da018c03500020244022823b00623eb486c812704820154039907c812300d40488e6081ab01d40008375043501d601a801f0562000200fc01f00ea015c1524075800208cc01a800104ae394a02bc05700ea037200fc2890002007c119801881a700d4000858d04a20a2400c40d187ca00d40694019806a0064841848b006a07f400c4005806a0012042c0352105006601a80cf010e03b40d08787095e12e40688e6329ca0004046801908da00d404186c9034200043b680df01e203f47f1808501aa010c8b688cb23320a4c3c94085806a021409f82cf1f9503f601a90950d9e424c09f828c81ab035416a8fb5042e0b3c85b40f1806a44ac84b914101aa3fa206fc03521b2037c87340ed806a034406781a100320004236876d03a240e480e8fc71ffe035482740dfa0da3f4487090e511ca17a432e846e81ab466c47240d1806a033c1a08786819700d479c40c9a20a099c87040c3806a3bfa05ec03521f102e601a90b0815700d484440a7825a16ba052ce491c15016616184b900b1028e01a9030812f00d40eb4095806a06a2029c03500a5017601a805c81230244872828b1ead024613982ac811f00d403f408b826e046a044d01d1ffe099481340859fce3fa43678fe4805f00bc0f74081897e12f4209407f807a05fa03ec24504f501d6000838700ad01ce20f827680d70984365957480d3009c35c405f964e015c58d979922ad015e1bb8b2900ae004c5928369161601a42938a391ef62b2c42f8b2b0ae6017a034c377165214bc02b8369161601a442f8b2715965b343ed406986ee2ca402b8013164a0da45858725006a2cac2b98069076a06fc1f38b270626432c57040698ae60ddc594836916161c94565914d11460dd441a931d15c1017ea8987da80af2c9c02b8b251652149c59683691d862c2a02bc001001228e402b8b270602017ca5a84b9095e070c58e8b211596057403b829080bf015c5948009147200045938301165a12e458e8069095e2c8202bc0090002))) (q (ReplayFast.packedGroup 6 0x1a0c0e687590329008600d84b7097a034402f800702560084318852b0e4a0632010c1e710f2498c9208d1129c206fa00dc1e9025600441d49365003d004e00180868023001c0c5400b9efa3c047d840058082058c03484493005000e001801b000a03e2001c003001602fc00d80128017006c0ac80030036072404a4003800604b4015801b011e002c00d80948017001400880c70015004600d80d48007006c0018097000600ec008801b0042014a008c0110036000c01d8031018e0cfc06940118006006c04b40038076004401180028023002412c40038076122c001803b0036035c02280888007006c105803b018e093c04e809b0142001400185ff03a659a413880670cd2140c05380108077006c14b801b04665fe2015c01b01d5008e04f817a8037032c011801b0115008e011802b03e20162015c0230bfe2102011c01b0176021200dc235000a08ccac7401983f2072a005c1f72b1d00260ed81df0031001600480a9001601742c3801b000a04dc05540058012006c01180050516002c8274023826a09040be401b8012002c054808e80170024054800b003617fc03e401b803604d4065400b8012001414280a90016006c0428ee920b23e640808175026e4152005c00901521634005838b02b1002e2ff8009000a02a42c6960d047e05f409b80608013010c004800b0b1a5fdc2c3858b0abe04b40158129022e06d4011825f082e0014064820b00aa094caca40238b1a008c010809680470754002400b8b1a0024bfb8043004604b4015812901aa163401d8021001500ee002858d0b16539cbfb80c90416078400180ad03dd008e00480230b1a5fdc02185870b16002c0108095096a19dc001812d06f204cc05681910346048485281b28047163401540098b0e00fc08e85870046009c004803a804700f401f80430b0e162c2c6856d0ab61ae40d091570a3a2294454886f2666065c0d0819902ea0b849ff96e70d5611640e280232cd500fe01f803d807a163407e81588087163402181752fee0bf47b180cb0087023417f8108807f0b8408440398d7e05d201bcb2b000e05fa01ac4b301a100be9af934f2d3d008e06d81248023142c0118a12800b00e40658039025e0014119802e800b00440618037000a00d40808175007204dcc004037805e00e482c8011000a032c08f9800802300e400880ff0195004601c801102e900be002803900ca032a008c13701d9001601d8039018600fc0028037005e004401c8043008e048c03f40438bfe034406581230976037cb06827100e60b3c0884037818600142ff803f007204040ba8037009604dc02180d1097609c406e82db059a01d2021c03902ea0044021404b800a00bc01c4037846600160028039006e034425f80ca806f00dc01c80cb002200e4021c137014500de048803f007217e4121817d057a02e408982db006e015a01fc03904560162008c047007204bc008804b00a20044021808d0d0e1a1401f404b8022010c04686850d0e012c01fc0b3007d012e025804d0e2e03c4a714065826e05b2025c0110c020234002870b0266041402584bf01020a7c07b404b82a218c405e4011820617f405291b5010608cc0328011011a046c025840926d2034414f81330c62036208dc047014a03c4a854103810617f4052822f049e019c0ad40a5810608cc03285fd007210344208018810712140bc40658bfa0194242840e80cb03c4023c0cb00710046246819302f2093c118822f01e2004201cc065010600e4023848d0bfa105c12c80d7013a02840bc824f00ce029201cc039000902f625f80d08073040c05e808d01060194096848b097e00e491a824f01a204ccb6f863104be052a081c597017a020c03281db008a17fc096848b097e00e491a824f236a035c068811b00ce0a7c081914a817b020c0e480648107020c0ba82e70179049e033932e81ab002c01080948107020c021808d01aa01940968207012d020e032812d024e02cc06b809f04a6020a093c065008a014a032c065011d00fe01f81d88237161c002406580ca0562081c103027610cc0a0406580ca001425e80fd8716006a078c4bf000902ce25e800480cb05d403280b281a716340fb81308167034c07882fd060202cc0cb40d581fa049c36a811a814703540518433027901fe03f8433027d00de08f803681fb1b4436780fc8373001c0d3817f035202d4341955d00da5fb4438847907ee02ba085c1b9021605dc0d39635030107d629b80d083e7005433b818f0dd2462c1e7871d10964d34999829c833f067c0c5859f021d07be1bc8132804b00540c785fb25b60094a03414d96ca001c0df40ef8e42018ea8180ef07f205340cc40018002018a0f6c001085d029600080a4805f000401741eb80020a3a070c00101c104860008120811b000404641e9800207aa0afc00102bd04ae000812a8127000404941b7800206da038c00100e1043e000810e83cf000414c41e5800210920f0c0010d31076600084dc83af000411c41d3800239220e8c0010635071e00081c6839f00040e741cd800235620e5c0011a9907160008b32838700046ad41bf8002358a0dcc00119cd06ce0008bd2836300046b641ad800226f20d5c001137106a60008cae834f000467241a5800226ea0d0c001166d06660008b30832f000459c419180022f5a0c5c0011775) (q (ReplayFast.packedGroup 6 0x51a40dd81bd0d5600ec018803303121b7403580fa8007000400f915111524ccc45787df1146498c412808d007a0bcc00980170006001c0028173003a00ac01d944100360024005819d2ec21ca435a86df0dba177c33d87970ebe0b7c40c8200801305ac1db942d094e06ea002c001007a004c00b816b003e45444549333114621e404682f30a5204e435b806f2caa002c24e867700361cec1db84fb004200bc01d8dcf00b6483c054806b020a08fc1064001811a0014005800100f6596498f803f02650016046801509ae002400781330a5e000c0038005005a00340ae800100f60e8c17996eb2e6e2e644228849030606148c892af2cf253d407280290f5d001600a85310012003c09992250022001400c8037003639940b94015801e08740468009001e04cc0088005002a006a004c001001e04cc004807b0046003401c80e3006e0094912839b03ea10c40464023801e04cc03d852f00120bc40118037004a0e6c0f9808c804701ec178800f026600d402085830a62009c0118016804f5fb408c40238a62133c0078133004e02340b980c1142a006c01180ae806b01ec007813305e21bcc021836b0069010e03d852f002e07940f14035801e04cc046837d00b6548431984fb1ffa00d40b94041836e2c8a01fc36d002d00f6000807a8027007c0468013006e5e64ad04013811a4c7c4c1800b0026006a01dc0ff015500e607f81c6804300840ba401d803a05d2019c12d02e900c609b8174805b07040ba402b895a0342011c40501a1008625d80d0803b12d4068401b8336069a00bc0c50351003610f818a8017084c0c040078356001c49e4009816e0692001c1ad000e2502000c007000600040c540038006008c099810f02ea051c00f8003800612dc00b40038002001c0c58175000e05dc6dd8e87022a069a000c00b02e607a4000816b003a591c00680030e2e006c2da8009019e049a00dc7172c2a40ec0aa80690966542a006c001003a07a400d84af006e133c2988027001a05acb2385830b3a22441b68133096603441e28631004244ea013c17100bd007600e802386da0002010c68302bd00760f484af03d201b425b8175000e007400682f509660084068401d8966017a00dc1e90966017c00680d1030e062425b81750002006c013814302ae0124257801d020a053c13081d106e604cc14f8022803b07a400d80270286061c0ab8049096e0624000969b003a0522013c1e90966017c0c4855f096e00040b59647095e14c400680d102ea451c1b68133078a008e3188f85016a057a00dc1e90966017c00d800c803b0dac0e8401b83d212dc0ba8001000e017c00e818106da006a00ec05f01a207a425b817505ea15a4000800700060db481d813300da00740678021ae3a069a00ec57b01a218c400381530dd25c6c25780ef0399006e00686b5006e001c099816f0069005e0f6800b8016005c00d81e9039d006e00d800b03d1006e00b80e702e9005e005801f002e001c013818a802f0004003836d033e04ca008c0d1097e05d2005c017006e0044099800b00360344732808c803712fc0ba8017006e002c0038a1502ed005e046800b0d6e161c0088133002e034420d94e10c6221f49d081af016201b200bc00b097e00e2008c00b0002005c00d86b7097e0344a70887911a605a4008401b801e003200bc00f02ea003435f800b82be0014005800d0002057c25c80d12032402c099863500230dcc02d400b811a003c099815f0972034480c8005897a05d2000c0010256006c002800b002204cc03680172aba00da00bc00300da15ec0998725000e00740688631002e021c0c786e900c5005e00b8132803b161c0eb4015a8aa5c6c01b86e9031d004600d800f0016001409580110346024c0189240802304ac002801b001e002c3a480072afa202c48a92411dae06c2005c005003604ac00580d1002204cc0078015255e07740114019896e05d200bc017277a024cb549706802f00cc4024011801603440958725000a0044a7b93bc8017006c002800a802b201448793bd2482024a005c58303ad0016095801b0032008401b802b000a05d409985310b0e0bd4a9697ed01a2243c46b920d248200ec00a84b30cee46bc0f640058a62161c0ba800f0bb63d9438480cd09660074004801701ea07ac0028167001500ae00d8021006e00640ba812b005600b401e8c8901ea03ca01ec175005a00ac25c803b800e073435f8460805b0584003818f001e1ba49bf80988057034402f82f502c2043496c87e924c6490401d4021803205d417a801b0256001c0b08021005600b40688077021a00ec920890f12224abc3ee83612bfe1c540e1403b800e06c40a6971d095e0732016c02b004200640ba801b007600b417a812b24821ad44878911255e4ccca0d80711a0d00ee25c801a80630584a2d402d82ea001c0e68a1508c100ae00d8021003205d4095800703d600b401580d12a5a04cc65391b7028a0fdc0c0822902c900aea4d802a805b001c0c0804f034d00ae0038133241a12cc070810a804300640ba876d003604ac02f800f0a6e04ccaae806d0b0648340dc4019803612fc00d84bd096e070409580d100be00840999235003218d4011c37900b5006601b800703ce008c0a680190e560eac341802c8047001c01188d310f2498ca7092410399008e01b80070dae) (ReplayFast.packedGroup 2 0xc000803d00260dac00b40038002007c001805b011a01e44d98635114e4e84957843b2731000e046803d0002007c8a888a32322000c006810701d200740b94003800e000400f915111524ccc046803d05e6004c00b800301b60012003c001003e4544457884f011a00f4179819d079d00160b5873b076e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37991 : (runProg 6 (evenMask 217) (s37991,get4 s37991 0) p37991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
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
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h64 h76 h78 h87 h90 h92 h93 h104 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7308 u16 16),(R u1 Z4 1)⟩,⟨Z960,(R Z4573 u120 120),Z960,Z960⟩,⟨Z1755,(R Z5307 u120 120),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6090,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3686,(R (R Z7443 u64 64) u128 128),(R Z188 u76 76)⟩,⟨Z1110,(R (R Z4849 u29 29) u93 93),Z1110,Z1110⟩,⟨Z1979,(R (R Z5463 u29 29) u93 93),Z1979,Z1979⟩,⟨Z2746,(R (R Z6490 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z354,Z3876,(R (R Z7666 u64 64) u128 128),Z354⟩,⟨Z1217,(R Z5096 u78 78),Z1217,Z1217⟩,⟨(R u107 Z2226 107),(R (R Z5723 u29 29) u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2973,(R (R Z6862 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u45 Z627 45),Z4276,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1533,(R (R Z5197 u29 29) u93 93),Z1533,Z1533⟩,⟨(R u45 Z2339 45),Z5793,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3201,(R (R Z7021 u64 64) u128 128),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,(R Z7338 u16 16),(R u65 Z31 65)⟩,⟨Z1002,Z4700,Z1002,Z1002⟩,⟨(R u107 Z1818 107),(R (R Z5365 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z6174,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z3756,Z7497,(R u65 Z227 65)⟩,⟨Z1133,Z4867,Z1133,Z1133⟩,⟨(R u104 Z2025 104),Z5496,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨(R Z2782 u120 120),(R (R Z6599 u64 64) u128 128),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u104 Z388 104),Z4004,Z7788,(R u104 Z388 104)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R (R Z5141 u29 29) u78 78) u93 93),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u43 Z2245 43),(R (R (R Z5739 u29 29) u93 93) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),(R Z6919 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4364,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1579,Z5219,Z1579,Z1579⟩,⟨(R (R Z2456 u40 40) u64 64),Z5835,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3260 u128 128),Z7099,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3603,(R Z7380 u16 16),(R u65 Z65 65)⟩,⟨Z1027,(R Z4761 u78 78),Z1027,Z1027⟩,⟨(R u104 Z1869 104),Z5382,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2654,(R Z6274 u16 16),Z2654,Z2654⟩⟩,⟨⟨Z271,Z3795,Z7573,Z271⟩,⟨(R u23 Z1154 23),(R Z4900 u120 120),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R (R u104 Z2096 104) u120 120),(R (R Z5662 u29 29) u93 93),(R (R u104 Z2096 104) u120 120),(R (R u104 Z2096 104) u120 120)⟩,⟨Z2830,(R (R Z6698 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z429,(R (R (R Z4147 u29 29) u78 78) u93 93),(R (R Z7850 u64 64) u128 128),Z429⟩,⟨(R u92 (R u90 Z1349 90) 92),(R Z5157 u78 78),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u45 Z2299 45),Z5755,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,Z6946,Z3054,Z3054⟩⟩,⟨⟨Z812,(R (R Z4520 u29 29) u93 93),Z812,Z812⟩,⟨(R Z1623 u87 87),(R (R Z5261 u29 29) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2506 113),Z5867,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R Z7181 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,Z7411,(R u65 Z126 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4791,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z1905 45),Z5446,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2688 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3847,(R (R Z7617 u64 64) u128 128),(R u23 Z310 23)⟩,⟨Z1201,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1201,Z1201⟩,⟨Z2179,Z5705,Z2179,Z2179⟩,⟨(R (R Z2866 u40 40) u64 64),Z6781,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4193,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u92 Z1395 92),(R Z5175 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2320 109),Z5772,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3119 45),Z6980,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4543 u29 29) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1663 92),Z5279,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2524 49),Z5994,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3403,Z7273,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7315 u16 16),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),Z4584,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1772,Z5311,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z6106 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3710,(R (R Z7460 u64 64) u128 128),(R Z192 u76 76)⟩,⟨Z1114,(R (R Z4853 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u104 Z1983 104),Z5480,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2754,Z6518,Z2754,Z2754⟩⟩,⟨⟨(R Z374 u16 16),Z3880,(R (R Z7681 u64 64) u128 128),(R Z374 u16 16)⟩,⟨Z1221,(R Z5101 u78 78),Z1221,Z1221⟩,⟨(R u107 Z2230 107),(R (R Z5727 u29 29) u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2984,(R (R Z6883 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u109 Z659 109),(R Z4300 u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1540 u26 26) u29 29),Z5201,(R (R Z1540 u26 26) u29 29),(R (R Z1540 u26 26) u29 29)⟩,⟨(R u109 Z2360 109),Z5801,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3207 u128 128),Z7032,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7348 u16 16),(R u1 Z37 1)⟩,⟨(R Z1015 u28 28),(R Z4715 u120 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1833,(R (R (R Z5369 u29 29) u93 93) u120 120),Z1833,Z1833⟩,⟨Z2636,Z6198,Z2636,Z2636⟩⟩,⟨⟨Z247,Z3761,Z7517,Z247⟩,⟨Z1140,(R Z4879 u120 120),Z1140,Z1140⟩,⟨Z2041,(R Z5505 u120 120),Z2041,Z2041⟩,⟨(R Z2786 u120 120),(R (R Z6626 u64 64) u128 128),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4008 u29 29) u93 93),(R (R Z7793 u64 64) u128 128),(R u104 Z392 104)⟩,⟨(R u90 Z1284 90),(R (R (R Z5145 u29 29) u78 78) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z5743 u29 29) u93 93) u120 120),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u43 Z3016 43),(R Z6928 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z750,(R (R Z4472 u29 29) u93 93),Z750,Z750⟩,⟨(R u23 Z1589 23),Z5248,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5842,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3317,Z7140,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R Z7390 u16 16),(R u65 Z69 65)⟩,⟨Z1031,(R Z4766 u78 78),Z1031,Z1031⟩,⟨(R u104 Z1876 104),Z5395,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2668,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z285,Z3811,Z7579,Z285⟩,⟨(R u23 Z1158 23),(R Z5058 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R (R u104 Z2101 104) u120 120),Z5666,(R (R u104 Z2101 104) u120 120),(R (R u104 Z2101 104) u120 120)⟩,⟨(R (R Z2837 u87 87) u120 120),Z6722,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4156 u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u90 Z1358 90),(R Z5162 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2306 45),Z5759,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3076 u28 28),Z6959,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4531 u29 29) u93 93),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5265 u29 29) u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5871 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3363,Z7190,Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z139,Z3658,Z7418,Z139⟩,⟨Z1098,Z4797,Z1098,Z1098⟩,⟨(R u109 Z1930 109),Z5451,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),Z6382,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3858,(R (R Z7632 u64 64) u128 128),(R u23 Z320 23)⟩,⟨(R u23 Z1205 23),(R Z5081 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2205,(R (R Z5711 u29 29) u93 93),Z2205,Z2205⟩,⟨Z2946,(R (R Z6792 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4212 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 (R u90 Z1440 90) 92),(R Z5180 u78 78),(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u109 Z2327 109),Z5776,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),(R (R Z6991 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z906,(R (R Z4547 u29 29) u93 93),Z906,Z906⟩,⟨Z1678,Z5284,Z1678,Z1678⟩,⟨(R u49 Z2528 49),Z6010,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3432,(R (R Z7291 u64 64) u128 128),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7323 u16 16),(R u65 Z23 65)⟩,⟨Z989,Z4632,Z989,Z989⟩,⟨Z1779,(R (R Z5352 u29 29) u93 93),Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z6134,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,Z7479,(R u1 Z200 1)⟩,⟨Z1122,(R (R Z4857 u29 29) u93 93),Z1122,Z1122⟩,⟨Z1994,Z5485,Z1994,Z1994⟩,⟨Z2768,Z6570,Z2768,Z2768⟩⟩,⟨⟨Z380,Z3884,(R (R Z7687 u64 64) u128 128),Z380⟩,⟨Z1241,(R Z5130 u78 78),Z1241,Z1241⟩,⟨(R u107 Z2235 107),(R (R Z5731 u29 29) u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2988 90),(R Z6901 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z688,Z4307,Z688,Z688⟩,⟨(R u90 Z1556 90),Z5210,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5814,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R Z7060 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,(R Z7365 u16 16),(R u1 Z41 1)⟩,⟨Z1019,(R Z4751 u78 78),Z1019,Z1019⟩,⟨Z1847,Z5373,Z1847,Z1847⟩,⟨Z2645,Z6222,Z2645,Z2645⟩⟩,⟨⟨Z258,Z3765,(R (R Z7538 u64 64) u128 128),Z258⟩,⟨Z1145,Z4886,Z1145,Z1145⟩,⟨(R u104 Z2079 104),(R (R Z5654 u29 29) u93 93),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2793,Z6646,Z2793,Z2793⟩⟩,⟨⟨Z396,Z4044,(R (R Z7814 u64 64) u128 128),Z396⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z5149 u78 78),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u107 Z2269 107),(R (R (R Z5747 u29 29) u93 93) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3033 107),Z6933,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z764,Z4496,Z764,Z764⟩,⟨Z1604,Z5252,Z1604,Z1604⟩,⟨(R u49 Z2490 49),Z5851,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,(R (R Z7151 u64 64) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R (R (R Z7396 u16 16) u64 64) u128 128),Z88⟩,⟨Z1038,Z4774,Z1038,Z1038⟩,⟨(R u104 Z1881 104),(R Z5408 u120 120),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R Z2675 u120 120),Z6314,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3823,Z7600,(R Z295 u78 78)⟩,⟨(R u23 Z1162 23),(R Z5065 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5671,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,(R Z6766 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z484 u26 26),(R Z4168 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1383 u28 28),(R Z5166 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2310 45),Z5763,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u92 Z3093 92),Z6964,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4535 u29 29) u93 93),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5269,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),Z5962,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,(R (R Z7226 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3674,Z7425,(R u12 Z152 12)⟩,⟨Z1102,(R Z4809 u120 120),Z1102,Z1102⟩,⟨Z1953,(R (R Z5455 u29 29) u93 93),Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,Z3862,Z7655,Z335⟩,⟨(R u23 Z1209 23),(R Z5085 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u43 Z2213 43),(R (R Z5715 u29 29) u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2957,Z6813,Z2957,Z2957⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4235,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u92 Z1446 92),(R Z5184 u78 78),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2331 45),Z5782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3165,Z7005,Z3165,Z3165⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4551 u29 29) u93 93),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5291,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z6022,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3437,(R Z7296 u16 16),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R Z7328 u16 16),(R u65 Z27 65)⟩,⟨Z995,(R Z4680 u120 120),Z995,Z995⟩,⟨Z1784,Z5360,Z1784,Z1784⟩,⟨(R u113 Z2613 113),Z6158,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z218,Z3722,Z7489,Z218⟩,⟨Z1127,Z4861,Z1127,Z1127⟩,⟨(R Z2018 u40 40),Z5491,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2778,Z6590,Z2778,Z2778⟩⟩,⟨⟨Z384,(R Z3979 u78 78),(R (R Z7775 u64 64) u128 128),Z384⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5137 u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2241 107),(R (R Z5735 u29 29) u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),Z6913,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4326 u29 29) u93 93),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5215,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5830,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R (R (R Z7369 u16 16) u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u92 Z1023 92),(R (R (R Z4757 u29 29) u78 78) u93 93),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1861,Z5377,Z1861,Z1861⟩,⟨Z2649,(R Z6238 u16 16),Z2649,Z2649⟩⟩,⟨⟨Z267,Z3773,Z7567,Z267⟩,⟨(R u23 Z1150 23),Z4895,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u104 Z2086 104),(R (R Z5658 u29 29) u93 93),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u23 Z2802 23),Z6682,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z400,(R Z4128 u78 78),(R (R Z7832 u64 64) u128 128),Z400⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R Z5153 u78 78) u120 120),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u107 Z2274 107),(R (R Z5751 u29 29) u93 93),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3042 107),Z6938,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z774,(R (R Z4513 u29 29) u93 93),Z774,Z774⟩,⟨(R (R Z1619 u87 87) u93 93),Z5257,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2499 49),(R Z5858 u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R Z7174 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z7400,(R u65 Z115 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4783,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),Z5415,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2679 u120 120),Z6332,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z3829,(R (R Z7604 u64 64) u128 128),(R Z299 u78 78)⟩,⟨(R u23 Z1166 23),(R Z5070 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2175,Z5687,Z2175,Z2175⟩,⟨(R Z2862 u64 64),(R Z6774 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z512,(R Z4183 u78 78),Z512,Z512⟩,⟨(R u92 Z1388 92),(R Z5170 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2314 109),Z5767,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3108 45),Z6973,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4539 u29 29) u93 93) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1656 92),(R Z5273 u120 120),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2518 113),Z5974,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R (R Z7237 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3680,(R (R Z7433 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1106,(R (R Z4838 u29 29) u93 93),Z1106,Z1106⟩,⟨(R Z1966 u40 40),(R (R Z5459 u29 29) u93 93),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2736,Z6466,Z2736,Z2736⟩⟩,⟨⟨(R Z350 u87 87),Z3868,(R (R Z7659 u64 64) u128 128),(R Z350 u87 87)⟩,⟨Z1213,(R (R (R Z5091 u29 29) u78 78) u93 93),Z1213,Z1213⟩,⟨(R u43 Z2222 43),(R (R Z5719 u29 29) u93 93),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2968 u26 26),Z6834,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4268,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1454 90) 92),(R Z5190 u78 78),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 Z2335 45),Z5786,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),Z7011,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z936,Z4565,Z936,Z936⟩,⟨Z1742,Z5302,Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z6054,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3454,(R Z7302 u16 16),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R Z7309 u16 16),(R u1 Z5 1)⟩,⟨Z970,(R Z4575 u120 120),Z970,Z970⟩,⟨Z1756,(R Z5308 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6094,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3688,Z7453,(R Z189 u76 76)⟩,⟨Z1111,(R (R Z4850 u29 29) u93 93),Z1111,Z1111⟩,⟨(R u104 Z1980 104),Z5476,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2748,Z6498,Z2748,Z2748⟩⟩,⟨⟨Z356,Z3877,Z7669,Z356⟩,⟨Z1218,(R (R Z5098 u78 78) u120 120),Z1218,Z1218⟩,⟨(R u107 Z2227 107),(R (R Z5724 u29 29) u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2976 90),Z6865,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z631 45),Z4280,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1534,Z5198,Z1534,Z1534⟩,⟨(R u109 Z2356 109),Z5794,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3202,Z7027,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R Z7339 u16 16),(R u65 Z32 65)⟩,⟨Z1005,Z4704,Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R (R Z5366 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z6178,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z7504,(R u65 Z232 65)⟩,⟨Z1134,Z4873,Z1134,Z1134⟩,⟨(R u104 Z2028 104),Z5500,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R Z2783 u120 120),(R (R Z6600 u64 64) u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4005 u29 29) u93 93),(R (R Z7790 u64 64) u128 128),(R u104 Z389 104)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R (R Z5142 u29 29) u78 78) u93 93),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z5740 u29 29) u93 93),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u43 Z3007 43),(R Z6920 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4469 u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u23 Z1580 23),Z5220,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5836,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3261 u128 128),Z7110,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1028,(R Z4763 u78 78),Z1028,Z1028⟩,⟨(R u104 Z1870 104),Z5387,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2662,(R Z6278 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z272,Z3799,Z7574,Z272⟩,⟨(R u23 Z1155 23),Z4901,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R (R u104 Z2098 104) u120 120),Z5663,(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨(R Z2834 u120 120),Z6702,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R (R Z7851 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R u90 Z1351 90),(R Z5158 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2300 45),Z5756,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3073 u64 64),Z6950,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z813,(R (R Z4524 u29 29) u93 93),Z813,Z813⟩,⟨Z1625,(R (R Z5262 u29 29) u93 93),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z5868,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R Z7183 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,Z7412,(R u65 Z127 65)⟩,⟨Z1095,Z4794,Z1095,Z1095⟩,⟨(R u109 Z1918 109),Z5447,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2693 49),Z6366,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z315,Z3848,(R (R Z7626 u64 64) u128 128),Z315⟩,⟨(R u23 Z1202 23),(R Z5078 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2202,(R (R Z5708 u29 29) u93 93),Z2202,Z2202⟩,⟨Z2893,Z6784,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z531 43),Z4208,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5176 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2322 109),Z5773,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3134 109),(R (R Z6981 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z883,(R (R Z4544 u29 29) u93 93),Z883,Z883⟩,⟨Z1665,(R Z5281 u120 120),Z1665,Z1665⟩,⟨(R u49 Z2525 49),Z5998,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3412,(R (R Z7277 u64 64) u128 128),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R (R Z7319 u16 16) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),Z4588,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1774,Z5312,Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z6110,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3712,Z7463,(R Z193 u76 76)⟩,⟨Z1115,(R (R Z4854 u29 29) u93 93),Z1115,Z1115⟩,⟨(R u104 Z1985 104),Z5481,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2756,Z6522,Z2756,Z2756⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3881,Z7683,(R (R Z377 u16 16) u40 40)⟩,⟨Z1227,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1227,Z1227⟩,⟨(R u107 Z2232 107),(R (R (R Z5728 u29 29) u93 93) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2985 90),Z6886,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4304,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z5204 u120 120),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u109 Z2361 109),(R Z5811 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3208 u128 128),(R (R Z7033 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R (R (R Z7352 u16 16) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1016,(R Z4716 u120 120),Z1016,Z1016⟩,⟨Z1837,(R (R Z5370 u29 29) u93 93),Z1837,Z1837⟩,⟨Z2639,Z6206,Z2639,Z2639⟩⟩,⟨⟨Z249,Z3762,Z7534,Z249⟩,⟨Z1142,Z4880,Z1142,Z1142⟩,⟨Z2048,Z5507,Z2048,Z2048⟩,⟨Z2787,Z6634,Z2787,Z2787⟩⟩,⟨⟨Z393,Z4012,(R (R Z7795 u64 64) u128 128),Z393⟩,⟨(R Z1306 u93 93),(R (R (R Z5146 u29 29) u78 78) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2250 43),(R (R Z5744 u29 29) u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3018 43),(R Z6929 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z753,Z4476,Z753,Z753⟩,⟨(R u23 Z1590 23),Z5249,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u104 Z2476 104),(R Z5847 u120 120),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3321,Z7142,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u92 Z1032 92),(R Z4767 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1877,(R Z5399 u120 120),Z1877,Z1877⟩,⟨Z2669,Z6294,Z2669,Z2669⟩⟩,⟨⟨Z286,Z3813,Z7584,Z286⟩,⟨(R u23 Z1159 23),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5667,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6748 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4157 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1360,(R Z5163 u78 78),Z1360,Z1360⟩,⟨(R u45 Z2307 45),Z5760,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6960,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4532 u29 29) u93 93),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5266 u29 29) u93 93),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z5872,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R (R Z7214 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3660,Z7419,Z141⟩,⟨Z1099,Z4801,Z1099,Z1099⟩,⟨Z1939,Z5452,Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z6386,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z322,Z3859,Z7639,Z322⟩,⟨(R u23 Z1206 23),(R Z5082 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2206,(R (R Z5712 u29 29) u93 93),Z2206,Z2206⟩,⟨Z2947,Z6794,Z2947,Z2947⟩⟩,⟨⟨(R u107 Z557 107),Z4216,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 (R u90 Z1441 90) 92),(R Z5181 u78 78),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u109 Z2328 109),Z5777,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),Z7001,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4548 u29 29) u93 93),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5288 u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z6012,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3433,(R (R Z7292 u64 64) u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7324 u16 16),(R u65 Z24 65)⟩,⟨Z990,(R Z4636 u120 120),Z990,Z990⟩,⟨Z1780,Z5353,Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z6138,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3718,(R (R Z7482 u64 64) u128 128),(R u1 Z205 1)⟩,⟨Z1124,(R (R Z4858 u29 29) u93 93),Z1124,Z1124⟩,⟨Z1996,Z5486,Z1996,Z1996⟩,⟨Z2769,Z6574,Z2769,Z2769⟩⟩,⟨⟨Z381,Z3885,(R (R Z7704 u64 64) u128 128),Z381⟩,⟨Z1244,(R Z5131 u78 78),Z1244,Z1244⟩,⟨(R u107 Z2238 107),(R (R Z5732 u29 29) u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2989,Z6904,Z2989,Z2989⟩⟩,⟨⟨(R Z692 u16 16),Z4308,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u90 Z1558 90),(R (R Z5211 u29 29) u93 93),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5819 u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7064 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,(R Z7366 u16 16),(R u1 Z42 1)⟩,⟨(R u92 Z1020 92),(R Z4752 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1853,Z5374,Z1853,Z1853⟩,⟨Z2646,Z6226,Z2646,Z2646⟩⟩,⟨⟨Z261,Z3767,Z7547,Z261⟩,⟨Z1146,Z4888,Z1146,Z1146⟩,⟨(R u104 Z2080 104),(R (R Z5655 u29 29) u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2795,(R (R Z6650 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u104 Z397 104),Z4048,(R (R Z7816 u64 64) u128 128),(R u104 Z397 104)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5150 u78 78),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u107 Z2270 107),(R (R (R Z5748 u29 29) u93 93) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3035 107),Z6934,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z767,(R Z4500 u120 120),Z767,Z767⟩,⟨Z1605,Z5253,Z1605,Z1605⟩,⟨(R u49 Z2491 49),Z5852,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,(R (R Z7166 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1042,Z4777,Z1042,Z1042⟩,⟨(R u104 Z1882 104),(R Z5412 u120 120),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R Z2676 u120 120),Z6318,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z296,Z3826,Z7601,Z296⟩,⟨(R u23 Z1163 23),(R Z5066 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5674,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z6767 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u90 Z495 90),(R Z4172 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1384 u28 28),(R Z5167 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2311 45),(R Z5764 u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u92 Z3098 92),Z6967,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4536 u29 29) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1652 92),Z5270,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2515 113),(R Z5966 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,Z7229,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3675,Z7426,(R u12 Z156 12)⟩,⟨Z1103,Z4810,Z1103,Z1103⟩,⟨Z1962,(R (R Z5456 u29 29) u93 93),Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z3863,Z7656,Z341⟩,⟨(R u23 Z1210 23),(R Z5086 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2214 43),(R (R Z5716 u29 29) u93 93),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2958,Z6820,Z2958,Z2958⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4240 u120 120),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u92 Z1448 92),(R (R Z5187 u78 78) u120 120),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2332 45),(R Z5783 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3176,Z7007,Z3176,Z3176⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4552 u29 29) u93 93),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5292,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3439,(R Z7298 u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3512,(R Z7330 u16 16),(R u65 Z28 65)⟩,⟨Z996,Z4684,Z996,Z996⟩,⟨(R u43 Z1789 43),Z5361,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z6162,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7492,(R u65 Z221 65)⟩,⟨Z1128,Z4863,Z1128,Z1128⟩,⟨(R Z2020 u40 40),Z5492,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2779,Z6594,Z2779,Z2779⟩⟩,⟨⟨Z385,(R Z3980 u78 78),Z7778,Z385⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z5138 u29 29) u78 78) u93 93),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2242,(R (R Z5736 u29 29) u93 93),Z2242,Z2242⟩,⟨Z2993,(R (R Z6916 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z696,(R (R Z4328 u29 29) u93 93),Z696,Z696⟩,⟨Z1572,Z5216,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5832 u120 120),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,Z7086,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R Z7372 u16 16),(R u65 Z62 65)⟩,⟨(R u92 Z1024 92),(R Z4758 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1862 u40 40),(R Z5378 u120 120),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2650,(R Z6246 u16 16),Z2650,Z2650⟩⟩,⟨⟨Z268,Z3774,Z7569,Z268⟩,⟨(R u23 Z1151 23),Z4897,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u104 Z2088 104),(R (R (R Z5659 u29 29) u93 93) u120 120),(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u23 Z2805 23),(R (R Z6686 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z406,(R Z4144 u78 78),(R (R Z7845 u64 64) u128 128),Z406⟩,⟨(R u92 (R u90 Z1346 90) 92),(R Z5154 u78 78),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u107 Z2276 107),(R (R Z5752 u29 29) u93 93),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3044 107),Z6941,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z775,(R (R Z4514 u29 29) u93 93),Z775,Z775⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5258 u29 29) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2500 49),(R Z5859 u120 120),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3337,(R Z7175 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7406,(R u65 Z116 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4787,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u45 Z1898 45),Z5417,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2680 u120 120),Z6334,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z300,Z3830,Z7607,Z300⟩,⟨(R u23 Z1167 23),(R Z5071 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2176,Z5693,Z2176,Z2176⟩,⟨(R Z2863 u40 40),(R Z6776 u16 16),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4184 u78 78),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u92 Z1391 92),(R Z5171 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2315 109),Z5768,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3111 45),Z6975,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4540 u29 29) u93 93) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1657 92),Z5274,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2521 113),Z5982,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3394,Z7261,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z164,Z3682,Z7435,Z164⟩,⟨Z1107,Z4839,Z1107,Z1107⟩,⟨(R Z1967 u40 40),(R (R (R Z5460 u29 29) u93 93) u120 120),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2737,Z6476,Z2737,Z2737⟩⟩,⟨⟨(R Z351 u87 87),Z3873,Z7662,(R Z351 u87 87)⟩,⟨Z1214,(R Z5093 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2223 43),(R (R Z5720 u29 29) u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2970 u26 26),Z6851,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4269 u29 29) u93 93),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u92 Z1457 92),(R Z5191 u78 78),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2336 45),Z5787,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3182 u64 64),Z7012,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u23 Z941 23),Z4567,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1745,(R Z5303 u120 120),Z1745,Z1745⟩,⟨(R u113 Z2553 113),Z6066,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3455,(R Z7303 u16 16),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z7311 u16 16),(R u1 Z8 1)⟩,⟨Z972,(R Z4576 u120 120),Z972,Z972⟩,⟨Z1768,(R Z5309 u120 120),Z1768,Z1768⟩,⟨(R u113 Z2558 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3707,Z7456,Z190⟩,⟨Z1112,(R (R Z4851 u29 29) u93 93),Z1112,Z1112⟩,⟨(R u104 Z1981 104),(R Z5477 u120 120),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2749,Z6506,Z2749,Z2749⟩⟩,⟨⟨Z359,Z3878,(R (R Z7672 u64 64) u128 128),Z359⟩,⟨Z1219,(R Z5099 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2228 107),(R (R Z5725 u29 29) u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2979 90),Z6874,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4292,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1535,Z5199,Z1535,Z1535⟩,⟨(R u109 Z2357 109),(R Z5798 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7340 u16 16),(R u65 Z34 65)⟩,⟨Z1008,(R Z4712 u120 120),Z1008,Z1008⟩,⟨(R u107 Z1827 107),(R (R Z5367 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2633,Z6186,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7507,(R u65 Z237 65)⟩,⟨Z1136,Z4874,Z1136,Z1136⟩,⟨(R u104 Z2029 104),(R Z5503 u120 120),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z2784 u120 120),Z6610,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z390,(R (R Z4006 u29 29) u93 93),Z7791,Z390⟩,⟨(R Z1278 u26 26),(R (R (R Z5143 u29 29) u78 78) u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2247 43),(R (R Z5741 u29 29) u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R Z6923 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4470 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1581 23),Z5221,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5837,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3262 u128 128),(R (R Z7117 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R Z7388 u16 16),(R u65 Z67 65)⟩,⟨(R u92 Z1029 92),(R (R Z4764 u78 78) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1873,Z5388,Z1873,Z1873⟩,⟨Z2663,(R Z6286 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z273,Z3800,Z7576,Z273⟩,⟨(R u23 Z1156 23),Z4902,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R (R u104 Z2099 104) u120 120),Z5664,(R (R u104 Z2099 104) u120 120),(R (R u104 Z2099 104) u120 120)⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z6706 u64 64) u128 128),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z459,(R Z4151 u78 78),(R (R Z7852 u64 64) u128 128),Z459⟩,⟨(R u90 Z1352 90),(R Z5159 u78 78),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2301 45),(R Z5757 u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6954,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z823,(R (R Z4528 u29 29) u93 93),Z823,Z823⟩,⟨Z1627,(R (R Z5263 u29 29) u93 93),Z1627,Z1627⟩,⟨(R u113 Z2508 113),(R Z5869 u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R Z7184 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z7414,(R u65 Z128 65)⟩,⟨Z1096,(R Z4795 u120 120),Z1096,Z1096⟩,⟨(R u109 Z1924 109),Z5448,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),Z6370,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3849,(R (R Z7629 u64 64) u128 128),(R u23 Z317 23)⟩,⟨(R u23 Z1203 23),(R Z5079 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2203,(R (R Z5709 u29 29) u93 93),Z2203,Z2203⟩,⟨(R u49 Z2902 49),Z6788,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4209 u29 29) u93 93),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1403,(R Z5177 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),Z6983,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4545 u29 29) u93 93),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u92 Z1668 92),Z5282,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2526 49),Z6002,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,(R (R Z7286 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7320 u16 16),(R u65 Z21 65)⟩,⟨Z986,Z4604,Z986,Z986⟩,⟨Z1775,(R (R Z5316 u29 29) u93 93),Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z6114,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z3713,Z7464,Z194⟩,⟨Z1119,(R (R (R Z4855 u29 29) u93 93) u120 120),Z1119,Z1119⟩,⟨Z1988,Z5482,Z1988,Z1988⟩,⟨Z2757,Z6526,Z2757,Z2757⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3882,(R (R Z7684 u64 64) u128 128),(R (R Z378 u16 16) u40 40)⟩,⟨Z1238,(R Z5128 u78 78),Z1238,Z1238⟩,⟨(R u107 Z2233 107),(R (R Z5729 u29 29) u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2986,Z6888,Z2986,Z2986⟩⟩,⟨⟨Z677,Z4305,Z677,Z677⟩,⟨(R (R Z1544 u26 26) u29 29),Z5205,(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u109 Z2363 109),(R Z5812 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3209,(R (R Z7036 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R Z7362 u16 16),(R u1 Z39 1)⟩,⟨(R u92 Z1017 92),(R Z4720 u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1840,(R (R Z5371 u29 29) u93 93),Z1840,Z1840⟩,⟨Z2640,Z6214,Z2640,Z2640⟩⟩,⟨⟨Z255,Z3763,Z7535,Z255⟩,⟨Z1143,Z4881,Z1143,Z1143⟩,⟨(R u104 Z2076 104),Z5508,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2789,Z6638,Z2789,Z2789⟩⟩,⟨⟨(R u104 Z394 104),Z4020,(R (R Z7796 u64 64) u128 128),(R u104 Z394 104)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z5745 u29 29) u93 93),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u107 Z3028 107),(R Z6930 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z756,Z4484,Z756,Z756⟩,⟨Z1591,Z5250,Z1591,Z1591⟩,⟨(R u104 Z2479 104),(R Z5848 u120 120),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3322,(R (R Z7144 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R Z7392 u16 16),(R u65 Z71 65)⟩,⟨(R u92 Z1033 92),Z4769,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1879,Z5401,Z1879,Z1879⟩,⟨Z2670,Z6304,Z2670,Z2670⟩⟩,⟨⟨Z289,Z3816,Z7597,Z289⟩,⟨(R u23 Z1160 23),(R Z5063 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5668 u120 120),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2839 u87 87),Z6757,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4160 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1371,(R Z5164 u78 78),Z1371,Z1371⟩,⟨(R u45 Z2308 45),Z5761,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6962,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z827 u78 78),(R (R Z4533 u29 29) u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5267 u29 29) u93 93),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z5954,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,Z7215,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3671,(R (R Z7422 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1100,(R (R Z4802 u29 29) u93 93),Z1100,Z1100⟩,⟨Z1943,Z5453,Z1943,Z1943⟩,⟨(R u113 Z2718 113),Z6390,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,Z3860,Z7652,Z328⟩,⟨(R u23 Z1207 23),(R Z5083 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2211 43),(R (R (R Z5713 u29 29) u93 93) u120 120),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2949,Z6795,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z558 107),Z4232,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 (R u90 Z1443 90) 92),(R Z5182 u78 78),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨Z2329,Z5778,Z2329,Z2329⟩,⟨Z3158,Z7002,Z3158,Z3158⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4549 u29 29) u93 93),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5289,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),Z6014,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3434,(R Z7294 u16 16),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7325 u16 16),(R u65 Z25 65)⟩,⟨Z992,Z4644,Z992,Z992⟩,⟨Z1781,Z5354,Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6142,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R (R Z7485 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1125,Z4859,Z1125,Z1125⟩,⟨Z2015,Z5487,Z2015,Z2015⟩,⟨Z2770,Z6582,Z2770,Z2770⟩⟩,⟨⟨Z382,Z3886,Z7771,Z382⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5134 u78 78) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 Z2239 107),(R (R Z5733 u29 29) u93 93),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2990 90),Z6905,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z693 u16 16),Z4310,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1560,Z5213,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5820,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R Z7367 u16 16),(R u1 Z43 1)⟩,⟨Z1021,(R Z4753 u78 78),Z1021,Z1021⟩,⟨(R Z1858 u40 40),Z5375,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2647,(R (R Z6230 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z262,Z3769,(R (R Z7560 u64 64) u128 128),Z262⟩,⟨Z1147,Z4892,Z1147,Z1147⟩,⟨(R u104 Z2082 104),(R (R Z5656 u29 29) u93 93),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u23 Z2796 23),Z6674,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4124 u78 78),(R (R Z7829 u64 64) u128 128),(R u104 Z398 104)⟩,⟨(R u90 Z1338 90),(R Z5151 u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2271 107),(R (R (R Z5749 u29 29) u93 93) u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3037 107),Z6935,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z772,Z4504,Z772,Z772⟩,⟨Z1608,Z5255,Z1608,Z1608⟩,⟨(R u49 Z2492 49),Z5854,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,(R (R Z7169 u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7398,(R u1 Z91 1)⟩,⟨(R u23 Z1058 23),Z4781,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨Z1883,(R Z5413 u120 120),Z1883,Z1883⟩,⟨(R Z2677 u120 120),Z6322,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3827,Z7602,(R Z297 u78 78)⟩,⟨(R u23 Z1164 23),(R Z5067 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5684,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R Z6770 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4176 u78 78) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1385 u28 28),(R (R Z5168 u78 78) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),Z5765,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3099 u128 128),Z6969,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4537 u29 29) u93 93) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1653,Z5271,Z1653,Z1653⟩,⟨(R u113 Z2516 113),Z5970,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,Z7233,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3677,Z7429,(R u12 Z158 12)⟩,⟨Z1104,Z4811,Z1104,Z1104⟩,⟨(R Z1964 u40 40),(R (R Z5457 u29 29) u93 93),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2726 113),Z6450,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3864,Z7657,(R Z347 u87 87)⟩,⟨(R u23 Z1211 23),(R Z5087 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u43 Z2217 43),(R (R Z5717 u29 29) u93 93),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2960,Z6824,Z2960,Z2960⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4265,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1450 90) 92),(R (R Z5188 u78 78) u120 120),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u45 Z2333 45),(R Z5784 u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3179 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4556,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5295,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6034,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,(R Z7299 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,(R (R (R Z7331 u16 16) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z999,Z4688,Z999,Z999⟩,⟨Z1807,(R (R Z5363 u29 29) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2616 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3735,Z7494,(R u65 Z225 65)⟩,⟨Z1130,(R Z4864 u120 120),Z1130,Z1130⟩,⟨(R Z2021 u40 40),Z5493,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2780,(R (R Z6597 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u104 Z386 104),Z3985,(R (R Z7781 u64 64) u128 128),(R u104 Z386 104)⟩,⟨(R Z1253 u120 120),(R (R (R Z5139 u29 29) u78 78) u93 93),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2243 43),(R (R Z5737 u29 29) u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,(R Z6917 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z697 u16 16),Z4340,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u23 Z1577 23),Z5217,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5833 u120 120),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,Z7087,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3601,(R Z7374 u16 16),(R u65 Z63 65)⟩,⟨Z1025,(R Z4759 u78 78),Z1025,Z1025⟩,⟨(R Z1863 u40 40),Z5380,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2651,(R Z6258 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z269,Z3793,Z7570,Z269⟩,⟨(R u23 Z1152 23),(R Z4898 u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u104 Z2090 104),(R (R Z5660 u29 29) u93 93),(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u23 Z2807 23),Z6690,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4145 u29 29) u78 78) u93 93),(R (R Z7847 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R Z5155 u78 78),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R Z2294 u76 76),Z5753,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3045 107),Z6942,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z776,(R (R Z4515 u29 29) u93 93),Z776,Z776⟩,⟨(R Z1621 u93 93),(R (R Z5259 u29 29) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2502 49),(R Z5864 u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3339,(R Z7176 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7407,(R u65 Z117 65)⟩,⟨(R Z1091 u87 87),(R (R Z4788 u29 29) u93 93),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1899 45),(R (R Z5443 u29 29) u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),Z6338,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3831,Z7608,(R u23 Z308 23)⟩,⟨(R u23 Z1168 23),(R Z5072 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2177,Z5697,Z2177,Z2177⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4186 u78 78),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u92 Z1392 92),(R Z5172 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2316 109),(R Z5770 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3113 45),Z6977,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4541 u29 29) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,Z5275,Z1659,Z1659⟩,⟨Z2522,Z5984,Z2522,Z2522⟩,⟨Z3395,(R (R Z7264 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z177,Z3683,Z7436,Z177⟩,⟨Z1108,Z4847,Z1108,Z1108⟩,⟨(R Z1969 u40 40),(R (R Z5461 u29 29) u93 93),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2742,Z6478,Z2742,Z2742⟩⟩,⟨⟨(R Z352 u87 87),Z3874,Z7663,(R Z352 u87 87)⟩,⟨Z1215,(R Z5094 u78 78),Z1215,Z1215⟩,⟨(R u43 Z2224 43),(R (R (R Z5721 u29 29) u93 93) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2971 u26 26),Z6852,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,(R (R Z4270 u29 29) u93 93),Z618,Z618⟩,⟨(R u92 (R Z1464 u76 76) 92),(R Z5192 u78 78),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u45 Z2337 45),Z5788,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3184 u64 64),(R (R Z7015 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u23 Z953 23),Z4568,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1746,Z5304,Z1746,Z1746⟩,⟨(R u113 Z2554 113),Z6074,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,(R Z7305 u16 16),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R Z7312 u16 16),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),Z4580,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1771,Z5310,Z1771,Z1771⟩,⟨Z2575,Z6102,Z2575,Z2575⟩⟩,⟨⟨(R Z191 u76 76),Z3708,Z7457,(R Z191 u76 76)⟩,⟨Z1113,(R (R Z4852 u29 29) u93 93),Z1113,Z1113⟩,⟨(R u104 Z1982 104),Z5478,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2750,Z6514,Z2750,Z2750⟩⟩,⟨⟨Z365,Z3879,Z7678,Z365⟩,⟨Z1220,(R Z5100 u78 78),Z1220,Z1220⟩,⟨(R u107 Z2229 107),(R (R Z5726 u29 29) u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2983,(R (R Z6880 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u109 Z657 109),Z4296,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1539,Z5200,Z1539,Z1539⟩,⟨(R u109 Z2358 109),Z5799,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),Z7031,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,(R (R (R Z7342 u16 16) u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1014 u28 28),(R Z4713 u120 120),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1828 107),(R (R Z5368 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2634,Z6190,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R (R Z7511 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1137,Z4875,Z1137,Z1137⟩,⟨(R u104 Z2032 104),(R Z5504 u120 120),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2785,Z6614,Z2785,Z2785⟩⟩,⟨⟨Z391,(R (R Z4007 u29 29) u93 93),Z7792,Z391⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R (R Z5144 u29 29) u78 78) u93 93) u120 120),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2248 43),(R (R Z5742 u29 29) u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3011 43),(R Z6925 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4471 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,(R (R Z5247 u29 29) u93 93),Z1582,Z1582⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5839 u120 120),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3263,Z7138,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R Z7389 u16 16),(R u65 Z68 65)⟩,⟨(R u92 Z1030 92),(R Z4765 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u104 Z1875 104),(R Z5393 u120 120),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2664,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z277,Z3810,(R (R Z7577 u64 64) u128 128),Z277⟩,⟨(R u23 Z1157 23),Z4903,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R (R u104 Z2100 104) u120 120),Z5665,(R (R u104 Z2100 104) u120 120),(R (R u104 Z2100 104) u120 120)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z6710 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4152 u78 78),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u90 Z1353 90),(R (R Z5161 u78 78) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2303 45),Z5758,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6955,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4530 u29 29) u93 93),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R (R Z5264 u29 29) u93 93) u120 120),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2509 113),(R Z5870 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,Z7415,(R u65 Z130 65)⟩,⟨Z1097,Z4796,Z1097,Z1097⟩,⟨(R u109 Z1925 109),Z5449,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z6374,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z318,Z3854,(R (R Z7631 u64 64) u128 128),Z318⟩,⟨(R u23 Z1204 23),(R Z5080 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2204,(R (R Z5710 u29 29) u93 93),Z2204,Z2204⟩,⟨Z2942,Z6789,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4211 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1412,(R (R Z5179 u78 78) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R Z5775 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3139 109),Z6988,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4546 u29 29) u93 93),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1675 u128 128),Z5283,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2527 49),Z6009,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3418,(R (R Z7289 u64 64) u128 128),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7321 u16 16),(R u65 Z22 65)⟩,⟨(R Z988 u87 87),Z4620,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1778,Z5324,Z1778,Z1778⟩,⟨(R u49 Z2591 49),Z6122,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R (R Z7467 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1121,(R (R Z4856 u29 29) u93 93),Z1121,Z1121⟩,⟨Z1989,(R Z5484 u120 120),Z1989,Z1989⟩,⟨Z2759,(R (R Z6530 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3883,(R (R Z7686 u64 64) u128 128),(R (R Z379 u16 16) u40 40)⟩,⟨Z1239,(R Z5129 u78 78),Z1239,Z1239⟩,⟨(R u107 Z2234 107),(R (R Z5730 u29 29) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2987 90),Z6892,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z679,Z4306,Z679,Z679⟩,⟨(R Z1545 u26 26),Z5207,(R Z1545 u26 26),(R Z1545 u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5813 u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3210 u128 128),(R Z7056 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R Z7363 u16 16),(R u1 Z40 1)⟩,⟨Z1018,Z4729,Z1018,Z1018⟩,⟨Z1841,(R (R Z5372 u29 29) u93 93),Z1841,Z1841⟩,⟨Z2642,Z6218,Z2642,Z2642⟩⟩,⟨⟨Z256,Z3764,Z7536,Z256⟩,⟨Z1144,Z4882,Z1144,Z1144⟩,⟨(R u104 Z2077 104),(R (R Z5653 u29 29) u93 93),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2790,Z6642,Z2790,Z2790⟩⟩,⟨⟨(R u104 Z395 104),(R Z4036 u120 120),Z7798,(R u104 Z395 104)⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5148 u78 78),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z5746 u29 29) u93 93),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u107 Z3031 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨(R u23 Z1592 23),Z5251,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2484 u128 128),Z5850,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3323,Z7149,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z87,Z3619,(R (R (R Z7394 u16 16) u64 64) u128 128),Z87⟩,⟨Z1034,(R (R Z4773 u29 29) u93 93),Z1034,Z1034⟩,⟨(R u104 Z1880 104),(R Z5404 u120 120),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2674,Z6306,Z2674,Z2674⟩⟩,⟨⟨(R Z294 u78 78),Z3817,Z7598,(R Z294 u78 78)⟩,⟨(R u23 Z1161 23),(R Z5064 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5670,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,Z6759,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z474 12),(R Z4166 u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1374,(R Z5165 u78 78),Z1374,Z1374⟩,⟨(R u45 Z2309 45),Z5762,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u92 Z3087 92),Z6963,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z828 u76 76),(R (R Z4534 u29 29) u93 93),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5268,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),Z5958,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,Z7218,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3672,Z7423,(R u12 Z150 12)⟩,⟨Z1101,Z4805,Z1101,Z1101⟩,⟨Z1950,(R (R Z5454 u29 29) u93 93),Z1950,Z1950⟩,⟨(R u113 Z2719 113),Z6394,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z331,Z3861,Z7653,Z331⟩,⟨(R u23 Z1208 23),(R (R Z5084 u78 78) u120 120),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2212 43),(R (R Z5714 u29 29) u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2952,Z6801,Z2952,Z2952⟩⟩,⟨⟨(R Z559 u76 76),Z4233,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u92 Z1444 92),(R (R Z5183 u78 78) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2330 45),(R Z5779 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3163,Z7004,Z3163,Z3163⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4550 u29 29) u93 93),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5290,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),Z6018,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3436,(R Z7295 u16 16),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7327 u16 16),(R u65 Z26 65)⟩,⟨Z993,Z4676,Z993,Z993⟩,⟨Z1782,Z5358,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6154,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3721,(R (R Z7487 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1126,Z4860,Z1126,Z1126⟩,⟨(R Z2017 u40 40),(R Z5490 u120 120),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2777,Z6586,Z2777,Z2777⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z3930 u29 29) u93 93),Z7772,(R u104 Z383 104)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5136 u78 78),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2240 107),(R (R (R Z5734 u29 29) u93 93) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2991 90),Z6908,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4325 u29 29) u93 93),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u90 Z1563 90),Z5214,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5821,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u64 64),Z7073,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7368 u16 16),(R u1 Z44 1)⟩,⟨Z1022,(R Z4756 u78 78),Z1022,Z1022⟩,⟨(R Z1859 u40 40),Z5376,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2648,(R Z6234 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z263,Z3771,(R (R Z7563 u64 64) u128 128),Z263⟩,⟨(R u23 Z1149 23),(R Z4894 u120 120),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u104 Z2084 104),(R (R Z5657 u29 29) u93 93),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨(R u23 Z2797 23),Z6678,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u104 Z399 104),(R Z4125 u78 78),(R (R Z7831 u64 64) u128 128),(R u104 Z399 104)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z5152 u78 78),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u107 Z2273 107),(R (R Z5750 u29 29) u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3041 107),Z6937,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z773,Z4512,Z773,Z773⟩,⟨Z1617,Z5256,Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z5856,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3327,(R Z7173 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7399,(R u1 Z92 1)⟩,⟨(R Z1067 u29 29),Z4782,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1887,(R Z5414 u120 120),Z1887,Z1887⟩,⟨Z2678,Z6330,Z2678,Z2678⟩⟩,⟨⟨(R Z298 u78 78),Z3828,Z7603,(R Z298 u78 78)⟩,⟨(R u23 Z1165 23),(R (R Z5069 u78 78) u120 120),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2155,Z5686,Z2155,Z2155⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6771 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4180 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u92 Z1387 92),(R Z5169 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2313 109),Z5766,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R (R Z6970 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4538 u29 29) u93 93) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1654,Z5272,Z1654,Z1654⟩,⟨(R u113 Z2517 113),Z5972,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,Z7234,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3679,Z7430,(R u12 Z159 12)⟩,⟨Z1105,Z4812,Z1105,Z1105⟩,⟨(R Z1965 u40 40),(R (R Z5458 u29 29) u93 93),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2734,Z6458,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),Z3866,Z7658,(R Z349 u87 87)⟩,⟨Z1212,(R Z5090 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2221 43),(R (R Z5718 u29 29) u93 93),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2963,Z6825,Z2963,Z2963⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4267,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u92 (R u90 Z1452 90) 92),(R (R Z5189 u78 78) u120 120),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2334 45),(R Z5785 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3180 u64 64),Z7009,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z932,Z4560,Z932,Z932⟩,⟨Z1731,(R Z5299 u120 120),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6038 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3452,(R Z7300 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,(R Z7334 u16 16),(R u65 Z30 65)⟩,⟨Z1001,(R Z4696 u120 120),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R (R Z5364 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z6170 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z7496,(R u65 Z226 65)⟩,⟨Z1131,Z4866,Z1131,Z1131⟩,⟨Z2022,Z5494,Z2022,Z2022⟩,⟨(R Z2781 u120 120),(R (R Z6598 u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z387,Z3987,Z7787,Z387⟩,⟨Z1254,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1254,Z1254⟩,⟨(R u43 Z2244 43),(R (R Z5738 u29 29) u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3002 43),(R Z6918 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z724,(R Z4356 u120 120),Z724,Z724⟩,⟨Z1578,(R Z5218 u120 120),Z1578,Z1578⟩,⟨Z2435,(R Z5834 u120 120),Z2435,Z2435⟩,⟨(R Z3258 u128 128),Z7098,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u92 Z1026 92),(R Z4760 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1866,Z5381,Z1866,Z1866⟩,⟨Z2653,(R Z6266 u16 16),Z2653,Z2653⟩⟩,⟨⟨Z270,Z3794,Z7571,Z270⟩,⟨(R u23 Z1153 23),(R Z4899 u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u104 Z2093 104),(R (R Z5661 u29 29) u93 93),(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2827,Z6694,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R (R Z7848 u64 64) u128 128),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R Z5156 u78 78),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u45 Z2297 45),Z5754,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3052,(R (R Z6945 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z811,(R (R Z4516 u29 29) u93 93),Z811,Z811⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5260 u29 29) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2505 49),(R Z5865 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R Z7179 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R (R Z7410 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z1093 u93 93),Z4789,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1904 45),Z5445,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2686 49),Z6342,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z309,Z3842,(R (R Z7611 u64 64) u128 128),Z309⟩,⟨(R u23 Z1173 23),(R Z5076 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2178,Z5701,Z2178,Z2178⟩,⟨(R (R Z2865 u40 40) u64 64),Z6779,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4188 u78 78),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u92 Z1394 92),(R (R Z5174 u78 78) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2317 109),Z5771,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3117 45),Z6978,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4542 u29 29) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1662 92),Z5276,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u49 Z2523 49),Z5986,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3399,Z7267,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z186,Z3684,Z7440,Z186⟩,⟨Z1109,Z4848,Z1109,Z1109⟩,⟨(R u104 Z1970 104),(R (R Z5462 u29 29) u93 93),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2743,Z6486,Z2743,Z2743⟩⟩,⟨⟨Z353,Z3875,Z7664,Z353⟩,⟨Z1216,(R Z5095 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2225 43),(R (R Z5722 u29 29) u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2972 u26 26),(R (R Z6855 u64 64) u128 128),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4272 u29 29) u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1519,Z5196,Z1519,Z1519⟩,⟨(R u45 Z2338 45),(R Z5792 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3193,Z7018,Z3193,Z3193⟩⟩,⟨⟨(R u23 Z954 23),Z4572,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1754,Z5305,Z1754,Z1754⟩,⟨(R u113 Z2555 113),Z6086,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37991 ok37991)
