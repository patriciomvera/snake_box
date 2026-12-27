import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s19517 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 10804740110) (lf 2113540) (lf 2113540)) (node (lf 16980091061) (lf 945846087204503566) (lf 16980091061) (lf 16980091061)) (lf 1827025) (lf 3342697)) (node (node (lf 1237015) (lf 1098986069003108385) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 130852889853978) (lf 44535120453701) (lf 44535120453701)) (lf 2023635) (lf 6862900447727854010392)) (node (node (lf 1315079681447600132) (lf 1071939183813246984) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14027448525) (lf 1126007670928080946) (lf 14027448525) (lf 14027448525)) (lf 14093889002893308837950) (lf 7527109338470707314718)) (node (node (lf 64324987412517) (lf 945838390622994444) (lf 64324987412517) (lf 64324987412517)) (lf 8120901657) (lf 3457321) (lf 9372081008709192351820))) (node (node (node (lf 9740205143287027277828) (lf 16778534926) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 17114325167) (lf 137452107366414) (lf 17114325167) (lf 17114325167)) (lf 62129453998121) (lf 3342711)) (node (node (lf 10330428900450345598984) (lf 137452242346054) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 128106595147913) (lf 130855977238554) (lf 128106595147913) (lf 128106595147913)) (lf 16980549813) (lf 8855148809891132719132)) (node (node (lf 11342749833) (lf 1125990075923202056) (lf 11342749833) (lf 11342749833)) (node (lf 14430150867) (lf 137454926839858) (lf 14430150867) (lf 14430150867)) (lf 3162371) (lf 9150566932148176764958)) (node (node (lf 12819292339) (lf 1098968476816801804) (lf 12819292339) (lf 12819292339)) (lf 16846135515) (lf 3408193) (lf 134151224172660))) (node (node (node (lf 42334217707533) (lf 108862456250394) (lf 42334217707533) (lf 42334217707533)) (node (lf 1548465) (lf 738672804676976662) (lf 1548465) (lf 1548465)) (lf 16980517037) (lf 3383707)) (node (node (lf 1286173) (lf 141304023285864) (lf 1286173) (lf 1286173)) (node (lf 14631420108) (lf 9002812838871671652388) (lf 14631420108) (lf 14631420108)) (lf 17114783959) (lf 7379535384781250838556)) (node (node (lf 12684992677) (lf 8560181037701221892104) (lf 12684992677) (lf 12684992677)) (node (lf 14832804037) (lf 9002956972751445442630) (lf 14832804037) (lf 14832804037)) (lf 3326217) (lf 8043618180232095678508)) (node (node (lf 16711622839) (lf 1107993268392067084) (lf 16711622839) (lf 16711622839)) (lf 14832853197) (lf 3293511) (lf 945844441561317384))) (node (node (node (lf 26939175837705) (lf 1157552658589745188) (lf 26939175837705) (lf 26939175837705)) (node (lf 117111747322053) (lf 1126007669049032726) (lf 117111747322053) (lf 117111747322053)) (lf 139654017433774) (lf 8043492064049366286352)) (node (node (lf 999903581619609750) (lf 882780298318807048) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12322848423588720590862) (lf 1071972171041620004) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 17114833147) (lf 9298140883638609985564)) (node (node (lf 16174686383) (lf 137454926495752) (lf 16174686383) (lf 16174686383)) (node (lf 118211661586583) (lf 137454927102034) (lf 118211661586583) (lf 118211661586583)) (lf 3408153) (lf 9150566947541339553850)) (node (node (lf 137451571470514) (lf 134156391448588) (lf 137451571470514) (lf 137451571470514)) (lf 14967038159) (lf 3424597) (lf 141298250317836)))) (node (node (node (node (lf 2483134469) (lf 107762944606222) (lf 2483134469) (lf 2483134469)) (node (lf 4228341791) (lf 1107975676205760526) (lf 4228341791) (lf 4228341791)) (lf 1810641) (lf 3441009)) (node (node (lf 47832447049751) (lf 137452107366433) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333745223) (lf 891810587452260378) (lf 57730333745223) (lf 57730333745223)) (lf 1728691) (lf 6862963498122637312024)) (node (node (lf 12081004709) (lf 945830694041632776) (lf 12081004709) (lf 12081004709)) (node (lf 14027432137) (lf 9002902918560800620594) (lf 14027432137) (lf 14027432137)) (lf 9445881521099733975230) (lf 8043618172535514284062)) (node (node (lf 16443154611) (lf 107756703137804) (lf 16443154611) (lf 16443154611)) (lf 14564384921) (lf 3260715) (lf 9150548947436481200212))) (node (node (node (lf 110511187435657) (lf 801729254424723478) (lf 110511187435657) (lf 110511187435657)) (node (lf 516145) (lf 1107994367903711246) (lf 516145) (lf 516145)) (lf 1621361843598065704) (lf 3506553)) (node (node (lf 10268893321) (lf 141303217799250) (lf 10268893321) (lf 10268893321)) (node (lf 119310502109321) (lf 1099005860212703258) (lf 119310502109321) (lf 119310502109321)) (lf 1135043461982617780) (lf 6862945485923151052828)) (node (node (lf 12416524425) (lf 8560090965708674318344) (lf 12416524425) (lf 12416524425)) (node (lf 48933972369477) (lf 9002902928456405270596) (lf 48933972369477) (lf 48933972369477)) (lf 3260675) (lf 9372062969021915398174)) (node (node (lf 16577388695) (lf 891810587452260364) (lf 16577388695) (lf 16577388695)) (lf 1126021967399051474) (lf 3522881) (lf 725162012505718792))) (node (node (node (lf 9887797112474236461060) (lf 141302814277658) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1515681) (lf 7231862349700968775702) (lf 1515681) (lf 1515681)) (lf 16913399980) (lf 3539327)) (node (node (lf 10478164998020239958028) (lf 16779165857) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1495245659191222284) (lf 7748515306650433257508) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 1144050661371592886) (lf 8043618171436002656284)) (node (node (lf 16040468655) (lf 1126008767621152776) (lf 16040468655) (lf 16040468655)) (node (lf 65426915254355) (lf 9003056051943247773766) (lf 65426915254355) (lf 65426915254355)) (lf 3211535) (lf 9372080995515052818484)) (node (node (lf 12416524441) (lf 130855171833868) (lf 12416524441) (lf 12416524441)) (lf 14832803997) (lf 3490121) (lf 130852689346568))) (node (node (node (lf 82209907429036952849055752) (lf 137449960644644) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 14228750533) (lf 8560235088593331830806) (lf 14228750533) (lf 14228750533)) (lf 13577380161131920359472) (lf 8043618164838932889616)) (node (node (lf 270367) (lf 130851010609160) (lf 270367) (lf 270367)) (node (lf 16040730831) (lf 1126027461198151716) (lf 16040730831) (lf 16040730831)) (lf 1144052860663316666) (lf 9372080982320913285148)) (node (node (lf 11879653521) (lf 1744945164) (lf 11879653521) (lf 11879653521)) (node (lf 9076798002144061571270) (lf 137454927282280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522841) (lf 7896161336625625464904)) (node (node (lf 4094124061) (lf 137455328985100) (lf 4094124061) (lf 4094124061)) (lf 14966972575) (lf 3391835) (lf 115459526115340)))) (node (node (node (node (lf 13745036271621) (lf 141301337702414) (lf 13745036271621) (lf 13745036271621)) (node (lf 4228243487) (lf 945853783786012686) (lf 4228243487) (lf 4228243487)) (lf 2105561) (lf 3539313)) (node (node (lf 118208171548823) (lf 945864784204152902) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729259970569) (lf 130855037599770) (lf 57729259970569) (lf 57729259970569)) (lf 68727597867061) (lf 6346391615862070296604)) (node (node (lf 1491112) (lf 6567779555349635563528) (lf 1491112) (lf 1491112)) (node (lf 14027399313) (lf 1071972171981144114) (lf 14027399313) (lf 14027399313)) (lf 1056895) (lf 9371783745845017919518)) (node (node (lf 9002857885867424759972) (lf 134148203429900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564270233) (lf 3195187) (lf 9150666042126304673878))) (node (node (node (lf 109961364504713) (lf 1157552657650221078) (lf 109961364504713) (lf 109961364504713)) (node (lf 1056825) (lf 137453047005198) (lf 1056825) (lf 1056825)) (lf 136904835670185) (lf 3375485)) (node (node (lf 7969822190145161576584) (lf 1108000967859552338) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560226109437932765320) (lf 16779165722) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826975031351) (lf 9297933718055750565916)) (node (node (lf 8560118009301034107016) (lf 7305793433487435923464) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12544200349672429731908) (lf 1126015368717549636) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3350935) (lf 7896107275837910876200)) (node (node (lf 3825639449) (lf 1098976173398310924) (lf 3825639449) (lf 3825639449)) (lf 6241869853) (lf 3227973) (lf 738678858701897736))) (node (node (node (lf 43432789811215) (lf 16778534938) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105505) (lf 1125990076862726166) (lf 2105505) (lf 2105505)) (lf 140203907735759) (lf 5829873768000938803216)) (node (node (lf 34636696870935) (lf 137455329091700) (lf 34636696870935) (lf 34636696870935)) (node (lf 14832738501) (lf 1126007669988556836) (lf 14832738501) (lf 14832738501)) (lf 66528306077753) (lf 9371783744745506291740)) (node (node (lf 3288702993) (lf 9076743914961557405704) (lf 3288702993) (lf 3288702993)) (node (lf 65426781003799) (lf 137454927003718) (lf 65426781003799) (lf 65426781003799)) (lf 3440913) (lf 7896125297933001785398)) (node (node (lf 4094124059) (lf 1044950569250865164) (lf 4094124059) (lf 4094124059)) (lf 6376087631) (lf 3457359) (lf 1107974028146950152))) (node (node (node (lf 936845490254913672) (lf 1157552659529269298) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 179226167279687) (lf 1099009161029386262) (lf 179226167279687) (lf 179226167279687)) (lf 16175194289) (lf 9372026932528314974224)) (node (node (lf 1319071) (lf 74768535633928) (lf 1319071) (lf 1319071)) (node (lf 131406606491847) (lf 9076897052742051069988) (lf 131406606491847) (lf 131406606491847)) (lf 14020102025498824769596) (lf 7527046288075924013086)) (node (node (lf 168228903354419) (lf 108856348885004) (lf 168228903354419) (lf 168228903354419)) (node (lf 9076798002144061472918) (lf 137455464202358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440925) (lf 8855401035659521736776)) (node (node (lf 4094009373) (lf 107756703137806) (lf 4094009373) (lf 4094009373)) (lf 778321) (lf 3440993) (lf 15973228556)))) (node (node (node (node (lf 40133852274697) (lf 134149076582414) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292335) (lf 1107983372787269646) (lf 12819292335) (lf 12819292335)) (lf 9445732885817342951584) (lf 3211639)) (node (node (lf 117659959230615) (lf 1098987169387544646) (lf 117659959230615) (lf 117659959230615)) (node (lf 119310502125765) (lf 130855171833882) (lf 119310502125765) (lf 119310502125765)) (lf 1675405039931916340) (lf 7526983236581629083676)) (node (node (lf 57727112224777) (lf 8560027915313891016712) (lf 57727112224777) (lf 57727112224777)) (node (lf 185823237144659) (lf 9076843017243103920178) (lf 185823237144659) (lf 185823237144659)) (lf 2105599) (lf 8043735266125826129950)) (node (node (lf 11437260579666835947542) (lf 891802890870751244) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 52232909905947) (lf 3359031) (lf 9372081016405773746266))) (node (node (node (lf 15944059559941) (lf 90170758299674) (lf 15944059559941) (lf 15944059559941)) (node (lf 1564849) (lf 16779165710) (lf 1564849) (lf 1564849)) (lf 136355079848104) (lf 3473789)) (node (node (lf 50031738740763) (lf 141303217979496) (lf 50031738740763) (lf 50031738740763)) (node (lf 14698537165) (lf 7305712384087305895972) (lf 14698537165) (lf 14698537165)) (lf 16712130743) (lf 8043591149838238384156)) (node (node (lf 163831125229612) (lf 9002893888271801679880) (lf 163831125229612) (lf 163831125229612)) (node (lf 121510330785989) (lf 137454926987332) (lf 121510330785989) (lf 121510330785989)) (lf 3514795) (lf 9150548923247225389096)) (node (node (lf 8120639513) (lf 945863679390810124) (lf 8120639513) (lf 8120639513)) (lf 8389369933) (lf 3162439) (lf 1157532865501102088))) (node (node (node (lf 1216014783430656015) (lf 891802890870751265) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 46734143692805) (lf 1071954577915789334) (lf 46734143692805) (lf 46734143692805)) (lf 139654084813006) (lf 6862900443329807499280)) (node (node (lf 34636696838159) (lf 675614712372756488) (lf 34636696838159) (lf 34636696838159)) (node (lf 14832738501) (lf 9002902910864219226148) (lf 14832738501) (lf 14832738501)) (lf 9445854497302812360920) (lf 8043735265026314502172)) (node (node (lf 7583703057) (lf 9076842994153359736840) (lf 7583703057) (lf 7583703057)) (node (lf 119311441649815) (lf 1071984268756713554) (lf 119311441649815) (lf 119311441649815)) (lf 3211543) (lf 8043699252721969889338)) (node (node (lf 104466222637234) (lf 137453047005196) (lf 104466222637234) (lf 104466222637234)) (lf 6376054815) (lf 3293523) (lf 17247092748))) (node (node (node (lf 14228357272) (lf 945863684692525124) (lf 14228357272) (lf 14228357272)) (node (lf 13826064583) (lf 882795691481792538) (lf 13826064583) (lf 13826064583)) (lf 2056437) (lf 6715317487938654404632)) (node (node (lf 1351717) (lf 137448080392200) (lf 1351717) (lf 1351717)) (node (lf 5436448785) (lf 7748515314347014651954) (lf 5436448785) (lf 5436448785)) (lf 9445872513900345000124) (lf 8043591150937750011934)) (node (node (lf 102266796671155) (lf 134148203331596) (lf 102266796671155) (lf 102266796671155)) (lf 8120901717) (lf 3178789) (lf 9372026963314640552008)) (node (node (lf 12685107373) (lf 134148203429902) (lf 12685107373) (lf 12685107373)) (lf 1056849) (lf 3539297) (lf 135250735710220))))) (node (node (node (node (node (lf 872488965) (lf 17247191054) (lf 872488965) (lf 872488965)) (node (lf 12684992669) (lf 1044925280483049486) (lf 12684992669) (lf 12684992669)) (lf 2105567) (lf 3285391)) (node (node (lf 30238650343447) (lf 1098986069875916868) (lf 30238650343447) (lf 30238650343447)) (node (lf 48933166964805) (lf 1107975676205760538) (lf 48933166964805) (lf 48933166964805)) (lf 2023603) (lf 7379409281792660979736)) (node (node (lf 99517413531813) (lf 738665108095582216) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027448521) (lf 7748524321546269409330) (lf 14027448521) (lf 14027448521)) (lf 140204578889967) (lf 7600896314765679738910)) (node (node (lf 64325524299813) (lf 130851950215180) (lf 64325524299813) (lf 64325524299813)) (lf 14564384981) (lf 3522857) (lf 9372026966613175435342))) (node (node (node (lf 9740205152083120300036) (lf 17249026062) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 17114325151) (lf 945864778902454286) (lf 17114325151) (lf 17114325151)) (lf 66527500509225) (lf 3408249)) (node (node (lf 10330573028833030774806) (lf 141304023007302) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 128107132035269) (lf 1098993765584617498) (lf 128107132035269) (lf 128107132035269)) (lf 139104933028053) (lf 9150296715071022415900)) (node (node (lf 15637749925) (lf 7231925392399170682888) (lf 15637749925) (lf 15637749925)) (node (lf 14698586323) (lf 9076897060438632464434) (lf 14698586323) (lf 14698586323)) (lf 3187075) (lf 9298140884738121613342)) (node (node (lf 12282388631) (lf 1107975676205760524) (lf 12282388631) (lf 12282388631)) (lf 14967070931) (lf 3440961) (lf 16778535041))) (node (node (node (lf 42333143932933) (lf 141300532297754) (lf 42333143932933) (lf 42333143932933)) (node (lf 1548449) (lf 891795194289274902) (lf 1548449) (lf 1548449)) (lf 16174915757) (lf 3441023)) (node (node (lf 33537051025421) (lf 141303620681844) (lf 33537051025421) (lf 33537051025421)) (node (lf 1679437) (lf 9076599815166644076580) (lf 1679437) (lf 1679437)) (lf 17114783927) (lf 7527109337371195686940)) (node (node (lf 103365905588388) (lf 1071965572092706824) (lf 103365905588388) (lf 103365905588388)) (node (lf 16443416773) (lf 9076743949046417866822) (lf 16443416773) (lf 16443416773)) (lf 3178765) (lf 8043618181331607306286)) (node (node (lf 12416622761) (lf 137452107366412) (lf 12416622761) (lf 12416622761)) (lf 14832853149) (lf 3342663) (lf 1157540562082611208))) (node (node (node (lf 44533509398537) (lf 141303217422372) (lf 44533509398537) (lf 44533509398537)) (node (lf 116561924391109) (lf 1071965573032230934) (lf 116561924391109) (lf 116561924391109)) (lf 1974385) (lf 6862963493724590800912)) (node (node (lf 122058542678175) (lf 891787497707765768) (lf 122058542678175) (lf 122058542678175)) (node (lf 1504253957957607438) (lf 1126015366570065956) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 140204713140443) (lf 9371927859933582409756)) (node (node (lf 11879686313) (lf 9076897037348888281096) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068487) (lf 1126034061355024466) (lf 135804653068487) (lf 135804653068487)) (lf 3424537) (lf 9298140900131284402234)) (node (node (lf 137451705688242) (lf 135255903092748) (lf 137451705688242) (lf 137451705688242)) (lf 17114587351) (lf 3473749) (lf 97867339808780)))) (node (node (node (node (lf 4630618117) (lf 141300398063630) (lf 4630618117) (lf 4630618117)) (node (lf 8523341883) (lf 137449959620622) (lf 8523341883) (lf 8523341883)) (lf 2105565) (lf 3457393)) (node (node (lf 1252047977422454807) (lf 137452108128324) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 48933166964745) (lf 130853829492762) (lf 48933166964745) (lf 48933166964745)) (lf 1126035163149123762) (lf 8043618169236979400728)) (node (node (lf 12282355881) (lf 1098953083653931016) (lf 12282355881) (lf 12282355881)) (node (lf 16174948557) (lf 9076689894855773044786) (lf 16174948557) (lf 16174948557)) (lf 9445881521099197104318) (lf 8855274911780210950174)) (node (node (lf 12416622757) (lf 108856348983308) (lf 12416622757) (lf 12416622757)) (lf 14564368585) (lf 3309867) (lf 9150666041026793046100))) (node (node (node (lf 110512261177481) (lf 882794047717539862) (lf 110512261177481) (lf 110512261177481)) (node (lf 499769) (lf 137452241600526) (lf 499769) (lf 499769)) (lf 136905372803273) (lf 3539321)) (node (node (lf 119307280507017) (lf 1098993765584617505) (lf 119307280507017) (lf 119307280507017)) (node (lf 128106595131529) (lf 137454523580442) (lf 128106595131529) (lf 128106595131529)) (lf 2023543) (lf 8043537106642709839900)) (node (node (lf 15637881001) (lf 9002812823478508863496) (lf 15637881001) (lf 15637881001)) (node (lf 51132995625029) (lf 9076689904751377694788) (lf 51132995625029) (lf 51132995625029)) (lf 3293443) (lf 9372080983420424912926)) (node (node (lf 9076653869361651925142) (lf 945853783786012684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241869909) (lf 3547567) (lf 1157507576733286408))) (node (node (node (lf 9887797121270329483268) (lf 15973228570) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 2105529) (lf 7305649325995941199894) (lf 2105529) (lf 2105529)) (lf 16107798700) (lf 5829855753602429288464)) (node (node (lf 14832607389) (lf 16779165825) (lf 14832607389) (lf 14832607389)) (node (lf 12249052440094493409292) (lf 8560172045895129923620) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2039929) (lf 8855274910680699322396)) (node (node (lf 16040583343) (lf 8560235080896750436360) (lf 16040583343) (lf 16040583343)) (node (lf 65427317907539) (lf 1126027463479853126) (lf 65427317907539) (lf 65427317907539)) (lf 3244303) (lf 8043618185729653817398)) (node (node (lf 16711622825) (lf 1098987168514752524) (lf 16711622825) (lf 16711622825)) (lf 14832738461) (lf 3391821) (lf 141303217192968))) (node (node (node (lf 96767761850504) (lf 882803394304573490) (lf 96767761850504) (lf 96767761850504)) (node (lf 1630279) (lf 1071972170102095894) (lf 1630279) (lf 1630279)) (lf 13577380161131920359472) (lf 7896107262643771342864)) (node (node (lf 270365) (lf 1098953083653816328) (lf 270365) (lf 270365)) (node (lf 14966972615) (lf 1099009161968910372) (lf 14966972615) (lf 14966972615)) (lf 2072701) (lf 6862945487022662680606)) (node (node (lf 16174686377) (lf 90162369511436) (lf 16174686377) (lf 16174686377)) (node (lf 8191327264458147414166) (lf 1126034062831419496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244315) (lf 8855392028460266979400)) (node (node (lf 8389107771) (lf 137455463219212) (lf 8389107771) (lf 8389107771)) (lf 17114587295) (lf 3318163) (lf 141301337702412)))) (node (node (node (node (lf 40133315338245) (lf 141302814277646) (lf 40133315338245) (lf 40133315338245)) (node (lf 8523341871) (lf 1044932977064558606) (lf 8523341871) (lf 8523341871)) (lf 1777825) (lf 3178869)) (node (node (lf 118209782161559) (lf 1157540566243360838) (lf 118209782161559) (lf 118209782161559)) (node (lf 99135754527527676485877768) (lf 1098986069003108378) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66528305913909) (lf 6715326497336932417564)) (node (node (lf 1491118) (lf 7231862342004387381256) (lf 1491118) (lf 1491118)) (node (lf 16174948497) (lf 1126015367509590066) (lf 16174948497) (lf 16174948497)) (lf 1056893) (lf 7896107270340352737310)) (node (node (lf 1499191) (lf 16777429004) (lf 1499191) (lf 1499191)) (lf 16711884953) (lf 3277107) (lf 9372081014206750490710))) (node (node (node (lf 109962438246537) (lf 1157559254720086038) (lf 109962438246537) (lf 109962438246537)) (node (lf 96718788214909369626001440) (lf 1099005860212703246) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136355549880520) (lf 3391869)) (node (node (lf 32437673631771) (lf 1157560358258262098) (lf 32437673631771) (lf 32437673631771)) (node (lf 8560262138234951729288) (lf 137455328985114) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1684415537923154006) (lf 6862972507520915324956)) (node (node (lf 385069) (lf 7748515291257270468616) (lf 385069) (lf 385069)) (node (lf 12544308438262711230546) (lf 1126027463345635396) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3416479) (lf 9371846801737359360040)) (node (node (lf 8120639541) (lf 1107983372787269644) (lf 8120639541) (lf 8120639541)) (lf 6241820749) (lf 3260741) (lf 801729253485199368))) (node (node (node (lf 43433863553039) (lf 17249026074) (lf 43433863553039) (lf 43433863553039)) (node (lf 9445588753034933305504) (lf 7231925400095752077334) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 140203907735727) (lf 6862891436130552741904)) (node (node (lf 52228882915351) (lf 137455463571574) (lf 52228882915351) (lf 52228882915351)) (node (lf 1679557) (lf 7748524313849688014884) (lf 1679557) (lf 1679557)) (lf 113643749955258445950812216) (lf 8043681221830785957916)) (node (node (lf 7583703085) (lf 1126015364691017736) (lf 7583703085) (lf 7583703085)) (node (lf 65426780905495) (lf 9076897071433748742214) (lf 65426780905495) (lf 65426780905495)) (lf 3457297) (lf 9150539923744552026166)) (node (node (lf 4228341811) (lf 130855977238540) (lf 4228341811) (lf 4228341811)) (lf 8523604059) (lf 3162451) (lf 1157560353292206088))) (node (node (node (lf 12147990681) (lf 141303217537074) (lf 12147990681) (lf 12147990681)) (node (lf 179226167328839) (lf 1108016360284143638) (lf 179226167328839) (lf 179226167328839)) (lf 16175145137) (lf 9372062961325334003728)) (node (node (lf 1319069) (lf 738665108095483912) (lf 1319069) (lf 1319069)) (node (lf 1071978771065200838) (lf 1126034058268016676) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1711438235534327868) (lf 8043555122140730982430)) (node (node (lf 168229171789875) (lf 115454223958028) (lf 168229171789875) (lf 168229171789875)) (node (lf 9076798001593970114710) (lf 1126035163148370036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473693) (lf 9150548940839411433544)) (node (node (lf 8389107757) (lf 108856348983310) (lf 8389107757) (lf 8389107757)) (lf 761945) (lf 3473761) (lf 17248927756)))) (node (node (node (node (lf 40134926016521) (lf 141303619682318) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819292319) (lf 137450899259406) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 3252619)) (node (node (lf 963870386419859607) (lf 1157559257941311558) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 128106595147973) (lf 1098987168514752538) (lf 128106595147973) (lf 128106595147973)) (lf 1675407238955171892) (lf 7600770212876601507868)) (node (node (lf 89464347826477860678565896) (lf 1071946880394756104) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 185823505580115) (lf 1126027462137675826) (lf 185823505580115) (lf 185823505580115)) (lf 2105597) (lf 8043744273325080887326)) (node (node (lf 11437512784544570728470) (lf 945846087204503564) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1558297154291458130) (lf 3424567) (lf 9372081032898448162936))) (node (node (node (lf 42332338626565) (lf 97867339808794) (lf 42332338626565) (lf 42332338626565)) (node (lf 1564833) (lf 1108019656671526926) (lf 1564833) (lf 1564833)) (lf 1117024664621220008) (lf 3506557)) (node (node (lf 1270046982769180699) (lf 1157559260223012968) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1695949) (lf 7748434241857140441124) (lf 1695949) (lf 1695949)) (lf 140204444672215) (lf 6863008536317934354460)) (node (node (lf 1417261) (lf 9076680864566774104072) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 9076897070334237114436) (lf 14832804051) (lf 14832804051)) (lf 3547567) (lf 9372026945722454507560)) (node (node (lf 12416639157) (lf 1044942872669356044) (lf 12416639157) (lf 12416639157)) (lf 6241755165) (lf 3211591) (lf 891787497707937800))) (node (node (node (lf 1216014783430770703) (lf 891802896977936420) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1459208065542299652) (lf 9002812831175090257942) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 139654084812974) (lf 7379409277394614468624)) (node (node (lf 52228882882575) (lf 74768535617544) (lf 52228882882575) (lf 52228882882575)) (node (lf 1695823) (lf 9076689887159191650340) (lf 1695823) (lf 1695823)) (lf 9445854497302812229816) (lf 8043744272225569259548)) (node (node (lf 11879702701) (lf 1126027459319103496) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 1126027464285159506) (lf 122609976631495) (lf 122609976631495)) (lf 3277079) (lf 8043708259921224646714)) (node (node (lf 1126004373065261234) (lf 130857453813772) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 8523603999) (lf 3342675) (lf 88520752545804))) (node (node (node (lf 116560313417880) (lf 1157540566109143108) (lf 116560313417880) (lf 116560313417880)) (node (lf 14362935495) (lf 891802890870751258) (lf 14362935495) (lf 14362935495)) (lf 2007251) (lf 6862891440528599253016)) (node (node (lf 1315079681447624741) (lf 7231799291609604079624) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 7583965257) (lf 8560172053591711318066) (lf 7583965257) (lf 7583965257)) (lf 2089087) (lf 6863008537417445982238)) (node (node (lf 1482805) (lf 16777330700) (lf 1482805) (lf 1482805)) (lf 5973385241) (lf 3195173) (lf 9298276015816687157320)) (node (node (lf 12685107357) (lf 135247849275406) (lf 12685107357) (lf 12685107357)) (lf 106390194915959185433296928) (lf 3178857) (lf 16778534924))))) (node (node (node (node (node (lf 2483101701) (lf 90170758299662) (lf 2483101701) (lf 2483101701)) (node (lf 16980091053) (lf 130852889853966) (lf 16980091053) (lf 16980091053)) (lf 1826977) (lf 3375473)) (node (node (lf 47830836387863) (lf 1157559257807093828) (lf 47830836387863) (lf 47830836387863)) (node (lf 57729259987013) (lf 137449959620634) (lf 57729259987013) (lf 57729259987013)) (lf 2056403) (lf 7895918115857467949080)) (node (node (lf 11544101029) (lf 882780298318921736) (lf 11544101029) (lf 11544101029)) (node (lf 16174948559) (lf 8560181060790966075442) (lf 16174948559) (lf 16174948559)) (lf 140204578824415) (lf 7822257243650597011486)) (node (node (lf 103915996995749) (lf 1107967979624251404) (lf 103915996995749) (lf 103915996995749)) (lf 14564384969) (lf 3162411) (lf 9372062995410194464846))) (node (node (node (lf 9740205152083657170948) (lf 88520752578582) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516157) (lf 1044943972181000206) (lf 516157) (lf 516157)) (lf 1621361844068098120) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 1044950573076250706) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912455598217) (lf 137453047005210) (lf 114912455598217) (lf 114912455598217)) (lf 139104933028021) (lf 9297870667660967264284)) (node (node (lf 11879653513) (lf 7305712368694143107080) (lf 11879653513) (lf 11879653513)) (node (lf 119861130461395) (lf 1126034059207540786) (lf 119861130461395) (lf 119861130461395)) (lf 3195139) (lf 9371927861033094037534)) (node (node (lf 16577388723) (lf 137449959620620) (lf 16577388723) (lf 16577388723)) (lf 16846151899) (lf 3473729) (lf 88519812939784))) (node (node (node (lf 42334217805837) (lf 115459526115354) (lf 42334217805837) (lf 42334217805837)) (node (lf 2105533) (lf 130851950247958) (lf 2105533) (lf 2105533)) (lf 16980222125) (lf 3473791)) (node (node (lf 51129237069837) (lf 141303754899574) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535388872717) (lf 1125997774383759396) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871) (lf 7600896313666168111132)) (node (node (lf 1433647) (lf 9002902895471056437256) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 1126015368851767366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244301) (lf 9372080992216517935150)) (node (node (lf 12416622745) (lf 945864778902454284) (lf 12416622745) (lf 12416622745)) (lf 14832804045) (lf 3424585) (lf 1044923633363648520))) (node (node (node (lf 82209907429036952849072140) (lf 1098968479837356068) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 13691846853) (lf 9002902903167637831702) (lf 13691846853) (lf 13691846853)) (lf 1657395039200673872) (lf 7896026197850478526480)) (node (node (lf 999903581619609750) (lf 945830694041518088) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12322848423588720590862) (lf 1071984265669705764) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 16980599003) (lf 9372026939125384740892)) (node (node (lf 11879686289) (lf 1126034056388968456) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 1126035160866668626) (lf 122609976533143) (lf 122609976533143)) (lf 3473689) (lf 9371927876426256826426)) (node (node (lf 4094124085) (lf 16779165708) (lf 4094124085) (lf 4094124085)) (lf 14967038111) (lf 3359063) (lf 107762944606220)))) (node (node (node (node (lf 4630814725) (lf 108862456250382) (lf 4630814725) (lf 4630814725)) (node (lf 4228309023) (lf 882803388063301646) (lf 4228309023) (lf 4228309023)) (lf 1810593) (lf 3482023)) (node (node (lf 1252047979033067543) (lf 137452107866180) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 57729259986953) (lf 137450899259418) (lf 57729259986953) (lf 57729259986953)) (lf 2007157) (lf 9372080980121890029592)) (node (node (lf 12215238824) (lf 1107960283042889736) (lf 12215238824) (lf 12215238824)) (node (lf 14027432081) (lf 1126008770439725106) (lf 14027432081) (lf 14027432081)) (lf 9445881518900173848766) (lf 9150422816960100646942)) (node (node (lf 12685058213) (lf 115454224056332) (lf 12685058213) (lf 12685058213)) (lf 14564368537) (lf 3457327) (lf 9372062998708729348180))) (node (node (node (lf 110512261243017) (lf 1157533965952270358) (lf 110512261243017) (lf 110512261243017)) (node (lf 499761) (lf 130855977238542) (lf 499761) (lf 499761)) (lf 136905372803241) (lf 3187075)) (node (node (lf 12416393353) (lf 1098993768604794962) (lf 12416393353) (lf 12416393353)) (node (lf 8560262142083443769540) (lf 134156391448602) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 69827109511223) (lf 6862963500321660567580)) (node (node (lf 15637749897) (lf 9076599799773481287688) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045651) (lf 1126008771647684676) (lf 64327672045651) (lf 64327672045651)) (lf 3318163) (lf 8043618178033072422952)) (node (node (lf 3825655833) (lf 1044932977064558604) (lf 3825655833) (lf 3825655833)) (lf 6241869901) (lf 3178821) (lf 88519813054472))) (node (node (node (lf 9887797121271134789636) (lf 134151224066074) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1450145) (lf 8560027923010472411158) (lf 1450145) (lf 1450145)) (lf 138554572898476) (lf 6715299469142098378768)) (node (node (lf 120958896832669) (lf 17249026286) (lf 120958896832669) (lf 120958896832669)) (node (lf 14027432133) (lf 1071964474460110884) (lf 14027432133) (lf 14027432133)) (lf 66528440393833) (lf 9150422815860589019164)) (node (node (lf 130854635831471) (lf 1071972169162571784) (lf 130854635831471) (lf 130854635831471)) (node (lf 65426781003847) (lf 1099009164250611782) (lf 65426781003847) (lf 65426781003847)) (lf 3375377) (lf 7822320307239519846454)) (node (node (lf 16711622809) (lf 1107994367903711244) (lf 16711622809) (lf 16711622809)) (lf 16980353181) (lf 3457357) (lf 1098966828892192776))) (node (node (node (lf 114359947894920) (lf 945853789087875122) (lf 114359947894920) (lf 114359947894920)) (node (lf 1468220762757857351) (lf 9002956946363166375958) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16175194345) (lf 8043681215233716191248)) (node (node (lf 270361) (lf 1107960283042775048) (lf 270361) (lf 270361)) (node (lf 16040714439) (lf 1108016361223667748) (lf 16040714439) (lf 16040714439)) (lf 1711438235534524508) (lf 8043537107742221467678)) (node (node (lf 16174686353) (lf 97859890429964) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571222) (lf 1126035162343063656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277083) (lf 9150539933640156676168)) (node (node (lf 4094074909) (lf 801723200399654926) (lf 4094074909) (lf 4094074909)) (lf 778333) (lf 3375457) (lf 127554154201100)))) (node (node (node (node (lf 40133852209157) (lf 17248927758) (lf 40133852209157) (lf 40133852209157)) (node (lf 8523341855) (lf 130853829492750) (lf 8523341855) (lf 8523341855)) (lf 2105553) (lf 3277173)) (node (node (lf 100066162573463) (lf 1157552660871446598) (lf 100066162573463) (lf 100066162573463)) (node (lf 99135754527527676485861384) (lf 137452107366426) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727329169461) (lf 6862900449926877265948)) (node (node (lf 1384489) (lf 7305649318299359805448) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 1071984266609229874) (lf 1728595) (lf 1728595)) (lf 1056889) (lf 8043681222930297585694)) (node (node (lf 31339772796951) (lf 801730896981164044) (lf 31339772796951) (lf 31339772796951)) (lf 1794139) (lf 3309875) (lf 9372026973210245202010))) (node (node (node (lf 109962438312073) (lf 1157560354231730198) (lf 109962438312073) (lf 109962438312073)) (node (lf 1564861) (lf 1108013059601661966) (lf 1564861) (lf 1564861)) (lf 136355549880488) (lf 3416479)) (node (node (lf 50029859676187) (lf 137453047652434) (lf 50029859676187) (lf 50029859676187)) (node (lf 8560262142083443769480) (lf 137455463219226) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1684412239320891446) (lf 8043564128240474112028)) (node (node (lf 483373) (lf 8560172030501967134728) (lf 483373) (lf 483373)) (node (lf 12544308438262711230532) (lf 1099009164116394052) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3449251) (lf 9150539916047970631720)) (node (node (lf 3825541145) (lf 137450899259404) (lf 3825541145) (lf 3825541145)) (lf 8389369941) (lf 3293509) (lf 882780298318979080))) (node (node (node (lf 1215997190170869775) (lf 801730904430362660) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1613893) (lf 7305712376390724501526) (lf 1613893) (lf 1613893)) (lf 132507191861423) (lf 8043483056850111528976)) (node (node (lf 52228882915343) (lf 141304023400566) (lf 52228882915343) (lf 52228882915343)) (node (lf 1810637) (lf 8560181053094384680996) (lf 1810637) (lf 1810637)) (lf 113643749955258445145505848) (lf 8043699236229295472668)) (node (node (lf 3288670225) (lf 1071984263790657544) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038939215052822) (lf 1126034060549718086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490065) (lf 9372080996614564446262)) (node (node (lf 4228341787) (lf 1098993765584617484) (lf 4228341787) (lf 4228341787)) (lf 6376087583) (lf 3195219) (lf 137449759113224))) (node (node (node (lf 14295670937) (lf 137450900168754) (lf 14295670937) (lf 14295670937)) (node (lf 118211393167559) (lf 137454926610454) (lf 118211393167559) (lf 118211393167559)) (lf 9445818464106941382832) (lf 9372080975723843518480)) (node (node (lf 1319065) (lf 801715503818194952) (lf 1319065) (lf 1319065)) (node (lf 5436465229) (lf 1126035157779660836) (lf 5436465229) (lf 5436465229)) (lf 14020102025498824769596) (lf 9371720695450234617886)) (node (node (lf 168229171806259) (lf 127550328258572) (lf 168229171806259) (lf 168229171806259)) (lf 5973401685) (lf 3490077) (lf 9371909869724328706120)) (node (node (lf 8389107741) (lf 115454224056334) (lf 8389107741) (lf 8389107741)) (lf 761937) (lf 3490145) (lf 134151224066060)))) (node (node (node (node (lf 40134926082057) (lf 135250735710222) (lf 40134926082057) (lf 40134926082057)) (node (lf 17114325175) (lf 130855037599758) (lf 17114325175) (lf 17114325175)) (lf 66528037642313) (lf 3277175)) (node (node (lf 117659959279767) (lf 1107994370789785670) (lf 117659959279767) (lf 117659959279767)) (node (lf 110514274869385) (lf 1107994367903711258) (lf 110514274869385) (lf 110514274869385)) (lf 16980582645) (lf 7895918118056491204636)) (node (node (lf 11879653541) (lf 9002749773083725561864) (lf 11879653541) (lf 11879653541)) (node (lf 185823505596499) (lf 1099009162908434482) (lf 185823505596499) (lf 185823505596499)) (lf 2105593) (lf 9150548917749667250206)) (node (node (lf 12416639155) (lf 1044925280483049484) (lf 12416639155) (lf 12416639155)) (lf 1558297154291458074) (lf 3350935) (lf 10805583884))) (node (node (node (lf 24740957921293) (lf 107762944606234) (lf 24740957921293) (lf 24740957921293)) (node (lf 2105535) (lf 137455328985102) (lf 2105535) (lf 2105535)) (lf 1117024664621220008) (lf 3539325)) (node (node (lf 1270064576834273307) (lf 1157560359734657128) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1794253) (lf 8560090981101837107236) (lf 1794253) (lf 1794253)) (lf 140204444672183) (lf 7896026204447548293148)) (node (node (lf 3020201997) (lf 1126007668109508616) (lf 3020201997) (lf 3020201997)) (node (lf 14295916741) (lf 1126034060415500356) (lf 14295916741) (lf 14295916741)) (lf 3178761) (lf 9372080988917983051816)) (node (node (lf 12416639145) (lf 130855037599756) (lf 12416639145) (lf 12416639145)) (lf 8389369885) (lf 3227975) (lf 891787501667663880))) (node (node (node (lf 9346855575561) (lf 891802894830452772) (lf 9346855575561) (lf 9346855575561)) (node (lf 1459212463588810756) (lf 1125997773444235286) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 131957436039342) (lf 7526983229984559317008)) (node (node (lf 86441664369572614550765582) (lf 738665108095467528) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535523106831) (lf 1126008769500200996) (lf 44535523106831) (lf 44535523106831)) (lf 9445854497302006923448) (lf 8855419025868775440412)) (node (node (lf 11879702697) (lf 1099009160089862152) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631447) (lf 1099009165055918162) (lf 122609976631447) (lf 122609976631447)) (lf 3326231) (lf 8043735281518988918842)) (node (node (lf 1126004373065261234) (lf 1099005860212703244) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 14967070935) (lf 3375445) (lf 10804740108))) (node (node (node (lf 14228553880) (lf 1157552660737228868) (lf 14228553880) (lf 14228553880)) (node (lf 14362984647) (lf 945846087204503578) (lf 14362984647) (lf 14362984647)) (lf 2007219) (lf 7895909108658213191704)) (node (node (lf 1315075283132653572) (lf 7305586267904576503816) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 5436416017) (lf 1071964475399634994) (lf 5436416017) (lf 5436416017)) (lf 1720445434923499614) (lf 8043600158137004769310)) (node (node (lf 31339638579237) (lf 882787994900283404) (lf 31339638579237) (lf 31339638579237)) (lf 8120901705) (lf 3309861) (lf 9372062992111659581512)) (node (node (lf 12685058221) (lf 16777429006) (lf 12685058221) (lf 12685058221)) (lf 1827037) (lf 3211625) (lf 17249026060))))) (node (node (node (node (node (lf 4630585349) (lf 97867339808782) (lf 4630585349) (lf 4630585349)) (node (lf 16980091037) (lf 1098968476816801806) (lf 16980091037) (lf 16980091037)) (lf 1810649) (lf 3408241)) (node (node (lf 47832447000599) (lf 1157560357318737988) (lf 47832447000599) (lf 47832447000599)) (node (lf 40136939708425) (lf 882803388063301658) (lf 40136939708425) (lf 40136939708425)) (lf 2056371) (lf 8043492068447412797464)) (node (node (lf 12080971941) (lf 891787497707880456) (lf 12080971941) (lf 12080971941)) (node (lf 14027448465) (lf 1071965574911279154) (lf 14027448465) (lf 14027448465)) (lf 140204578824383) (lf 7896044219945569435678)) (node (node (lf 12148170917) (lf 137449019981836) (lf 12148170917) (lf 12148170917)) (lf 16711885015) (lf 3244331) (lf 9372081009808703979598))) (node (node (node (lf 92919001391241) (lf 738678859641421846) (lf 92919001391241) (lf 92919001391241)) (node (lf 516153) (lf 1098987168514752526) (lf 516153) (lf 516153)) (lf 1621357445551554600) (lf 3473785)) (node (node (lf 10330573028833030774792) (lf 1157552661676752978) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 128107668906181) (lf 130857453813786) (lf 128107668906181) (lf 128107668906181)) (lf 136905641074869) (lf 9371657643955939688476)) (node (node (lf 15637815465) (lf 7748434226463977652232) (lf 15637815465) (lf 15637815465)) (node (lf 1744981) (lf 1126035158719184946) (lf 1744981) (lf 1744981)) (lf 3227907) (lf 9372026940224896368670)) (node (node (lf 12819292311) (lf 882803388063301644) (lf 12819292311) (lf 12819292311)) (lf 16846119123) (lf 3506497) (lf 88519812956168))) (node (node (node (lf 9887652997286160605188) (lf 141301337702426) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1515697) (lf 137449020014614) (lf 1515697) (lf 1515697)) (lf 16913400012) (lf 3506559)) (node (node (lf 10478164998020239958042) (lf 16779165729) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 51132458639373) (lf 7305793448880598712356) (lf 51132458639373) (lf 51132458639373)) (lf 140204310192311) (lf 7822257242551085383708)) (node (node (lf 1360121175547961358) (lf 9076689871766028861448) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1761367) (lf 1071984267951407174) (lf 1761367) (lf 1761367)) (lf 3293453) (lf 8043618184630142189620)) (node (node (lf 16711622837) (lf 1044943972181000204) (lf 16711622837) (lf 16711622837)) (lf 16980353237) (lf 3457353) (lf 1157552656710696968))) (node (node (node (lf 82209907429036952849072136) (lf 1157559255659610148) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 14228717765) (lf 1126008768560676886) (lf 14228717765) (lf 14228717765)) (lf 1657395039200477232) (lf 7379535378184181071888)) (node (node (lf 1318945) (lf 1044909887320064008) (lf 1318945) (lf 1318945)) (node (lf 14027448519) (lf 9003056033251550101540) (lf 14027448519) (lf 14027448519)) (lf 17114816731) (lf 9372062967922403770396)) (node (node (lf 16174686381) (lf 1126035155900612616) (lf 16174686381) (lf 16174686381)) (node (lf 135804116066455) (lf 1099009166532313192) (lf 135804116066455) (lf 135804116066455)) (lf 3490073) (lf 9372080998813587701818)) (node (node (lf 4094124077) (lf 1108019656671526924) (lf 4094124077) (lf 4094124077)) (lf 17114587343) (lf 3359067) (lf 108862456250380)))) (node (node (node (node (lf 1122313) (lf 115459526115342) (lf 1122313) (lf 1122313)) (node (lf 8523341879) (lf 891810587452260366) (lf 8523341879) (lf 8523341879)) (lf 1777873) (lf 3506545)) (node (node (lf 1252047979033116695) (lf 141304022990916) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 48933166948361) (lf 1044942872669356058) (lf 48933166948361) (lf 48933166948361)) (lf 68727597867093) (lf 6198817663272125448220)) (node (node (lf 1425576) (lf 137448080490504) (lf 1425576) (lf 1425576)) (node (lf 16174948553) (lf 8560235103986494619698) (lf 16174948553) (lf 16174948553)) (lf 2105473) (lf 9297996769550045495326)) (node (node (lf 16443154597) (lf 15972122636) (lf 16443154597) (lf 16443154597)) (lf 16711885001) (lf 3162419) (lf 9372081013107238862932))) (node (node (node (lf 92369178460297) (lf 1157540563022135318) (lf 92369178460297) (lf 92369178460297)) (node (lf 466993) (lf 1098993765584617486) (lf 466993) (lf 466993)) (lf 132506789159081) (lf 3219847)) (node (node (lf 14563877001) (lf 1098993766457311314) (lf 14563877001) (lf 14563877001)) (node (lf 7969930299079227113608) (lf 135255903092762) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 66528440148023) (lf 8043555121041219354652)) (node (node (lf 128104447385737) (lf 1125997772504711176) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158341) (lf 9002956971651933814852) (lf 64327135158341) (lf 64327135158341)) (lf 3326211) (lf 7822320299542938452008)) (node (node (lf 8120639543) (lf 130853829492748) (lf 8120639543) (lf 8120639543)) (lf 8389369947) (lf 3195205) (lf 141296371187720))) (node (node (node (lf 25840603766799) (lf 135250735710234) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105521) (lf 1071946881334280214) (lf 2105521) (lf 2105521)) (lf 16913105068) (lf 7895891089861657165840)) (node (node (lf 17044242358287) (lf 137455328985121) (lf 17044242358287) (lf 17044242358287)) (node (lf 1712333) (lf 9076680879959936892964) (lf 1712333) (lf 1712333)) (lf 66528440393817) (lf 9297996768450533867548)) (node (node (lf 3288719377) (lf 9002956938666584981512) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 1108016363505369158) (lf 47834326425623) (lf 47834326425623)) (lf 3408145) (lf 9150485880549023481910)) (node (node (lf 1531963) (lf 137452241600524) (lf 1531963) (lf 1531963)) (lf 6376087639) (lf 3359055) (lf 1157559253780561928))) (node (node (node (lf 114361021759633) (lf 1157540564901183538) (lf 114361021759633) (lf 114361021759633)) (node (lf 179225630408775) (lf 1126015365630541846) (lf 179225630408775) (lf 179225630408775)) (lf 16175194321) (lf 9371846788543219826704)) (node (node (lf 270353) (lf 137448080375816) (lf 270353) (lf 270353)) (node (lf 16040845519) (lf 137454926725156) (lf 16040845519) (lf 16040845519)) (lf 1711438235534524476) (lf 6862963501421172195358)) (node (node (lf 1466419) (lf 107756703039500) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 137455329984628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391773) (lf 9371900862525073948744)) (node (node (lf 8389107765) (lf 137449019981838) (lf 8389107765) (lf 8389107765)) (lf 778329) (lf 3408225) (lf 141302814277644)))) (node (node (node (node (lf 22541666230281) (lf 134148203487246) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819325103) (lf 1098976173398310926) (lf 12819325103) (lf 12819325103)) (lf 1712289) (lf 3309941)) (node (node (lf 117658348617879) (lf 141303217700934) (lf 117658348617879) (lf 117658348617879)) (node (lf 114912455614661) (lf 945864778902454298) (lf 114912455614661) (lf 114912455614661)) (lf 1675407239156768852) (lf 7379409283991684235292)) (node (node (lf 26940786647049) (lf 7748371176069194350600) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033618231379) (lf 9003056040948131495986) (lf 50033618231379) (lf 50033618231379)) (lf 1056881) (lf 8043699237328807100446)) (node (node (lf 65424633258007) (lf 882795691481792524) (lf 65424633258007) (lf 65424633258007)) (lf 51133398278171) (lf 3326259) (lf 9372063002007264231514))) (node (node (node (lf 900812294652559497) (lf 137449759227926) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1564857) (lf 134156391448590) (lf 1564857) (lf 1564857)) (lf 131957033337000) (lf 3441021)) (node (node (lf 50031738724379) (lf 141304023105618) (lf 50031738724379) (lf 50031738724379)) (node (lf 8560262142083443753096) (lf 7231925407792333471780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16712130775) (lf 6862999529118679597084)) (node (node (lf 483375) (lf 1071964472581062664) (lf 483375) (lf 483375)) (node (lf 119311307530437) (lf 1108016363371151428) (lf 119311307530437) (lf 119311307530437)) (lf 3482023) (lf 8855401018067335692328)) (node (node (lf 8120639529) (lf 891820483057057804) (lf 8120639529) (lf 8120639529)) (lf 6241820701) (lf 3342661) (lf 882794046778015752))) (node (node (node (lf 1216014782356914191) (lf 882795697723179044) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 46734412161093) (lf 8560090973405255712790) (lf 46734412161093) (lf 46734412161093)) (lf 140203773255855) (lf 6346391609265000529936)) (node (node (lf 52231030431771) (lf 74767730311176) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027432133) (lf 1071965573971755044) (lf 14027432133) (lf 14027432133)) (lf 113643749955257345633878072) (lf 8043708243428550230044)) (node (node (lf 7583703081) (lf 9003056017858387312648) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 1126035160061362246) (lf 119311441748167) (lf 119311441748167)) (lf 3522833) (lf 8043681238323460374586)) (node (node (lf 3959840795) (lf 1108000964973576204) (lf 3959840795) (lf 3959840795)) (lf 8523604055) (lf 3277139) (lf 10804641804))) (node (node (node (lf 12080873624) (lf 1157533969039278148) (lf 12080873624) (lf 12080873624)) (node (lf 117661570236615) (lf 1126034057328492566) (lf 117661570236615) (lf 117661570236615)) (lf 2023669) (lf 5829873772398985314328)) (node (node (lf 1319057) (lf 882780298318823432) (lf 1319057) (lf 1319057)) (node (lf 5436465169) (lf 7305793456577180106802) (lf 5436465169) (lf 5436465169)) (lf 16980598973) (lf 6862972508620426952734)) (node (node (lf 12282405043) (lf 15972024332) (lf 12282405043) (lf 12282405043)) (lf 5973401625) (lf 3490079) (lf 9150666034429723279432)) (node (node (lf 12685107381) (lf 127550328356878) (lf 12685107381) (lf 12685107381)) (lf 1056857) (lf 3514795) (lf 141303619682316)))) (node (node (node (node (lf 9740061028098951421956) (lf 141303753916430) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12819226783) (lf 1098986069003108366) (lf 12819226783) (lf 12819226783)) (lf 66528037642281) (lf 3309943)) (node (node (lf 1253401) (lf 1157560357452955718) (lf 1253401) (lf 1253401)) (node (lf 128107668906183) (lf 137452241600538) (lf 128107668906183) (lf 128107668906183)) (lf 16980549845) (lf 8043492070646436053020)) (node (node (lf 12416524453) (lf 9076536749378697986056) (lf 12416524453) (lf 12416524453)) (node (lf 120410953392339) (lf 1108016362163191858) (lf 120410953392339) (lf 120410953392339)) (lf 2105585) (lf 8855419026968287068190)) (node (node (lf 12416639127) (lf 130852889853964) (lf 12416639127) (lf 12416639127)) (lf 14832853203) (lf 3375425) (lf 141302814277665))) (node (node (node (lf 42333143965709) (lf 141300398063642) (lf 42333143965709) (lf 42333143965709)) (node (lf 1548473) (lf 137455463219214) (lf 1548473) (lf 1548473)) (lf 16980517069) (lf 3359103)) (node (node (lf 1270064576834289691) (lf 137454524047464) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1794255) (lf 1071954578855313444) (lf 1794255) (lf 1794255)) (lf 136905775308983) (lf 8043600157037493141532)) (node (node (lf 11879686309) (lf 7748524298456525225992) (lf 11879686309) (lf 11879686309)) (node (lf 14564368581) (lf 1126035159927144516) (lf 14564368581) (lf 14564368581)) (lf 3211529) (lf 7527109346167288709164)) (node (node (lf 12416639129) (lf 1098986069003108364) (lf 12416639129) (lf 12416639129)) (lf 14832853205) (lf 3260743) (lf 1157533965012746248))) (node (node (node (lf 26939175854089) (lf 945846092506480676) (lf 26939175854089) (lf 26939175854089)) (node (lf 1459212463857246212) (lf 1071964473520586774) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1144046262788145326) (lf 7895918111459421437968)) (node (node (lf 122056529404054) (lf 801715503818178568) (lf 122056529404054) (lf 122056529404054)) (node (lf 52232104501263) (lf 8560235096289913225252) (lf 52232104501263) (lf 52232104501263)) (lf 9445854496202495295672) (lf 9150566931048665137180)) (node (node (lf 11879702673) (lf 1108016359344619528) (lf 11879702673) (lf 11879702673)) (node (lf 135804116164807) (lf 1108016364310675538) (lf 135804116164807) (lf 135804116164807)) (lf 3375385) (lf 8855419042361449857082)) (node (node (lf 137451705696443) (lf 137454523580428) (lf 137451705696443) (lf 137451705696443)) (lf 14967070879) (lf 3391829) (lf 90170758299660))) (node (node (node (lf 14228553884) (lf 141303217684548) (lf 14228553884) (lf 14228553884)) (node (lf 1646665) (lf 1044925280483049498) (lf 1646665) (lf 1646665)) (lf 2056439) (lf 8043483061248158040088)) (node (node (lf 1315079681179164676) (lf 7748308125674411048968) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 7583965201) (lf 9076680887656518287410) (lf 7583965201) (lf 7583965201)) (lf 1720445434923302974) (lf 7379535385880762466334)) (node (node (lf 33538661834789) (lf 891795194289242124) (lf 33538661834789) (lf 33538661834789)) (lf 5973286937) (lf 3326245) (lf 9372081006510169096264)) (node (node (lf 12685058205) (lf 882795691481792526) (lf 12685058205) (lf 12685058205)) (lf 1827033) (lf 3309929) (lf 141297310679054))))))
set_option maxRecDepth 524288 in
private def p19517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c94232852d0a1e1cce30784688e4b146c28c852d04a2105412787248dcb10ec232852d0a3614642878251082a093c37284690e4b0bfc03786748dcb003c28d85190c161834372868d01521cca372c5650c4e1e7c44a851b0a3214743cd850f0822100c0dc838109aa0294255835301021c92232c52d0a3614640ab81590e7a00ac33a443b8a36146421d86e50a36146428e879b0a1e06e43bf837d001e10ec04080ed014a159c2fb852d05f6183c232443b8a3e1474399812d08751cce28d8519080608f412880e50e56204c4188729819e212222fc51b0a321e1c28f874508be014c40a45558bee1552393c15905fe0192392c3710f2519ce33a86730e791c460db81b90e7a1b9e016868c8dcb02a434646e388fa2f6428d851904a2102c2018245047a0af40ec80e3019a1d9c27486e50dd11246296851b0a321054208824f049604c415a873d09221dfa247c0eb077a123a368c29d04c91a9e28d851918121a9c3c945758bee15d2353c087106919c633886e30da202e435346718ce21c4405a87648dcb14644298671816e02cc39245e1853a00c229ac5350bc20cca337c0eb019114b62968bd88b03159430685808c6703b460e45a3846602942d185638c4a158a2dac5a30465166628f8519082a2ef422f455781da2fba29cc5630c4a1542278c6410b31123e24785750a7218ec278452d8a3e146420a840b04a2093c12282bd05761e5403780cd179e1e0c33886e50e4e014405a880289a706e426980a70c5212a62fb856689231084605448f83ea032221ec49117cd054e60387bf10ee0a3443e40e18a3a146c28c84150822100c1938bd9171e03842478153055e10f42548c050c6611dc23d86e706d21ca444a887d0f8e22f44538287069a1dd221ec411082a0abc28f8519049e092c3e7888511360a1c3bc843d0a5a1ccc60281308a5b147c28e8115083e10ec45d443d8a3e146c2968449020610f439488ba82a703842478b8f17b20b0c193851f0a3610542088557055a1cec45d888511361ca4142815310ce14b408184488a5b09145db807e82a7146428f8779022a0ed4193850f001a096c2da852d0afa03fc07e817b02a601f417f80270cdd1cee28e851b095218cc5d68b9700651ca628f85190e52107439d47298a3e146460687788dcf093c1258bc08ce7107c5ff46338a3e146c22440e181c20c9c2058251048a033403c455387f614ce2b186250be107ce193807881c3147428c8b8f17b207cc37385330e5218cc2018251047a02a407045338a3a146420a8251049e14cc15d88030f0a01bc02886728a6f14dc2a946338a3a14642088415055e1df4299883f10860a1c3d745338a3a146412882bd0f2e2f3c05a872883e7102c12882450199054e0a981f309ea18cc299860708cd3076053856f0191306e2c886198c5e186260cc251179e025260bc251179e025a60ac121020d304e18c8b8702e130462eb83188a5314a40004c0f81520262603c7bf0522301a5efcbdf04b91cee211873a981b107c3994c0b80361f1a604c51d0a3614643cd84af0f25301e1438894980b147c28e841508220abc2194c03868609a2264c1a90991300615582648aaf147c28e812d086914ee29d855697ff005c3e34bfd8702029a5fdc51f0a3a048c21a4bf98a36147c5f9844c97ef2f7c07e456f8ade18d42b04bf58a6e182a5f9c24f048a050a3dfc7bf0f720a143e3443d8a3e1474081843c97e3147c28e84328b9714cc2e582c897df01a45f6c5510a6a158c0534beb96fa16e2235c15908d52fa60ac82ff08d52f9e0f784f497cb07d41de84d709ea188c5f1c6350c652f8628e851f08692f7e2be8bdd8bd616d25edc1b90702182605385630a6a182423345698a7615a25ecc51f0a36111a5ebc31d0baf00042eb86030a5114f6316853c97ab0d8413e4bd3878603325e8c42d09bd1ac65e881eb03ce1ac25e8c6ad03e61b3a5e4c30917912ee65dc80c8977b100c28c8bbc979f08f420180e2976b2ed41fd4bcd87f62ed419a4bcb8a32147c22d4bc984c20aba5e3c38b04d12f161df83c104d116862d08232978710bc22c4bb3976608ca5e0c10302612efe1df8078977b116c1794bbb8a7617e25dcc3fb0ade18d42f74bb781e60f2c0664bb58bde177e31a85de8beb14e42fa83fa9767167c31fc6410c7d1566317855897630d0c0c84baf8862137a3f0c7e10fbe094a5d6c16303fa040c0a14bab820607f40c8418b8316047c083438d80ee01fc1c68ba49753061c03b4ba781ea0e440584ba581ea02c25d1cba10b792e7e0fa8b9e9743186c2a545018a2214025cfc513077a08cc06485a1173b18d42b74b9b88d208cc305860d0b49173e32085ce9733063c084455b8c06156a5cbc41504a2093c03745c18bd61702293c527000115ae5bf856a8f23147c28e87908a570004296852a8a9318bc2a447918842108c3c84b958a3e146422c4b93863a2e462dd862f0ba916b612f85238b5a148c290c521000115fe00681008a6314c42bf4b8f8a3e146c5c445d396fa174a5bbc00116ee04025c6c173170e0c6a2ecc5eb0bb12e2e30185d697130b4c2234b878bb217ac2ca4b858b1e15e63168578970706040b945438c5a150a5c0c33d00fd164e301859296ff186c2934b7d8c5a16b25bdc1d702e92de60008b778af218b42904b758c5e16ea2c3c61b0b0d) (ReplayFast.packedGroup 6 0x1f2a0dbc0cf00b600045bf854a836700640a8803d0aad02b6056807c835f0ac420782b283070c241e084188237145c23440db862201ba06cc51b038e129426d40c983ea13ca05dc0ef007e0eec06440b181d607c401e80c880e700042b580ba80e306e41c0802b87f614cc051402981de06e41c08bed00cd006e28d85190a3a1e6c296824f049606bc014801b005610ec409841d083e1dfc39e829d026100ae00d81af0dc6146c28c851d0f36094420a824f00e612041ec802b0cea01c41508bf081232fdc12e40738036202c371881b0a361464208840b06622042015c51b0a3200ac395801b0fb2146c28c82510816091406688030dd202d401f8799057a1e02015c251179d006e1288403047a038c28d85190e56006c0d78415049e094401582a100e219d4028878704ea092c208807301620274027874502162f82039c5190a3610541278251035e006c01582a100e219d414d80290dc6104420584030496091411e868d00e60de41a2801700fa1cf40c88483012203941b6872b0d4e013c3aa810b0e890246014824b035e006c0158251053601cc3718245081610441a2807d0322100c11e81a301c60252039c51b0a3214743cd868d070206e40d7801b00560a842968415049e0944038867505fe0564077841b0a1e024404080730145024628c851b082a093c12881af003600ac15080710cea100c11e80e50e56013c02887450f0e09d43c98481010a1a9c3d58755002e042c39e402b8036146c28c851d0f3614b4048841f0e7a14b4014824f049604c428c851b005619d42328725001e14743cd802d0d1a0e040dc850f01de1822048c01b0a36146412884110496024434680d901b602c2048c51b0a3214743cd83810121036e01480db0dc622ec28d85190a3a1e6c127824b0906068c45e8111099e04c404886e681b71b8c45d88610a3614641258245032221c40c0874881b3146c28c8251080608f405480e510621ca4395409181b2003c392809081b300a428d85190a3a1e6c2968251082a093c1258071026219ca048c51b0a3214743cd81b90f3e14b428787c7014e1194039c5670bee1cca00dc1af04d6146c28c851d0f3614b43bf82fb083a0df400d82930b8e18342b28bf10f3e01cc34681b9014d01ce28c851b01221d24296851d0f361dfc20e801b17e21e7c3e382fb06fa06bc13582930b8a18942f8850f04a2100c11e80a900ea01cc07288310f1e1ba439580db076e0fea048c01b0a5a146c28c851d0f361dfc20e8bf10f8e00a43cf86e31176218417d837d035e09ac14985c70c1a15942e485f70b4e143c12884150806093c11e81b30306029c34680a901ca20c439580d900de08cc0ac86748037146c28c877f0052147428f8251082a093c125800f00e219d400d873d086604c2014c51b0a3214743cd852d04a21054127802900e219d408d80910efe2fc420e873b1025024612881af080608f4048827501c62fec28d8519036e046c20a824f04a200a403886750dc614743cd852d0e5602740d483d900ba013c3a2810b0e7a107c3f7409197f606bc1aa81b70a32146c20a824f04a200a403886750dc614743cd878704fa02441b3872b00a20f6640d8813099a207a1aac51b0a3206dc08d8415049e094401480710cea06bc3468019002e1dfc39e8c1704ea117c0858c18836f046c28c851b082a093c128802900e219d407781af04d61044201824b047a02c4072868d0e56006400b877f0e7a06dc13a878708be01443ff808302161d520dbc51b0a3214743cd838103721b8c3c9808507b220cc051855f0c8217941aa84cd17f620c208dc029035e146c28c82510822092c0db80b102361a320dbcbfb036d10ee14d8bf086f31ee437187cf0a361464208840b0f860cc61a2832f0f1d06de37187cf0a36146428e879b0f8e13343e983670991046e29685190a3610541278251005201c433a8159013e1b92014c0f90a36146428e879b0a5a003c198846506f200ac014873d0d1a107c0db811b01da0e042c080a686f30cc43928465001e146c28c851d0f3614b4287867501de0de420f873d005a2f6c34643798a32146c33a80ef06621c94232800f01f214743cd852d0a1e11a430586110c1a16ac2b2858302361cf4016868d03722ff208dc1b702350cc600781af04d6146c28c851d0f3614b4287877f05f610741be82930b9217dc3078b9708d619d20d7c5190a3610541278251087601c433a851f0a3a1d942488331035e10ca198c24f047a146428d841504a210ec038867508060bcc0a6845e835f147c28c851b082a093c128843b00e219d43b284910e22147421a841b04aa14b417f815901de1e6c287841108061664234810b0c161d5430681af17f2189c2b285e317921e3c1bc84d509ae12ac604849306e20da43a48081062a028c198868d076e01cc3744765882a10ec208876517f60ad23b2c5190a3610541278251087601c433a851d0f3614b43bf841d17e2204c3e3873b80ba1fba388c5190a36105421d851f0a3a1044157877f0866054a21dc5190a3614b428e879b087610743bf841f0e7a00ac33a802d08ca003c372c52d05fe146c28c851d0f361a341c081b901da143c304443b8a36146428e879b08761c4421d86e50a32146c5cb867501de003c39d85f70ace14743cd87650e7a00b45fe868c8ecb04545f0473b8876)) (q (ReplayFast.packedGroup 6 0x10545c78245055a0f64246851f0a3a14642058403068a0da400d87690ede1db43b5835507ae1334268841f010213bc39786430216166c3a6820f0335006e2018251082208f41b4840b171e0f642468345048a054c210851b06620b6c20a82ad0a3a0cbc459801b099a1dcc1aa84b10e9e068c137886f0b7e164c24a451b88221054156848d0a3a102c4518895113e121426683450a36224a210c251049608f40a9824507b212345c7851f0a3a1464208840b08061f1c242834506d21dec44a8893113e0cbc266878b0f1a1e2421084b10e6a042c3a9477b971e0f6411e824502a6094419887c7090a123416d82850782229c1be861504e50cc62088415055a2e5419888b9050a225a198cb95091a10442058403119a12141a2836911520cc43e94251847a09145c7847f0f8e1dec5ca82508ef70b6c11e847f02a6228c13785b916fa2f64161825b00161ff228dc32f0ed91256201841106d2147428d851911260a1445984cd0ef61dcc3b6877d092a12c40b847d3865e1da2158c1150065054e3ec83d9171e08f4122887d10ee104420a82ad0a3a100c447848508fe21ec1b48887069a133415887730242054a127c4cd096508f612587d3049e08f40a647d98a3e146c5f984488fa7147c28c82ed08b117de0d5811087b32e3c28f85190bee11e444787fd001611ec23b88cd08b20b6c17688a307b20bea2fbcb8f110a147c28d85191186116416d82ed048a226c45d828504de16e45be8447171e2214161825b00161fda2f8c34500f516be5f1852c86fb229c19788ba84972f2c1be851b0a3e111c2248b8f10fe1fcc00585f70fa6044c087824b118a094623f88cc849721cc125823d095606ac12888c308f22332128c13b0586094445482bb17a9094608a832f04be17c42d788630ad62fec12888b905221dd23e9cbcb090e23323e7c63f09f919165fa86448f97158c05347c79146223c14288c086fb0df4122cb8f0a3e147428d84150822093c1228433089210d4157812f02850df65c7837d179621fc44b88b90fe61f0e142800b0e210df628f851b06f91efe22b84d88f73070426a47af80de01b40b480348f5703340ff807c8f3f05340ae81108f37087c071479987160e0c13b4797856609ba3cac1450bed1e4e1a682728f232f8c2d0478f86a20c623c3c19302210fa61f480e28f0b04840874783832e05d23c0c1fd02b6094a3bfc7eb0fd2094a3bcc847108a094a3bac4cd08511dc61b480968ecf0d1403c476582f6041a3aaca0d050e23d23a4c0a900611d161a682708e7f0c1413c473d8246043a39dcbb309f91ce618c827f068e09ea39bc5930a511cce10c814c8e630eac12f472b8382133a394c6e50af91c9e14e827a8e4b0cf413347118a46096a095c12b033e0442331c1970cc51ba614b82788dcf0a6c13c46e5800a14aa371c559011d1a9e2bb82328ba3174430f468d8b4a14ca33ac29b04f519ce133826507060f1420c4663830205c2323c27f0c830c9c1334635896a12cc317c511041e17962f284fc8c5b0a341384627831e3052312c193022a044230ec4cd0931186e132826904fe0c9c138861597220c62309c0070a5518361938318837b06f40d5460b831a0422304c50508b1180e0a4811d021d17f624c85670b1d012e02e804a8bf70a1c13845f98232001407e45f78326044a2f9c05d0006149c2a2804a8be306042f7c1710bdb2e1408045eb801203f22f4c32f0631179e05480788bcb17d432345d18bb20c622e6c50d0b932dd413845c789f612ca2e2c4670b772fd429945ab81d62ee20d9c2fd036501c6076807089a7144c5f240e18a2a134a00dc0e1003516a60758b9e8193144c064443d8a2a10f22d3c51d17a113fe28e8bae89af145426b40c781d6031a27ec51109fd13be28884fc81df144c277406981de01a2032c0ef00c9029e07680a6814703b405140a181da0282052c0ed014913d628984f489db144c27644f38a2613ca233c51708cd16762fb85c88aef17dc2bb40018b3a00022cbc59d0b2d15762ce855c8a8316742a045478bd6151a2d2c60d0ba1167e30685cc8b1b18342c6459b8c4a166a2ccc6350bd1160e32085e68b03180c30a456d8c0615b22a2c61b0a8915ae31785fc8a7f18bc29f45678c5a184a2a5c62d0bf50fee2fc83fa8a6717cc1fd452f8be20fea296c5ef07f514962f683fa8467169c119450f8b4a08ca000c52f00011436292800080cf03bc03340dd81d2037206dc0f701b5142e07787268a13145c5f444f987162f2226fc0f317a513760e18baa80db03dc036406b81ee01aa037c0f700dd033607980cc81cb03c407244758a3e11d226dc51d09bd136628c850c89ab147426e44cf8a3a136a264c51d09b1037e07880de81c703c407144938a32142a248c5190a1111ae28d84f888d308cc1fd8bbb0b5111962cf823288bf08cc2d585a88877133425a441d896a16fc301861c86630cc446243d991460f6446a43c1912a22f41a688a68563147415883c087b30d3445b4331912e0d3445442b18a3a0cc43c882b087830cc43b9841f0e610df6161844686ab0d541e0889e86ab0df41aa43c191260d44416437d869a0d4c41743318a3e0cc204ec1a301390de61a782fa86ab22cc1a7883486631cdc3c8877085f709cc159c0010b7618bc29242b1883a1ce2149c73f0d5a00fc33142518242) (ReplayFast.packedGroup 6 0x172c29644ed80961bec23c848d01e203cc07a85f10ce2212407880f30d2a08541ea84ef075e1bb427646fb88f2123402580f101e602dc05c85f10ce20f4c10586dd0d4a07ac07786ed8f9e18c236ec0f501e62122336c0f101e61b74059871e803b012c209824909aa1a1c07b80f5085a10ac01b86ed0faa005c00e866c8ddb03c407986ab01661bb235dc4770d751b7e00b81b500d2030c22f46bb8826092426a80f70cd203d4345842d08561cb401b80170fa917c6202823b08ee12422d8c04b0b621d821e0c04b01e203cc1e045b3841614022d8c0f101e61b7a2c0c04b01e203cc3a586fb016a1aea025c04b0fb90f6626683d889370d3430d404b90a211e402582c10826101412480f701e203cc121824d047603d4243848508fe20ec3bc884f09360254412836d032e0d443a886bd007e199224dc23b0492104c20280f101e6103407a81ab012e0da413a82650ecd012e4288479109a0b0c169883d001621f412f85b31716012c12480f10486093411d80f5090e121423f81130ef206ac2f68318809708ec42882d3107a002c1618479109a21f412f85b30b0216c42a28243049a126c400814d0be2114c27084490276050c02586f30f5917c6274843f08b1126e079885108f2213441e887d0826103411d80f510fe13ac24d817b090a17c243fc4e908fe1db243ec2490486093411d832f090a1de243dc44709c2116243bc46d08b61384223445b88da116a439c15908cd17160ac82ff0b89100e20182328f971f2c297487189b2124e23f849290df03cc07880f50cee0ddc1c0869d09761a8a285c569014d10861ed842081af035c17f815908d208cc06285550952142c06780a281af056406b422582b20e040dc81f510de035e06b80d3044921be0fa83bd05fe05641c081b908d20344038420d81e21c240798215041a19c425e874a90c312a41bf8852905b104c07881b503621bb437c84a703951926209824901e2192431e85010956133c24684a310c112ee2098405049208ec25d882d099d219e25e867090c703c405980f70cc207a4209824901b21354395870f0e46106c24684f50c722fd428444bd8826101411d84bd105a1caa430c4f50e45214e00c80a690931294251807a908f003c15a4843894e1b6241fc0f701e219640ac870a906b03c4079870d016a1b32277c0f101e613ba390c0f701e2196417f82f70e161144381467b81e203cc07a867b016a1a0236fc6df01661c82387c0b3077a1c8a343c0f101e603d434380b30cfd1a9e04181ad0d4e0372277c4ef0e1d20ce4018252906304f407e47c790461f1a417c0ed01d20d3c045482d88f212420e3c1c7094e136a411c27b060609f240fc20502b6050a40dc56b0af50c161828474902b0cf41344813864e01fa30ec32f0c39204619b82668a07140c22c480b81ee03d401845ed868e025a28fc5ed02e5089605185630b69080611282270a3e19ba0ddc1c3037604420fec1fd0402113a327c2a104f114e632f80830c9d0ffe01a802f070a0c44129437383720e04052853900cd0dbe1b983ff06dd0fae1c2836881cb0fac072480387160e0c13d47ff828204fc0f145d38632174c12e47fd85a60994134844708960a6414b83c7093e0504129846b05d6139416047f797ba17fa39fc7770e7e11d23f9c27904fa0e1415b47ef82c219f43bb82788fd7069c08947e9869e0c62035c60300d50916090820f0f0a180c083814b048a006a3ecc1210e7a041c10787d3822208640dd801a848b09140dfc1bf0221091601780db04891f1e15b827a8f7f0c9c03e41c18246070408847b9850a096a3cdc3e7043b0874248418384f209f41ee81828f1b0f943cd478b8b5e13d23c4c109038604123c0c31b096218723bec29104b51dee02e80228eef0c3c23a476f82421dba3b9cb05050e2bea3b7c10503fa041a3b6c3e70f7d19e6266867908511dae142825c8ed304b40874183870a060a3a9c4b90f711d3e168829904a507e60b181f903c51d3609184388e6b0c3c15a472f904e1ea4379c0f701ea1bca1bec0f101ea0df2379c121005d1bbe07980f517511b865cc83448d9f03cc07a80788d2703dc07a802e8cfb0c1422a816108e919e62e085fe86170c2c23a467387ca037a048c00d012113fe25c872a8397072c27f464586ee028a321c3bd0c4b2f8c279459b870a0e4404c451f8ade028a28ec0af055200c228dc46d08b9006e00d87808833006c33941838036060a129c01b0831078e00d825283c3078411a81e28a330d3413643c187821c8a277c0b50d9d13465ee86168963176430b449585b609ba210c21509f9107e34e80830cf9105634980850cf1104636a871701661d62205c6910de602dc37744038aea031a1ecc56b0c3210a431284b487831d8c05986e080b3152402c437d834602521aac00d04b50cc6197825c84a30b0c1ca82c0810f1c1c37d80870d01092e2558500848b048401a423d801a097a107c1210209055e193861c82a704543b2401b84a2054c2088415171e08f412282ad07b2123420584030842006c4608485068a0da41e0837d0ed1006e5c783d9047a09140a982510842146c19882db08221054156824b028a147c28e85190036121446a84cd0eee1df4411826f0b7216f42a58ba10852016c02c8157042a0f6c17f84fd03371914233401b88420944125823d0822))) (q (q (ReplayFast.packedGroup 6 0x7434f80f70caa093411d804f0d6a053400e80f301e21a7c07b865500a21b5c02786b5009602cc33880650d921154210819b0cd902ce07980f1003a1a7c07b8655080a08ec05986d70176013c35a845709261db205dc01d01e602cc36b83c101620ed436c80f100960ee420883ed0d9207ac28980650d3e082407a867f01ee195407386a70d7e12f42d881b90a1e08cc29b857700ce03740078019010a1b4c36d827509f102ce079801d078202c41da86d901e2012c1dc841107da1b240f5851300ca1a7c10480f50cfe03dc32a80e700a21a9c35f84bd0b6206e428785370b4a019c00780190da613e413582e081630f04079801d0d9207ac289806501e21a7c10480f50cfe012c209824901ce13cc318863b0c7a18fc22f81ad037206c435f85b10d7212f433883db0a0217d4255837b1086133a032c0f3003a1b24078869f041203d433f80f70caa012c20980e707f20fd417c82ff082219b4221843f07821ac4279863d08be06d40d681b90d561afc2d8842d0ea500760258065016202cc0ea801c816703dc078804b00ca02cc33085170a2619b4391843f0e2e00fc3ce40b181ee03c40258065016619840ac866d01e6054420584430e2e110438783c103d2032431d857501750076078804b00ca02cc0f4868701ce03cc00e83ef07e60ddc1bd838106fe1c6c38c85b10e2a12ec416867108be192200ec0f100960194059868701e602c40d681b903621bf42d886f9097a19c406183c10e1e13a4064863b0c6218fc06283d70e3612fc00e88630cd9031607b80f100960194059866101ce17d417f85010cda12ac00e40c38826090c20680d9094a11fc23540b181ee03c40258065016619840f486870826039c07984170a1e117c2d0823317ea18f45ce84a910c21c5406180b108d21c3c1dd83b70822029c38c843f001e098433682b708361c7a058c04b00ca07a41f684670cda031407b80f100960194059866101e61104058840a818b13cc1e040c381ee03c40258065016619840f480f305f20bfc208866d087e190c1e04065809603dc07880e701e603d4384868b0cd2030c0d98201041a16c428a838101f611e42f88671042a035c3af8231083601943ad867d0e86053c027850f0b1a051a032c0e7009603c438480f70cd203d4345820d0b6214541c08201018603cc07d84790be219c410a80d70ebe0f6c0d982f700a201940a8874108820f041de878a80cb143c2348537018a019207dc0f50d1608342d883810a2a080406180f70cd203c4384804b01ce03cc121840d01f61d7c11280d70ec6085423581c789c219c207dc0f10e12012c20280f3047603ec10a82110ce21d0c229887081f703d4345820d0b620e0410081b3018603dc33480e7082e0934118841b08ea071c07d8741007a1fd20e3c0f50d1608342d883810a2a06cc06180f70cd203c4384804b01ce03cc0a8814f0e821d0c0e3844308a60f043ac8671077a13d417c83db0b5d08c628a84d309ae1d8c315844108be05443a0420d840206cc06180f70cd203d4345804b08260924073820d04621e8426d841b0e3e1d7c2d3842b0e5a00dc00b87cc8463012c10682010366030c07b866901ea1a2c078870901ce03cc23c85f10ce21444118875f02b2035c22f83f306f618f43ae84f509461d8a118c4790d7508060d980c301ee19a407a868b01e21c2402580e701e608c40d681b9036216042d88747097a19c41ed8201094a129c1e0875d077a0dec27a848f0c7600f401f85f50e82104417f84430ebd080607a868b037216c40d68581082613fa0d9c0f50d16104c24681b3035a06e42c084ff0b6106ce07b86690ae61d040a880c301ea1a2c02580e703660fdc1f98381016216c42ba820d046506ce121840d091a08043b1846b01ee19a42b9874101ea1a2c025841301e203cc0d9875709420eec1db84110eba09842428344894303dc33480f50d1615cc3a081b30eae00f40a8848d018603c4384804b0826039c05886330ae215d400b85630e5a028c0e580d10b621454119420181ee19a42b98741007a054407a868b01e21c2402583bd094216c41c081b90b52034410044a1891a03dc33485730e820544250875f0a26030c07a868b0096104c12480e709b608342d3842b0e5a1d5c0da8861046515ce24680c301ee19a407a868b01e21c2402584130492071c1e08513077a03ec117815502b21cb43af85a7088616c43ac838105f200fc33785ab0ae2034c2b180a281f7071c1e083bd01ee19a4250875f08861d6417c803f01f603dc33481c7078212843af84430eb2030c2b980ba89430ef428980c301ee19a407a868b01e21c2402584130492039c079822505fe16c426d820d08361424307861117ea155422f86df035a1cb42c081cb097a1d5c338837f07b614ca0e3c0c301ee19a422084450ebe1d6401f83bb038e15cc33741c781ee19a417f80fb8b3e0b22061c04b01ee19a407a868b04861034115822d03e2030c0f681f50e821d1c3b184410ebe071c00b80fb0e5a123426e848708d5071e07b866905fe03d4345841300d2155c2aa837b0702183c3ae85b10236106c0e340fb8e821d1c07b866901ea1a2c00b80110e5a14ac081857d01f61284432474b89ea0be42d7471f82b20bfc5cd46ed81e603dc32a86c9009605440ac86af088219b22ddc2ff0b7614222e5c2f9007e) (ReplayFast.packedGroup 6 0x9240738243081a08ec07a85f50c760324277846b08fe121c2428071010206ac1b68086817703c407b865901ce106c21780ba8163006417e87ca80cb007407880f30d2a0ec407b865900a2012c33d81b90702145407380650162106c05980bb8b761c2a059c405047611b443840b181e203dc32c841301ce105c126809b0e1611d4050872108a61c0c29283fb0dee173c2b4850b00a60b94429800f04d60ad437f409b81ce1712032c0f10096007433d8051080a08ec1f883d1079e1c0c383806501421c2c04d80f101ee19640dc83810826105c17688730c1e1844430850b108e1bfa050c417049a114423a406581e20f3c38383f1080a08ec20d806502361c2c236809b89821362032c0f101e61a541d88243081a181c5f1805f819213bc270846a80a300740258413049203dc07880e701e603d402880b5076202dc32c86810e1a019404d81cb09b6169c37f841b00be1c2c1bf85170a12183c43085f5035a0f4c4338580813700740258051016a03c405b870d076203cc24684790be21b7433884ef07a607d427a86310c7e026c11484fc81371234028804b003a02dc05a80f10e1a1b7427781f5076213d431c8bf50c6218fc07984790be219c41e9806501ee196420982490136089c28084ab09aa106c216805f02361c2a04dc48d00a2012c00e80b7016a03c438686dd09de07d41d884f50c76019407880f50d0203dc32c84130492218437f84310161019600e804b00a202d407880b701ea1a0407b86590dd6005c03284790d261f52032c04b003a014405b80f501e202d438684130492133c25c84b708fe021c04d883680bf0bfc17e870b08561bfa028c01d0096104c12480f701e602cc276806509b6017c05d867b0ca6014405082ff05fa1b2c21586c0814303dc07986530d52005c0aa80c300cd014607b80f30ca61aa400b81b501e21a54124841309b6106c06780510d8a031436585090c1e12a405040c5880a03dc20b80f5085611b401b82f30f520d9c13d40c381ee03cc32986a9002e05540da82490826136c20d85510aaa158c307811b0d9610ac360837f014d02ee1248413003a13b426d841b00ca12ac02580f701e203cc07a80b90ca219dc05d868f002e030c350842b08da00dc3e440c381e203d4079804b003a02e433b80f70ca2005c28486050c1e18fc061886f0b6619c2061c4a9036a029a02fc04b003a02cc124841309da136c20d805f0396030c07b80f101ce03cc33d86530d2a1b2c36083d50a2e056417f850906fe006430785550b3a17d40348295075a0eac00585ac81870924209801d09da136c20d804b01ee03c407380f301ea02e432886770d421a5c28b815905fe14241bf80190c1e2fd42aa859d00d20a5400580010b6e02ec29983ad0e6102ee00e804b01e203cc1e983cf0ce212ec34e40b381e203cc41a80b90d45019600e8413049213b4267405f803a104c12480f300be1b3427685a680bf00740258413049203c407980b90d461bec2d3401d8096104c12480f701e60074364865500ca05540ac86ab0cda017c2d885a7085a02c623b84d480bf007403280f301ee195402f81550d56053c35a822f01e21a7c07a867f070202c4052808302161afa058c01d00ca1bb41e080f301ee19540a886af00961b240ac866d08861b541dc822d0c4a1582030c0cf01aa154c052405f81e603dc32a806100be1f5a032c0f101e6007434f80f50cfe1b2402580b100ca033c059822b03ca1ae406185b10702028c079801d00ca03c434f80f70caa013c35a80510dae0314364804b0ce2035410487cf0abd02ce07880f30096007405880650d3e03dc32a804f0d6a014436b80c50ce2144406a80cf0d92082407a867f0826092407380b301a616c405d84650b6a18fc2b18501014a12ac1bd84cf09461b62069c3810372168a062c24d0476115c0a640b381e60074078869f01ee1954032804b01aa02c4364820901ea19fc073801700321aac36980b30b6214540dc84650c7e031427e81c680cb03cc00e86c90096074407a80f3003a19fc05880f70caa019400b86ab00321b4c05985b10372145436480f10d3e0824073823308ca15dc31f80c509c203cc00e86c901e21a7c10480f50cfe012c12480e7047619c423f83db090e0374353808103561afa062c0f3003a1b24078869f0412012c121840d08d617c433883db09f902ce07a80f3082621240e5406581620194079801d0d9203c434f820901ee1954209824901ce019c2aa80b3018a16c426780bb01b211e435c87a303ca08ca062c0f301ee007432a806500ce155436480f10d3e082407a867f0492039c11d851503720dcc11980810106079435f86b902ee06aa059c0f301ee007432a806500ce153431f85550d9203c434f820901ea19fc02584ab016616c41b98083010a034c35f86db0a02131c33840b3816203cc00e86c901e21a7c10480e70176031411981e501650316079804b01e214440e387a2817703d4079801d0cfe06c4059c0c30d7102c603280f3003a1b2402580f10d3e082407b8655078202c41f683b9076a104436c80b30ce213a405d80ef00ce1534062863f049503be07a80f30cfe03dc32a801900221b4c38880d784c2222a062c0f3003a1b241e081eb0a2603c434f820901ea19fc209824901ce153c2aa8be3046603bc0dc848d099e16c205dc0f101e6)) (q (ReplayFast.packedGroup 6 0xbb413e40fb8a821802077c09f0049039e12e8beb0e8901a6142806881cb15e42c78b8281c30a8413d40dd83ae1cdc5c140d9858608f206bc2db028a118206ac3a9002d034e258849881a32e945d380c9871209da062c34f1821030e13f871080d701ac05dc6f3048902de14b874e816b03b407040b3801220c2052c1b10c8902861a1826681370a9c408408784460392038c6f30fb101a619780678e8a0d3430a4065800e0a4412e4063860e01ba02fc46d08690146142835480970524089402986a609c200ec1a90225005e20280f101e608ec025801d002e02dc05c805f0ce200a41f683f107a21a6c02886a503d613cc31c8bf510e203cc07b80f10ca2114443986a080a303c4079804b00be19c42708243081a17c423540298096005c0ea80f101e6012c028801d002e02dc07a80b90cee0e0407b86510a2a018c30880650816079c0a8802907ea0ebc1d686a50d3210fc23386a0805318f407880e701e60fec27980290d49019607980f701e21944073806507f60be417f869908861a82032c0f101e6019a031c0510096007400b80b701e203d407980b90cee06e407b86510a2a039c032840b00c6019e1d783ad0d4a111434c4063809603cc078801d002e02e407380510a2a02dc07b865101ea19dc0dc806508160e0403186a508821714350406583ce054422f406380a2012c00e8017016e03c407a80f3017219dc0dc838101ee194428a80e703d613cc22f863b02b205442fa86a108160be4221869880bf0144025801d002e02dc07880f501e602e433b81b9070203dc328851501ce0f4c105805f0d4a0ebc0f584f30c7618f42fa845f05f20bfc0a886990d42110c205405f802e082c00e83d300a2012c05b80f101ea03cc05c8677037203dc328851501ce017c1d68699087e1114350840b02b2079c39d405f8096007400b80b7017200a410583d300a203c407a80f30cee0e0428a80e70bc900a607980f701e2194417c82ff0d3210fc350401780a2145400e804b01ee03c407380f30cf60e040dc802908f2017c05a83b10cb217c433883d30162007407880f3009600a423c805f016a17c433883d301ee19641d880510cf60e0428a80e70b960074025805f016a03c4079802908f217c433883d301ee19641d8848d00a219ec0dc83810a2a1c0400b808701e203dc32c80e70e160bfc3e540618bbe158200bc0f10e021bfc07b8659070214542098417001e005c00886eb0a561c4405d8063056e188c13085df066a1c1202fc02908f2012c00e867b01ee03cc329805f003200443608061075a0eac361871101ae1b1a030c01d009603c4079869501ee194c33d805f002214ac00c8017005211e42f88671042a0f54246805103720e0428a80e700c2018c314862b0bea117c17c82ff0d861b2c221843f0d61018e2ff81b90702145407384d70b8a109a030c0f301ee194c025801d0cf6017c00b86a901e21a5401484790be219c410a83d500a20e0428a80e702b205440a780630d961ab435985250bea1104278863b09de10f4034405f81e203cc025802908f217c4338801d0d2a0f5407b8653091a014433d81b907021454073805f00ce1b2c030822d02a21ab422184410d861d2c277406181e6039c33d80f70ca603c434a83d500ce1b2c10a806500c1019e0ac82ff00c1017e025802908f200741cb847b116900a6079801d0096017c05a867b0486103403883af075a0eac1cb84ef0d8e11ac04d804b003a017c05a80f301ee194c03386cb05fe0564028867b03720e0401480cf014a15945fa8466813703cc36180f70ca6006400886c10e220984041c48510f100a607b80f30ca60bfc0ac802880e303dc079801d0096017c05a865300ce1b2c1ea80510cf60e0428a809a80d303cc00e804b016a03dc32980510cf606e4008810b0a5616042ca808302e60662033c0f3003a012c02f80b507aa014433d83810a2a039c03880670d5202841fd85330bea14ec2b4859f0c76030c356806901661b0a061c07101ee03cc329867b03720e04124824d088213bc21e86b70206029c0078019026210bc360406981ee03cc3298413082e054402080690596003c00c82550d8210bc15b40b380e203cc221843f0d6213cc27740a1803a012c02f80b501e6019c35480f70ca6014433d81b90a2a03c417c82f705fa1b0c36286c1088610bc35680a102a219c410a806480cf012c00e80510cf606e41c08515016a03cc07b865301ce19ec1ea807100ce0be4361843f09de110c358801702aa019427980d10c6e158c052407181e60ebc1d684ef087e1b0a033c01702aa018603083fb0a76019a032c0f701e6194c07383f505f21b0c221843f0d6213bc22f863d09e5017e028804b003a19ec0dc838101ee03c407986590d2a0ec403286eb002e017c03882f905fe1c0438580878886102c0f8803d0c65017e07880650dd6014400e804b0cf603c407b8659002e03cc34a83b103720e04121840d0a1618f402f406581e203dc32c804b01e6105c1268065107e05440a7840b0dee110c38082f900e202cc229847480cb007407880f30d2a0ec407b865900a2012c33d81b90702145407380650ce20f4c05886ff017601c417c82ff05ee1c043858703088610fc33e840b09de1bdc0f884f304261e42038c04b003a03c4079867107a61a541d880510cf60e0428a8413080a) (q (ReplayFast.packedGroup 6 0x76217bc41301e6103407a817700f2063c1a242f383b2005a178c33f0682094a136c11f022108f61f0836c84530574089821f03c5089e1c7872a82bb04440ae8112843709a415640df8436026406f416582ca14b2108c15f029905962cc839c82c30c4c0b041638406078c0b18165005d08160a587ea83ab01dc03e83c90199065641982f282db0f34066416182da01ba0adc21902c2078a0a7c2f10c11032623680b98896111c10280b5878e11aa046c3bf07060f74129407387220322038c08d087a05c202dc073069e01c414282e1048a08f411385b90b7a16fc2e1832b065202e41cc854b1742156c2c983f300020bdc0038195029e056c417834f019e016c045822905ba02d42b184250a2e14ba0adc8d70c4e25e20a7c07300e20a1412282e10b860fcc1a78001001a0c9c4b581d7019e1102038c07103aa053c005800702b50756038814f001600344ce414f80e6031419783ef03ae01c413683b11469016e1a780cf0422016c045814f016a155c17f842480e707540398007001601c4040831504aa0f5c10788e905da040c13c87f3070a1004187836d0a0623ba0adc8e70fda056a1ebc073001a002c4d2807300160034038899d08f226841eb822d88fe268a0eac073001625c40eb80cf139e11fc4e68351032e08b203dc0c100f501ce0ea807308aa10e41f7842a88730fbc228442b88f228fa039c42b03ae09b4039442b885607540388a29144a0f5c513442b88f207541f78b5683ab075422a8477075e0cbc23f8a3c88470bb413c43f5852204643bd43b188ee28ca0eac31503ae01cc13681d480e714a42c981d702ea064c29385870002176c2d6831b06320b0c1ca8089058201cc16d8113028a06dc09c804512e1075623b81d484db14a42c9855b064e033c1d841e7854210e2038c42b04da001c006800b08460d3c03881e702460fd20f3c1e7123d10ae211834f04da002c006807108fe09b400382f9801623ba038c0710396064c4b581d7019e0be2136c42b084609b423c846507de11144b3426d8856108c23283ef069e00040628bd70b860cbc1ca8963050e09b438844658396064c295845f8b2a2dea136c2c304da115e16d82c08857108c23f845708ee10ac222896488af11fc211834f0396064c1ed842b08ee28f20f3c0b903cd0fd6083817b03ae05cc1fa8594888b0a1c16544418aba165c0b9808b087b05ec04f807c88570cbc062442381020c54215843d00160034003842308a623743d283d4884710f4003800d0856115c2118479088a01c42208ad888af2b6c0388946887b0fbc21e44538c9e0384150812d07c210e41c3836c887b114c215843d08f2115451f4453887a114c22ac0cf000214ac29483730b2a156c19381d7076302fc03983b102e5114e215843d08a30ed451d443d87de10f2222c94508830cbc0f3443d887a10ac23c8b56887b10ac5a981d70a5603742ca8adb02e6048c3b24433974a101c066442b88fe10aa218c0c102f601fa06cc0d9089d10ae2158477086210b6176842c8863075c450843107aa2b72218cb55065e00340c08b830b1e15e42b380ff09320454265805e885b09e413e84c509822f0c088442b96a210ac0008373065e11dc5b7442b80162792211cadd00e22522210c46d086509661a68258883b118c2234411850a019a12cc00d0ba504360c9810c81730d3c0cb83ef04b20fd411382090b2a16fc3c1855b0172023a116c22d0f05102e60d84b483cf075c0f343fb841e1f541ea820f12b50fe61a68af487ef0d3418c43f58b82176410482590fd10fce005800087e311b421b43ef86a2065c2948bd70ab6164c04780b90f050fb639b8782876f003419783b706e50bf633980df05d609f20eec32f05f9035611d840d0486077406a43db819e0f6c29440bf819e02fc29443db8ab6023a1ebc32f06ed079e1a881e70f05083e379815b8ede1e14090820f0222041c0ad82190376078a1eac73d0246041c3e98104803706ec00d43d3801627621e0c19f03650ef608a878702e90ee6005899a876f14c42cb815480f7027c03d43b5865e0eba1d8c17b01820c5c03d809f01150ebe0008372817f15b405f437786a2065c2e8843a86e7176c2db82fc866b2f742ec82fd8e72097217cc22d02e90bde04780b902e90b9609a817285c30a1410442cb85660822153c333115e22ac5da422b819e08aa14ac41d005109ce004813d16ed092e19787e8848b08245c887e8847b0d3c19786150411018e0b48062847300bc06d803484672e140b94231865e1daa02bc54900ad08ae1a9808e84230844067822a845f2a540eb8b00845b1b8c2c8422b9746015a053c3fb0116023c2b480a68453022c04780a7835a029a113c34f17260822112c115005d088e0d48110842b0cbc048420b850e0cbc1054213850e09ba108c34f04e508362918064841709745f58209869e09c2100c0a9181e1e3404a41ff86c209ea0f8c40d03e107d6268849883e3104c1a286ce83d706440ff807883d3030405e4151801a05420f3cb8706310796143871083ab289c1978a2283a3052c08941278472091c09385f6837b044c0de810e839704b408841c783ae05ca0dcc217022506ce09481108337075c0ccc73702e505de07a80f300ed05560c0811a82a315e45be856701fe09742118498828f15f42ca811b81fe04543c381708207) (ReplayFast.packedGroup 6 0xc424387b2807f119c01d80130022203440e83530a1a14a42e68b75171609fc242880f06320c9c233835301ee03d401883f28073004423383cd0b99004e009824304760bcc01c840502de104c01d83a706da040c00b84e5007e0a6c13282b904ed00fe00b8417049a11d45c44015802a004e009848703b500ee23f8039848608ec00981a4802b10ac06a40138856005a008c011002e004c00a800900060df43d840158026005c3ef800506fa1e92009c01708561bbc00980a107ae104c12484cf0e99004e11d8249002e10ac121824d002a1dfc233829b0fce09fc07980f5002601e200ac0150dde005c21583d700061f043d9846702de104c2028249047606ac1b687d106a2065c01f4015802e03dc07a82ab025e00da008c0c30022005400b846702de104c202824901ee03c4079823b01ea10ac377804303560db401d803f010a105401c864c80871bbc00b842b07ad00fe07b80f30d7a00e4332403b88ce03dc07880f301ea022420f80390a71005600a87e7002e10ac0b78413080a1fc43fd847f06da040a00ac01701860924121824d047610ac3bf86f30fda09ac00b84670826105c3d282b5051a099c009c32704890046061803b0022005c133832708ce1bcc3e2842b0dde0d0c3e087b30f9a0ddc1eb87d0802303c407a80150022004c341403b802e030c07c84670492090c126823b007e00ec1ce842b0efe0d441eb87f88077005c01d82610d9d00ee07b80f101e6010c328803b0d31010e07b80f1008600e432e403f818600fc3778083002e05bc209840502b100fe061803f002e03e40b78413080a0e740acc42b07ae0db201fc0f701e203d432f8685002200fa061c01708ce05bc2098405049203dc0788243049a08ec07a80c3001200143f687a508561784405877f06d6110413f834f041216e42df854b0ab605c432f808f0d0a06b4112842708520bfc0ac83810aad05c6061800908ce1f5c06787dc8187005c233816f0826101412480f70486093411d80f50fc2000c3d8842b0bc2217c1b58441069e020c2338805019e20e2041c0f701e203cc32f80390d39013e0618278807b15f40594017802e00f4006800b000e1f7c01fc6f30f4900f600b803d058603cc07a81f30b59005e01f8395002e090c11d81d90fca1bbc42b813d0fca090c07a829303a900fe4458083007a0af400b81cf062a104c079840d01ea05dc03c817b064e0d145c6818910d500f601f87e5007a090c126823b009e0e5400b83130285013e01f804f10d605c4004800310ae1bcc3db4171807e20f40eb8454809f121c027403d807e20f4233803d019e202201ec03f007a1f92022c18104e500fe01f800b0762013c0b8803f0016003417b87de807f119c121824d007e0cfc02280cf007a050c17b804f0dde05c2022c04f090a09240798243049a08ec07a877908d211941ca8017008a10f2234c467068e0d3c42081031095119611d8243049209345eb8778867f2004027846701e603d4242880f00b6201c022c0790826090c20680f5068a06240ea403f809e1f5c01f8017090e10f201fc16f072a121c19f403d807e03dc07880f3008a1a6401e865c808b03dc07880f3008a010432843b1801a0e72149c17b08c9077e1a78bd683b7090c11d81a583be076a027c04f1115063e1a88bd6807f03dc07880f30de21a4401f8656809f0a4c3fd804f0016119c410818f05820e5405f8850831f119c16d81b710a1013e0c78145104223241d882ed034a22840a2846702de104c2028417047612441b888d308b60d4c45f82ad050a013a1d8c4050476118424884c3022506960d28112873b1bbc3ef4293831e073c24481db802e101420683a8831f1fec43a818f1116090c11d81db0016119c00b839508d20a4c05f88208527092412182930f5a1bcc1ce42938c2616541d88172831f1fec121823b03b621d4121824d0526063c0a1429388d203dc079848f027a0a4a247cb9910d111a60eb885088cf05bc3ed846701f205bc23480030e5d11a60b784670dde20a40bb817b03362092233c16f104e00240bb817b16ee05bc09e882688cb00245bb445582de20f440480bf1055005607b80f101ea196c00a864a88a3008c222c53d0a4111063f3800910b5013e07b80f10cd6013c389437d8556202a0b7c37d08820df40b743f38f4e09c42fd827f04ce20220b7c16f088a21b41ca80f101ea1f8c228886b07e6176c2f6831c88a311141ca816f0fc6114442a845500061bcc3d9445582de21b407980f500f20c9c2eb831a88a3090c12480f301ea03e40bb8bb100f111160b783a710e90c7e161871082e3090c11d83a705e505be0b7817101e203cc07a831e82df05bc220c24304760bca21ec2430476076221cc5c90b2110ae07980f5067a01e20f8c2d304c905c60b881f108fe22d21f7cb83000a1cda1ebc47f01a905c60b8826b0826101407880f50ee105c60b881f181e603d403c8177064e05ec07880f5012a025c0c98347182505c607880f5112205c40c9809482e305c40f8816f08f203520b8c3d7116205bc209824901e203cc12180f502ee025c03c817b068e0d0c0b888ad099e06442c886190876229414d874c81ab101406a43d781e203d41b38096879b0d3c1a988b0863f025c18f8078876305ec0bb439d832205da19fc7e30fb61f740eb80be831f063c0bb43138dde))))) (q (q (q (ReplayFast.packedGroup 6 0xb0413c817904fe0c7a10bc217002205e4061810307ba0ea4204825505da09e41c2829f041e0ada10bc011018609ac571838113b107e600683b8839b0044176845d08b20e1c0fc41c58746085a0bcc0c302f20b4c0088b3082f3030c00882ed0582040c1ee82f3077e005c59840c380220bb413c8103070a0d7c1ad808905820e7c061803a81130b5404440c3861e0922039c6190ad61334127842509f6118c22c401185da01cc06182c1074a0e8413c8103070a00ec187845d08b2141c27180110899053e0a780090006244a0a7c997000a2382068c1c501a103361978c10819726841978996818701cc17682790206030c1c28309039a0dbc1fe814f06020f8c1128471087e13a40e2817880e70bb4066825f00fa01fc03981fb040e032c130827901860c24274850500750986176807305820e9413c803b061e139c22c425f85da1e6413c8103039a097c16082f1077e0a5c1c741cd84f209840e640cd819a0bb413c839305c609841784393819a0bb43cc8103039a097c16083bf071d073613c8799039a0f141ad838f88f20d12066c2ed00fe033426f83cb05810a7e176851b035a11b41c3842d03f2138422382cf05aa09e414f803a870f0bfc0814381968a0e041c38a6e870304f41c08b1316c20814176829502060d94552849103ae11840a281390b0a16242bc8593077a17aa1c3c009070e04545bc80b2870f0024088819316c2040c518834707b62a921c0c1a30432044408a8b610166120c21182ed020615ec23e8b6504fe0d1c1b28b6307b207e40d68b5a86ff047408f803881db29dc1978a6e81630dfc07680b08373133c0dc8387013105a60b48b1c86fb033c4b840d3865e034c2f44259865e0d44608415f865e096209ac13516ed036e01a802f02be036a047c0cf069e023a1bbc287066107be24c849703de13ca119c2330afd0dc60138094827f04fc087436f85aa00ea177c2ef00750096222802486db001400488de837f07240df436b899a0d440cb840b0cc50d9e1a88197011d0d0e004896e81ff1ca407f4217873e00ea071c973027a2802037c2350482038c200806e81ff046400280fe8147103c051406186f601820f2c3fd042d069600381e480af000c02b41898312069219fc00d04b907361c581cc8627127422343118fde043a186c7af00610c061f083e308c101b6036803085ff0f841f1845882d329c45568b3500b62d72044c2cf007501b601d838900de01b40b4808885ef0a1c2e6417187a205c41d6868c82cf059c23a425f874e0b020d8c2d3178e07c2092cbdd0bb20772051c2a90a3a02bc0378125006901362a18b7d009a097c060881280c306c4199806101450bce1d482c0859b0b3401d42f18582023413e42e385ce1ba215ec2850b990ae61ad8339007508f613d823d04f10aae054809484cf303c054848303060fac13340e981da03a41a7850d053715640454187830e001c005847f11dd0a561b38102830f002c00381ab052a0a6c0c380d511ce239403488ec830f06ac06a80070016239c471829b052a001c00588e511da0cbc0c3817b0c3a185c2ec8319068e040c4744187800e002c476829b11ca061c14a832f06ee2364003800b0356062c08488e9040a02da0c3c1ab000e002c46f8083818e061c0848083034202da14dc007001612144774295852a001c00588ea852b001c005826d88f223ba0d5c00d035506360c6803883db13341a98197052906761428744818f06741364033825a00ca02bc05d00ae1432052c1ed014a15bc0634277871e133a038c55b0b2601c2104c36505d609da019c10f05563004019830d041100fe33a86e7053600fa149c181001204f42f74253808204e210fc7eb034e087c04a424d806a00bc18882ac83d707ac03e424988ba07e422c4247903610a20fac1f504bd064612082470321090e0cf803884772d740c08ae084532b4c0c08b40844b1eac03c4221800614a210cc1a30225073e0e782c0842f0a7424283ea829b08d4120814c84170a7413c420982be01ba0fcc221092107de19c826883e7111c40f844a83c70e1401d41db82d610bc3bb41d986c20c920e7c3df01c507361e28309007506e61c981cd099d05e60fb82170071020e084810702f206e404141c3821e04440838105043200420d6c46d08b106ae003800b11b906964918285124906563b98189851a0a4457b418387ca02541b74177801a2f7c08040df81be038a0b8c2f505c505be4da81d71325058e1e5844e82b70dd429a852e82b302a403b820303a904fe0928129007100fe1f08265060200fa097c23f0386075200dc38306d10046008801a81f3004417840f78022056a046c011011903d6008819481e7004411440f18022058a06ac01107a9030e0088182816f00443ff408980220ffa042c0110ff9020e00881f88087004405b403f8022106201dc01104a500e600881e28033001c105401580220bac1768253078e005200bc2d304d10056223844f02ce1dda009c13f02d60412008c017002a006401d80131082119c00b8011090a211401c852904fe2e2c32087e88033119c079803b0026004407a8485003222744588079064e031200cc013090a119c008801911220d4400085db0c1a1b3a00cc03b082605bc202801306e21214233803f019e03dc00880f101ea0d4c01c83db0d0a197c13f81970032) (ReplayFast.packedGroup 6 0x3400489c28577003400489a685472de42fc429d80120014471424d8012001447241bb80120f2a0b3c1f702ce2e22094cb35079626f2056c34d069e261201ac1bf037604a401a80ad071609320ecc1d9086d099e05b844a8457068c11b821884230a7415d827882d70c440b5873e832f0a1c0124103832e08aa077c1a904020072073caef090a040c56680e70016267a073c103159a2b840738a4f0002176c1258aeb08f22bba073c26701de267c0818acd00162b840d1848303962bb4572828515de0844073426795c22afc0818acd01de2bbc108826708fe2bb2133c34d08220c6457285db0396165c0c98b7b1501084619783c4805f02a40e5812d0ed2069c108802e821b051408640ef82062b3448d8ae101de293c00c8aeb08fa099a0b8c1710639099e5668a4f157e016c54040ef8206246c1ee8ae102062b34143850d0b9a14fc1a3834d15da06a407782228307068c24180a904ce303c0c1801a83570e7448f40598006017402c850c8207040c2428aee82072b841c38aed08fe2bba04dc67d021d00ee19e81ab006600ec04d8103044909261698c0280771c9404d82a3035600ec0e2835d04910bae16d879685cf11cc399423d81521d2413c83070f5d01c60cb835100e101b614e80430e4e09e41f0823d081e01b20f3c0e1039612fc0f3406d8712101c03642b783260b9a0b1c32701e30f0405485e7043e0894078816d02c509f62fe817283ff001c1e9407983ae291a021c489008601e207ac011164101e62428079002203d453a836110462f540ff820f01aa0adc17582f4841702dc084407981ea020406a820f031611ec03c827b0f8e2e9c203838b044901e604080f500220d5c0818321038601e403e811d09ba05b439f8448820706fc5d240f581ea010e105810304f609f4175804287b7004451c43d780222bba19dcad10016269207ac489002203d215fc13707d903d624280f51641076613b843481eb0f5c1ed8a4f06c2208c5ea82eb057e076419d80f487b7121455889e508f6075c004813d01ca2dba1ebc48509022bbc59c8b71156200340eb83ec836f0f6c3ca81b6846f057411b811087ab0f5c1ea43dd959a001c48d439f87a6000c4c44343873e00341a1404f809e25f400188fa87af001c00588de87ab248c00189a685f30f5417c893c87ab000c00389c287a7241400588da8723000c00389c0827f00e40a4813e831b063408442f58722025a0b8c2f502e1072616980b8825f072409743d180160fd2168c77703e107de169844e83570b440fb414f8356053a1e6c0070ef90056181801484cf068c13340eb81d6100a1e5c13d01c9049e09381cb0e661da21e2c47915d50f0e48b8003133503960c080e4877f003400489b885cb0b942bf407b82f601ea1dcc47f12590ec60858226832309040c881d4857b002c15e40c381862c421d6ca8900222a2a1d3cac700b6292a1cfc9ff001625aa1b7c36f12350e7600189a28727004455f438f88fe2b0a1c3c34d05a6186a1b7c003133d0c5e03982d303620dbc13441e9864e0c5c0f44385890a27421c0c3e9039d0dbe1a080f906cb0e9414a41cd839a0c6a154c2a907ed0d8e169835a86bf0cbc1fb42bb85761b42080c18103ae0396072810086b711b40f98876866f0ce414a4325869a2f5a184c4cd023210a2180c4cd0c69051e295814685ff060400286e5028d0bf616d827f03590b3608a82cc83cf04b40f342ef8346072a152c17b05490bb628d879b08b50b9e1a38c0e81a3116c068851a80e330440388528812b02543c6809881df026408a80ee85af0d342fd422787e2089c02f42cd87e2017c113811085730d3414686790c590aa63238744854b02a43df429f86621fdc3ba429b850e0cfa14cc0a903d50a5e0d481ca835b10840d684cb0b8d085e1548216840f0a3414889b683c70f740f140df83ae2aaa04bc0df012d01362908b7702f60132068c3e701a105b6103816c846f04c411b879e852b0b0413ac2e905dd098e275844684c30c3c0f8421d84ca09a410780d507160ad2081c103066e0a64131410385c60874175810284bf2a7c0eb8b0c84930cf4192420b84920d6c1ab820b05ce09d415c826284930d6c1ab820b043b0b8c0e282c083d307a403f4217854a00ea105c2d1059907361ca8456811b005c16982e3011a0b0413a81f082f30f741f082c0820707dc01d407385ae0a94132401185da004413e835906ca09e414a81cd061e00ec14f82d505820bc41e180170bce0ada027c00b000e2362008c01105da013c03982c104f2040c17e827f070a0c241a3817914c20a7c04482b707c60d8c17f846308862cfc4e18a9514422ccc067820f15a2002409e800107b61bd430084ad084905e617682d3058101ce1ca804f018600441768103068e05e404f807304162a5418e8a2114c21754067829a80e70044061831502060f741d483bf07860bb4039417981860c5400883dd07520f0c5df40d189860872039c07f01a201e2027c0c30022040c1a3804f00e6291c00085290bb617a4559847708fa2ad45468319032e01c6193807080e7013c008800b1325013e17680110186040c13c827f068e013c003800b130e23bc02d864f136a277c23e89e90bd21754039848313d5013e06182ed009e040c1608395068e2f5a027c2ed0586013a061c179018600441e982ed042e)) (q (ReplayFast.packedGroup 6 0xdc06c85210af214a42c980010b6e170c070828705ae0cc408d804908ee11e455a404982f600042db829b0a42150c286853f1322017402440e185fe2a4c23c8a9481b314842bc85290b2605544858479121d029623b8a7280c30cbc14d40378062143429f852b0b2a00042db85c30142029406c80dd03ae00dc07082870536069410985cd07660b7c16e8375038e0ccc2ee85e30b06167c164805d00420e6c05f806081c311e45984037800216dc2e18037165e1c4414d83b30426173416f82dd06ea0a9a06cc5290ada14ac2ca80010b6e176c2e180dd03ae05cc0bd80ff01b20384075c47913850366294856d01b20386143829b03d2173206cc8811106038459e847f1675029629580dd03ae03fc13680d8814300c405080eb04920294062c2ff15450296000850d0a42176c0a3853f0a86060416981f1132209a413f805d027a17cc1938021008e0eec06280a5063103ae124852b0b2a03ac06e81d702ea07c40c9811113aa09fc08a804481d714ac06e81d701fe0e1c4f3847f13d1038619287930e8a0fdc1cb839905ba0a2c5e640a181c22424294850d0a42164c5ba857902aa242c050847704fe1d1448640e18492036e29580dd01b323ac060c1d701fd00de4a78287165d00c6018803701822b72068c0d10225030601b803107ad024e601848a806f00c401b8b0d006e00c40498a2a803b00740d480948127024c01b8031139e0304019812d03961da4596819305262d5406c847b1689036606d8a9f0152016c53340c1806e00c44e7809312921b942be813d0be62d4416182730166060408a8b5508da0c4c02f4093806200dc04989cf001204f40608b4504be039423d8b548183273c09e800901822cb412f8a9f01fe147c072805b17ba05ec5aa8a6702b203c4193849f01b1030609e800904be03941248b5481272d2c14e89cf0126252201bc031006e03d2049c13d054500de01b803107b501be23681f2806f00c403780370122010c006801116c2232c4b086e50a4e00042be85950a8a0dcc08d89e5065605f40bf813d01fe017405981d303ae011c08b80ea8123004401f8b3880df01bc021800d00222d845b489e5027a0a8c4b08ab103ae016c07f823314ea0a9419a406f802200f60b5803d1671018e08c8044806f010c0f380e1025a072c1508453012600dc0b08436807b0b4c00b8b89093e02e2018c031007a0e4c55c4031807a024401889a908f22c1c23f8077124a1b942be82cd016500c601e8091006212145814031807a02440608af7160a00345838479161200c452a825908fe2c2a018c03d0122030457b8b09141e26a409e8189040a0f0409f8241015208e408a821504fe00c4031816100de0dc4085845c8187113c0fe81588183024401e848505a62c0c4d48b07036209a419380090002176c058c31b06820e5414a409188f200f4048804301850246008803d002a2bf400683b516390056171803f05a6005c1328803002901de0968227039500f6048803d08f201dc2428ad280ef26640588ac715b201dc56a80c1122a29ec0e5812d074e0a5c1138ad681830cbc005885910ba14ac00085ad0b2a185c2ed85b7058e0b142f4831b066229ec23f83cf051e075c56d85f502ea12bc31d81ee80ef2b640588ac7065e2664005820d14f6245456c8ac7065e0c540eb83a708fe2b6c266827d02f602a403e807707920d14207838b061902c6058836315ad02c6058831715ad02c64cc8915000614ac2ca8a7b03ae05d40c9812f022100f623c803d012212141148273138900f623c803c808b0174228403d8122040401e8045039604b423f8226808b00f40488101021a01140eb80b103022e0c2c781bb138e26dc19781508163075c59488991396003402d813d01fe29942a38bdd0bb20f0423f820516a604fc28f817b02fa02a40ac807d00ee0c9c06081fb06320c6c19f80470d120d2c1cb80b0821b024408680459316011454d410d83ae04340c08b830b1e159c06e8009138e11fc16989cd02ae09a2086c1d71396002429580ff827a15f42c58595016604e40ba8115021900f60488101007a0d8c07f890705fe2a6a07fc2f103ae03fc37280dd0afa16544e583bd016503fe14e89450796238a01ec211120e00f40c080ff04e6271a108c29d01ba00f65a4894513960464372803c82032d3454c89c903ae06ea048c09100860044516801101222814048810108f2004450e83b7146d04060088211007e11e411b8193146e0a4c4bb4091863a010c008809115c202440088043077e274c09e8101032311e45ae410182022a82048c09108f200445668aeb133e0cbc00583ae82532b2c005899c812311e4173801101220edc4de80090252075c54840918022010c59a89e1027a05a405483c1047a06440f5827f04720c9c08a809085cf0cf417f832108f21b942be801113c204f405985f3022a0b0c088810f05ce07ca190c011046e064c23c801106410cf6008847912ba0edc49b431d8422004401f8479046e064c19e836f000a0c7219ec011007e08dc0c98479064214ac22f8a8086430c7417f86e50b2a05d40eb8aac863b257414988e8846f08dc089418995ee003449281890232114402e89a885e300340028930802b0054178412f82ba04bc0984049864e01fc03e80c1013e012412b8020862303040bd8b80860f0034004897c85eb) (q (ReplayFast.packedGroup 6 0x17541a683d8809300bc01b80310092121417a807d84d600cc03980da809300bc02482f5005e012403e800908ee06c40b789d913d227945c18b87016101f6024802f05ea0124028c2d30125012623f8037005e0124004800d077e27044c481d7137a11e407089bf137606041b584cd060e058c13e4049806e00bc0188033001209ac024847900e607c40d882d304fe086c193805100fa08141e0813f09ee030a03ec981070e2612028c245070a275c0f689d48093278c1c389d2805f0144017807f143500be242804900a200dc018802f142a286c5088479142e0384509828502be11fc50c402f8092014401b8031005e28c44fe807d147a016c23b81d7147e25ec4f780ff0bb2058c1fb407d8302051a017c02f0092014401b803100fa27d40eb8479145e038c072407d80fa25a409e847901c227e44fb8181065e0a140bb407d88f203840eb807d03020cbc0728b83027a163c0a8897480fb206440b8979146611fc07f8285147617045ee85d9067e0d541a68519065205c2024c05101b200c450689f1144211e40244051814a00dc03e808f00fe00c423d80e1090a2c6c24280010b6e0a1402887970b9a0b0c16d834705820e8c24080af14ba081404b84910156116423781c4815f0d4c59340a580fa01fc06c84851601023e03e807f090a2c8203ec07f006e029401880d9011e0304000852b0bfe02bc58789ab04e605ec03e40af818200042db85db0b8602cc23b80af01de296c1188a56818303ac07040b3800216dc2ed85c3016611e458d819d164d02ce0598b1906be2c5a059c231033a2c8a057c2e104962c5a047c03100fe00dc052850d0ab214ac2be80d915f22a1c4d380b3022a043c0888149032608e404780a914a5029603f803101b200dc57e8b2108fe029458a812d03961da423c81270782053407b81d8814b0a142e68b11069a2c7a03fc0dd006e029401880d90a5617fc2ca857d0002055408d817b00fa01fc23c80eb13be037c07f407f81c22aa406089dc80fb16dc2e1826b08360a14028826f067e0b0c16d8327058201f403f80af09be05b4101844d08c611bc0b08427055a0ac2075c12d08da0fc402f827f063e0c4a070c12d039601dc25c805e81bb0364295857d0b2a055406e8479045e03fc07540dd9526075c07f89be814b00bc29585950afa121423d815516dd00be018803701c214ac2ca857d01b202942ca857d01ba00bc093847702aa05a206ecaa70182276a052c0010b6e170c0528aa116c203740c840a5850a0cfc193819d04620b84172817b00fa02a4052816881c303644de827303022ce423c8b3481b7040406d40d981b200dc019803104d6042c13580e081b300dc019803104d606c403982d303e2086c13f80f501b204341a080f9052a0e94589410d864e00043cb85db039903d606c803100f62c4206cc03101b200dc019826b01ea042e039810183e206c4169821b038a0cda07ac03104d600dc01980d901c301cc06dc48508f607c40d882d302ce086c1e3846b0392090416840d9806e028c039852b0afa165406c815501b60b4c1348c03068203e414a83a516c5036e00085db014602c61698269064e02c206cc0c90a5616541698c03154208ec0e340c9806201ee00085db0b8607c4169827f04d20c9c18d8395092a0b02030c0c904d1011e1a6879305fa1d1201dc409081e0d1201bc03706da011c23d803a808f00ec01b8031008e018403d8477006200042e18b0116260b5c593407b88f200ea030c0010bb6170c23b847916260aa4593404788f224ba01dc03700c200ec2428a1a8077018401b8031007601ec00085b7090a2c044da828705360c9c023403b8062018401b803b00f5018e1698814807700ec03180d90546036a06cc0010c0204f44d680d9090226ca031cb1700c626c206dc485163501ee242892e80c300dc01880e100c2285c508875501422832030c03701c200c40308af9124e0a1c00085b705360c9c4d580478a42150c29e805d027a09cc023807b0041018629580010c3e170c2db80db01ea040400085b708fe2c940308b00820309ac080834d0f261d1416d827f035a0652080caff00c22c8a07acb1d15fa03c614380a081b700042ed892b124617a41a680da81c300dc07088f50dca15f450a896d027a17e450983631435038601b80e1124e00c458889ab00c62c3c1b18b1281c300c407080010bb6170c13582a901e203d416981f104d206c423f80fb8172032413082b481eb11fc59040f181e226cc031848b06c62c62078c2a9163d038601880010bb6170c15480db925a11fc49740d9851a0c22062c11907a203ec3ba40a18a460cc2031c28d00c500de01b80310142001400488ee8143121412680050012053c1c3847f11d900de01b80a111e203144fc847913f90286050847b014200dc0188479000203642e18a3108ee23e416b8a3e81b3092451040a1806e075c06e852b01fe25e2024c0dd143e28bc1c3847f147500de01b847b009200dc0508485156606041f7827302dd03160c0813507dd0286485818104e6236a024c03700620124050847b090a0c540d280010b6e0a6c1d9828701ba170c109827111a2233c16f82dd02b5028623d852b03ae03742ca80a1090a2cf2050c5210a8612144f4805d027a05cc1888046809311ec06d4037806e012448480c508f22a92024c0310142) (ReplayFast.packedGroup 6 0xce008800d00fa09642418b5680630d3c608818f0b9a0bec195832905020b7c0b24009805e00740028009090600345b880010bb60d342f4803480130074002802f16a2003400085b70bb6077401a4005800a00740048487166100260028009003a121c5104009803a120c002801d00760014018801d0066121c0044037840e26ea004c50d0c322dd40048047167d002659f850d0c322dd41a68c110f261d145eb83ab05be0b74444888d00122cca019c005003a121c59c400985120c045e64005806200fc0028009008225cc01b801d006609ac03982d3036209a44eb89d1131a0d0407c818308fa05e44c089d50992274c1a980cf099a0a541ef871c808300c401f80050012007401982d303e209a413f8327048a01040288487130d0106135801d0306260a002c041000a0024474403f806201bc036803e8123121c518406d803a120c019806d003a121c02881f104fe29bc045cb65056600a2036c033004e0b4c0f8826904fe0f1c10b8b6105a60e9417582c0807f0074018808b090e09ac00e847d00da00fa047c2b504c202e2045c06f00f700bc5b0406f80f600c2020c04100db0074243806e8083007423e826b090e00fe169826904ca06c439a81c8806b11f45b74031806a00c400e8009090e273a018c031006a007401dc48705e900c60088035007e00742418005001200c4036848711dd00d601a803b003a121c515403b802200d40178a38806b00bc01d8b45006e00ec01a802f165a01bc020407d88fa2d52037c2d3005901060208051840a00740d18113003a0b4c0f982610cfa0b040f881cf178a078c04e404194ce2d5c54f804106a20e540db82d308ad01065ab818f14cd00f61d882ec8077004401a40378906007201ac035005e2d4201ac02f012200bc01e4031803a08ac10c81a30366053407982aa805f121c00e4027971209840b3401d805e007401384851589009e017801d004e2adc01a8031158900d600589948063009c00e802f156e2aec01880010bb60e3c1a685e908f22b02013c01d005e2b14013802f003a26540018034804f00c4017801d1576009c01ac08f1221009e07380010b860d8c23f8abd15860d34316401d804e00d400e8342806b00bc0138a0b004e00bc01d8037006a009c018802f01ce11e40708a0708fe280c1978411141100de013802f006e00ee2428a00806f00d40188027005e23cc14380010142170c50382d708ee282201ac027005e282c013802f13fe00bc01880e7090a009c01b8a00805b01bc0684027805e00d400e833b00761204017801d006a2b440138a85005e00d4018852b03ae16540ba8193022604440e58115005a025404f8197124100b60eb8a5107da2bd2013c02f006a2a14018802f003a00d456881e10a5600040eb858b0b2a16dc0ba819302ba044c088814500a202540df8131004e00b457489a5050a1ee409c80410ccd01460eb8ae914a22bd41428062807700bc00e803b006a0cea01dc031005e00ec01a805115c601f423b80e7000216dc5798331050e0384490407d81ce14ac000861f0b86011c57a406386a610e43c14051806200bc01d803515c6014400085b715d208c423b8af280a32b8c574828507f2173201dc02f006a00745684035890a00c4017801d007600d2024c5c30c42011a01dc03b009207e453e80e70a5616540eb81750326072c48b81a505860d6a024c47901ce01240708186809311e407380e108fe0004024891f01e22bc2024c5db0b860b5c1a685e9123900ee564847901ce00ec070814e8077039c29580010c3e170c23f8047159d00d6018802f08f20074031803503f2002c09480cb082208b201ac051006200bc23c801d159229e40eb807d006a29241e0847f159e1d1413f80a9053200ec186403588f2033c01a8783009100d61a7826b0b2216542ac85d901161fa404f8327006a07aa03ec5bf0ab6164c03e4063803a0144018802f08f214ac000850d0b2a176c2ac807d00c62b7c53f8ae700b6075c2f48a4d056e05d2031c4790a5215b400085b70b8614ac2ca826b050a096c3cb825d05860b6c19382c1072a00d4031829914fa0b84520407d803a00c40178a7903ae05d40c9811300fa0804524407d82060122028c031005e11e400e814f0002170c028807d15be24640788ae680fb00042e1852b0b2a0144294856d0b6e0a1412d879704ba0b0c16d832705820e5423f806314fa240c16b8a8280c7075c05e843102e501465648acb12260a343a2804988fe2b3a00ec031003a01f4031401d806200bc049804900a207c4169826904fe0c9c04d8223005a007204dcae3048a2942028c0510127018c047c031005e039c23f8073006609ac0f881b105a6086c04983fd07420f1c0f2808f012e0b045c4802d0135024e1b28216811f0b4c23f803307420f1c16081f7171211c433e8143046a06f2031c049006200bc07382d3036209a419c83230529012601780490786018c018802f01ce09ac03fc2d303e206c460180fb04d1018e0248031005e0e1c23f81aa8093012401780c915c500de2948b8b006d0126018802f01ce09ac29585950092018c0eb8a7c80c705d40c982d306b607c40d882b5022609840f940498a522e2c0738037836202c2017c02f00920aec0318037009200bc0048031136a028c01989ad135626bc23c847f03e202c44d889b304fe)))) (q (q (ReplayFast.packedGroup 6 0x4c59c820500f608fc02f401b80160174143850d0002069401687970a7e16dc16282c705be008412e837b036a00aa009c01b08f2007c16981f7089613dc0028261002601ec06a8474803f006c00f8205000a1e240308104803f006c002804b090e04240bd801f1522066c57e401f803e0c5400280d5090e012c005805100ca00ec197829116cd007e00280d5090a28b4017848513a6001402582d5003600e4082809f022a007a01cc0050f12041408e830b089213dc01c81a7044a02641c186e0805f006c01784850582001402589d3074a1e24082847f01aa112c2278115023a05ac27b84750072103c0d383690132027c516801f80160174222801e805f006c002810501aa112c08e8304803712140028141008e00fc243801b009604ec0178afd1522075c295858b02720514089402f800a03542438141008e00fc00d8051009604ec005802f15422c445ac8a2d03ae0a44029802c805f0014005800f00ca0cbc01d8479146e095c01740658bae001406a800b00020c642db834704ba019413f828704f62d1a01dc00b065e11e451b8b1d155a00ec016405382a60662028c04b001626f44e989db0522028423c89e08097002c00380031379006e00280d508fe002c00782d3002a07c40d88269056a09fc19384010036025c04f8075020e0454025800313a6272403389e280970094005404993ee27cc4fc82b913f5005e16982690362005c14a8275074a139c07c826108b1011e0cf806a807f08141bf811080630814301803080670a34016400b800a01b4008800b05a609a40d8821d0812100413082e9052a116419184e70751002e03680110176002c4a4806d0176002c477893d05f200cc4b2847b08ee254c4b3834d00020af4024895a8067002c03680bb05f224f424680330902254c00085b704620fea019c00b00da02ec17c88f911de00740088033007e256c091804a807f24f4497841b050a06bc48781e103ae14ac33387c30f2e162c0298252801701b400880bb0066121406a84790016248c49383b9125624940348928801711fc03680d5017611e40088485007e1eec3de894711c6251449f89311282002c266832f04b223f4102804703ea034c13e8781058e0b141a4834b03ae0592023c17b00a100fe23f806d01aa02ec23c8485007e24cc49a893912761ed447b818b120a075c03785910b2a2dd42ec879305be0fdc196804680df1e0c0b988fb02f60814105403f88f2035424280bb030e01bc4a5803f12ae0d34066406f8176061c23c847f090a0a1403b806f00e6253c27b81ed11fe01ee102837f0c06090c088407792a2258c291823080e7061c23c806f129e133414280010e221804161841d084901be142834d0b9901b6107896108f2083c4b0847f00da0b4c2428269002a07c4193827f12be2534033894280db070c0918115041e258423f895f11d2257449b800b00da12144a6406d92aa133412c832f00d20a7c480894304fe05ac092827b0412185c1ac84970112098a019c4870066083c4b0403380da121c24180c708fa02ec0088033091200244ad896712ca25244a9806912790026008800880db121c063812100da02dc1bf8185021101b64b081a103a101ae0d380b680c30dfc02fc0b70c1501460c5820a809b061c1da404b80be07040194047869a2dd430c87930e8a093c21d82dd051218ba022c9b113560ddc46f404188ee27aa01fc47f12b100de01b88e0807b11fc54e403b822a075c3b2819880130b4c0d8800903e2023c134403583aa10cc1c6403387e209dc02f4031816e0632006cc03001900be4ae85f313c100b60018044804f0e7c12a81fe803b01ac002401785b20d04134400d8022005c04681c90cea0b440138241016900261698060800b0014004801d091200ca004c01d0906007424380051416001400e8031062a00b4002802f001a002401a8005003a0d345688a51134a068c15e81cb15d100d60a7834d15a20bdc4904009801a00bc016800506760024568400d805e0034008800515b900b6002802d003a00ce2438ae2805b00b4002801d0063121c57a402d805a00bc002838715b900b6008800d800a00742438aee800b0074244800480130d340748001001218842888515096500261a681df06f21434165803107320e5c16e855905060a1c06780a6800b00740048091003a0024002848709062d92002c03500660024002801d090e00fc016847d01c200345378b5b16c627640d18285099a04f40888115048e03f2016c03f003a00140048033090e12ac01d847d007a11f412a8a6f025606e4016403b807e00740028009006600d401d81a3009604440898131037e025201fc01d000a00240198035095600fc020847d00ed010624384ab001a2d6c142808a807f00140048035003a121c255800d12a60a1c045403b91fe0a1c534847d14da03144c0403580660044004801d090e2d12016c1cb002210842cd82af059e00b2019c07b001300cc0178009000a007401a800d007612340508285050e120c5b680e112cd00d6006834d019a0d3401a800d18221734142828708fa03b44b282ef16d500d600680010bb6092c01a803b890611f45b94035801a00042ed824b0b861e3c3a2825708fa27a409e804c806700bc0048005003a00cc0068035065e00442d68c1114ce0b0c1a382050702027201ac01100f9) (ReplayFast.packedGroup 4 0xb44f682cb1421006e02289a6803314ac2ca81d70031001e006800b001e001c00183d5009e0e4401b81d700c5004e005800f0036000c013898f05a6004a00dc00b01aa11fc006850d16ea006c5228aaf154e0a34014401b8016143429f80d508fe003400b848508f2070c08a801b0b9a008c00f805d009227d200fc0ad1319006e143828d151d0026005800500360084004899313fa070c06a811500662aaa004c00d0a5616540048a5d14ea01e400cc19b02ea05ec0c981070212044c08f814b016d00262958595003e28e4005800f1436075c3c18a3f08ee12040048a3d1462006451040218016003c00182f900fe279200fc00b001e14342ac801d136a2794081804113d600244f48481138600644ec401d8a1a1524067800b00ba015c02a82db026604dc2f98251017d006e00681e10016097c5a88a67139e2a7c001801d1456143402e80cf0a92196402b8055010e035a009c26504d20e2c005800f01aa0ad4187830310f50036009801b05a609a4132800d003e0874002401f85a6102420082610606072423d82f2801b006c16980130019006e002800b0026006c008804b000216dc59c80d503862da40b58115023e0a441e680250586027c10f82668037002c00f8007000a004c040818b006228e45a889e5118e232c00d401f800a)) (q (ReplayFast.packedGroup 3 0x140088b2100062ce40e181f103b60212001c0110086003453a8b6100b62ac2000c009000a0004005800d000e2954521897f14c6000c00c40078016001c1d6898b007a12140018071152d001e0058007141e26a4001801c800f002c23f81d7000e016c00987830b22164c2ac822106fa0d9a009cb4f002e2caa003c47f000e16543c184851685001e005852b000612144e240018026002c23f8001000e000c02589e305a6121424d89d2800f004c000800b001a003c003819b02f6041c084811f028200d2003c00d135e296400e8a148003002c06a847f001a003c00b848508f2070c08a8007000216dc00c81950036) (q (ReplayFast.packedGroup 2 0x2c7c52c8b1104b22c72003c0010022000c00a804b08f211fc003801100860034005800f0012004c0268a708027004402d83b5155900260068b5f14d60fb40eb8aa0800f000c0008015000a0044025847f001a002c0e18115000e09fc13c82db14be26f459b8a1d057e0162003c00b137a00b450e40038002) (ReplayFast.packedGroup 0 0xa020c000800308f2010c23f8011002a012c0038afd001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19517 : (runProg 6 (evenMask 217) (s19517,get4 s19517 0) p19517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h83 h85 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u77 := (R u101 (R u69 (R u65 Z238 65) 69) 101)
  have good : Claims4 f s19517 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R Z6110 u71 71) u77 77),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1558 96),(R Z7088 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2474 112),Z3800⟩,⟨⟨Z512,Z6557,Z512,Z512⟩,⟨Z1819,(R (R Z7407 u55 55) u77 77),Z1819,Z1819⟩,(R u121 (R u113 Z2933 113) 121),Z4926⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6775 u55 55),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u112 Z2058 112),(R Z7696 u61 61),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3236 u55 55),Z5259⟩,⟨⟨Z1316,(R Z6925 u70 70),Z1316,Z1316⟩,(R u48 Z2261 48),Z3512,Z5816⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z6166 u61 61) u71 71),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1607 96),(R (R Z7136 u61 61) u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2647,Z3857⟩,⟨⟨(R Z586 u10 10),(R Z6598 u61 61),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1854,(R (R Z7470 u55 55) u77 77),Z1854,Z1854⟩,(R u121 Z2979 121),Z5069⟩,⟨⟨(R u83 Z1018 83),(R Z6805 u61 61),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u121 Z2112 121),(R (R Z7729 u55 55) u61 61),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3317,Z5304⟩,⟨⟨(R u83 Z1397 83),(R Z6956 u70 70),(R u83 Z1397 83),(R u83 Z1397 83)⟩,(R u101 Z2329 101),Z3615,Z5943⟩⟩,⟨⟨⟨Z263,(R Z6314 u77 77),Z263,Z263⟩,⟨(R u96 Z1649 96),(R Z7293 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 Z2775 118),Z3881⟩,⟨⟨Z671,(R Z6672 u61 61),Z671,Z671⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z7519,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,(R u121 Z3037 121),Z5138⟩,⟨⟨(R u118 Z1139 118),Z6850,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u74 Z2180 74),Z7779,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3359,Z5459⟩,⟨⟨(R u96 Z1446 96),(R Z6999 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2376 112),Z3649,Z6002⟩⟩,⟨⟨⟨Z365,Z6380,Z365,Z365⟩,⟨Z1749,(R Z7361 u61 61),Z1749,Z1749⟩,(R (R Z2839 u115 115) u117 117),Z4779⟩,⟨⟨(R Z773 u77 77),(R Z6721 u70 70),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1999 u37 37),(R Z7548 u55 55),(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R u121 Z3132 121),Z5185⟩,⟨⟨(R u96 Z1236 96),(R (R Z6880 u55 55) u61 61),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2230,(R (R Z7829 u55 55) u61 61),Z2230,Z2230⟩,Z3433,Z5744⟩,⟨⟨(R (R Z1517 u77 77) u85 85),(R (R Z7031 u55 55) u70 70),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,(R u112 Z2432 112),Z3710,(R Z6048 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6130 u71 71),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1575 32),(R Z7093 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2478 112),Z3828⟩,⟨⟨Z531,(R Z6565 u61 61),Z531,Z531⟩,⟨Z1826,(R Z7435 u77 77),Z1826,Z1826⟩,(R u121 (R u113 Z2939 113) 121),Z4955⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6786 u77 77),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2067 112),Z7702,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3260,Z5263⟩,⟨⟨(R u74 Z1343 74),(R (R Z6936 u70 70) u77 77),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2275 112),Z3522,Z5840⟩⟩,⟨⟨⟨Z185,Z6250,Z185,Z185⟩,⟨(R u32 Z1629 32),(R Z7143 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2652 u50 50) u51 51),Z3863⟩,⟨⟨(R u74 Z593 74),(R Z6640 u55 55),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1859,(R Z7476 u77 77),Z1859,Z1859⟩,(R Z2998 u114 114),Z5077⟩,⟨⟨(R u83 Z1023 83),Z6833,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2138,Z7738,Z2138,Z2138⟩,Z3323,Z5311⟩,⟨⟨(R u83 Z1406 83),(R Z6983 u70 70),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R Z2344 u77 77),Z3619,Z5966⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6328 u77 77),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1653 96),Z7310,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3886⟩,⟨⟨(R Z697 u10 10),(R (R Z6698 u55 55) u61 61),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1948 u37 37) u54 54),Z7524,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,(R Z3050 u115 115),Z5143⟩,⟨⟨(R u83 Z1181 83),(R Z6855 u61 61),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2192,Z7784,Z2192,Z2192⟩,Z3384,Z5652⟩,⟨⟨(R u96 Z1456 96),(R (R Z7005 u55 55) u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2387 112),Z3658,(R Z6014 u55 55)⟩⟩,⟨⟨⟨Z379,(R Z6398 u61 61),Z379,Z379⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7377,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R Z2865 u55 55),Z4854⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6727 u55 55) u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u101 Z2006 101),(R Z7556 u61 61),(R u101 Z2006 101),(R u101 Z2006 101)⟩,(R Z3155 u117 117),Z5192⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6886 u70 70) u71 71) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2236,(R (R Z7839 u55 55) u61 61),Z2236,Z2236⟩,Z3439,Z5768⟩,⟨⟨(R u32 Z1522 32),(R (R Z7035 u61 61) u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2436 112),Z3735,(R Z6074 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z6144 u71 71),Z152,Z152⟩,⟨(R u32 Z1580 32),(R Z7121 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2482 112),Z3832⟩,⟨⟨Z545,Z6574,Z545,Z545⟩,⟨Z1834,(R (R Z7449 u55 55) u77 77),Z1834,Z1834⟩,Z2959,Z5058⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6795,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2074 112),(R Z7714 u55 55),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5267⟩,⟨⟨Z1355,(R (R Z6943 u70 70) u77 77),Z1355,Z1355⟩,(R u112 Z2286 112),Z3555,Z5857⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6272,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1638 32),(R (R Z7157 u61 61) u71 71),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2674,Z3873⟩,⟨⟨Z616,Z6646,Z616,Z616⟩,⟨Z1867,(R (R (R Z7485 u55 55) u61 61) u77 77),Z1867,Z1867⟩,Z3018,Z5100⟩,⟨⟨Z1041,Z6839,Z1041,Z1041⟩,⟨(R Z2158 u10 10),(R Z7753 u61 61),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3328,Z5376⟩,⟨⟨(R u32 Z1425 32),(R Z6989 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2352 48),Z3635,Z5974⟩⟩,⟨⟨⟨Z309,(R (R Z6346 u61 61) u77 77),Z309,Z309⟩,⟨(R u96 Z1657 96),(R Z7319 u61 61),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2821,Z4751⟩,⟨⟨Z736,(R Z6707 u61 61),Z736,Z736⟩,⟨(R u101 Z1955 101),(R Z7530 u61 61),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3067,Z5147⟩,⟨⟨(R u32 Z1215 32),Z6867,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2205,(R (R Z7793 u55 55) u61 61),Z2205,Z2205⟩,Z3394,Z5674⟩,⟨⟨(R u21 Z1474 21),(R Z7016 u70 70),(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u48 Z2403 48),Z3684,Z6022⟩⟩,⟨⟨⟨(R Z404 u71 71),Z6512,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7392 u55 55),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u118 Z2870 118),Z4900⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6733 u71 71) u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2020,Z7564,Z2020,Z2020⟩,(R Z3181 u61 61),Z5213⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6892 u70 70) u71 71),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2240,(R (R Z7851 u55 55) u61 61),Z2240,Z2240⟩,Z3454,Z5775⟩,⟨⟨(R u32 Z1533 32),(R (R Z7072 u71 71) u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2458 48),Z3760,(R (R Z6086 u55 55) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6159 u71 71),Z159,Z159⟩,⟨(R u96 Z1603 96),(R Z7126 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2487 112),Z3852⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6591,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1846,(R (R Z7457 u55 55) u77 77),Z1846,Z1846⟩,(R (R Z2970 u50 50) u57 57),Z5064⟩,⟨⟨Z1005,Z6800,Z1005,Z1005⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7721,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3300 96) 112),Z5293⟩,⟨⟨(R Z1381 u19 19),(R Z6950 u70 70),(R Z1381 u19 19),(R Z1381 u19 19)⟩,Z2308,Z3572,Z5868⟩⟩,⟨⟨⟨Z258,(R Z6294 u77 77),Z258,Z258⟩,⟨(R u96 Z1645 96),(R (R (R Z7169 u55 55) u61 61) u71 71),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2678 u114 114) u115 115),Z3877⟩,⟨⟨Z634,(R Z6660 u55 55),Z634,Z634⟩,⟨(R u101 Z1899 101),Z7513,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3029 121),Z5122⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6845,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2167,(R (R Z7765 u55 55) u61 61),Z2167,Z2167⟩,Z3337,Z5405⟩,⟨⟨(R u32 Z1432 32),(R Z6994 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2362 48),Z3642,Z5992⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6365,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1727,(R Z7349 u55 55),Z1727,Z1727⟩,(R (R Z2834 u115 115) u117 117),Z4773⟩,⟨⟨Z741,(R Z6715 u70 70),Z741,Z741⟩,⟨(R u118 Z1967 118),Z7536,(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3099,Z5173⟩,⟨⟨(R u32 Z1221 32),Z6872,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2224,(R Z7819 u55 55),Z2224,Z2224⟩,Z3424,Z5720⟩,⟨⟨(R (R Z1513 u77 77) u85 85),(R (R Z7021 u61 61) u70 70),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,(R u48 Z2408 48),Z3704,(R (R Z6032 u70 70) u71 71)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z6542,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7401 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u121 (R u113 Z2924 113) 121),Z4909⟩,⟨⟨Z883,(R (R Z6747 u61 61) u71 71),Z883,Z883⟩,⟨(R u48 Z2045 48),Z7690,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3207,Z5242⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6898 u70 70) u71 71),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u48 Z2254 48),Z3488,Z5785⟩,⟨⟨(R u96 Z1547 96),(R (R Z7079 u71 71) u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2468 48),Z3764,(R Z6094 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6112 u71 71) u77 77),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1559 96),(R Z7089 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2475 112),Z3823⟩,⟨⟨Z518,Z6559,Z518,Z518⟩,⟨Z1820,(R Z7409 u77 77),Z1820,Z1820⟩,(R u121 (R u113 Z2934 113) 121),Z4927⟩,⟨⟨Z920,(R Z6779 u77 77),Z920,Z920⟩,⟨(R u112 Z2061 112),Z7698,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3248,Z5260⟩,⟨⟨Z1325,(R (R Z6928 u55 55) u70 70),Z1325,Z1325⟩,(R u112 Z2269 112),Z3515,Z5834⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z6168 u61 61) u71 71),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1608 96),(R Z7138 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2648,Z3859⟩,⟨⟨(R Z588 u10 10),(R Z6600 u61 61),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1856,(R Z7471 u77 77),Z1856,Z1856⟩,Z2984,Z5070⟩,⟨⟨(R u83 Z1019 83),Z6829,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u121 Z2115 121),Z7730,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318,Z5305⟩,⟨⟨(R u83 Z1400 83),(R Z6957 u70 70),(R u83 Z1400 83),(R u83 Z1400 83)⟩,(R u101 Z2332 101),Z3616,(R Z5951 u61 61)⟩⟩,⟨⟨⟨Z265,(R Z6316 u77 77),Z265,Z265⟩,⟨(R u96 Z1650 96),(R Z7298 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 Z2776 118),Z3883⟩,⟨⟨Z679,(R Z6692 u55 55),Z679,Z679⟩,⟨Z1924,Z7520,Z1924,Z1924⟩,(R u121 Z3038 121),Z5139⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z6852 u55 55),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u74 Z2182 74),Z7780,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3372,Z5537⟩,⟨⟨(R u96 Z1450 96),(R (R Z7000 u61 61) u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2378 112),Z3651,Z6004⟩⟩,⟨⟨⟨Z372,(R Z6388 u55 55),Z372,Z372⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7366 u55 55),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2840,Z4802⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R Z6722 u70 70),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z7551 u61 61),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,Z3134,Z5186⟩,⟨⟨(R u96 Z1238 96),Z6881,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2232,(R Z7831 u61 61),Z2232,Z2232⟩,Z3434,Z5745⟩,⟨⟨(R (R Z1518 u77 77) u85 85),(R (R Z7032 u55 55) u70 70),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,(R u112 Z2433 112),Z3712,(R Z6058 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6132 u71 71),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1576 32),(R (R Z7094 u61 61) u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2479 112),Z3829⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6566 u61 61),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1827,(R (R Z7440 u55 55) u77 77),Z1827,Z1827⟩,(R u121 Z2942 121),Z5007⟩,⟨⟨(R u83 Z967 83),(R Z6790 u77 77),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u112 Z2070 112),Z7703,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3261,Z5264⟩,⟨⟨(R u74 Z1347 74),(R (R Z6937 u70 70) u77 77),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2279 112),Z3524,Z5847⟩⟩,⟨⟨⟨Z186,Z6254,Z186,Z186⟩,⟨(R u32 Z1632 32),(R (R Z7144 u61 61) u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2671,Z3864⟩,⟨⟨Z600,Z6641,Z600,Z600⟩,⟨Z1860,(R (R Z7478 u61 61) u77 77),Z1860,Z1860⟩,Z2999,Z5083⟩,⟨⟨(R u83 Z1024 83),Z6836,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2141,Z7739,Z2141,Z2141⟩,Z3325,Z5312⟩,⟨⟨Z1409,(R Z6985 u70 70),Z1409,Z1409⟩,(R u48 Z2349 48),Z3620,Z5968⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6334 u55 55) u77 77),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1654 96),Z7311,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4734⟩,⟨⟨(R u74 Z716 74),(R (R Z6699 u55 55) u61 61),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1950 u54 54),Z7525,(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3052,Z5144⟩,⟨⟨(R u83 Z1192 83),Z6863,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2201,(R Z7786 u61 61),Z2201,Z2201⟩,Z3385,Z5658⟩,⟨⟨(R u96 Z1457 96),(R Z7006 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2389 112),Z3672,(R Z6016 u55 55)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z6494,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1765,(R Z7379 u55 55),Z1765,Z1765⟩,(R Z2866 u54 54),Z4862⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6728 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u101 Z2014 101),(R Z7561 u55 55),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3158,Z5197⟩,⟨⟨(R u96 Z1245 96),(R (R Z6887 u70 70) u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2237,(R Z7841 u61 61),Z2237,Z2237⟩,Z3445,Z5770⟩,⟨⟨(R u32 Z1523 32),(R (R Z7036 u61 61) u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2437 112),Z3756,(R Z6076 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z154,(R Z6148 u71 71),Z154,Z154⟩,⟨(R u32 Z1581 32),(R Z7122 u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2483 112),Z3842⟩,⟨⟨Z548,Z6576,Z548,Z548⟩,⟨Z1843,(R Z7450 u77 77),Z1843,Z1843⟩,Z2962,Z5061⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6796,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2076 112),(R Z7717 u61 61),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5271⟩,⟨⟨Z1360,(R (R (R Z6945 u61 61) u70 70) u77 77),Z1360,Z1360⟩,(R u112 Z2287 112),Z3559,Z5862⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6284,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1642 32),(R Z7160 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2675 u114 114) u115 115),Z3874⟩,⟨⟨Z621,Z6648,Z621,Z621⟩,⟨Z1868,(R (R Z7487 u61 61) u77 77),Z1868,Z1868⟩,(R (R Z3020 u51 51) u57 57),Z5104⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z6841,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R Z2159 u10 10),(R Z7758 u61 61),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3331,Z5381⟩,⟨⟨(R u32 Z1426 32),(R Z6990 u70 70),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2359 48),Z3637,Z5986⟩⟩,⟨⟨⟨Z310,(R (R Z6348 u61 61) u77 77),Z310,Z310⟩,⟨(R u96 Z1658 96),Z7343,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2822,Z4757⟩,⟨⟨Z737,(R Z6710 u61 61),Z737,Z737⟩,⟨(R u118 (R u101 Z1956 101) 118),Z7532,(R u118 (R u101 Z1956 101) 118),(R u118 (R u101 Z1956 101) 118)⟩,Z3075,Z5152⟩,⟨⟨(R u32 Z1216 32),(R Z6868 u61 61),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2209,Z7794,Z2209,Z2209⟩,Z3395,Z5690⟩,⟨⟨(R u21 Z1477 21),(R (R Z7018 u55 55) u70 70),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u48 Z2404 48),Z3697,Z6024⟩⟩,⟨⟨⟨(R u74 Z497 74),(R Z6520 u55 55),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7393 u55 55),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u118 Z2879 118),Z4902⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6734 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2028 u71 71),(R Z7565 u61 61),(R Z2028 u71 71),(R Z2028 u71 71)⟩,(R (R Z3182 u54 54) u61 61),Z5217⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6894 u70 70) u71 71),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2241,(R Z7852 u61 61),Z2241,Z2241⟩,Z3455,Z5776⟩,⟨⟨(R u32 Z1534 32),(R (R Z7073 u71 71) u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2461 48),Z3761,(R (R Z6088 u55 55) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6160 u71 71),Z160,Z160⟩,⟨(R u96 Z1604 96),(R (R Z7127 u61 61) u71 71),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2628,Z3854⟩,⟨⟨(R Z563 u67 67),Z6592,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1847,(R Z7458 u77 77),Z1847,Z1847⟩,(R (R Z2971 u50 50) u57 57),Z5065⟩,⟨⟨Z1015,(R Z6802 u55 55),Z1015,Z1015⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7722 u61 61),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3306 96) 112),Z5298⟩,⟨⟨(R Z1385 u19 19),(R Z6952 u70 70),(R Z1385 u19 19),(R Z1385 u19 19)⟩,(R (R Z2316 u37 37) u61 61),Z3575,Z5872⟩⟩,⟨⟨⟨Z260,(R Z6306 u77 77),Z260,Z260⟩,⟨(R u96 Z1646 96),(R Z7170 u71 71),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2679 u115 115),Z3878⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6664,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u101 (R u69 Z1901 69) 101),Z7515,(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,Z3031,Z5127⟩,⟨⟨Z1095,Z6846,Z1095,Z1095⟩,⟨(R u74 Z2169 74),Z7766,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3339,Z5414⟩,⟨⟨(R u96 Z1440 96),(R Z6995 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2363 48),Z3644,Z5993⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6366,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7350,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z2835 u115 115) u117 117),Z4774⟩,⟨⟨Z742,(R (R Z6716 u70 70) u77 77),Z742,Z742⟩,⟨Z1977,Z7537,Z1977,Z1977⟩,Z3101,Z5178⟩,⟨⟨(R u96 Z1229 96),(R Z6873 u61 61),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2226,(R Z7822 u61 61),Z2226,Z2226⟩,Z3427,Z5727⟩,⟨⟨(R Z1514 u85 85),(R (R Z7023 u55 55) u70 70),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u48 Z2411 48),Z3706,(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z6544,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7402 u77 77),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u121 (R u113 Z2927 113) 121),Z4910⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6769,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u48 Z2047 48),Z7691,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3211,Z5247⟩,⟨⟨Z1307,(R (R (R Z6900 u61 61) u70 70) u71 71),Z1307,Z1307⟩,(R u48 Z2255 48),Z3489,Z5786⟩,⟨⟨(R u96 Z1548 96),(R (R Z7080 u71 71) u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2471 48),Z3793,(R (R Z6098 u61 61) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R Z6114 u71 71),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1560 96),(R (R Z7091 u55 55) u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2476 112),Z3826⟩,⟨⟨Z519,Z6560,Z519,Z519⟩,⟨Z1821,(R (R Z7410 u61 61) u77 77),Z1821,Z1821⟩,(R u121 (R u113 Z2936 113) 121),Z4931⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6783 u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2064 112),Z7699,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3251,Z5261⟩,⟨⟨Z1338,(R Z6930 u70 70),Z1338,Z1338⟩,(R u112 Z2273 112),Z3517,Z5836⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z6234 u77 77),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u32 Z1627 32),(R Z7139 u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R (R Z2649 u50 50) u51 51),Z3861⟩,⟨⟨Z590,Z6630,Z590,Z590⟩,⟨Z1857,(R (R Z7473 u61 61) u77 77),Z1857,Z1857⟩,Z2985,Z5071⟩,⟨⟨(R u83 Z1021 83),Z6830,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7731 u61 61),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3319,Z5306⟩,⟨⟨(R u83 Z1401 83),(R (R Z6958 u61 61) u70 70),(R u83 Z1401 83),(R u83 Z1401 83)⟩,(R u101 Z2335 101),Z3617,(R Z5954 u70 70)⟩⟩,⟨⟨⟨Z267,(R Z6322 u77 77),Z267,Z267⟩,⟨(R u96 Z1651 96),(R (R Z7303 u55 55) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 Z2780 118),Z3884⟩,⟨⟨Z680,(R Z6696 u55 55),Z680,Z680⟩,⟨Z1937,(R Z7521 u61 61),Z1937,Z1937⟩,(R u121 Z3041 121),Z5140⟩,⟨⟨Z1148,Z6853,Z1148,Z1148⟩,⟨Z2183,(R Z7781 u61 61),Z2183,Z2183⟩,Z3375,Z5586⟩,⟨⟨(R u96 Z1451 96),(R Z7002 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2385 112),Z3654,Z6006⟩⟩,⟨⟨⟨Z377,Z6390,Z377,Z377⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7367,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2861 u54 54) u55 55),Z4843⟩,⟨⟨(R Z775 u71 71),(R Z6724 u70 70),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z2002 u55 55),(R Z7553 u55 55),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R u121 Z3137 121),Z5189⟩,⟨⟨(R u96 Z1241 96),(R Z6882 u61 61),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2233,(R Z7832 u61 61),Z2233,Z2233⟩,Z3436,Z5746⟩,⟨⟨(R u32 Z1520 32),(R (R (R Z7033 u55 55) u61 61) u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2434 112),Z3716,(R Z6062 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6134 u71 71),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1578 32),(R Z7118 u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2480 112),Z3830⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6567 u61 61),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1828,(R (R Z7443 u61 61) u77 77),Z1828,Z1828⟩,Z2946,Z5056⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R Z6791 u77 77),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u112 Z2071 112),(R Z7704 u61 61),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3262,Z5265⟩,⟨⟨(R u74 Z1350 74),(R (R Z6939 u70 70) u77 77),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2281 112),Z3540,Z5851⟩⟩,⟨⟨⟨Z187,Z6260,Z187,Z187⟩,⟨(R u32 Z1633 32),(R (R Z7154 u55 55) u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2672,Z3866⟩,⟨⟨(R u74 Z605 74),Z6642,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1865,(R (R Z7483 u55 55) u77 77),Z1865,Z1865⟩,Z3006,Z5091⟩,⟨⟨(R u83 Z1025 83),Z6837,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2142,(R Z7740 u61 61),Z2142,Z2142⟩,Z3326,Z5368⟩,⟨⟨(R u32 Z1419 32),(R Z6986 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2350 48),Z3632,(R Z5970 u77 77)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6338 u77 77),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1655 96),Z7314,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 (R Z2784 u117 117) 118),Z4739⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z6700 u55 55) u61 61),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u101 Z1951 101),(R Z7527 u55 55),(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3054,Z5145⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R Z6865 u55 55),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2203,(R Z7791 u55 55),Z2203,Z2203⟩,Z3392,Z5665⟩,⟨⟨(R u96 Z1458 96),(R Z7007 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2390 112),Z3675,Z6018⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z6506,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R (R Z1787 u3 3) u33 33),Z7380,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u118 Z2867 118),Z4863⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6729 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u101 Z2015 101),(R Z7562 u55 55),(R u101 Z2015 101),(R u101 Z2015 101)⟩,(R (R Z3179 u54 54) u61 61),Z5203⟩,⟨⟨(R u96 Z1247 96),(R (R Z6890 u70 70) u71 71),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2238,(R Z7842 u61 61),Z2238,Z2238⟩,Z3446,Z5771⟩,⟨⟨(R u32 Z1531 32),(R Z7057 u71 71),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2456 48),Z3758,(R Z6078 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z156,(R (R Z6156 u55 55) u71 71),Z156,Z156⟩,⟨(R u32 Z1582 32),(R (R Z7124 u55 55) u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2484 112),Z3847⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6580,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1844,(R (R Z7452 u61 61) u77 77),Z1844,Z1844⟩,Z2965,Z5062⟩,⟨⟨Z989,Z6797,Z989,Z989⟩,⟨Z2083,(R Z7719 u55 55),Z2083,Z2083⟩,(R u48 (R u32 Z3283 32) 48),Z5272⟩,⟨⟨Z1363,(R Z6948 u70 70),Z1363,Z1363⟩,Z2295,Z3560,Z5865⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6288,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1643 96),(R Z7161 u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2676 u114 114) u115 115),Z3875⟩,⟨⟨Z622,(R Z6650 u61 61),Z622,Z622⟩,⟨Z1869,(R (R Z7488 u61 61) u77 77),Z1869,Z1869⟩,(R (R Z3023 u51 51) u57 57),Z5110⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z6842,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R Z2162 u10 10),(R Z7763 u55 55),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3333,Z5400⟩,⟨⟨(R u32 Z1430 32),(R (R Z6991 u61 61) u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2360 48),Z3639,Z5989⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z6358,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1712,Z7344,Z1712,Z1712⟩,Z2823,Z4763⟩,⟨⟨Z739,(R Z6712 u61 61),Z739,Z739⟩,⟨(R u118 (R u101 Z1958 101) 118),Z7533,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,Z3077,Z5160⟩,⟨⟨(R u32 Z1218 32),(R Z6870 u55 55),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2214,(R Z7795 u61 61),Z2214,Z2214⟩,Z3397,Z5707⟩,⟨⟨(R u21 Z1480 21),(R Z7019 u70 70),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2405 48),Z3699,(R Z6026 u61 61)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z6530 u61 61),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1796,(R (R Z7394 u55 55) u61 61),Z1796,Z1796⟩,Z2891,Z4903⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6737 u71 71),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2032 48),(R Z7566 u61 61),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3184 u54 54),Z5221⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6895 u70 70) u71 71),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2243 48),Z3456,Z5778⟩,⟨⟨(R u32 Z1535 32),(R (R Z7075 u71 71) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2462 48),Z3762,(R Z6090 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6162 u71 71),Z161,Z161⟩,⟨(R u96 Z1605 96),(R (R Z7133 u55 55) u71 71),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2645,Z3855⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6594,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1848,(R Z7459 u77 77),Z1848,Z1848⟩,(R u121 Z2973 121),Z5067⟩,⟨⟨(R u83 Z1016 83),Z6803,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7727 u55 55),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3309 96) 112),Z5300⟩,⟨⟨(R u83 Z1388 83),(R Z6953 u70 70),(R u83 Z1388 83),(R u83 Z1388 83)⟩,(R (R Z2319 u37 37) u61 61),Z3613,(R Z5879 u70 70)⟩⟩,⟨⟨⟨Z261,(R Z6310 u77 77),Z261,Z261⟩,⟨(R u96 Z1647 96),(R (R Z7171 u61 61) u71 71),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2680 u114 114),Z3879⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6668,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u101 (R u69 Z1906 69) 101),Z7516,(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,Z3032,Z5132⟩,⟨⟨(R u21 Z1101 21),(R Z6847 u61 61),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u74 Z2171 74),(R Z7767 u61 61),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3351,Z5417⟩,⟨⟨(R u96 Z1444 96),(R (R Z6997 u55 55) u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2364 48),Z3645,Z5995⟩⟩,⟨⟨⟨Z354,Z6367,Z354,Z354⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7352 u61 61),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z2836 u115 115) u117 117),Z4775⟩,⟨⟨Z749,(R Z6717 u70 70),Z749,Z749⟩,⟨Z1984,(R Z7538 u61 61),Z1984,Z1984⟩,Z3103,Z5183⟩,⟨⟨(R u96 Z1232 96),(R Z6878 u55 55),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2228,(R Z7827 u55 55),Z2228,Z2228⟩,Z3430,Z5733⟩,⟨⟨(R Z1515 u77 77),(R Z7024 u70 70),(R Z1515 u77 77),(R Z1515 u77 77)⟩,(R u112 Z2428 112),Z3707,(R (R Z6042 u70 70) u77 77)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6548,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7404 u77 77),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u121 (R u113 Z2928 113) 121),Z4915⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6770,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u48 Z2048 48),(R Z7693 u55 55),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3232 u55 55) u61 61),Z5253⟩,⟨⟨Z1309,(R Z6922 u70 70),Z1309,Z1309⟩,(R u48 Z2259 48),Z3495,Z5787⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z7081 u61 61) u71 71) u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2472 112),Z3794,(R (R Z6100 u61 61) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),(R Z6126 u71 71),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1561 96),(R Z7092 u71 71),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2477 112),Z3827⟩,⟨⟨Z522,Z6564,Z522,Z522⟩,⟨Z1822,(R Z7434 u77 77),Z1822,Z1822⟩,(R u121 (R u113 Z2937 113) 121),Z4932⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6784 u77 77),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2065 112),(R Z7701 u55 55),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3252,Z5262⟩,⟨⟨(R u74 Z1341 74),(R (R Z6931 u61 61) u70 70),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u112 Z2274 112),Z3521,Z5837⟩⟩,⟨⟨⟨Z184,Z6238,Z184,Z184⟩,⟨(R u32 Z1628 32),(R Z7142 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R Z2651 u50 50) u51 51),Z3862⟩,⟨⟨(R Z591 u10 10),Z6632,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1858,(R (R Z7475 u55 55) u77 77),Z1858,Z1858⟩,Z2988,Z5072⟩,⟨⟨(R u83 Z1022 83),Z6832,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z2136,(R Z7732 u61 61),Z2136,Z2136⟩,Z3321,Z5309⟩,⟨⟨(R u83 Z1403 83),(R Z6982 u70 70),(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R u101 Z2338 101),Z3618,(R Z5958 u71 71)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6324 u77 77),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1652 96),(R (R Z7306 u61 61) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3885⟩,⟨⟨(R Z694 u10 10),(R (R Z6697 u55 55) u61 61),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1942,Z7522,Z1942,Z1942⟩,Z3044,Z5141⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z6854,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z2189,(R Z7783 u55 55),Z2189,Z2189⟩,Z3378,Z5603⟩,⟨⟨(R u96 Z1452 96),(R Z7003 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2386 112),Z3656,Z6008⟩⟩,⟨⟨⟨Z378,Z6392,Z378,Z378⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7369 u61 61),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z2864 u54 54) u55 55),Z4849⟩,⟨⟨Z777,(R Z6725 u70 70),Z777,Z777⟩,⟨(R u101 Z2004 101),Z7554,(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R u121 Z3143 121),Z5191⟩,⟨⟨(R u96 Z1242 96),(R Z6883 u61 61),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2235,(R Z7837 u55 55),Z2235,Z2235⟩,Z3437,Z5752⟩,⟨⟨(R u32 Z1521 32),(R Z7034 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2435 112),Z3733,(R Z6066 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6142 u71 71),Z141,Z141⟩,⟨(R u32 Z1579 32),(R Z7119 u71 71),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2481 112),Z3831⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6568 u61 61),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1833,(R Z7447 u77 77),Z1833,Z1833⟩,Z2958,Z5057⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R Z6792 u61 61) u77 77),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u112 Z2073 112),Z7712,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3264,Z5266⟩,⟨⟨(R u74 Z1353 74),(R (R (R Z6942 u55 55) u70 70) u77 77),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2285 112),Z3553,Z5852⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6268,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1636 32),(R Z7155 u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2673,Z3868⟩,⟨⟨(R u74 Z606 74),Z6643,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1866,(R (R Z7484 u55 55) u77 77),Z1866,Z1866⟩,Z3009,Z5097⟩,⟨⟨Z1031,(R Z6838 u61 61),Z1031,Z1031⟩,⟨Z2144,Z7751,Z2144,Z2144⟩,Z3327,Z5375⟩,⟨⟨(R u32 Z1420 32),(R (R Z6988 u55 55) u70 70),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2351 48),Z3633,(R Z5972 u77 77)⟩⟩,⟨⟨⟨Z308,(R Z6342 u77 77),Z308,Z308⟩,⟨(R u96 Z1656 96),(R Z7316 u55 55),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4745⟩,⟨⟨Z735,(R Z6705 u61 61),Z735,Z735⟩,⟨(R u118 (R u101 Z1953 101) 118),Z7529,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,Z3055,Z5146⟩,⟨⟨(R u32 Z1209 32),Z6866,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2204,(R Z7792 u55 55),Z2204,Z2204⟩,Z3393,Z5669⟩,⟨⟨Z1466,(R (R Z7008 u61 61) u70 70),Z1466,Z1466⟩,(R u48 Z2402 48),Z3680,Z6020⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z6508,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7382 u61 61),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u118 Z2869 118),Z4867⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6730 u61 61) u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z2017 101),(R (R Z7563 u55 55) u61 61),(R u101 Z2017 101),(R u101 Z2017 101)⟩,(R (R Z3180 u54 54) u61 61),Z5211⟩,⟨⟨Z1254,(R (R Z6891 u70 70) u71 71),Z1254,Z1254⟩,⟨Z2239,(R (R Z7850 u55 55) u61 61),Z2239,Z2239⟩,Z3452,Z5773⟩,⟨⟨(R u32 Z1532 32),(R (R Z7067 u61 61) u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2457 48),Z3759,(R Z6080 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6157 u71 71),Z158,Z158⟩,⟨(R u96 Z1600 96),(R Z7125 u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2485 112),Z3848⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z6588 u55 55),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1845,(R Z7454 u77 77),Z1845,Z1845⟩,(R (R Z2967 u50 50) u57 57),Z5063⟩,⟨⟨Z1001,Z6799,Z1001,Z1001⟩,⟨Z2084,Z7720,Z2084,Z2084⟩,(R u48 (R u32 Z3284 32) 48),Z5280⟩,⟨⟨Z1376,(R Z6949 u70 70),Z1376,Z1376⟩,Z2302,Z3561,Z5867⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6290 u61 61),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1644 96),(R (R Z7167 u55 55) u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2677 u114 114) u115 115),Z3876⟩,⟨⟨Z628,(R Z6652 u61 61),Z628,Z628⟩,⟨Z1870,Z7512,Z1870,Z1870⟩,(R u121 Z3028 121),Z5116⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R Z6844 u55 55),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z2164,(R Z7764 u55 55),Z2164,Z2164⟩,Z3335,Z5404⟩,⟨⟨(R u32 Z1431 32),(R Z6992 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2361 48),Z3641,Z5990⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z6362,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1723,Z7347,Z1723,Z1723⟩,Z2833,Z4769⟩,⟨⟨Z740,(R (R Z6713 u70 70) u71 71),Z740,Z740⟩,⟨(R u118 Z1962 118),(R Z7535 u55 55),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3078,Z5167⟩,⟨⟨(R u32 Z1219 32),Z6871,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2217,(R Z7796 u61 61),Z2217,Z2217⟩,Z3399,Z5712⟩,⟨⟨(R u21 Z1483 21),(R Z7020 u70 70),(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2407 48),Z3703,(R (R Z6030 u70 70) u71 71)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6536,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7396 u61 61),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u121 (R u113 Z2921 113) 121),Z4904⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6738 u71 71),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2039 48),Z7688,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u118 Z3193 118),Z5224⟩,⟨⟨(R u121 Z1284 121),(R (R (R Z6897 u55 55) u70 70) u71 71),(R u121 Z1284 121),(R u121 Z1284 121)⟩,(R u48 Z2249 48),Z3465,Z5783⟩,⟨⟨(R u96 Z1546 96),(R (R Z7076 u71 71) u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2466 48),Z3763,(R Z6092 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),(R Z6164 u71 71),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1606 96),(R Z7134 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2646,Z3856⟩,⟨⟨Z565,Z6596,Z565,Z565⟩,⟨Z1852,(R (R Z7460 u61 61) u77 77),Z1852,Z1852⟩,(R u121 Z2978 121),Z5068⟩,⟨⟨(R u83 Z1017 83),Z6804,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z2110,(R Z7728 u55 55),Z2110,Z2110⟩,(R u112 (R u96 Z3310 96) 112),Z5303⟩,⟨⟨(R u83 Z1394 83),(R (R Z6955 u55 55) u70 70),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R u101 Z2326 101),Z3614,Z5930⟩⟩,⟨⟨⟨Z262,(R Z6312 u77 77),Z262,Z262⟩,⟨(R u96 Z1648 96),(R (R Z7172 u61 61) u71 71),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z2774 118),Z3880⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6670 u61 61),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u101 (R u69 Z1912 69) 101),(R Z7518 u55 55),(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,Z3035,Z5133⟩,⟨⟨(R u118 Z1134 118),Z6849,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u74 Z2177 74),(R Z7768 u61 61),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3352,Z5455⟩,⟨⟨(R u96 Z1445 96),(R Z6998 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2375 112),Z3647,Z5996⟩⟩,⟨⟨⟨Z359,Z6374,Z359,Z359⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7358 u55 55),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z2837 u117 117),Z4778⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R Z6720 u70 70),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨Z1995,Z7546,Z1995,Z1995⟩,Z3104,Z5184⟩,⟨⟨(R u96 Z1235 96),(R Z6879 u55 55),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2229,(R Z7828 u55 55),Z2229,Z2229⟩,Z3432,Z5743⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z7026 u61 61) u70 70),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2431 112),Z3708,(R Z6046 u70 70)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6556 u55 55),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1818,(R Z7405 u77 77),Z1818,Z1818⟩,(R u121 (R u113 Z2930 113) 121),Z4916⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6772,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u48 Z2050 48),Z7695,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3235 u55 55) u61 61),Z5258⟩,⟨⟨Z1312,(R Z6923 u70 70),Z1312,Z1312⟩,(R u48 Z2260 48),Z3496,Z5788⟩,⟨⟨(R u96 Z1557 96),(R Z7085 u71 71),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2473 112),Z3799,(R Z6108 u71 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19517 ok19517)
