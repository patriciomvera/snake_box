import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s40436 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3416479) (lf 1044925280483049498) (lf 1597579)) (node (lf 1062952877965025444) (lf 7379535385880762466334) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241755205) (lf 119855224062042) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 6051171642093026263048) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955787) (lf 136352529105016) (lf 8560181053094384680996) (lf 113810124955787)) (node (lf 12685058213) (lf 9298140890235679752232) (lf 12685058213) (lf 12685058213)) (node (lf 133605361377491) (lf 945844441829752844) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706483601589) (lf 9002956938666584981512) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14563877001) (lf 1134986279256981520) (lf 8781695121958818873412) (lf 14563877001)) (node (lf 4094074909) (lf 927837188266770478) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 115459526115354) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 9002902897670079692812) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3087335463) (lf 774704906270769180) (lf 3087335463) (lf 3087335463)) (node (lf 46734412161093) (lf 102263038017594) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 1157560355305472038) (lf 6376054863) (lf 6376054863)) (node (lf 3424553) (lf 9076689875064563744782) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92919001391241) (lf 878296495001272336) (lf 945863679390810138) (lf 92919001391241)) (node (lf 131403519221927) (lf 7896134291938117009438) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097415308) (lf 134151224172660) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 138554371571884) (lf 8707538817509052563464) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82209907429036952849072136) (lf 7379400270195359711248) (lf 9076870031144286797860) (lf 82209907429036952849072136)) (node (lf 12416639143) (lf 819749698637578284) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 738668412871671822) (lf 121510330785989) (lf 121510330785989)) (node (lf 69277286588470) (lf 9002650696090946486284) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 14832345229) (lf 6198817661073102192664) (lf 9003056051943247773766) (lf 14832345229)) (node (lf 4228341815) (lf 1116988373556199470) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 747687700647411745) (lf 16711884953) (lf 16711884953)) (node (lf 69827243728991) (lf 9224479999337111142412) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 57727649128485) (lf 8043681221830785957916) (lf 57727649128485) (lf 57727649128485)) (node (lf 118211393167559) (lf 963880279876485192) (lf 118211393167559) (lf 118211393167559)) (node (lf 778273) (lf 1062958370958917665) (lf 778273) (lf 778273)) (node (lf 3359035) (lf 9003083042754686468110) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42334217805837) (lf 927848736091652124) (lf 1098993765584617498) (lf 42334217805837)) (node (lf 3288703017) (lf 1116979577463177246) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 882780298318979080) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946281) (lf 7305649318299359805448) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670941) (lf 8043492064049366286352) (lf 9002902911963730853926) (lf 14295670941)) (node (lf 3825655833) (lf 8043744281021662281772) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907539) (lf 1157555955648282638) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440295513) (lf 1062926485121351692) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 86441664369572614550765582) (lf 9150503878454858579992) (lf 9224435013918372233320) (lf 86441664369572614550765582)) (node (lf 516157) (lf 8043618185729653817398) (lf 516157) (lf 516157)) (node (lf 138003542139091) (lf 1044925280483049505) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 1062927584632979470) (lf 2105593) (lf 2105593))) (node (node (lf 97318121808009) (lf 85770363600924) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874249) (lf 9298140910026889052236) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105565) (lf 1157555961688080488) (lf 2105565) (lf 2105565)) (node (lf 3457357) (lf 7748371183765775745046) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171471) (lf 981891933633462330) (lf 7748380198661611896868) (lf 1171471)) (node (lf 16308986039) (lf 837761898123837480) (lf 16308986039) (lf 16308986039)) (node (lf 7583965257) (lf 725162012774154252) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 7748515291257270468616) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 810727106220032016) (lf 9003083055948826001446) (lf 118208171548823)) (node (lf 16711622809) (lf 819750798149206062) (lf 16711622809) (lf 16711622809)) (node (lf 118211661586583) (lf 1157559254720086038) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243499579) (lf 8781397853597086302220) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319065) (lf 6862900449926877265948) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 900822188511789114) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 882796790993436705) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 8707610878401625505806) (lf 3424537) (lf 3424537))) (node (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1117005965742243918) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 1126035157578367094) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539297) (lf 9076680872263355498518) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 565257) (lf 3539325) (lf 1107975676205760538) (lf 565257)) (node (lf 8707709976289488437388) (lf 8043618172535514284062) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315496973) (lf 1135043453861691504) (lf 7315496973) (lf 7315496973)) (node (lf 68726792233005) (lf 8559928836122088685576) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764490) (lf 6346364587667236257808) (lf 9076689887159191650340) (lf 927828394321764490)) (node (lf 16443154597) (lf 92367433367592) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970819895490) (lf 1157554856002420748) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664330421) (lf 9003056017858387312648) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738724379) (lf 1134986279391297552) (lf 9224434994127162933316) (lf 50031738724379)) (node (lf 8389107741) (lf 954858786970566702) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 129753177489434) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419804) (lf 8707809035685718540300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 100067236446375) (lf 8043591149838238384156) (lf 100067236446375) (lf 100067236446375)) (node (lf 46184589230149) (lf 918844282663174216) (lf 46184589230149) (lf 46184589230149)) (node (lf 6375989279) (lf 945863679390810145) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 8781596013080202592270) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92369178460297) (lf 981891930814890000) (lf 1098986069003108378) (lf 92369178460297)) (node (lf 131403384938639) (lf 927828393113272350) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449747535) (lf 630578716837249032) (lf 7449747535) (lf 7449747535)) (node (lf 62129856700463) (lf 747672307484540936) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059469) (lf 7895909104260166680592) (lf 7305793449980110340134) (lf 114908697059469)) (node (lf 12819292327) (lf 9150485875051465343020) (lf 12819292327) (lf 12819292327)) (node (lf 14295916741) (lf 882794047180668942) (lf 14295916741) (lf 14295916741)) (node (lf 136905775538359) (lf 6124994649384040972300) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 17044242358287) (lf 6862900447727854010392) (lf 9224434995226674561094) (lf 17044242358287)) (node (lf 4228309039) (lf 7527172400960118521908) (lf 4228309039) (lf 4228309039)) (node (lf 8255152219) (lf 882795691481792545) (lf 8255152219) (lf 8255152219)) (node (lf 69826975227967) (lf 7305586271203111387150) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 89462576903014139050622984) (lf 918820093407363100) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 117661570228418) (lf 9298276015816687157320) (lf 117661570228418) (lf 117661570228418)) (node (lf 729169) (lf 1157559257941311558) (lf 729169) (lf 729169)) (node (lf 3408193) (lf 738672804676976662) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293049483) (lf 878300893987373086) (lf 1071984262045827098) (lf 95118293049483)) (node (lf 7583703081) (lf 6715398561528040243240) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378695822) (lf 1157540562082611208) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 62129722695761) (lf 8781388844198808289288) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14228553884) (lf 6420223621556246741008) (lf 8707809049979369701414) (lf 14228553884)) (node (lf 3825541145) (lf 9298140892434703007788) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907479) (lf 88520752578582) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528305946681) (lf 7231862344203410636812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 855771900802154638) (lf 9298140881439586730008) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 499769) (lf 918834387998048310) (lf 499769) (lf 499769)) (node (lf 1126021967399051474) (lf 1157554857613033508) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3482023) (lf 7231862345302922264590) (lf 3482023) (lf 3482023))) (node (node (lf 128104447385737) (lf 6862945487022662680606) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 112158642667596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777825) (lf 1157562558757945448) (lf 1777825) (lf 1777825)) (node (lf 3539279) (lf 9224110709665224228886) (lf 3539279) (lf 3539279)))) (node (node (node (lf 43433863667727) (lf 112163273293900) (lf 9002758795676143108132) (lf 43433863667727)) (node (lf 16241868980) (lf 900812291967615016) (lf 16241868980) (lf 16241868980)) (node (lf 14027448521) (lf 738667307118895116) (lf 14027448521) (lf 14027448521)) (node (lf 1990867) (lf 9076680864566774104072) (lf 1990867) (lf 1990867))) (node (node (lf 117658348617879) (lf 9297996761853464100880) (lf 7748524331441874059332) (lf 117658348617879)) (node (lf 67624059232283) (lf 837765196658720814) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068439) (lf 90162369667098) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067032763) (lf 7305793435686459179020) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3020234789) (lf 7822131141761518780444) (lf 3020234789) (lf 3020234789)) (node (lf 2105533) (lf 9298077849736501100602) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 891803996489564198) (lf 16980353243) (lf 16980353243)) (node (lf 3375389) (lf 7305793436785970806798) (lf 3375389) (lf 3375389))) (node (node (lf 7315234853) (lf 7600842271570151194654) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769540) (lf 981901275455766612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 65977744687144) (lf 6051162634893771505672) (lf 65977744687144) (lf 65977744687144)) (node (lf 3457393) (lf 8781541974282720559126) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1170973288927690760) (lf 3441023) (lf 945847186716147738) (lf 1170973288927690760)) (node (lf 4228243495) (lf 837756400565698590) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 141296773898254) (lf 114912724033677) (lf 114912724033677)) (node (lf 68177036410924) (lf 9224011622776840503304) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 9346855575561) (lf 7526956208386795044880) (lf 8781596025174830497828) (lf 9346855575561)) (node (lf 16443154597) (lf 7527055302971760164908) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610195) (lf 1157560353560641548) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513849524) (lf 9076870015751124008968) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 8560235114981610897478) (lf 1286173)) (node (lf 16980091067) (lf 981880383795314734) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 130850541649946) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 9224317869750525509644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1384489) (lf 7379535384781250838556) (lf 1384489) (lf 1384489)) (node (lf 116561655931074) (lf 927851481917931592) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967070879) (lf 1157554859760517188) (lf 14967070879) (lf 14967070879)) (node (lf 3457327) (lf 8707908115977032499214) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900812294652559497) (lf 878297595049787416) (lf 1044943972181000218) (lf 900812294652559497)) (node (lf 1071953480082833550) (lf 981871587702292510) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449862223) (lf 725157614459142152) (lf 7449862223) (lf 7449862223)) (node (lf 61580100878382) (lf 1044909887320178696) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 114908697043081) (lf 6346391609265000529936) (lf 8781532975879558823974) (lf 114908697043081)) (node (lf 16577388711) (lf 918828889500385324) (lf 16577388711) (lf 16577388711)) (node (lf 16443416773) (lf 891801246435426318) (lf 16443416773) (lf 16443416773)) (node (lf 136356019716278) (lf 8781325796003048243212) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 52228882915343) (lf 711652312464211992) (lf 8707908153360427843666) (lf 52228882915343)) (node (lf 8523341871) (lf 927840487741177908) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905947) (lf 891802890870751265) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186097745982) (lf 9076473702282449567758) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335525) (lf 954848891365916700) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 9150512914241415659596) (lf 40136939708425) (lf 40136939708425)) (node (lf 106390194915959185433296928) (lf 1157554860700041298) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 945838390623027222) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112710479126669) (lf 954870333990141982) (lf 1099008059235991578) (lf 112710479126669)) (node (lf 11879702673) (lf 9150368779262130241576) (lf 11879702673) (lf 11879702673)) (node (lf 1071978770998018190) (lf 1157555955245629448) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279995991998988336) (lf 7305658325498614562824) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47830836387863) (lf 6862963493724590800912) (lf 9224317884044176670758) (lf 47830836387863)) (node (lf 12416639145) (lf 9298276000423524368428) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 882787998994300950) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 8707601870102859120652) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140627843072142) (lf 9298275989428408090648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 466977) (lf 9298140897932261146678) (lf 466977) (lf 466977)) (node (lf 6241869909) (lf 1157555957124677668) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 8707601871202370748430) (lf 3375377) (lf 3375377))) (node (node (lf 8560081976655523119240) (lf 6862963501421172195358) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 963883577471844430) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 1126029660020228204) (lf 1990891) (lf 1990891)) (node (lf 3473749) (lf 8707610882799672016918) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42884040736783) (lf 963886881576763476) (lf 7748515306650433257508) (lf 42884040736783)) (node (lf 64325524299813) (lf 918826691416653864) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 1157516373094875148) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 8707754990291166740488) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 9150503874056812068880) (lf 9002902928456405270596) (lf 1253401)) (node (lf 11585104751533025091610) (lf 900815591442022446) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061571222) (lf 91270269943834) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135045111048913082) (lf 8781532961585907662860) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 99517413531813) (lf 9150296715071022415900) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 927843786276061242) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 1062940778772611105) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 8781532962685419290638) (lf 3490077) (lf 3490077))) (node (node (lf 97318390243469) (lf 783713205037154334) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 9150566962934502342742) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638003880) (lf 7748263089678137262088) (lf 15638003880) (lf 15638003880)) (node (lf 3408249) (lf 8560235088593331830806) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 2751668233) (lf 878285499884830736) (lf 1098969576328445978) (lf 2751668233)) (node (lf 7449468943) (lf 918821192918990878) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472298815684) (lf 141302814277665) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 138554371817676) (lf 7231799291609604079624) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 44531361898505) (lf 5829873768000938803216) (lf 8781695104366632828964) (lf 44531361898505)) (node (lf 65424633159703) (lf 783720901618548780) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262711230546) (lf 88520215707662) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827109511223) (lf 7231763265011608305676) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958042) (lf 7600761203478323494936) (lf 9076743949046417866822) (lf 10478164998020239958042)) (node (lf 12684992669) (lf 1116988373153480750) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 135250735710234) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345000124) (lf 9224416948942327840780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 837755300114546716) (lf 57727112241189) (lf 57727112241189)) (node (lf 47284235075655) (lf 8043744296414825070664) (lf 47284235075655) (lf 47284235075655)) (node (lf 1004422578034032798) (lf 1157562556342026308) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424565) (lf 8781713106670514438158) (lf 3424565) (lf 3424565)))) (node (node (node (lf 3020038157) (lf 963877532842246168) (lf 1126008766681628698) (lf 3020038157)) (node (lf 3288719405) (lf 1116979577060458526) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 738678858701897736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040935598) (lf 1107960283042889736) (lf 16040935598) (lf 16040935598))) (node (node (lf 7674638256168252833928) (lf 7379409277394614468624) (lf 7748524314949199642662) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 927836088755142700) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254355) (lf 1044913185855119374) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 882782497342177292) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431767) (lf 7600842268271616311320) (lf 9076861049233799479378) (lf 52231030431767)) (node (lf 12819325087) (lf 981883683269722164) (lf 12819325087) (lf 12819325087)) (node (lf 8255135827) (lf 945846087204503585) (lf 8255135827) (lf 8255135827)) (node (lf 1056893) (lf 882783596853805070) (lf 1056893) (lf 1056893))) (node (node (lf 128104984289447) (lf 9150566931048665137180) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 9150548943038434689100) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 1126015366369067090) (lf 2105567) (lf 2105567)) (node (lf 3457353) (lf 1125982378402201622) (lf 3457353) (lf 3457353)))) (node (node (node (lf 918820095555379338) (lf 963877534318641198) (lf 1108016358136594458) (lf 918820095555379338)) (node (lf 797232803100295312) (lf 8043618178033072422952) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5436465169) (lf 1157562552315494408) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 9002758780282980319240) (lf 16846332147) (lf 16846332147))) (node (node (lf 47282624069655) (lf 9297933711458680799248) (lf 8781713119864653971494) (lf 47282624069655)) (node (lf 12416622745) (lf 7600878309163263246382) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 1044923634303172630) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 7231871351402665394188) (lf 2056315) (lf 2056315))) (node (node (lf 270361) (lf 6346391615862070296604) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 1135007170112225334) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 1157559255659610148) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 9224110705267177717774) (lf 3490065) (lf 3490065))) (node (node (lf 3959808045) (lf 7822194193255813709854) (lf 3959808045) (lf 3959808045)) (node (lf 128106595147913) (lf 981897976920883278) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1126030759531855982) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 7748515298953851863062) (lf 3440993) (lf 3440993)))) (node (node (node (lf 96217938927759) (lf 1135026965952036954) (lf 9002893903664964468772) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 8043744278822639026216) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5772050515) (lf 1157532865769537548) (lf 5772050515) (lf 5772050515)) (node (lf 65978550091828) (lf 9224263824355973709832) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 84628054252200188107210760) (lf 954842294296150032) (lf 8707809066472044118084) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 9298077843139431333934) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 141300398063642) (lf 1777753) (lf 1777753)) (node (lf 1130536563082215610) (lf 7748524300655548481548) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12081004709) (lf 8043537106642709839900) (lf 12081004709) (lf 12081004709)) (node (lf 1614019) (lf 9150566947541339553850) (lf 1614019) (lf 1614019)) (node (lf 6376087639) (lf 1157555957258895398) (lf 6376087639) (lf 6376087639)) (node (lf 3440927) (lf 7748524301755060109326) (lf 3440927) (lf 3440927))) (node (node (lf 130304812884133) (lf 8043591150937750011934) (lf 130304812884133) (lf 130304812884133)) (node (lf 737356) (lf 1117010363788755030) (lf 737356) (lf 737356)) (node (lf 16040960235) (lf 9076428662987640897544) (lf 16040960235) (lf 16040960235)) (node (lf 3506553) (lf 747687700647411738) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1589386) (lf 3441021) (lf 1062939679260966938) (lf 1589386)) (node (lf 1062946280693858444) (lf 7527109338470707314718) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7315497029) (lf 9298276025712291807322) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930637) (lf 7231763262812585050120) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697611) (lf 138551552360572) (lf 8707755005684329529380) (lf 113811198697611)) (node (lf 1548469) (lf 981877086199955496) (lf 1548469) (lf 1548469)) (node (lf 8929206034056162730178) (lf 1157540562351046668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 9076743914961557405704) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7969822190145161576584) (lf 79173293834256) (lf 9076843027138708570180) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 9150512897748741242926) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 141301337702426) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366109) (lf 9076689873965052117004) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3624206375) (lf 8043564128240474112028) (lf 3624206375) (lf 3624206375)) (node (lf 5167980613) (lf 9298276008120105762874) (lf 5167980613) (lf 5167980613)) (node (lf 8523604055) (lf 1157562554328760358) (lf 8523604055) (lf 8523604055)) (node (lf 3457321) (lf 9224263827654508593166) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110511187435657) (lf 878300893047848976) (lf 1044942872669356058) (lf 110511187435657)) (node (lf 131403519221903) (lf 8043708244528061857822) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 141303753916449) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 8781325793804024987656) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849055752) (lf 7526974222785304559632) (lf 9076897052742051069988) (lf 82209907429036952849055752)) (node (lf 12416639127) (lf 7527109346167288709164) (lf 12416639127) (lf 12416639127)) (node (lf 134705007206611) (lf 1157515273717448718) (lf 134705007206611) (lf 134705007206611)) (node (lf 65978684325942) (lf 9076437672385918910476) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 14832607389) (lf 6346391613663047041048) (lf 9076843028238220197958) (lf 14832607389)) (node (lf 4228341807) (lf 1135002772065714222) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 747687708901818404) (lf 1794139) (lf 1794139)) (node (lf 69827243663455) (lf 6051207674188580175886) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 57728185999397) (lf 9150485866255372320796) (lf 57728185999397) (lf 57728185999397)) (node (lf 963883583378350274) (lf 1117002666804641864) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761945) (lf 1157554859894734918) (lf 761945) (lf 761945)) (node (lf 3391803) (lf 9076870019049658892302) (lf 3391803) (lf 3391803)))) (node (node (node (lf 86321394720907) (lf 963877533110681628) (lf 1108000964973576218) (lf 86321394720907)) (node (lf 3288702993) (lf 1134993975972691998) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 882780302412906504) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 7748371176069194350600) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12080873624) (lf 711647913478176784) (lf 9076689888258703278118) (lf 12080873624)) (node (lf 8120639543) (lf 963864886713696300) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 1157559254183215118) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295481) (lf 1107962482066145292) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014031999119) (lf 918817895323631640) (lf 9224480052113669275756) (lf 105014031999119)) (node (lf 516153) (lf 9297996782744185028662) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 1157552658589745188) (lf 138003676356819) (lf 138003676356819)) (node (lf 3416479) (lf 1107963581577773070) (lf 3416479) (lf 3416479))) (node (node (lf 128104984289445) (lf 1116978477951549468) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 981896877409255500) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810593) (lf 1157559260223012968) (lf 1810593) (lf 1810593)) (node (lf 3490125) (lf 8707601875600417259542) (lf 3490125) (lf 3490125)))) (node (node (node (lf 25840603766799) (lf 963880284506996808) (lf 8560036937906308562980) (lf 25840603766799)) (node (lf 12483739828) (lf 7527172394363048755240) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 1157507577001721868) (lf 5436416017) (lf 5436416017)) (node (lf 2023667) (lf 8560172030501967134728) (lf 2023667) (lf 2023667))) (node (node (lf 118209782161559) (lf 819734305474789392) (lf 9224443984833743274022) (lf 118209782161559)) (node (lf 1531963) (lf 7600896323561772761134) (lf 1531963) (lf 1531963)) (node (lf 135804116164759) (lf 1157560354231730198) (lf 135804116164759) (lf 135804116164759)) (node (lf 68177976049722) (lf 9002758782482003574796) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1319057) (lf 7379409283991684235292) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 8043699252721969889338) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 882796797234806822) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 8781397854696597929998) (lf 3473689) (lf 3473689))) (node (node (lf 7315267629) (lf 774706005782396958) (lf 7315267629) (lf 7315267629)) (node (lf 128106595131529) (lf 1135020364251758670) (lf 128106595131529) (lf 128106595131529)) (node (lf 65978214719560) (lf 1157562559697469558) (lf 65978214719560) (lf 65978214719560)) (node (lf 3375473) (lf 9224254824853300346902) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 303117) (lf 3359103) (lf 1125990074983677978) (lf 303117)) (node (lf 1433647) (lf 837756399626174494) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 136347898544240) (lf 59928551661581) (lf 59928551661581)) (node (lf 68177238007884) (lf 8707502788712033533960) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 927837190414786698) (lf 6420151563962208682000) (lf 9224263839749136498724) (lf 927837190414786698)) (node (lf 2007221) (lf 9298275998224501112872) (lf 2007221) (lf 2007221)) (node (lf 1089990970954113218) (lf 1071933684510367756) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863572) (lf 9224416946743304585224) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 50031738740763) (lf 5829873772398985314328) (lf 9076870048736472842308) (lf 50031738740763)) (node (lf 12685107381) (lf 8043744282121173909550) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 141303082745882) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419772) (lf 8781596011980690964492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11678318759) (lf 6863008536317934354460) (lf 11678318759) (lf 11678318759)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 1157540566109143108) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 9002956941965119864846) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109961364504713) (lf 878287699444989976) (lf 1107993268392067098) (lf 109961364504713)) (node (lf 131404458745999) (lf 8043735266125826129950) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 725156514947497992) (lf 6375989319) (lf 6375989319)) (node (lf 69826438094895) (lf 882780298318921736) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015049) (lf 8043483056850111528976) (lf 7748515307749944885286) (lf 97316511015049)) (node (lf 12819292311) (lf 900814491930394668) (lf 12819292311) (lf 12819292311)) (node (lf 16443416787) (lf 882783600947789838) (lf 16443416787) (lf 16443416787)) (node (lf 136905775308983) (lf 7231799293808627335180) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696870935) (lf 7526983234382605828120) (lf 9076870049835984470086) (lf 34636696870935)) (node (lf 4228309023) (lf 900818889976905780) (lf 4228309023) (lf 4228309023)) (node (lf 6241869851) (lf 882795697723179044) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186634747998) (lf 7748308128972945932302) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 89464347826477860678582280) (lf 9298077833243826683932) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 1117002667207360584) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 1157560357452955718) (lf 1056857) (lf 1056857)) (node (lf 3440961) (lf 747680004065935382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479093899) (lf 878304192522305566) (lf 1108013059601661978) (lf 112710479093899)) (node (lf 7583703057) (lf 7379481348182792060968) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416623758) (lf 1157552656710696968) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129722695729) (lf 9076536749378697986056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116560313417880) (lf 6715371526736136437776) (lf 8781596026274342125606) (lf 116560313417880)) (node (lf 8120639529) (lf 1116987273641852972) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 738672804677034006) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445950812216) (lf 7305649320498383061004) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 999887088878010510) (lf 981868290106933272) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 499761) (lf 927841587252805686) (lf 499761) (lf 499761)) (node (lf 137453853442267) (lf 1071946878649925665) (lf 137453853442267) (lf 137453853442267)) (node (lf 3514795) (lf 7305649321597894688782) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289417) (lf 7379454321087469649950) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 9298276018015710412876) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105553) (lf 1157555961956515948) (lf 2105553) (lf 2105553)) (node (lf 3375445) (lf 7231871356900223533078) (lf 3375445) (lf 3375445)))) (node (node (node (lf 25290780835855) (lf 963883583041880142) (lf 9076545771971115532324) (lf 25290780835855)) (node (lf 16241868982) (lf 9298059825442386935848) (lf 16241868982) (lf 16241868982)) (node (lf 14027448465) (lf 738678858970333196) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 9224254817156718952456) (lf 2007157) (lf 2007157))) (node (node (lf 117659959230615) (lf 837748703984304144) (lf 8560181070686570725444) (lf 117659959230615)) (node (lf 4228341787) (lf 7600959373956556062766) (lf 4228341787) (lf 4228341787)) (node (lf 135804116066455) (lf 90170758299674) (lf 135804116066455) (lf 135804116066455)) (node (lf 138005018534075) (lf 7748515293456293724172) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3557105701) (lf 7895918118056491204636) (lf 3557105701) (lf 3557105701)) (node (lf 1515697) (lf 918836587021303866) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 1157533967026012198) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 7748515294555805351950) (lf 3391773) (lf 3391773))) (node (node (lf 7315365933) (lf 7895990176750040891422) (lf 7315365933) (lf 7315365933)) (node (lf 7969930299079227113608) (lf 116556689178708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 6124949611188743929864) (lf 136904835670185) (lf 136904835670185)) (node (lf 3482023) (lf 9002902903167637831702) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1122313) (lf 3473791) (lf 1044926379994693658) (lf 1122313)) (node (lf 3154436111) (lf 8043681222930297585694) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629957) (lf 10805583898) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 675614712641273864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854093) (lf 7600743184681767469072) (lf 9002956954059747770404) (lf 26939175854093)) (node (lf 1499191) (lf 7600842279266732589100) (lf 1499191) (lf 1499191)) (node (lf 64327672045651) (lf 1157562552583929868) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982617780) (lf 9076897037348888281096) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 33537051025421) (lf 6641530511643681980440) (lf 8707809067571555745862) (lf 33537051025421)) (node (lf 12685058221) (lf 9150566940944269787182) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 141303216979994) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245805) (lf 8707908114877520871436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26940786663461) (lf 7527109337371195686940) (lf 26940786663461) (lf 26940786663461)) (node (lf 116561924366530) (lf 9150512912042392404040) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967038159) (lf 1157555959272161348) (lf 14967038159) (lf 14967038159)) (node (lf 3506479) (lf 8781695092272004923406) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597722763) (lf 878304192119652376) (lf 1062958370958917658) (lf 9597722763)) (node (lf 1071961176731410574) (lf 9150566932148176764958) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7449731087) (lf 1157503178686709768) (lf 7449731087) (lf 7449731087)) (node (lf 69276682272814) (lf 1062924286098096136) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 114910844559497) (lf 6420178585559972954128) (lf 9002893904764476096550) (lf 114910844559497)) (node (lf 16577388695) (lf 9150503889449974857772) (lf 16577388695) (lf 16577388695)) (node (lf 9003002018649834406084) (lf 1157533965415399438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117028513516011702) (lf 9076473701182937939980) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52231030431771) (lf 6715371531134182948888) (lf 8781695129655400267858) (lf 52231030431771)) (node (lf 8523341855) (lf 954862085505450036) (lf 8523341855) (lf 8523341855)) (node (lf 8255168603) (lf 891802896977936420) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711701987074490430) (lf 9224047654872394416142) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 92919941079177) (lf 8043744272225569259548) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 9298086866831360507980) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827037) (lf 1157555960211685458) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 1062931982679490582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552868493) (lf 963877533244899358) (lf 1108015258624950298) (lf 112711552868493)) (node (lf 11879686313) (lf 783718702595293224) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 1157559253780561928) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 7748380183268449107976) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47832447000599) (lf 7527046280379342618640) (lf 8781695105466144456742) (lf 47832447000599)) (node (lf 12416639129) (lf 1116987274044571692) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 1157532866440626198) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 8781388846397831544844) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 1116976278928293912) (lf 1318945) (lf 1318945)) (node (lf 1056825) (lf 981884782781349942) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 1098968476816801825) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 8781388847497343172622) (lf 3408145) (lf 3408145))) (node (node (lf 8560118005452542083208) (lf 7379472335485979164702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 9150548944137946316878) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 1157562559026380908) (lf 1925315) (lf 1925315)) (node (lf 3359063) (lf 8781397859094644441110) (lf 3359063) (lf 3359063)))) (node (node (node (lf 87420906365067) (lf 981902379597906006) (lf 8560172045895129923620) (lf 87420906365067)) (node (lf 1387141674337476644) (lf 927833889731887144) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1728595) (lf 882782497342234636) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 8781541966586139164680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346057) (lf 918813497277120528) (lf 9076689904751377694788) (lf 48929945346057)) (node (lf 16845873339) (lf 7600977388355065577518) (lf 16845873339) (lf 16845873339)) (node (lf 9076770979996205891734) (lf 141298384551962) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135045111048782010) (lf 9002893890470824935436) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 98967590600869) (lf 9297870667660967264284) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105521) (lf 8043735281518988918842) (lf 2105521) (lf 2105521)) (node (lf 16980353229) (lf 1062940780182470694) (lf 16980353229) (lf 16980353229)) (node (lf 3522845) (lf 9002893891570336563214) (lf 3522845) (lf 3522845))) (node (node (lf 130304007577765) (lf 6862999530218191224862) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 1117010363386036310) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136355079848104) (lf 8559919828922833928200) (lf 136355079848104) (lf 136355079848104)) (node (lf 3424633) (lf 8707809041183276679190) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 22541666230281) (lf 878287698908119056) (lf 1107976775717404698) (lf 22541666230281)) (node (lf 61026049777679) (lf 9150503881753393463326) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989720716) (lf 141303082745889) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 138554371817644) (lf 7305586267904576503816) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 44531361882121) (lf 6346382602065745772560) (lf 9003056033251550101540) (lf 44531361882121)) (node (lf 11437260579666835849238) (lf 810742498443296812) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12544308438262711230532) (lf 141296773840910) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440148023) (lf 7305550241306580729868) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 8043483061248158040088) (lf 9224317901636362715206) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 1135002771931398190) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 141303753916442) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513899808129212) (lf 9224434963340837355532) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 26940786663433) (lf 9150422815860589019164) (lf 26940786663433) (lf 26940786663433)) (node (lf 5235081287) (lf 963880278936961096) (lf 5235081287) (lf 5235081287)) (node (lf 778333) (lf 945864778902454305) (lf 778333) (lf 778333)) (node (lf 3473717) (lf 9003074035555431710734) (lf 3473717) (lf 3473717)))) (node (node (node (lf 24740957921293) (lf 981891931351760920) (lf 1044950569250865178) (lf 24740957921293)) (node (lf 3288719401) (lf 1134993975838375966) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967751) (lf 1157515273314795528) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407344681134) (lf 1125974681820807176) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12147990681) (lf 7526983229984559317008) (lf 8560181054193896308774) (lf 12147990681)) (node (lf 135801968320663) (lf 9298086849239174463532) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 1157552657113350158) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528440393833) (lf 891789696731136012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52231030431759) (lf 819738703521300504) (lf 9224435001823744327762) (lf 52231030431759)) (node (lf 12819292335) (lf 98964503134260) (lf 12819292335) (lf 12819292335)) (node (lf 6107586587) (lf 945846092506480676) (lf 6107586587) (lf 6107586587)) (node (lf 1056889) (lf 891790796242763790) (lf 1056889) (lf 1056889))) (node (node (lf 101716168335497) (lf 9298140883638609985564) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 9298122895628379537484) (lf 57729796874309) (lf 57729796874309)) (node (lf 1826977) (lf 1157562557281550418) (lf 1826977) (lf 1826977)) (node (lf 3490121) (lf 6125057705276382412822) (lf 3490121) (lf 3490121)))) (node (node (node (lf 918828891648401546) (lf 927848737836482614) (lf 1126035154961088538) (lf 918828891648401546)) (node (lf 12550856885) (lf 837761897184313384) (lf 12550856885) (lf 12550856885)) (node (lf 5436448841) (lf 639588115115261964) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 9076545756577952743432) (lf 16443662547) (lf 16443662547))) (node (node (lf 387339256781275159) (lf 774698309201002512) (lf 9003074048749571244070) (lf 387339256781275159)) (node (lf 16711622837) (lf 7896026214343152943150) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 1157552657650221078) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 7305658327697637818380) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270353) (lf 6420178592157042720796) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 8043681238323460374586) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 1157560355171254308) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 7231871352502177021966) (lf 3522833) (lf 3522833))) (node (node (lf 376876) (lf 7895981169550786134046) (lf 376876) (lf 376876)) (node (lf 128107132035269) (lf 1117005965339525198) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 1157562559160598638) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473761) (lf 8560172038198548529174) (lf 3473761) (lf 3473761)))) (node (node (node (lf 113810124972175) (lf 119859854688346) (lf 9076680879959936892964) (lf 113810124972175)) (node (lf 12416622757) (lf 963862686750916648) (lf 12416622757) (lf 12416622757)) (node (lf 6040485971) (lf 891789696731193356) (lf 6040485971) (lf 6040485971)) (node (lf 68177573347380) (lf 8560235080896750436360) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 10330573028833030774792) (lf 9298140877041540218896) (lf 8781596042767016542276) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 918829989951537198) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 108856349040666) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 8560181039900245147660) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 6862963500321660567580) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 9298140900131284402234) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 1098969576328445985) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 8560181040999756775438) (lf 3490079) (lf 3490079))) (node (node (lf 130303739076749) (lf 6863008537417445982238) (lf 130303739076749) (lf 130303739076749)) (node (lf 737358) (lf 1135024762298269782) (lf 737358) (lf 737358)) (node (lf 16846266603) (lf 9224002615577585745928) (lf 16846266603) (lf 16846266603)) (node (lf 3539321) (lf 882795691481792538) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 106505) (lf 3473789) (lf 1071946878649925658) (lf 106505)) (node (lf 1062952877965025420) (lf 7822257243650597011486) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5167947789) (lf 1117012562812010586) (lf 5167947789) (lf 5167947789)) (node (lf 68727060930605) (lf 7305550239107557474312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 5756068777307456864272) (lf 8781541981979301953572) (lf 113811198828687)) (node (lf 16443220149) (lf 1116985074618597416) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739748034) (lf 1157552656979132428) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104933028021) (lf 9224317867551502254088) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673631771) (lf 9298275985030361579536) (lf 9224416979728653418564) (lf 32437673631771)) (node (lf 4094009373) (lf 9298086850338686091310) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 127554154201114) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 9224263826554996965388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3624255527) (lf 783712104586002460) (lf 3624255527) (lf 3624255527)) (node (lf 5704851525) (lf 1116994970625966138) (lf 5704851525) (lf 5704851525)) (node (lf 6376054815) (lf 891820483057057825) (lf 6376054815) (lf 6376054815)) (node (lf 3506473) (lf 8560235084195285319694) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261177481) (lf 954870333050617872) (lf 1062957271447273498) (lf 110512261177481)) (node (lf 105015105872015) (lf 927828392173748254) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 141304022384673) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 9076473698983914684424) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79724190736521) (lf 7600761199080276983824) (lf 9224471005331995918372) (lf 79724190736521)) (node (lf 16577405111) (lf 8043618180232095678508) (lf 16577405111) (lf 16577405111)) (node (lf 14832804051) (lf 1157516373229092878) (lf 14832804051) (lf 14832804051)) (node (lf 69277219209270) (lf 9224011624975863758860) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 990895282853224588) (lf 6420178589958019465240) (lf 9224416980828165046342) (lf 990895282853224588)) (node (lf 4228341791) (lf 819754096684089396) (lf 4228341791) (lf 4228341791)) (node (lf 6241869907) (lf 747687706754334756) (lf 6241869907) (lf 6241869907)) (node (lf 69827243663423) (lf 6124994650483552600078) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727112224777) (lf 900805695837372444) (lf 57727112224777) (lf 57727112224777)) (node (lf 113263121064130) (lf 1135017065582559304) (lf 113263121064130) (lf 113263121064130)) (node (lf 761937) (lf 1071965573770756166) (lf 761937) (lf 761937)) (node (lf 3440955) (lf 9224470993237368012814) (lf 3440955) (lf 3440955)))) (node (node (node (lf 95117487743115) (lf 878294296917508126) (lf 1126015363751493658) (lf 95117487743115)) (node (lf 7583703085) (lf 774711502401011752) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491791) (lf 1157532865501102088) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129856913489) (lf 8560027915313891016712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14228357272) (lf 9297870661063897497616) (lf 9224263840848648126502) (lf 14228357272)) (node (lf 3825639449) (lf 981879284283686956) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 1157560353694859278) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 1125976880844062732) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 122606218043535) (lf 927825094578389016) (lf 122606218043535) (lf 122606218043535)) (node (lf 516145) (lf 900819989488533558) (lf 516145) (lf 516145)) (node (lf 1126021967399051474) (lf 1062939679260966945) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3449251) (lf 1125977980355690510) (lf 3449251) (lf 3449251))) (node (node (lf 101716168319113) (lf 1134992876461064220) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 1117004865827897420) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777873) (lf 1157560359734657128) (lf 1777873) (lf 1777873)) (node (lf 3359055) (lf 8781388851895389683734) (lf 3359055) (lf 3359055)))) (node (node (node (lf 43432789811215) (lf 109964250038344) (lf 8707610890496253411364) (lf 43432789811215)) (node (lf 133053390700724) (lf 7600959370658021179432) (lf 133053390700724) (lf 133053390700724)) (node (lf 7583965201) (lf 88520081489932) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 8707745983091911983112) (lf 16846315731) (lf 16846315731))) (node (node (lf 118209782210711) (lf 7527109330774125920272) (lf 9076897053841562697766) (lf 118209782210711)) (node (lf 4094124059) (lf 8043618181331607306286) (lf 4094124059) (lf 4094124059)) (node (lf 135804653068487) (lf 1125988427595989014) (lf 135804653068487) (lf 135804653068487)) (node (lf 69277487677498) (lf 9076545758776975998988) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 1351717) (lf 7526983236581629083676) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 918836586081779770) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 1157532867514368038) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 9002758783581515202574) (lf 3490073) (lf 3490073))) (node (node (lf 4094009381) (lf 6715398556030482104350) (lf 4094009381) (lf 4094009381)) (node (lf 128107132035209) (lf 963886876946251860) (lf 128107132035209) (lf 128107132035209)) (node (lf 65978214719528) (lf 5239505895649074839560) (lf 65978214719528) (lf 65978214719528)) (node (lf 3408241) (lf 7748524306153106620438) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 565261) (lf 3383707) (lf 882796790993436698) (lf 565261)) (node (lf 3288719399) (lf 9150422816960100646942) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114897932) (lf 138546921832560) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68177238007852) (lf 9002650693891923230728) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 927837191354318991) (lf 6715299469142098378768) (lf 8560235096289913225252) (lf 927837191354318991)) (node (lf 12416622757) (lf 1116985075021316136) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 1157555955514064908) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 8781713103371979554824) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 49480036745243) (lf 6198808653873847435288) (lf 9224444001326417690692) (lf 49480036745243)) (node (lf 12685107373) (lf 9150548926545760272430) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 130849265950746) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 9002956940865608237068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12215189671) (lf 8043600157037493141532) (lf 12215189671) (lf 12215189671)) (node (lf 954875284611965122) (lf 9298077857433082495048) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 1157552660737228868) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 9076743918260092289038) (lf 3506477) (lf 3506477)))) (node (node (node (lf 109962438246537) (lf 878288798956634136) (lf 1126007667169984538) (lf 109962438246537)) (node (lf 855780697969049742) (lf 954849990877544478) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731143) (lf 1157502079175065608) (lf 7449731143) (lf 7449731143)) (node (lf 69276749652046) (lf 891787497707880456) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 114908697059465) (lf 702640715162943504) (lf 8560172046994641551398) (lf 114908697059465)) (node (lf 16577454263) (lf 7600977387255553949740) (lf 16577454263) (lf 16577454263)) (node (lf 14564368581) (lf 1157532865903755278) (lf 14564368581) (lf 14564368581)) (node (lf 135805995245751) (lf 7305586270103599759372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882915351) (lf 7600770210677578252312) (lf 9076897071433748742214) (lf 52228882915351)) (node (lf 8523341879) (lf 918833288486420532) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978075) (lf 882795695575695396) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634747966) (lf 8707538820807587446798) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 89464347826477860678565896) (lf 918820094346887196) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933166964805) (lf 1135017065716875336) (lf 48933166964805) (lf 48933166964805)) (node (lf 729121) (lf 1157562556476244038) (lf 729121) (lf 729121)) (node (lf 3473729) (lf 882787994900316182) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552835723) (lf 900827138461597726) (lf 1126027458379579418) (lf 112711552835723)) (node (lf 11879702701) (lf 7600842277067709333544) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065200782) (lf 1157554855733985288) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 62129722499121) (lf 9224110701968642834440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 756683909751963664) (lf 9002956955159259398182) (lf 1237015)) (node (lf 8120639513) (lf 1135001672419770412) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 738678859641421846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 7748371178268217606156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 999903581619609750) (lf 1116976278525575192) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 499745) (lf 954863185017077814) (lf 499745) (lf 499745)) (node (lf 137453719216338) (lf 1071946882073083940) (lf 137453719216338) (lf 137453719216338)) (node (lf 3547567) (lf 7748371179367729233934) (lf 3547567) (lf 3547567))) (node (node (lf 6789194545579406164104) (lf 7895963155152276619294) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 1117004866230616140) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 1157559260491448428) (lf 1712289) (lf 1712289)) (node (lf 3391829) (lf 7305658333195195957270) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42882966880271) (lf 1117005970372755534) (lf 9224119724561060380708) (lf 42882966880271)) (node (lf 1482805) (lf 900812292907139112) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 738667313360044044) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 7748524298456525225992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963870386419859607) (lf 9150485859658302554128) (lf 8707755023276515573828) (lf 963870386419859607)) (node (lf 8254906427) (lf 900815590502498350) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002144061571270) (lf 90168610816026) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 8560172032700990390284) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 3557138469) (lf 8043492070646436053020) (lf 3557138469) (lf 3557138469)) (node (lf 1515681) (lf 8043708259921224646714) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 1157540564095877158) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 8560172033800502018062) (lf 3440925) (lf 3440925))) (node (node (lf 7315234829) (lf 783713204097630238) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 1117009264277127252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16644907208) (lf 7231754255613330292744) (lf 16644907208) (lf 16644907208)) (node (lf 3506545) (lf 9076689879462610255894) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1677860873) (lf 3506559) (lf 1062940778772611098) (lf 1677860873)) (node (lf 7449468967) (lf 900806795349000222) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 141300398063649) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 6051207670890045292552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 8043465042451602014224) (lf 9076743930354720194596) (lf 44531361898509)) (node (lf 65424767508519) (lf 783720900679024684) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 675618011645919246) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 9224479997138087886856) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 8781596043866528170054) (lf 51129237069837)) (node (lf 12685058205) (lf 9298140893534214635566) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 134151224066074) (lf 14564384921) (lf 14564384921)) (node (lf 139104664527069) (lf 8781695091172493295628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31338833174565) (lf 7822257242551085383708) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 927851482857455688) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1157559257807093828) (lf 14967038111) (lf 14967038111)) (node (lf 3522863) (lf 9003056021156922195982) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9530605707) (lf 918841536568459288) (lf 1071965570347876378) (lf 9530605707)) (node (lf 8781505959783715618958) (lf 9298140884738121613342) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 725162012505718792) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407411798191) (lf 1071931485487054856) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7674638256168252850316) (lf 6641539514444890226704) (lf 9076680881059448520742) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 9298077842039919706156) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 945844441963970574) (lf 1761367) (lf 1761367)) (node (lf 136356019486902) (lf 738667307118837772) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 34636696838159) (lf 7527046284777389129752) (lf 9003056058540317540434) (lf 34636696838159)) (node (lf 12819325111) (lf 963869284760207412) (lf 12819325111) (lf 12819325111)) (node (lf 6376087579) (lf 891802894830452772) (lf 6376087579) (lf 6376087579)) (node (lf 2105473) (lf 738668406630465550) (lf 2105473) (lf 2105473))) (node (node (lf 128104447402149) (lf 963856090620674076) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745223) (lf 927853681880711244) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827033) (lf 1157559258746617938) (lf 1827033) (lf 1827033)) (node (lf 3408201) (lf 1071939182068449302) (lf 3408201) (lf 3408201)))) (node (node (node (lf 112711552966797) (lf 900827139132686376) (lf 1126029657402867738) (lf 112711552966797)) (node (lf 11879686289) (lf 819747499614322728) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 1157560353292206088) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279994892218925104) (lf 8707610875103090622472) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29688827412503) (lf 7822194185559232315408) (lf 9076843010646034153510) (lf 29688827412503)) (node (lf 16711622839) (lf 1135001672554086444) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 945838390623084566) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 9076536751577721241612) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270367) (lf 1134990677437808664) (lf 270367) (lf 270367)) (node (lf 401441) (lf 100064014762038) (lf 401441) (lf 401441)) (node (lf 8389369947) (lf 1098968479837356068) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 9002749776382260445198) (lf 3440913) (lf 3440913))) (node (node (lf 8560118009301034123400) (lf 7527046288075924013086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 963883578411368526) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 1157559260625666158) (lf 1990851) (lf 1990851)) (node (lf 3375457) (lf 9076545764274534137878) (lf 3375457) (lf 3375457)))) (node (node (node (lf 96216999387275) (lf 117660831318102) (lf 8707745998485074772004) (lf 96216999387275)) (node (lf 11363716799950966136868) (lf 9150512894450206359592) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 882794047046451212) (lf 50033618231379) (lf 50033618231379)) (node (lf 68177774944340) (lf 9002902895471056437256) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 10330428900450345598984) (lf 927820695592353808) (lf 9224263857341322543172) (lf 10330428900450345598984)) (node (lf 16845889723) (lf 8043699246124900122670) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061472918) (lf 107756703195162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135045110511911098) (lf 9076680866765797359628) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 11544101029) (lf 711654511487467548) (lf 11544101029) (lf 11544101029)) (node (lf 2105505) (lf 8043744288718243676218) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 1157554857747251238) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 9076680867865308987406) (lf 3359007) (lf 3359007))) (node (node (lf 130304007577741) (lf 7379508364282998194206) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107553869) (lf 117656200806486) (lf 6107553869) (lf 6107553869)) (node (lf 136355079848104) (lf 8707493781512778776584) (lf 136355079848104) (lf 136355079848104)) (node (lf 3449251) (lf 8781596017478249103382) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 1125991174495322138) (lf 40133852274697)) (node (lf 91277957943850287122137102) (lf 9298077834343338311710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027648652) (lf 141303216980001) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 130307833036972) (lf 7748308125674411048968) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 82208726765350394861289480) (lf 6420169578360718196752) (lf 9224416962136467374116) (lf 82208726765350394861289480)) (node (lf 11437512784544570728486) (lf 810742499382820908) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119311307530437) (lf 738668406630522894) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975031351) (lf 7748272099076415275020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958028) (lf 702645112269930520) (lf 8707908146763358076998) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 95665968250926) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 137449758998554) (lf 16711885001) (lf 16711885001)) (node (lf 9445872510601273245884) (lf 9003083041655174840332) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 31338833174537) (lf 9297996768450533867548) (lf 31338833174537) (lf 31338833174537)) (node (lf 5771952199) (lf 9150548940839411433544) (lf 5771952199) (lf 5771952199)) (node (lf 778329) (lf 1157540566243360838) (lf 778329) (lf 778329)) (node (lf 3359031) (lf 9076861011850404134926) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42333143965709) (lf 878288799225069596) (lf 1062964968028782618) (lf 42333143965709)) (node (lf 3288719377) (lf 86869875228702) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 747686057956655112) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040706222) (lf 6125057697579801018376) (lf 16040706222) (lf 16040706222))) (node (node (lf 14295474329) (lf 7822131135164449013776) (lf 8707755006783841157158) (lf 14295474329)) (node (lf 9076653869361651826838) (lf 927836089694666796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1062938032275816462) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440393817) (lf 945832893064888332) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 86441664369572614550798358) (lf 8043618169236979400728) (lf 9076870056433054236754) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 1116991672091082804) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694811) (lf 945846090358997028) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 945833992576516110) (lf 1056881) (lf 1056881))) (node (node (lf 128105521160359) (lf 981870489130188828) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 981896876469731404) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810649) (lf 1062977062656868385) (lf 1810649) (lf 1810649)) (node (lf 3539273) (lf 7231862349700968775702) (lf 3539273) (lf 3539273)))) (node (node (node (lf 918828892453707914) (lf 963877534855512118) (lf 7231871364596804927524) (lf 918828892453707914)) (node (lf 16308953269) (lf 9150422822457658785832) (lf 16308953269) (lf 16308953269)) (node (lf 7583965261) (lf 1157503178955145228) (lf 7583965261) (lf 7583965261)) (node (lf 2007283) (lf 9224119709167897591816) (lf 2007283) (lf 2007283))) (node (node (lf 47282624118807) (lf 6715398548333900709904) (lf 9076861025044543668262) (lf 47282624118807)) (node (lf 12416524441) (lf 819750797209681966) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631447) (lf 1157554856673509398) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979451) (lf 7748380185467472363532) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319071) (lf 6641539521041959993372) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 9150485882748046737466) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1125990077601628196) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 7305658328797149446158) (lf 3375385) (lf 3375385))) (node (node (lf 475180) (lf 8043555122140730982430) (lf 475180) (lf 475180)) (node (lf 114912455598217) (lf 1135020364117442638) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 1157560360539963508) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490145) (lf 8707745990788493377558) (lf 3490145) (lf 3490145)))) (node (node (node (lf 113811198713999) (lf 13087260784) (lf 9224254832549881741348) (lf 113811198713999)) (node (lf 1515701) (lf 9150548923247225389096) (lf 1515701) (lf 1515701)) (node (lf 6040502355) (lf 891801246301208588) (lf 6040502355) (lf 6040502355)) (node (lf 139104664576213) (lf 8707809033486695284744) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893321) (lf 981863892060422160) (lf 9076743947946906239044) (lf 10268893321)) (node (lf 4094124061) (lf 7896134300734210031662) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 108860308766746) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 8707754992490189996044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 30239724216359) (lf 7527046286976412385308) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 981886981804605498) (lf 1728707) (lf 1728707)) (node (lf 8523604059) (lf 1098969577201500198) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 8707754993589701623822) (lf 3522847) (lf 3522847))) (node (node (lf 130304812884109) (lf 8043600158137004769310) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1117012562409291866) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 5534662808028219293704) (lf 16846282987) (lf 16846282987)) (node (lf 3375485) (lf 891802890870751258) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 303113) (lf 3506557) (lf 1098968476816801818) (lf 303113)) (node (lf 1062952877763625100) (lf 7896044219945569435678) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7315628109) (lf 1135026961321525338) (lf 7315628109) (lf 7315628109)) (node (lf 62129722466349) (lf 7748272096877392019464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 5829855753602429288464) (lf 9002902910864219226148) (lf 783713206245908618)) (node (lf 1482917) (lf 1134999473396514856) (lf 1482917) (lf 1482917)) (node (lf 1089988771796639938) (lf 1062926485121409036) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905641074869) (lf 8781695088973470040072) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 1116971880881782800) (lf 9076861041537218084932) (lf 50029859676187)) (node (lf 8389107757) (lf 927837189206294574) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 141302814277658) (lf 5973385241) (lf 5973385241)) (node (lf 68727329235005) (lf 8560235083095773691916) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 100617059377319) (lf 6862999529118679597084) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704884293) (lf 1135009369135480890) (lf 5704884293) (lf 5704884293)) (node (lf 8523604047) (lf 1157533969039278148) (lf 8523604047) (lf 8523604047)) (node (lf 3522857) (lf 8707809036785230168078) (lf 3522857) (lf 3522857)))) (node (node (node (lf 110512261243017) (lf 963877532305375248) (lf 1071964470836232218) (lf 110512261243017)) (node (lf 131404458746023) (lf 9298086841542593069086) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465223) (lf 137449759055994) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574767) (lf 738665108095582216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015053) (lf 7822122127965194256400) (lf 9224480012531250675748) (lf 97316511015053)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 882783596853862414) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538391) (lf 6051207673089068548108) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1302559) (lf 6641539518842936737816) (lf 9076861042636729712710) (lf 1302559)) (node (lf 8523341883) (lf 8043618184630142189620) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 1157516374705487908) (lf 51133398278171) (lf 51133398278171)) (node (lf 69826975227999) (lf 7231799294908138962958) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 57728185999369) (lf 8043699236229295472668) (lf 57728185999369) (lf 57728185999369)) (node (lf 117661167575234) (lf 109959619412040) (lf 117661167575234) (lf 117661167575234)) (node (lf 761889) (lf 1157555959406379078) (lf 761889) (lf 761889)) (node (lf 3375425) (lf 9224480000436622770190) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112709673787531) (lf 878296495940796446) (lf 1062977062656868378) (lf 112709673787531)) (node (lf 3288670225) (lf 9150359772062875484200) (lf 3288670225) (lf 3288670225)) (node (lf 1071978771065200838) (lf 1157533965012746248) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129856913457) (lf 8707601867903835865096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14228553880) (lf 711647914417700880) (lf 8560235097389424853030) (lf 14228553880)) (node (lf 8120639541) (lf 9150566939844758159404) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 1157562552718147598) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528306077753) (lf 6125057699778824273932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 122608365592719) (lf 954846692342661144) (lf 122608365592719) (lf 122608365592719)) (node (lf 516129) (lf 9298077847537477845046) (lf 516129) (lf 516129)) (node (lf 122060556427474) (lf 1062939680670842916) (lf 122060556427474) (lf 122060556427474)) (node (lf 3457285) (lf 6125057700878335901710) (lf 3457285) (lf 3457285))) (node (node (lf 128105521160357) (lf 6641584558137745408030) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 1135019264605814860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105561) (lf 1126027460996972648) (lf 2105561) (lf 2105561)) (node (lf 3490127) (lf 9076536757075279380502) (lf 3490127) (lf 3490127)))) (node (node (node (lf 43433863553039) (lf 963882483530252364) (lf 8781397866791225835556) (lf 43433863553039)) (node (lf 16241836212) (lf 7896107275837910876200) (lf 16241836212) (lf 16241836212)) (node (lf 14027448525) (lf 141296639623180) (lf 14027448525) (lf 14027448525)) (node (lf 2056435) (lf 8781532959386884407304) (lf 2056435) (lf 2056435))) (node (node (lf 100066162573463) (lf 8043618164838932889616) (lf 9224471006431507546150) (lf 100066162573463)) (node (lf 8254890043) (lf 9297996778346138517550) (lf 8254890043) (lf 8254890043)) (node (lf 122609976533143) (lf 1157562553255018518) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067163835) (lf 9224119711366920847372) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 29140078370853) (lf 7600770212876601507868) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 9150503897146556252218) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 891803990382395425) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 9224119712466432475150) (lf 3522841) (lf 3522841))) (node (node (lf 3020201997) (lf 6862972508620426952734) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906121) (lf 9298140914424935563348) (lf 128107668906121) (lf 128107668906121)) (node (lf 61579698176040) (lf 630578716367486984) (lf 61579698176040) (lf 61579698176040)) (node (lf 3441009) (lf 8707754997987748134934) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 565285) (lf 3408255) (lf 891803990382395418) (lf 565285)) (node (lf 7449485359) (lf 9297996769550045495326) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323589) (lf 1135043453995942008) (lf 130306155323589) (lf 130306155323589)) (node (lf 61579966644268) (lf 9076437670186895654920) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 927837191354310794) (lf 6862873421732043227152) (lf 8707809048879858073636) (lf 927837191354310794)) (node (lf 12685058213) (lf 1134999473530830888) (lf 12685058213) (lf 12685058213)) (node (lf 48933972369477) (lf 1157559254048997388) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117027414004367540) (lf 9224434961141814099976) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 49481915809819) (lf 6346382606463792283672) (lf 9224480030123436720196) (lf 49481915809819)) (node (lf 12685107357) (lf 963865986225324078) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 130852689133594) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672121417788) (lf 9076743917160580661260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12215238823) (lf 819740902544556060) (lf 12215238823) (lf 12215238823)) (node (lf 112163609419970) (lf 918844283602698312) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070927) (lf 1062957271447273505) (lf 14967070927) (lf 14967070927)) (node (lf 3359023) (lf 9224317870850037137422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 109962438312073) (lf 878296495538143256) (lf 945864778902454298) (lf 109962438312073)) (node (lf 1071961176731410598) (lf 8043744273325080887326) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5302181903) (lf 639585916092006408) (lf 5302181903) (lf 5302181903)) (node (lf 69276749652014) (lf 945830694041632776) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 97316510998665) (lf 6198817656675055681552) (lf 8707745999584586399782) (lf 97316510998665)) (node (lf 12282290327) (lf 8043699245025388494892) (lf 12282290327) (lf 12282290327)) (node (lf 14832804037) (lf 891790796242821134) (lf 14832804037) (lf 14832804037)) (node (lf 136356019716310) (lf 7748308127873434304524) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 34636696870927) (lf 8043492068447412797464) (lf 9224480031222948347974) (lf 34636696870927)) (node (lf 4228243487) (lf 927840486801653812) (lf 4228243487) (lf 4228243487)) (node (lf 6376087635) (lf 1157532867380150308) (lf 6376087635) (lf 6376087635)) (node (lf 115457138711704186634616894) (lf 8781325797102559870990) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318121824421) (lf 8043735265026314502172) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 927853680941187148) (lf 57729259987013) (lf 57729259987013)) (node (lf 663585) (lf 1157552661676752978) (lf 663585) (lf 663585)) (node (lf 3506497) (lf 891795194289274902) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95118293082253) (lf 918841536971112478) (lf 1071986461069115418) (lf 95118293082253)) (node (lf 11879702697) (lf 783718701655769128) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 1071945231127920648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184944) (lf 7231871349203642138632) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 30238650343447) (lf 6641602564839673528336) (lf 9076743931454231822374) (lf 30238650343447)) (node (lf 12416639157) (lf 94566456623148) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 882787994900373526) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 8560027917512914272268) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 999903581619609742) (lf 83571340345368) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 466993) (lf 963870384271835190) (lf 466993) (lf 466993)) (node (lf 137453853434066) (lf 1071946879925600292) (lf 137453853434066) (lf 137453853434066)) (node (lf 3383707) (lf 8560027918612425900046) (lf 3383707) (lf 3383707))) (node (node (lf 8560118009301034123428) (lf 8043537107742221467678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 1135019264740130892) (lf 128106595147973) (lf 128106595147973)) (node (lf 9445732885817342951584) (lf 1157560360003092588) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424597) (lf 7748380190965030502422) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42884040622095) (lf 113262784921678) (lf 7305793448880598712356) (lf 42884040622095)) (node (lf 64325255864357) (lf 9150503887250951602216) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432081) (lf 1157515273583230988) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 8560181037701221892104) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959279767) (lf 900799098767605776) (lf 8781541999571487998020) (lf 117659959279767)) (node (lf 8254873627) (lf 9150485876150976970798) (lf 8254873627) (lf 8254873627)) (node (lf 8191327264458147414166) (lf 141298250317850) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135045111048913114) (lf 8707745985290935238668) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 28590255439909) (lf 711654510547943452) (lf 28590255439909) (lf 28590255439909)) (node (lf 2105529) (lf 9298086856935755857978) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 1157552658723962918) (lf 16980353237) (lf 16980353237)) (node (lf 3473693) (lf 8707745986390446866446) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238059478307602444) (lf 9297942726354516951070) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262138234951729288) (lf 1135023662786642004) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16644907176) (lf 7305541231908302716936) (lf 16644907176) (lf 16644907176)) (node (lf 3539313) (lf 9224263832052555104278) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 2751602697) (lf 3539327) (lf 1071947978161569818) (lf 2751602697)) (node (lf 7449600047) (lf 8043699237328807100446) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 141300532297761) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 6124994647185017716744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 684626316653428752) (lf 9224317882944665042980) (lf 26939175854089)) (node (lf 65425170161703) (lf 9297942734051098345516) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544200349672429731908) (lf 1157507577135939598) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 69827109511255) (lf 5534662810227242549260) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478020867438799962124) (lf 7526974227183351070744) (lf 9002956972751445442630) (lf 10478020867438799962124)) (node (lf 16980091061) (lf 981880384734838830) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 141303619682330) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345131196) (lf 9076842996352382992396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 22542605918217) (lf 8043618171436002656284) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 954873080621727816) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 1157560357318737988) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 9224416950041839468558) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 927848735823216664) (lf 1107994367903711258) (lf 1155085)) (node (lf 1071961176664227982) (lf 981871588641816606) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61029271330831) (lf 1157507576733286408) (lf 61029271330831) (lf 61029271330831)) (node (lf 16040935630) (lf 1098953083653931016) (lf 16040935630) (lf 16040935630))) (node (node (lf 7674638256168252850312) (lf 6862900443329807499280) (lf 9224254833649393369126) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 918828890439909420) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 1157540562485264398) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805928128694) (lf 747674506507796492) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 52228882882575) (lf 774702707247513624) (lf 9224416987425234813010) (lf 52228882882575)) (node (lf 12819325103) (lf 9298140896832749518900) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195803) (lf 1157533966891794468) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056895) (lf 747675606019424270) (lf 1056895) (lf 1056895))) (node (node (lf 97318121824393) (lf 981870488190664732) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964745) (lf 954875279644983372) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827025) (lf 1157560358258262098) (lf 1827025) (lf 1827025)) (node (lf 3424585) (lf 1107967979624284182) (lf 3424585) (lf 3424585)))) (node (node (node (lf 774704907479523466) (lf 927848737299611694) (lf 1099009158747635738) (lf 774704907479523466)) (node (lf 11879653521) (lf 7379535391378320605224) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 1125988426656464904) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 8781397851398063046664) (lf 16577896691) (lf 16577896691))) (node (node (lf 47281013456919) (lf 8043555114444149587984) (lf 9224416963235979001894) (lf 47281013456919)) (node (lf 12416622761) (lf 810743598894448686) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 945844442500841494) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854496202495295672) (lf 9224110704167666089996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270365) (lf 6198817663272125448220) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 1116992771602710582) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 1098968477689872420) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 9076536752677232869390) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034107016) (lf 7600833264370896437278) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906183) (lf 9298140911126400680014) (lf 128107668906183) (lf 128107668906183)) (node (lf 16242262210) (lf 1157560360137310318) (lf 16242262210) (lf 16242262210)) (node (lf 3408225) (lf 7305793441184017317910) (lf 3408225) (lf 3408225)))) (node (node (node (lf 113809185431691) (lf 119859854573658) (lf 8781532974780047196196) (lf 113809185431691)) (node (lf 1387172460931514421) (lf 927833890671411240) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 49483795300435) (lf 882782501436162060) (lf 49483795300435) (lf 49483795300435)) (node (lf 68177774944308) (lf 9076689871766028861448) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 10330573028833030774806) (lf 927820696531877904) (lf 8560235113882099269700) (lf 10330573028833030774806)) (node (lf 137451705696443) (lf 918829989012013102) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798001593970114710) (lf 107762944606234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 9224254819355742208012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12080971941) (lf 6862945485923151052828) (lf 12080971941) (lf 12080971941)) (node (lf 9445588753034933305504) (lf 981886980865081402) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 1071947981584711718) (lf 16980353181) (lf 16980353181)) (node (lf 3408159) (lf 9224254820455253835790) (lf 3408159) (lf 3408159))) (node (node (lf 103915460010125) (lf 7896017198347805163550) (lf 103915460010125) (lf 103915460010125)) (node (lf 639052) (lf 9298276023513268551766) (lf 639052) (lf 639052)) (node (lf 136355079848104) (lf 8781280757807751200776) (lf 136355079848104) (lf 136355079848104)) (node (lf 3473785) (lf 9076870023447705403414) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 40134926016521) (lf 878294295977984016) (lf 891820483057057818) (lf 40134926016521)) (node (lf 97318524477583) (lf 918821193858514974) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815628) (lf 141303619682337) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413930401964) (lf 8559964864919107715080) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 9003074047650059616292) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 7527091331768779194412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368595) (lf 738678859104550926) (lf 14564368595) (lf 14564368595)) (node (lf 69277286588502) (lf 8559928838321111941132) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 12684861581) (lf 702645113209454616) (lf 8781695123058330501190) (lf 12684861581)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 141304022384666) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 9076870017950147264524) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 57727112241161) (lf 837755301054070812) (lf 57727112241161) (lf 57727112241161)) (node (lf 5772001351) (lf 9298122893429356281928) (lf 5772001351) (lf 5772001351)) (node (lf 778321) (lf 1157552660871446598) (lf 778321) (lf 778321)) (node (lf 3424567) (lf 9224434964440348983310) (lf 3424567) (lf 3424567)))) (node (node (node (lf 42334217707533) (lf 900827138327379996) (lf 1071972167417741338) (lf 42334217707533)) (node (lf 7583703087) (lf 9298275992726942973982) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491847) (lf 1157516372826439688) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407344681134) (lf 7231862342004387381256) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14295670937) (lf 7895918111459421437968) (lf 8781541983078813581350) (lf 14295670937)) (node (lf 3825655861) (lf 954857687458938924) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1157554856136638478) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440393785) (lf 1044912086343434252) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86441664369572614550798350) (lf 900803496814116888) (lf 9224444009022999085138) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 1135006070600597556) (lf 12819226783) (lf 12819226783)) (node (lf 8255135771) (lf 1157540563961659428) (lf 8255135771) (lf 8255135771)) (node (lf 2105597) (lf 1044913185855062030) (lf 2105597) (lf 2105597))) (node (node (lf 128104447402121) (lf 1116978477548830748) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 9150566957436944203852) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 1157554862176436328) (lf 1810641) (lf 1810641)) (node (lf 3391821) (lf 7305649325995941199894) (lf 3391821) (lf 3391821)))) (node (node (node (lf 918828892453732493) (lf 107214598553654) (lf 7305658340891777351716) (lf 918828892453732493)) (node (lf 16308986037) (lf 9297996775047603634216) (lf 16308986037) (lf 16308986037)) (node (lf 5436448785) (lf 675616912134291468) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 7305793433487435923464) (lf 16846348531) (lf 16846348531))) (node (node (lf 100615985504407) (lf 7600842263873569800208) (lf 9224434977634488516646) (lf 100615985504407)) (node (lf 16711622825) (lf 9150404811357684154414) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 1157555956185153558) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 8707610877302113878028) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319069) (lf 6715326497336932417564) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 9298059835337991585850) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 1157562554194542628) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 7748380186566983991310) (lf 3408153) (lf 3408153))) (node (node (lf 475182) (lf 774706004842872862) (lf 475182) (lf 475182)) (node (lf 128107668906181) (lf 113258154295374) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 1157562559563251828) (lf 62129453998121) (lf 62129453998121)) (node (lf 3514795) (lf 8781532967083465801750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 96217938911371) (lf 1135043458626453624) (lf 7748524313849688014884) (lf 96217938911371)) (node (lf 16443187381) (lf 9150566937645734903848) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 1157533965281181708) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 8781596009781667708936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563877015) (lf 1116971880479064080) (lf 9224317900536851087428) (lf 14563877015)) (node (lf 8389107771) (lf 8043708253324154880046) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 141300532297754) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 8781541968785162420236) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 29689901285415) (lf 8043555121041219354652) (lf 29689901285415) (lf 29689901285415)) (node (lf 1613893) (lf 1135009369001164858) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 1157559255793827878) (lf 6376087583) (lf 6376087583)) (node (lf 3408169) (lf 8781541969884674048014) (lf 3408169) (lf 3408169))) (node (node (lf 846773498580074636) (lf 819742002056183838) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7315529805) (lf 1135026961187209306) (lf 7315529805) (lf 7315529805)) (node (lf 137454927315179) (lf 639585915622244360) (lf 137454927315179) (lf 137454927315179)) (node (lf 3391869) (lf 945846087204503578) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p40436 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20043ff529b817e24ea94cc5cb06ea0dcc02980b8a52f19b4282855b0d9e126490587f0a52b1d042f752938cb6463a945d27910be19a42eb427584ea2d543a08b570bba295493c885f0cd2099c39f861b0c321a06001804d23cd09d65aa874116ae176c5a285dd14aa176493c86010e7e2d6439a837306de1a0430d86192516105c1c58b4d0cda156c94781d702ca05c45928303058e09d4388879925231fd4401528f8e822d5c5aa85db168a177452a802723ce031a945cb550e822d5c2ed8b450bba29542ec85cb0b8e17041b484b307e6009c90880c4a5131d343b34681a4f2180442f92890bae1d045ab8b550bb62d142ee8a550b9617642e383f3004e24ec28682cd004a238c232824b02b6004c335873f16b21cd42e0837506d24a2c3408b25060603ec3af87610e861d143ff87550e22028c2b18037251b04944c7528b8e822d5c28682cd16aa1194125815b0cd61cfc5ac8b4d0ab603ec3af87610e861d143e687550936003405152898e7e49e430c861b16aa1d045ab85db168a177452a85d90e6a171c2e085b906e60dbc1bf838b0d161a4c5a686570cb205c42a281d716a600941e888e309da056c232920f169d4a1e6e485391b5d4a163a0873f0b9617bc2f6817124661882941c80325031d143cc8276a4ff12c4345527d83f645ca93dc563023949e62e885fb06d20d8417b826aa4ef32240f38d48a4eb17041ba8369024949ce66185cb06ea0dcc62980b70122238a938cdcb042a35d2937cdad085a376a936c65d22f149ae3a08bbf0c062ff2934c73f0bf21862915c741245618da933c4e124b549960f081daa4c715ac09252618672053a92fc25302e2073292ec73b09fe15e42d8525b86f60ea291cc46d2471496690a811ca4af16e4224525588d2000c910837907d5494e1b085b9029d494617d878ca41b16c4906849aa49f16c439791fd0fa949363a1924b8f2e09e2924c33b049e491e0c3822ca48b057c187833506ed490e19d8187243d490617b923f8cce099a91ec6590bad48ee1438176a4730e2c1f5523798ea31e41bb52358b7216ec1bb5233871615b420d52318f520d5a917c43f0b9d48b63208630a45717443575229850e0322913c485090e19942a5522586f20e428ffd1ff06ad488e0b881d6829705740a5522186f6000a90fc2bd243b198c134521b8cbe1aba90cc74d0fc1485e3a287f2a42b16c43b588010fad483e2a88579241d484e4168002a423057c2ba80550249483e27d84750b62125c906c7d7241720043e647dd8e961f742d852098a7e043a903c049000548061839200a40b480c092478d8ab2181c3c652038096000a900c55f0c121e360f7840d0f1a1f0e3ef87c2a3ff1e9c8fec80d101547ee0c781cca3f314ec84b51f790021e5a8fac17703fd47ce2fd861ea3e3044406151ef85ea0aa48f6c66704d5470e2f586d68f17470c3c551eb8bf618728f4cc6f18d60dda8f3c253062605c40ff51e5871612ca6aecd5d1abe0dda8f1c161239a171c1bb51e1823a09e43b691df8fea1e628eec65f0bad476e189825306ed05260ae8148a3b317ec2eb51d7851a06c40bb451b8186146c06451b786f246da8eac28704d1146e28d91cca3a70a1c06151d186f2000a8e7c5fd2339147e0b0851f020547360b08102a397057419c8148a3930c248e051c7850e099a3d0c80d0f4147162fe85d687470dec1d151c38fd61dba399c7370e65470639c856306ae04743d491bf90021daa8dec73d0ca646ee1ab87e90fd61eb28dcc7390e7a18328dbc4a9091146d640087e4a3670de41e783a2a363198c2eb47c5901a1f128d7c29102f1297639f8be30c4e2f7252dc5cb06ea0dcc02980b494af1d0452e8a570bb6296a56ec17b0e7e17042dc837306c22b742fe86670dde18dc31c822d0106151c8d6c37d000546ae10981dea35310941fd51a38e82468a8d3c42f07f546963a085ed07560e6a8d1c5df0bc22fca8d0c5fd0c6d465e261839e95bb1cfc56e91970cce1bba8cfc49508f5465e2e085b9232e151a8cec6670bad466e1e785eca33308540ed519795ba46563329168a32706640c151919bae10b46d5518f8e821cfc255868aa3170df48c5518d8066022a8c5c4a9072546261fe83f8a30f1a7459051798e821cfc144868ca2ef1cfc8bc9176a2d30df42eb4ae188060fe2542c741151a2a143138a5095bb1cfc2e885fb22d21bcc2e085b90a8e148c0bd836106e608bc2e985d1230e372c10a83fb02f60dbc1b08425085a368c8c283a91b9e138466e82bd05322b743128ae0a30f148c0bd836106e608bc2e983f90812461c10a8213191a459c6605187a2f2076a8c2c74109be1aba8c1c03323030294045517f852609aa8bec38b083145ee2e585b909c20ea4077844d0102000a8bcc73f0c0e182458d5177952e180c54a51698bf60b8c8a89168a2eb10b4318516985c6372c0ee916903c245ce143817896232c4458b91718c4a0fea8b7c7410e7e45b6145868ca2d7174c8b35169a2a207740f48d50a2cf00cc001516583da07728b1cd130a7636ca8b0c2e303bd457e1719150a2bb36a42168dd4a2b707b42048aaea2b31abc15984eea2af174c2e884e109154556303860917fd454e216839ea2a308540ef514f842a37028a6c4b508ed452e23082490bbe194a8a4c37306de061c0e751478b96171c8a2c3a107d1) (ReplayFast.packedGroup 6 0xc0c16386cf228e1fc4104874302ca492a5a6c85f0e822d5c39f8b4d16b149e65a5885f16aa1d045ab82750e7e2d6455086051b9a2d363378b4c96971d044ff85ed169549ce01b8b550e822d5c4ff8b450bb614242308735059a1b3c3f98745228e05643aa898f009e238c12580a2a28f00dc5aa874116ae27fc5a285db0a121cfc5ac8735254249cc30188e300a62d225a5c66b10be2d543a08b5713fe2d142ed850904ea1cfc5ac85cb0b8236fc302860315422d245a58423006e014c02a88e3131e49cc16682c712762d3605f8b24969712c442fc9ff10be0e445a685c10b9609d439f8b5916aa27fc5a28b4b08322d225a7c7410bd92d2e30183811b2127fe2e58b4f0026171c4ff83f10bb22d2c1bf8b55228e2d2422e873f16b2180c2af885f0e6a0dd41b99279006e10343df87430fca195412588e3251b459c05b49ff93fe49e68a38b49169e004c2e5837506e649e25a5d14716922d3c00985cb06ea0dcc5a5927981724a3c4714b4b969e004c2e385cb07d627fe93c8b550e7e2d648a38b490c062d3c00982750b960dd41b9803324a6342c05b8cbf13fe238c094806519ba2d2c1d080eea28f2d3c00987410b96171c8a3928d071617bc1f9528d96aa1d045ab914714aa177416582750e7e2d6439a85cb0b822d3433685050ab61b3c3f887430f9a126c1bf8418a28f451c13a928d1b9a4a6c3a0873f0cba1a2a94dc2750b9617048be528d84ea1d045ab873f16b2172c2e0866d22fa2d328a3c2750b9617048a38418a4f3217c00152738e7e2d64184856316aa1194125815b0e822d5c39a83750d9e1fc43f987430e8a1dac3aa87d90236027c2d8813100c2494c4ff51478e7e2d64956874116ae1cd41bf838b169a19b4282855b228e176436787f10e861f3424d51478e7e2d641c58b4d0ab61d045ab85050cda2d545a780130c0a2a8494c88e308ca056c13a873506ea0dcc1b7836903ae07540b8818f164a1a4c1818dc30c8237541148205198649cc02a898f1a2e494c92c813113fd2d3e13a874116ae2d5439f8b590b96171c1b9836f24f217642ee8a55169e31341f981d70c0a180c5508b4902e20e2c59286930cde314a5a7cb550e822d5c93c85dd14aa176413a873f16b21cd4951929b004e009449d88e302b21434232928d1692157c301928f006e028c3a987550eae1d643a187450e921d2c3df87610fb61fb420680f90b6219441bf84311696451c5a786b50992373a947cb550e7e2d64301827506e60da4644803f040a2a82946cb550e822d5c93c85dd14aa0094471802712764a6c95182750b9617041ba8369255e108c1c592b1251e2a8401d928ca5631cfc5ac874116ae2d34336827516aa0dcc1b48c89191e18143498aa102e20822957cb5508ca1d045ab850d02b200dc953c0a325171d543a2876101f504e6066873f16b21cd42dc837506c2158c18485b106ae04e40a689fea4f309d45aa873f16b2172c2e0928b0c0a180c5508b49255a4a9c93c8423006e014c02a88e3131e056c125856306121ed43a987430ed60472956cb550e7e2d643018b490c0a2a8413a874116ae217c1b9836905960b1c52a8b2502e20824955c04d00054a9e3a08b57169a141439f8b590cda2d5494586031692181455082750e6a0dcc1b486cf0fe61d143aa92a718964a6462988e304961a4c3da820902e217ba953c74116ae2d34282873f16b219b439a86cf0fee1d243c187f30e8a1d545aa928b0c062d243028aa104ea172c2e0837306d24a8c3da842304120f8c0b28dc3035a1a4c0b88a548f6b00dc02988e302b61ed2945c2750e822d5c5aa873f16b21cd46268dbf07b20f8c95192a70fce1d143f9929b25162d3433685050d9d4a2e3a08b5704ea313494d8dbf07b20f8c5aa92a3254e1f9c3a287811b224a2c286893b004e295400781aca5370b2c1668a55004e24ea945c275189a36fc1ec83e316aa4a8c95387e70e8a1fcc3b08c1b0e822d5c39f8b590e6a1b3c366866f25162c9407c929aa54f09d45aa87350b9617042dc86550c9e117422b84650c462d245a588e30846029422752a38492092c52a802511c54a2e066869504ea171c2dc8dbf07b2368c27a84cb169d49e613a8b550e7e2d641c58b490c0631341f18dbe8f6b1194051427584ea49e4300874116ae2d5439f8b590e6a171c2e085b90c36186494587b50b4616a427f85050a1214345a78b4d168a24ec1c584b30cd602f405f898f0d1a0c2432b871109e21ffc07e874325321f944718b53849619523dad28b0e7e49e430c82750c021d045ab8b590e6a171c2e085b9254619ac336866f169a2c9425980bf01820dfc1c5893b131e2d140ac856306121ed43a1876b0ffe046438785470a7e2d4a3dacb5508c21d045ab82cd02b21cd42e385b90ebe1ed43f880f707861b3406684cb0d2a13c45a752a384ea18043a08b5716aa1cfc5ac87350b960dd41b992a3131e055c2b1830925421c441a782cb059a1ffc4038a5512761d0c3a587e50ee2195408e846108ca00dc5a288e3004e02e2951c73f24f2186430d82750c021d045ab8b550e6a4a8c36787f10fe61fe43a187450e961ffc3f38765254e24ec0ac80fb00264a6447192a98496119432a52a78e7e2d6439a80bd01762d34592855b254b0c0c38852a3859a0b1c49d80bb16494a8618485630d9e1c4494fc7f1253b)) (q (ReplayFast.packedGroup 6 0x2f241b9836f156e18146df85db0bba2e3c53881d70026009493b8bc911e61194550873f179e2adc3028c1b060e091439a803716aa028c3a98a550e861ffc38547898f120a44596478996921d045e68bc90f1229c42ee8aa110d21cfc5e78b570cda2edc5b58dbf0dfa1c146e489ad15f6473c1b9836122ce08ca4d6c741179a2f243c48a710bba082c4d685fd1b8208540c58d6e935b082c3a08bcd17921e2453885dd18322cb412482cb169200dc39f8bcf0c72370410b80c1238226b25b5c7410f1217ba5abc741179a2f243c48b56965b05dc3c4cb49006e05943a08bcd0e7e2f3c5e4873516d62e3c28484610bb61e2455b8171165a19bc18182c70d9e49343f84789848a181418381ef0caa46d43c44b6b969200dc0b2873f179e2f245b58013004a23cc0ad824b08ca028c3a987430f12451c5968171156e181418381eea28f2dac0138943004a23cc3a08bcd0e7e2f3c337914696d72d243a08bcd0e7e2f3c5b5866f0cda2cb45db8171018201762e5837506e6017c02e8033016d2dae5a4803702ca1d045e6873f179e172c1ba8373239223cc05b803316d626b402e8563061205c459682c723c3055c8f04b6b96922a8439f8bcf1792013c5b551c995421cfc5e78bc9239205c455b8605052237328e4cbc908ca092c0ad8b49006e05943a08bcd0e7e2f3c39a8b2d06060b1c8a3894304f21e5c3cc87430e8a1d4c3d4876d013e0d5c8e4927b1359472603087410e7e0dd405e92530d26287c0978d16a28f1d045e6850d058e1cfc5e7830317921194125815b169200dc0b287350b720dd41b082790f2e1d0c3a9875f0f52027c07b835700c2033409a8151143d2d26550837306d208145a44bc38a1a03ea5a4cb4917922a8439f8bcf16d72adc30291af1b992d263a08bcd17922d242ed8b8f0bba29c45a588f315421cfc5e7866f0cda2cb45db8171156e238c5b54b4b8b960dd41b9802501712d265508741179a1cfc5e78bc916922cb45e1914702e22d2c55b89ad0c0a3734060866d176d451e550837306d208140ba4bc396920a445964b4b96922cb45a58aa10e7e2f3c5e485cb06ea0dcc0b881c9156e02e447188f2976b1d040da85ee96932a843a08bcd0e7e2f3c3378b4924da37325a4c73f179e2a845e4837306d22d225a5c36915420dcc5e4873f179e36fc5a4c605040a2ada550c73f06e60da43108aa1169249b40ff4b4995421cfc310837306d22d240ff8741179a1cfc5e7866d176e2d2c55086210c022f2439a837306c205940b88a710c3249a416582490bba17ec9428c191b8237243808bc3002606b43c087450f561f9c1ab8655042e115c2328afb176a23cc03e823297872a845a5873f0c424a143a08bcd179205c453885dd0b960dd41b980b9189623cc00d80bf12852d265a58aa10e7e18843a08bcd17922d240b88b5794e217742f78dc296971cfc3a08bcd179e2cb45ab866f0c3217ec52a8dde96931cfc4ffc9ff0c412a863a08bcd179200dc550801316aa2d2c5a48b2d058e2d5c6e18c1f0bb617745c78a71004a009c47989430496119428692a696af1d0439f868d0ba218625a4c0370e7e2a840098b550c021d045ab86190ba217ec3458b4916d703044d64b57806e1cfc3108aa100262d545a588690e822f345e78bc906ea370c60f85db0bba2e3c5388025004e000c47989430066012412582cd24a6345c66189ad239204bc50f4b558e822f3439f8bcf0cde19b45968bb7018202fc4d6894302ae158c184811d0a1a0b3407d8b4d8ed620043af4aa18e822f3439f8bcf169a19bc5508b2c969b1cfc31081fb0e822f345e4837306de2d2c0eb8a710bba18642fd8a551b912d2e39f8621006e18045e487350b9616e41b983610bb2186493485fb169226b402788f302b6092c23286550fda1d2c3ac809f00c208cc2268afb00ce2ed25a4c73f179e1cd42e085b906d20d840ab856306121c44403874b0ee2046c17b854b16d604245e14b458e921fa2592c04500052a8639f8bcf0e822f343368bb7018226b418486010ac61cd40ab8037023a1dc43a588070e1e295636c873f179e17042dc836906c20bdc2a58b6b0dbe2f0a4ffc37306d207fa4c7c37306d2000c49d8171005a0114102493b86e60da410048e382220784302803b00be322242fc7410bde009c2f647b5988e31141d78c4a8bef1fac3dc427583f6186a09ccb5513fe2d14230874116ae176c39f8b590bee2a843028735048a19543f487490fb61eb43f387450ec22d2c13a8dcd0cde2c945a6893b059a056442f8509018203dc09c898e8bef2d543a08b5713fe2d142ed82750e7e2d641b98369249619bc59287b51692180c6df82010e8205c42fb47b58e822d5c5a6893b059a05644ff8b450a122d54230914714aa0154029898f11c6092c3da87550eae1d143a487610f5a1f6c09c80f894ab451c3a08b570e7e2d64925866f164a2d3449d82cd16aa27fc5a285db0a12118413a85cb0b820dcc1b4842304120dfc0b28171079229543de8249035a49ce3a68786a4971d045ab8b4d12760b345a58b5513fe2d142ed850908c209d439f8b590e6a172c2e08dcd0d9e180c3fb8b490e921ee48a383c924e60dfc2115147969a24ec4ff8b450026007494c88e2969b217c5aa874116ae27fc5a285db0a1209d439f8b590e6a0dcc1b49279169a02fc05e8b25131e) (q (ReplayFast.packedGroup 6 0xcac1ab48e18e6a1efc59989b50e220d2418486cf1362143447049b58e6a168c2b186cf13620b34470c0bb128d1efe33782c714e2168c36746818bb20dfc1bc8b8f0e821cfc2e585c10b720dd41b983fd0c420e4c30c9269095217ec22385ef0a8a481c3df87430fca1a044da80b923ce23843378da91baa10b48d248e18e6a23845a98b3a936b1cfc1fe86210abe1d0439a85c70b720dcc1b7803703f610340e687c10e921dbc4028a71164a26d427784ed05761ac24dacb35018226d2592c30902391a062e585b9088e1cd41aa8c17183a19542168bde8b0304f43da85d906fe0de43a0873f0b96171c2e085b906ea0dcc6ac923909521c1c310861924d2157c2fd84470bde151490387bf0e861f5c3f28581164a02e22c0c4ff0e6a1a042c085b102b60d5432a89028d032f6447b815b0d011efe903855f0e6a1efc3ff8a711672103401b83f523ce2cc2903c45d08a62f7a59ccc01167211748f380370819356625a83790e6a172c2e085b906ea0dcc5f58393082e02e447c815b08ca092c32a87e90e921f6c3408be9090e151a3dac5d90e7e1cd42e385d10c32186c91c929917d623e40ad8465049619543f487490fb635645f286670f6935662e385b90cd2198c2764a718cde4a923dac5c10b721a045f486690a891a062aa925c890329c43da8d870772363209ec7410e7e172c2e385b9091a481c09e84810cda1a041f58d590d261a2c50f92af0cae196c91184ed228e367c6c68c4b1b8a36bc1d884c3174135662e385cb07d60dcc1b78c531b2a36a41d88ba7250a35645368a1f03ad35663a081910bba17d46e14681890219b409e9207091a172c2e392b707d21a046ca800f1ab24a161438369019248440bc46818e821cfc3499285255e1a042e585c1005a296c052841aa56f2e3c95b52b98e9605643b280faa56f36543a085ef03924ace0078d58a55f1d0439f868b2497174430d5147a28e176c9255147a28e2e9a911c37306de488a596c5dd16594a462d8813f183f1f343ea4a41824a0312440c5b10b3f1d843fa87d8890312043a08881027a481c2ad85cb0b820dd42cf89c30612000c60f8a410836483e0199252983f172c2e08c1f0026106c3a08c0b006e0134023811d15a6241c3b7824508ca028c902c7490ead307e3a08c0b0e6a172c2e385c10b720fac5d5850308c2106c01b803324b211242c48be08b3f1d0444085c106ea0da490244818e82055c0ac89c312a62adc05d8c1f0ce62cf209ed207091a1d042e5837506e60de420b8391255e04f40ac815b12a6241c01180b8827b4abc3a0859f09f62fe428389530b5216741bc848d0722481c20b85c10b720dd41b48125138604f42a3854b0902476209ec7410b8e16e4602813d09ea13bc3308488827b1d0460587350b96171c1ba8373019a03f407180e101720fc409c8a41120e176419581070496195409e87e30f9b20343ba459f8e824abc605920706fe156c39a85cb0b724acc3e6859f256e16c22cfd20706fe4abc95984170b820dd41b4859f024a156c3a087350b8216e49078c050a8e152c23986d9092e1c3c94887cea41f12343a087350b720dd41b0920f0afe2fe4520814d01c2031295bc45708ca2f844838447089201f495ac5f90c711f362ad87410e6a17042dc87d70e861f343ff84970e1e11cc36c85450a723012959c74106d20c2418389c324222b4a957c48d240e105c1bf83fd0ab61d0439f873506e60da4336850509361f343e787430e8a1f5c4018711069a4abc349868b052217440ff861aa55f1cd46d483f7084e10ac2d85207891a481c956c3790725481e5c7873f0c421c1c24687410b9616e430c92690ba6111c957866d0ce62f8459e9207255a361c958c42d1b25481e3a085cb0b8e17bc2f691e707d6217c90380c4a55f172c2dc84470b8e36a46ca8dd5070210b45ca91a507d14ab63a085cb0b8e0dfc1c083e917554a8e07d8b4d02394a6e1ba818f01ce01fc929528f86ea496c074808124a54a163a0873f0baa1a2a93dc74109d61aba93cc0fd01d549361bc89ac94e31ed41df8a7096ab368c6d884c31b9d295639f8a5516aa30325c7c7410e7e2e3a925c5e1151147268b3844ca36b100c6cb51478bba29b255bc7410e7e02f405d8692927f172c2e383f30e82253c4a98ab7127d2f3600f8c4a97931cfc3a08c0f181a172c2e383f3175a176c00e8c4a976f1d0439f8c0f0d362fea5aac60715a92ade2ed87b51b1a29c61d88d9e94ab180c3048ace943f1d042e585c707d617b24d6c4b107251e2615d86b48e0f1cfc5e7878915422f24383860512762ada4a1c5391bbd1c1e5508b57006e1d0439f8b550e0d23ce1f1838e90d31d040df85ee8e0f2d5c3c48aa110d20dd44798707055e000c49d803300ba29549298dd301ce199c05d82668e0f2d5c43491670e0d23ce5508c4d0f1235241b9836f14e11c1e4d685d91792172c1b98375016e23cc125873508ca19543f487490fb61eb43f387450fe62a8465f8c1b0e822f3439f8bcf0b720dbc1b4836119ba478c0a88943143e14341668137026a1b3c2d8870706ad2d560098b551b9a2e3e32e916c94e307346ba819714e12dae3a6875a96af0dcc3c48aa10e7e2f3c5e4836904122adc30292769693065c6b74b2d8036312a57dc129197526b63c489ad154224ea4d6c78915421d045e6873f179e) (ReplayFast.packedGroup 6 0x2a2209dc2c702ae143407b412f8e7e30343a08c0b006e04bc4a781590a1a0b343b589c310fa04ec001477f82b2158c592413b8e7e30343a08c0b02762cec337804900962b3c3108707171e1dfa3b5c12f129e29b451e80d117ea033439f8c0d0e82302c09d8b3b0cde254c43e85c70b72117c2788669000647c44e0804900962b3c310918f0efe1c1a22fc7410562198c358413b82761d04605812f129e0b342868159006e1cfc606887d050e2cac001803311de03ec3af87610e861d143b58755164a2704024804300962b3c48187070486117c05148ef8b960dd41b9836f0026075c05b8a890036240a09dc741181604bc4a782cd0bb20a2c477813b17d523be39f8c0d0e82302c39a85c10b7219b494b8d1708e614ec2a38c0082771d044a985ed10d204ec1e785cb06e60dd443e828b000600cc05b8903165629b451e8c0b025e253c166850d02b200dc39f8c0d0e6a171c2e080c1096627041848b250ed61d0c3af80f701a22fd41d0847f17be300422c88ee8277172c1b9837510fa0a2c0018033016e240c5958a6d147a1d04605812f129e14340ac80370e7e303439a85b9027611245ef858900ca16c466187d70cda1d0c47c8bea8f071d8c3f58782966305649514b2b8e7e30342b1855b138203045f54b1d8e821cfc253865b0d152ade1ab80f90f562a863fa8760951b172c1ba837300fa02da536c9b110fa000a4e1c9c10ac62c945a680f6936b1eac1ab49b186ea483a4a9c87d12a6000a2a4c6d90a9230024a9c73f06ea0dcc1b08033136208b49298b1d147a018c4818047008a1c1c3108a5512a635d24d8c73f181a17042dc836906c200cc6528add05ee152c66389a597021b7c600495386e60d84030822d04262c724a3c5cb24ae18f249fc159254d241e3b087f50ea923e6060876b164a270209dc5cb06e60dd405b89030b7211642248bde825f04ec43e8003006623e44e0879d171e04ba3cec73f181a1d04605866d0cde2fac05f8b3a8e9f08646bc429b901a1e72097c73f181a0c242b1837524a628f4066874118161cd42e085b91a2e330c083812f1802152c36c8add0e1a35fc3fe82af0e9e04e43ce82c3053504ee1b9836f06d20d8409d91e291f31cfc606874111f2302a09dc87d00060dd439f8c0d0e82302c2dc83610066054451e813b138223e605e8ab7009601245f587070c422b3c336877f8c12373209dc1550066004c01b873f181a1d04605873506e60d842b18309164a1dac3a1877f0f5223e4567813b15120b2c1208357065e0cac1928b1d02722e04116817b04b606a40b38b3a82771d04605802700422e9c4818243027523e639f8c0d0ac6055401b8b250ed61d0c3a9803300260dcc1b48361008a0134481870708be028c11e8247163a2a24119822d036649a4100413b8e7e30342b184630e6a14240ab87d70b6216145fa87a90ea60c242e3836f0146027c009801d0276253c1ab91cd0586038c09c48ef82ae041c2bf9215023521962e587e58b82106a3c5c0fb0ff21d263ef87648d0308fc32a458183de0edc1d78531a29e35ba1dbcd6b042a369a09ec7410b96171c1db83eb0bda04f20f7cd93042a359209ec5c70b960edc1f58b8f027a1d041ba8373090221945d38bab172e14c46e1866f165602fc49f81ef14da2cb4477928d017107be1db84810b8e172c1f5874117562e3c2988dc30cde2cac39f837306de075c91181ef0c3514c62e083b70b8e172c1f584810e822eac39f837306de451c0eb81ef0c32186c0fd841a83df04f42e385cb076e0fac5cb874117562e3c2dc85f9088e2e540f78b2b0cde45720f7c165174e1cfc2e585c1018205c44d286211556055c2b183090836091401b81ef0f162c921dbc7410b96171c2dc837506e60dbc1bc858107e20e3c1c88417095202e43408c0b1756241c3f98a8d03aa0edc2988c470e9231442fc88e1089218da3a4c7410b9616e4311842d088e2f82298c7410b8216e41dc8d9d0a8e33fc29d8c04876f0dcc3a08c0b0b96171c1f88bab06ea02e4483824b02b6118439a85c10b72367c6258daf0caa0edc00e87e50fd2254c3a18749017e02f43b587db167a270c18185630232151c2d8853118091fce2ef8bcc8d030de42e585b90d02112422385f90fe5238611486388fe718e404180028d031a043dac5f90c6d1a065c785810b96171c1f8837907220dcc1ba838f082e02e43da87410e7e0dbc34081d703aa1efc3f98ba711de056c12588e10c522bc40c3842d1b5219bc35d8b2b1b5605c492586b091c32e9c22b87351baa369c328866f0d8a10ac3f48b2b0e9203043ed89a50ac616c23f9c5db12061fcc1dc842d18a11fce6d48c470cde007459d80bf129d1efe6cf842d1b811ed65ca8bdf11ee176c6258dc3003a19bc4a280bf16611a062e585c707e2451c6cf8c4b1b8210b45ca8a77003e23da2c0c7410bda04f43a0873f0b96171c2e085b90b022fb491c84a90e0e186493485fb088e15145f083f5180916062ec813d0e6a172c2e3837506e60dbc3da85810d022a8420b923901722fac5f288f902b6119412586550fca1f9c3f487430e8a1d243ff87610fe61eb43df8b3311c226d44d882cd0586251c09c8a7181c647324d8c7350b8e16e4366869509ea033407b89b1128d26d639a85c706de14343648947239a26c605d80e101c626c451681390612)))) (q (q (ReplayFast.packedGroup 6 0x336a599c73f0b720d841ba8151148605540498bad08c2004c3a08735165617d40df81c9004224241258b3301421d643ef87ed166a18049544b3599461cfc49d8ad503d232fa599c73f06e60d84596c063045a2c8a595c73f0b720d841ba8151148632ec66d8afb8252341a3c5c1550e7e1d0460785090126176c39a85c70b720b340688bfb09ea1a543c586cc959f113c11a8a6c951308d45914a6d8e7e2f8c0498b230c521cfc5f18b230c7a019c6604a618fda27fe3ef87589387092c232809e938313d45fd49a58e821aba4cfc6570d5d254e4848b2d151d253e39f89b10066290c57d8d069207151c68388f98a76301a43ec2cb059a2a3c432c02712a91dd607e8954872312c41c8434196b21ad43be411782b601942c4809f0ea21d5c40687eb0eea1dbc09f8341022d1ffe39f888300051fce049873f0b96171c1b9836f03ae0fc454787f317591fc60f48d4282231cfc08887068f53024c39f8605007627123cec37b07a20e3a3bec73f176e1df45fd47718fbe1dc23ccc6570bad1e5e1e8802e8efb034c671413b827626f44cf810b12e904ee09d8a11020e2df23b5cd130c82341a3a6c65d051609a23a5c38b08451d160858d1e8e871cfc2e085b90a96151c2fd86650de11b2e3a6877c81371cfc383862114aa026a29bc5dd059613268dd86548933024c3a08b850bba298209dc109020a28da097c2ef03b9026e1b983691912081404d88ad0082236a04dc03d007e2602049c5c106ea0da40978093024a270204cc3d10055024e097873f181a1d0460585cb06ea0dcc1b7836906c2024c06680990172478c481894f01361c1c01e8c2d00362a245c78c8f0cde2cec8f381118c422954644409b8e82302c1b9836106d20dbc04980cd0132478c4a782cd0a1a172c1ba812f0172240c39f8c0d0612158c04d866d17d604ec9198ba7003a14da04dc09b0b9604bc2e0841f0c021d04605837306c20da41b78093019a02648f1894f059a14341ba80b91206044439f8c0d0e6a314c9508c8f003a006c2ec803b174e2a2456792332446032a04dc5cb025e170420d841f0c021d04605837306c20da41b78093019a02648f1894f059a14341ba80b912061cfc60683090ac6055c39a85c70b7219ac58e87110ffe1d0c3eb87f10d961a542788bf5098e13246418c49013616c204cc73f181a0c242b187411816004c24c8beb027602644a7850d0f2d1bae2048c668a6f055c3b5409982761cfc60683090ac6055c097874118161cd42e585c106e60da43ce80bf167604643b687710e8a1d2c3cc880701321c440b28601041214da09dc093019a04bc2e585c10b720dd41b0814d147a04140838b811802152c2a386ed0dd604ec4a7879d231e12a46478d950836101438344998126033439f8c0d0612158c3a08c0b0e6a17042dc837506c219b428287a9029a28f40838c010a96151c36c84730e1a200c3a284988f531d0460585050e7e303433683090ac6055c09787350b96170408c876d0ee21d143a587cf100e126c388837f08361c1c5c7840b191d1e5e0ab82cd0ed703ec5a681188ebf019465f413d8c0204f224cc7cf093104ee1b085b9012603341ba814d147a21f42e380d1019e2fd409c847f027613c22a4c3090ac61c3494f86ca86570da41b981ff0e7e1c1c3108a5524ed04ee35685d6812704bc1b983690276024c0ff8ace8127024c3a187ff0a9207841954549827604bc1b983690e0e15241048acf14aa0104644454982761cfc09789fe8a6f107c52a870686571cfc60683090ac604bc39a85cb0b8216e41b48361083e180430d870f0bf6152c17b89a48277059404987430f2e1cfc60683090e82302c04c82871675026633782c704f1025e2b1809582ae0472049c1570e82302c3af8093129e143416680f68127024c59d80950f3a0a2c6704095825e172c1ba8373012a240c07e80b8812b1d04605813b17ea13fc3eb87770e7e30342b18157025e1cd404b8343058604e406f80fd147a16142d881410132025461640978fe2024c59d8741181604ec5fa84ff012e1ea439f8c0d0612055c39a83570f3a1b2c34d813901be28f4192825b1701025e1a7824704862a24567874118161cd43ce80fd012e1b3a09dc09316761fc43d4873f181a0c240ab812f0e82302c39a85cb06ea0dcc07080e3147a04e4161832b06ae1e7407e80bf01722fac4818505048e090c3678a89159e025e2ec922281271ea43bb875f0e7e30341848157025e1d0460587350b960dd41b9866f058e04ec4a785370b3a13fc2848bf5174e152407080e3147a04e419583570282018405a8903012e171c1b78345048e024c5448141004e28f407091cc812f1d0460585370a122e9c27f8bf50b3a1d7c09d894f058e1ea43bb873f181a0c240ab812f0e6a318c07080e3147a04e419583570282091c04b8a89004e30b229bc74118160b1c39f8c0d0cde1cd43f886cf0ebe04ec4a787d70ed61cfc6068741181619bc29b8549971e338229bc5d90e82302c163873f181a19bc13683090ac6055c088812f0e6a172c2e085b906ea0dcc1b780fd0172240c01e8b5711de2e9c8a3846303ae16c40b280c904f221943cc84a90e8a1db440181190e1a14dc2a448ef8b96171c1f9838b01911dae2ec874118160b1c39f8c0d0cde0c242b1812f06e60dbc63191e101fa059461681d7034a) (q (ReplayFast.packedGroup 6 0x6c547809308ca092c39a85b906de0d840ea85d90ca6188c11a844d14d91336227873f0b960dcc1ba82cb016e24240ad8117072a171c2dc836f06c2040c0a889551486007400d8bad151e13341d08be314da019464b80cf248e2d62266c73f0e82303c28682cd171e0dbc1b08bfb01a2161467080f70eba20343e984cd0d2a1aec5db8cdb16b22ed415e444f8596045c39f8741181e0dd42e3836f0d9a040c4aa850d059a113a366c6cd176a1e0c3c4c3cf169d1e0e366876109c21d843a085ef032230fc3b38c55176e060a3b3c66113491d866228b8f18a61cfc2e385c118921d7e259849517dd1b365c78c530e7e1d04607809306e60dbc62585dd0d762a3c62a81d509d61e22227c0930e7e172c1b98375059602dc48484650496056c3a08c0f06c203c407d893f0eca1f7c3f6844f0bb2176c2ee8bc9175a2a3c3d48623046630cc39f87f2889f024c39f85cb06e60dd416580b71212119412581170e6a312c32a8b4f079e1fa2165c1650e7e1d0460780930026113c3ba86cd004a008c54789550bba0b2c3b381590a1a1e0c07d46cd889e045c1e885a50eea004c5c7873f0e82303c049873506e60d84484815b0d9a17745478027036625543b08d7f059a143407d893f19861d943f487df0fda1d7c32847618e7e113c3a08c0f01261b342ee8a8f004e25540d9890902b6045c1e885a50eea004c39a837306c21b1c36280fb127e1d943b087df0fea1fb43aa80a10fd2194431182350fe7086459147e9806e1cfc2e585c10c0249d421189c50f0f00f45e746cd8e7e24240ad844f0b4a1dd400981650e82303c04987350d9a188c32987e90fde1fac3d987630f0e1d9c3c5ca8f004e25541668bc28ecf0b2c0d646cd822e113c1ec837306c21b340d9823303151b366e08cbb0e7e0dcc1b086cd1add113e0098117072a1cfc3a08c0f01261cd41b98361175a11842ed8509078e1eec3ef87ed169e32ec2278909005a092c0d986531ade1d7e31186cd84362a22227cb4f0e7e2eb444183750b960dcc05a85050d9a113a282c1170e7e220c28283a68d9b16a41c7444f81261cfc3a08c0f0bb62e3c2e385c11b1a12cc2278bee8a0b045c5a780930e7e1d046078bad0bb6220c2708003129e336a227c73f11060e042d48bce865719848c241178e7e172c1b983750ece02dc48487410f161fcc19581170bd90cae1b983610e7e172c1ba8767016e24242dc844f046629b208bc73f0b960dcc1ba8767016e24243c587f30ebe1d0443e85ef0bb20dfc08b809308ca092c0ad8c0f0e6a171c2dc83690c46251c329818703fe1fa45ac8ad50fd60b0c19587f70ec61f4491c8bef0a0a1b343678695176e19c427a84ed167e033423980f7092e25542ae80bb138921f639f85cb06e60dd43b380b712121fcc3a0836f039a17ba3c5c73f0b960dcc1ba8767016e24242e383610f160fc45da8acf045a251a3c5c1170e7e172c1b983750ece02dc4848741181e024c5d685db169e32ec625809119091d7e39f85cb0ece1d042e383eb175a17b424041178e7e0dd42dc836116761cfc3af89c5006e024c2e5837306ea1d9c05b890908ca092c2e085b908922f8c0328117020e04146038b870a9632cc21686ed0c6e33023adc50d08ca092c0ad85db003a028c1e4875b0f661ef23afc73f11061e2c521875f00051e2e1ba92528ebf1cfc2e5837306ea1d9c05b8909012616e4024804b08922b543108bcf17c6181c3af47678e7e1d04607809300261d9c2ed85dd175a2a3c3ba8027004a255448482cd0a1a119449f873f01261d0460787670bb62eb42ee8a8f004a242401385cb0b8e17641f4877500261e2c0d98acf0c461ea601b809308ca1cfc3a08c0f12aa143416681590e6a03ec3b287df0fda194493a89c50f5200f456a8bcf02e20e2c43e478b806e024c39f8741181e1d9c2ed8bad0bba2a3c0128909004e172c2e385d907d20dd42e083690f16290243ed27501951e2e01b873f06e60da41c58bcf007e07fc56a47678e7e1d04607876710fa1d9c3c5873f138224240ad801316561f7c3b28741181e2ccc547802717862552599c19125292cae39f89c112121d9c3c585a50eea004c3a08c0f01261cd43c287ed0ca6188c567817b037e2a3c16581aa93831d9c009873f0e82303c1ba85cb06e602d40128023151e2554165873f16562f3c3a08c0f0a1a00dc4418003008601144e28ad50ac22702595c73f110616a602380028b4b004c39f8741181e024c1ba85cb06e616a42d2846508ba24245e780b5004a008c0298051006e2a3c4aa8ad5138a0b2c4e0c30516611e2e3b3877501261cfc39a85cb0b7232ec6cf8b330f16194c22b844917c51e2e009873f0fd21fac3c5895501fa2caa3c5c7630fee30646cf873f0e82303c39a85c70b720b3428686cd01f21a5426580cd13811dd6049873f0492092c547802512111d9e39f878b0ece1dd2599c73f0b9616e43118435089e2f8a567c5cb0b720dcc1b08ace8ecf2d3c39f8741181e1cd41668bad0a12004c3c580cd02b203e404984610ece1ecc3f083750b720d8459985b116722cee0a78a42967332ec0988d069667024c39f8bad08c2004c3a08c0f0a1203340ac82cd01f21d9c3d987bd079203c444183750b960dcc0158003016a011c2008bce8f171cfc5d6801306ea16e41b0815114862ccc4aa8b4f0f16) (ReplayFast.packedGroup 6 0x6cc5d6822f0bb614c459142cb822e1cfc3a08c0f01262a3c2f785dd089d0b1e0f78013003e018439f8741181e024c39a815b049602843ac87570fbe1fac3f687632552176c2ee878b175907be08b873f0e82303c04983750b96171c1b98369017224241638bcf059608140f783f3175a176c227cd8d080a3212165c73f179e2b5401f811083df176439f82c7179e172c1b98375017224240ad8117003e0184049873506d20d843008621255207fc93487ed176a1f7c11787591646270c20281ee858f172c3f281178e7e170400f87ff06d20dd40198125138a172c1b98741022e0b1c05c89090126055c03087350bb20f0c30092a90fda1f7c3ac89c300762b5401e8bcf0f12171c16585ef2472479c06443c38b9617041b98369040a107c04d4341842246f2165cb4f022d0b1e1f185ec822f045c3ff42bb82b60b1a08bc2bb003e018439f8741181e024c1ba85cb0b8e17041b48033024a27140ab81170bb617745d68a8f07e200940098775004e24244aa8465058f0b34286928b0141045e39f85c1003e00cc1b48375024a0dcc64282c70952032414381171a850b1e683873f0b8216e46d7854711f10aee1bf801f0e7e1d04607888301261cd41ba85c10b720da41ca82bb175a11842ed8509078630643db87b90fea1fac3ec87d122ce32146838125138a04542d88535180e151c23984a9092e2fba15dc3d106de0dcc39f8741181e024c16385dd151e075400f82bb11060dd42e0836922ce049439f837306de0da4143851b02f223bc15782050c32174413342c7803e0f4415d873f11060dd42e585c106e60da41439167017232144848125138a23bc3c342bb803e1cfc3a08c0f1106024c1b9836f06d2075c54785dd1a86459c642811783fe079c56a401f8e7e1d04607809306e60dbc08b82bb003e0b1c3c48cbb0bb617745d68a8f07a2075a163c01f022e2e3c39f8741181e0dd42e5837305960cac36682c7121202dc1ec8b4e858f007c15d8c1101261cd42ec82c7166a00dc30089c314c24aa2165c01f195a2e3c661873f0b8e17043af8cb6858f007c62e873f06ea172c2e08369024a271401e841b179d040e0ff841b0c41007e1ba85b906c2053c08b801f058e0f641ba873f0b960dcc05b890906c2290c0318b23045a1cfc521801f022e172c1b98375058e0f6405b890900ca2f8c1d0836f0b8e0b2c08180ef00c62c8c0c3929485971cfc2e5837306ea045c00f82c707b202dc48483cf0576171c2dc836f06c22554165876100362a3c0e6845f068205442788a430efa018c5ac818716450d0615d836f06e6045c00f82c707b21cfc4aa85cb06ea02dc48483cf05961d8400d8a8f039a16e41b082af029e039a165c73f12aa045c1ba85b906c20b2c270814f01d10b2e39f85cb06e60dd408b801f058e0f6405b89090b720dbc1b081511486018c0328b2317c60e845fd876701a21df461b8b5900360af40c38a8e858f007c15d81170e7e1d04607809306ea16e41b9836f06c20b1c2ee8a8f03ae0094013890912aa0b2c0a88a4300c601945918be322920e841a042cb81260aec1b9836f03ae045c1e8873f004a24243ba85a500261d04607802712aa1434166893f0fd21cd40ad80fb0eca1f7c3f686510c46073c441836100060b2c8a48a6d07424a3a165c233031d0b1e00f82bb0e7e0dd42e3837306de350c16389550596312c08181d7089e2d24547444f85761cfc1b9836f055e06340eb82c710c90b2e39f83750b720d8407e815119b62bec52142c78596004c16342cb85761cfc3a08c0f01260dd42e5837306de02dc0eb8952858f0aec6a1811718960f440078d8c803f045c1ca873f0e82303c0498bad08c2176c284801f078e1ee43f58763169e30641638955059a03ea163c73f058e2cfc0498741181e2eb42ed801f169e306462584610a12045c1ca83c70f6e1fd43ec873506ea16e41b080fd017e02ec0a88cdb17de271452181370aba16c2163c01f01261cfc3a08c0f175a176c5a78c4b057630645c78dc31a8611842848117072a0f1c3dc87eb0ec61eec3ef87af11061cd41ba85cb0b720dcc1b082c704e203ec4aa80fd0006054466d894f148604d405a83570496242200fc73f175a0aec3a083750b960dcc1b78013016e242400f8a8f0bda075a15dc73f0e82303c04983750b9617042dc8373059602dc484844f05762eb45a785db197602446428505120636ba15dc44f022e13341e782bb001232b215dc4cd022e0f3c15d873f1106000c22785cb06e60dd416580b712120d84048858513622cb45214585801231e2266c2bb0b0a1cfc4418003089e172c1b98375059602dc4848741181e024c2e3836f07e60754547817702ea177405f8cbb072602440268c848577172c1ba82cb022e171c2dc8361176a0fcc3c183a1029e2ed42c2873f11061334001844f0b960dcc1ba82cb016e24245c78741181e024c52180ef05761b3404880631646061c547817702ea177405f8c85009a0e4a3c1cbb5022e1614266873f0b960dcc1ba82cb016e24245c78741181e220c5f183a901c213ac52180650d9b330c65d86bb1989161639f8883099a000c22785cb06e60dd416580b71212045c4aa801d00362eb45478585251e0e8453681872535161639f85cb06e60dd416580b71212056c26680cd0e82303c28682cd01ee1d943ef87ed089e))) (q (ReplayFast.packedGroup 6 0x272385c7390e15028e0ad80a2813f056c04f464f8e7a193a32ac73d0ca903ee0ac80fa81ef056407b40f582b203d207cc15901f11c3639c870c8e231ce438847098e721c22387c7390e1d194639e86508f2b1ecc3ca47738f661dca3e3c7df0f8d1eee3ef87ba8ef71f7c3bd40118fd600423e0c7eb0f811e463f587908f9f1fd43e7479f8fea1e7a3d1c8010f4516c63f085b08faf1f6c2d847d58fb216c23d7c7d70b611eb63ea85b086af1ebc1ab47478f5a0d5a008c74700212e861bc9166827f055409f40a182b602820a0c1550281141639f85048eb3058c3ac459f82c6167a0f7c30303dd270e0ad89c2973f1cf49544b9d82be498a5cdc15d24c12e6616b925e972f11b49194a5d8fa2297205cc163017102de0b180b6871f0de41c740b582c602d2092c15f024905460ae8150829b05740a6448786fa121a242c37d0909120e1be8482972b1cf48a5438d86f20e321d3c37b074d0e961bd83a489130df4244448b86fa122a38ec73f0e391b5e3a086d68dab1d0436a46d38e821b4a368c7410da1053e0ae814e8e371cfc38d47198e7e1c6238bc73f0e2d23ce1bc88f297270c649084b8f8bfa18ea5c3c3fb07ee11d433c880c8f5706ac1ab87ab0f031fd43c04b858df61bda406c407101926b6212863a901b0ff41ff8403101a1ec61ab85b124321ec2406cd61135a35ea405c5230a5e1be439882e31016077440681eb0f4f1e9c1ab4b8186ae1ecc3d84b718066029402d44518bfa18e2225cffd07530dec22183a8846f11442db844a846308c41ae823696df17042e58419197e32b42018782943f21a450f4b5d8fc61e3e406878e96b3100c6c346b59af236cc29c86b5096a11f235ac7410d6a0a4c2f78b578322060a59fc7410b8e16e459f4b538e82024c5f085db17292d360cc8d5c96931c7c37241118e7e0442471c8e312a6253e39f894e9687132c1cf4b3f8cc645643584b3d825201c259dcda70c82368a532ca65167617842ee8b9096771d045ed85df17252c263368b0895df1d045268b030bba2c0253bc09317c2177453b4a7b94f6375a45fc06700d222fa525c741149529963a08a6494af1d045778a56966b36b459a8de294cf299c6c04acf85c646aa556c36906c22b7417b4a51886610bc6d34a4b955a2b3c52885db14952ce639f8b010c0a2c123a7c2130e9d299e6b584c31ad927163a089c514cd2cd62618dba94f7369c2618db2938b1d0453d91a31389299e53d8b9d0bba299a599cb790bba2962541c741012630142ee8a82965b378c35d8dde965717042dc854a934b26944a9873f0272269436e8b50961f1cfc0498bff0dba2dda586c6fd0dc52bfe39f8ba117321b6c5cf4afd9a0e2bee29f83fa955b1d045564aef8bba2d72575cbe11606189c5ed4a4194822bf256fc74101262fe42ed8ba095b7109456ac20b0c7926c63a0873f136129ee53d91a317352b3e2ee85df15dd2ab658c8a4f0bc22bb2549c4c308f92a2639f8b07160a29d636d83fa94cb29cc53a85db14c92a1e10a8d8294fb1c7c31947578e821d5a536c74116062c042ed8aea94832f543138bd08eaf1d5c52086990d2e2b6a520c7410eae04e434d8b0e938b176c53e49c19bba36dc58e8d969363302454385e11749269639f813916821b6c5a149538dc21b7c00f494f91c62f6436e8bd6920749ac60148f99b9610b46d148ef8e3e1fca472d2650c35238e39f8b6d16e21b6c5b7487d8e7e1c1c5b486db16c51fde2018cf88fe7007c58b86df15d11e2e54a862515251d1663881ed1ae90dd61b9806106c208cc2e085b906d20bdc2a5874506ea2b8c5b682190f710dd62e085b90a960dd4030925308661ee4504806915c91d162e085b90a960dd403092530e7e1edc10c84330f162c1c5828aff0dba1d121e1c5c106d20dd409283c30b96107c39f85b906c20bdc2a588ef0fee1fcc3f488e513262d944718b688fd31fa429f87d28fe71cfc3f947f791de172c2e0841f0e7e076443e8af90dba1fda477c5c10b72152c39f88ef0fd21f4c29f87e491df17042dc854b0b96107c3ff87f690fb1fa417787d290cb32342048dca8fff2a8c3708aae8fef17042dc854b0b96107c6498d1f1ba6456c0f68aa3021627523f9cb77132e2dec47188e68fd31bac68547e5954a1b7456447d3992610246e947d18c5618a404947b99a2614fc6ed47b79a260bbc6ed47a99af206cc628478b9452289431389e88f0f2f045de8605155d1e0e383873f175e1df63128aad0c0a2eca3bac9b10e7e2c045128bdd00c623d40238045175e182455c4767882e18623b2caeb172a189c5c8476182ae0b2407d475f803a090c01d893e8cfb19f42eb475984aa02d23abcadf230e2c321f7c2ab04d60ce407343ed87da17141f7465388da159c2e743918ba60e422d2c73d0ca5167e23880b48b0b08fc32845058d1215bc38c44cd8e7e0b6c34286d2889f0c24387440d8bf218fa1c9c38108b61032165c15508a601a42d88c1f02810b1e30b8392823b055c182803b023907be39c855b0ce61c4208bc65b06fa12ac2444041859a14342d8859f01ed007e020801f00661ffa020c5c10b96045c20d80408223197c37840418e7e0dd42e0837306d22f3c0f7820515aa04440208125138907be049873f179e11740f78741181e0dcc1b483610c0218840ff9269058e242416580250392) (q (ReplayFast.packedGroup 6 0x6867fe8cfd19f606640f4919302de076c0d081dc97db12d42fe83a724b609241d5842507f60fdc29d847517da401c003917aa4674a9c95492bd098648ca954d2a70bfa4aec3338bcd256e4aa295fd24324494aee33384c3210207a40ed92b704263bec5d08f7aa54f4a9c95d925b096a4af65e69023001e400295dc42508860fdc2019073254a3db2953c5fd0cce4adc9538bcd25514ade0f68409170a4abe29183f8a553400475f81e903b6084c5d08f3ea54f12d492d842508860fec29d90011e7e4a960f492a38426076a950c3af07394a7e351869f0e6e0cb46088730a5370294016529781fa00ba5c2c1dd0c220b8c5c2528f8a764a361fc928b88f64a161fe9281891a4ab293ac3fd24d7490c956526983c2497c931c19102e9498614981910319497e1fe8607071e0eac2f351c7855e471a92ec5fd24b30de48ce5257855e099a929c1b302e5494635d8678a49710bc1fb5247a3820e3a921c48d08f148e61798268a46743ac81892278806488e29d83f8a43317f437c52158bfa48461bd919ca41f14840635207851e05e28f8c4652379478617181dca3b708848d1c1af03152fae20a92ac8f9712bc95643bb87762fac3e591a323874214261915ca3830eac1ce51a38f96463e8ae84b524b610941fd91878a7640128aecbcd20091f2e36c81e9237207740ed820b064645748c3818f05261a9435186bb0d82003c23c87cb08f9461e10584c3098e30dc7f4515d831e062c149819102de003c17c915d0d4a1a8c23c847d0d761b043e5c52f0a4a126c39891fd0f95457625a84b909820e9c92d83ab084a17a42f383fb0d86192c324853b0a4a34343d84beba1322fac88f84c3179a41225f5c00f000e44047439049174f0f4486c4b8f9c2a00247de4a558986131c7df43bba2ba45642fe8a55179a2e3c8a781e303d618e4105822903be2e9c1498321031a06448c386bb0d821b0c8038f351ffa09248d3873b0a5e14948c78beb0bce0ebc1dd8d310f612fae39d8beaa31f41bc6948f490f6210bc1d98398a30f1794303918597be18da5d3c2e30d4a1a8c19386bb08fa14bc5d34b8fa2ba29545e691590bfa453c31c820b03be0b8c6aa86bb200e19641248ffb08062e3c1fc4d558d460a4c0c681910bd217941d58607181b2f7c1d24beb8c921ec40aa815b00d632725d3c6d90d4a1a8c5d387370e621b0c32c88171aa62e0252ad1590986131c52a8fbf17d6082c5fdcbfb03bd2fae8ac84c314aa131c61b8fbe94ab12d48ac85fd06f60e9c92d83ab084a10ec21f83fb07ee11d48a781e10c0e18242f186bb0d2e29545f58c0d0a2e15bc33e8d550b9d45ee12483d11c6d45768ac90010a762f341fd84b50986109492d9080a2b70a4c0c7515983d2453e0ed820b08a1452e5e6914987f6451e25a8bf8a1b314ec6e1d1a9074936761e8838c9ae706440c54d718452062a6b4c1db07ee356610589ac9a2f082c0ed4cf9884a0e92671c1db0c77082c31d4ce1891a0e3261bc2af031d2fee1718bef8cce0abc1354bc983b620360c8820b031509261bc923c834720340d1824917912eb635d86a2849343642fe8d711ae612d426184b9098242f41bd923d24b60e9c86d842507561aec2f485e307f60fdc22e82490a4a2eb20d1c80d03462fbc80b853b07f211ec1fe8403091a4ab48584bef8bfa2fbc3338c3717f611e263cc30d04092fee5e6848d17f6406435d86a30526471a5fdc2890d221bec5fd861098bb125423c4c37979a100c8068c1f86f2175a5f7c4c3183e403c29d8bee985b0cbc1654c1f896a17f41bd923d074e496c1d5842507f60fdc29d847517da406260bc0fd018930463ee881498170eac1d24bfb83c205e25fcc42524b52fd60f684090c212fbe1fc847b07fa100c24692ad21512fb635d86750c06178a0d1c1a31ff214ec5e683fb096a130c212925b20bd2f962048be3a4b62f7e21283f6901b20345e6901297ab0fdc5e1c3ab170f0ff41c7480d896a130c85d925b084a2f5c80947a588120fda0d1c1a3179212d426190bd24b610945e183fa834707a40d1880d03b9068619482bf05f21e9417886bb0f421e9c0d0823f0bc91e9617c82f125021e92406c2e310170a4c8f641a383d2076c1058bd503462f3422890168f2f148c8d441a383d2077417184c3098e08ec0d18fd30cce09a4136816f001e001c0c890b10f2e395a11dcd6b1ad23f34333826b04d20aac151826d02de002c00381911db6394414180fd06ee02bc01441a38bfa130425c81e903b60774191820b23721b641bd8bdf02de08ec0d18667101a18ec3508b87084a0d3440583fa901b20342ee82ff0c192f7e171826d17b3199c1344bd78a760fea5eac45121a52f3e1368268979b14ec23e4bc988fa2f0e29d9014976f10bc1cf4bad8ca22d143eb4ba788fa2e3e29186f88f2f03f43cb480da372177435d86c1101a183a5c3c37b171e10945c34b2586fa45ea29bc2490a6d1e36122878c9003055c92c47f5848a49423afc4630ebd152639c85488083056402047eb85a2490a3f0c37d244d1f7e0ab91c08ec3141c3b045858e7a1612163c379058d0e4e2ac8392889f1ce422746818e7a1a023edc157164904f609e801e8fb30b5c8ed47b38e82470a367c73b0d9d046e0ab811a8233055c08c472f8e6e1cba398c7370e611cae39b872a8e5b1cdc396409d82b6) (ReplayFast.packedGroup 6 0x49ac0f481db25ba07a40ee81db0416062c0c8816f05f2131c25c84c300160b8c3d0837f042e46e4970840707fe20048c3853b021a0b2c1fd5187a06233ec11d47a18416062c0c7819105261e8425a8be58d4a11f43138b5d8a461bcc37d860c8f43001c92d83a7084a0eac1e883fb0a7638c4394c6410bcd06860f4819b077606840ed820b22b2062c0df800f0deb001c733445784420c8e0dc818a8347496c1d3842507b20fec29d92588343066c1dd85d903d21b640d081a3179a0fdc0ed81dd0c1e1844191823f08ae4b8a0d1c1e9096a130c2638ce303463fa40ed86c3841630da0d1c1e90bfa35a20d0c19b07760ff493583fd096a130c671925d255a123481a819d8a7611ea0cdc19b033a068c36186d903421bd410a8729179a0fe41fb81db03be148c0f181eb05c6350439e86250d4a0a5c14a82f10f4233a43d34729896a2f8c969419b834606840ce86c30dea2f942018d291a5a085425a84c309721304837823b20e60e9c1ec819b1c7d1bd683b8403230e0fe2361c1e903ba0b8c36183f90c22148c37a46c383d2068c0ed82150426082c003819d034210242018ef11ee2399c01980a5011610941fd853b204d068e0ce81a320ba100c39442418c1e182c0f5870c834706740d081e90346076c96e8403048242a421684c3258d09060f48403237209045e6900c84830e542018d6125c212d425c823b215a0e9c1ec92c88347003c858419d8342068c361824116ba06745f292d387ee10b4960419d96ba130c0ce92c0a59b19041fc81df0c16470e29182e30de906762618d351a62130425c821506fe0ff411d908111e639040cdc1810336076c0f5819ca2bb0f44912511f87960e925aecb5d042a2f340ef82e317ca0fdc1fc84250a46350432090011a9f0f3c1d24d418c161bd637d86f38dea17443794be5842a076c30392cd0c612d7625a821503b6078c0f58ce3098212e45ae873d0c82190c3038d4125a60fe25aec62f0d3a0612120c6c323860904361915c84831b0c6a58d4f096a12e42608be51da62e848028f530a76084c8d583f9030206140ed82e5080e0ffc12087c48d871b640f481db03ba0854108820d0d86001c88f8bcd16ba2f342ec92df073a0e7c1d58455170e183c30892e38b4a0bfc3f187a105e14b7e73983e3257d447e0f480070d86076c10a84c3223e39cc47983fd07f214ec81a511f83d2076c10a911f25a3199c67e46c38d862f345ae8d25879e34861d28425170e0fda5aec1e903b608543338cfd20911b0e0f481db042a084c25a8ce30cce33f47c98ba100163c520d3c21903b5068e0d081a3034e417c2618bcd1ff1069e0d081a320ce2d741ca837f034e4b4483141a78342419c9708d251a42190436192df078a08ec0f181eb07ee0fe42148525034d4b86297843107f54b7e36085e30a0611e25aec3951a4a34841bf84b50972130467190630e5208ee32083c50d86078c0f5823a8e530fe429d8ff88477101c11d46c3842e1ca431743c58c8207740ed860d0c1e0c8c107855f05fe08ee1ff81a78f621f5c36185f70bc617940d383c4834708ec0f492e103ba076c19181a30bb24b7c85f847d25c60fdc307924b084e08fc2d28b5d04394b8e5c383f507560e620d1c1e903b618040d192dd0c02068c5e683fd08f212341c683ab201e10b41cc52e184764b84968c3cf25a14b860f481db0c02068c96fd27525bb0fdc314860e8477131c26192dd03d20774171823aa5bb12d492d83a7084a0f441fd853b25b3001c71452d38a4a1f140c2444b853206120d0c1a124ba112c0ef82e32553202c0c251818ef60d5a225c5fd22b2112c0f691810426082c954839d073e2f342128ffb1e6a3ad41d8918d014a389a954c5fd22b2112c0f69181179a48547fe51818426082c25a84c325b23b2c8378f4b00664b54969842523023902225d1592552112a96dc52307f54aa626192a8889745642fe844b255317f45e692a91ad1112e25a84b90982112c95192d9a4b6109422192d51e914b5e1098184a5a7130c6988d35098212e425a844b03c607ac960819d880e0ffc3e28185030608440ce87b08f8b0a5c14a87b0889734c469a862303b635a4109840707fe3d2c3d687c508720fec29d844aa4b3001c71551c1800e380a671c3cf074d068692c81a119c6417c8e0905d248711e41c2839ca383068492c8ce320be470495f4ce38bfa07a49218ce3258f4b541cf90a8a4874b1c0f485fd2486338e2128ce2a59b0fd423e52c7979a0eac1ce900e834349640d092cd258e0e9421292d525a6417296ac40307ed4b4e96392d1874a4b3e2129242a58f0f641e792c6a59b2f340078479091a4b34912900ca59b0f641e792c4a597144c369524387ee0ff4921838ca4b306842fe84c32596417c007925921514b2e25a83a707b20f3c964d2c5258f38f4004905ca58b003c95dc0071c9d068631186010342068a919c3ab091a48925f6c1970301068636c8667246633f45f692bb179a48540d092a11ff54b0e1bd85d6a57712d426192bb20de100c960c3f9257b14ec7fe52bba4b610941fd83f70a764aa62018ffa97db199c67e85fd256e2fb45e686670492401c75a86bb0d460a4c5d0826b159e3cd25f6c66719fa17f495b84c317da3b2c5d08f4b254f084c8d5818522f70b8c8bf4cfd833207a48c9816f03ba0a4c13682e304c9))))) (q (q (q (ReplayFast.packedGroup 6 0x390a971cce104824b8c976907720de4b94764837d0a5e4bbe8b38f48a5db0904670925d210a470e2978f5317423b4c0f6840917ea07748e183f8a5d70b8c29186f2a5d312241c6852323114b9e2fe9194a5c7090408692e320e14b962fe81ed081235a2971c241021a497484852df821601c295bcce104820434830906720be19942fe92df20ba100c96a842f1e8e0fe495b85231d8e12245c28033091a07841c48009075638f4052802b017a015a96fc5fd021a4b7c83052e1896a0e7296fc665183d3386120810d19c2100c96a842507f2148c8a790910cca302c935514fa5aa10948d04ce1a29e090467052d1894e489284cc3a30f2f1e5c0cd4ce199c2388c83b92df074a499c1e783d11f8a42649688e48a5bf35446a6842507ee0ff491752d38c760612968c299033e060a670c10d20e2043484885fd230a0ff43d0810d08123b341fe90910bfa423412490930d764b4430386090bc619d41d58ce0a5a3076c1098ba11e99453e120810d20c2419c332914f20ba4b3e20192d5084a0e941fc83ab0a4649ae1c4848d0911461e2528488a29f04348308d271a4619942fe918720c64adc763914f24d60fdc21283a524b60f341e584d90b9e12845f5526b9a46349c1fe860724d60eac2f186bb078a41a2935c3a5087e0e341d284a1093a10ec2e7522f8cca12a42438489071a133c1e5915aa30f0f3c91283a50942127421d922e8483003c1204e578a4646da297c42f234e49ac1cf448f89524892120c10d0a5e090424781e90d2a395c0ed820b0426002c8c391590dea3bc47b890ef230610941cf83fb24d712d4291819aa383109431e51878cca462c1fe83f90a4612241c5849d094e17c42f6913385be1b4a72bc10d0a5e090424781e90bee453c8584d8983d2076c105852322664b122fbc6650af312a4292c4890a4613f61fc83fd2559123e2ec81e903b646e4105848f21f614946c490e90bfa001c6b48e610016101c1ff8eeb230610941fd839f073613f42bc83c90bee1f5a247c1e903b6082c92e90cb000e084c73f8f8900160f8c7858b8717be460a120c52f0482199472b800722b2123c8c385230a82150c1fc8add07fa12a41c68487075612d4288839d1b4a39cc1ee85cea30f19948db517fa2fe1a92405c19b096a202a72bc2410cca14bc0f481db0416456485f848f000e395c25484890a460fe41fd91a7081210947b191831dc1456e2a085430b9d44ce1fd91a7084a460c7ad4cfd86e20d9c0af81630402017a120c52f021a090487b92d1215509060f4810d03b609042fe83792266084c3338cfd1f0a4adc8b38f06a26742e40f481db0bfa35a41fe838f04160eac4d6839a8a5f07a4086852f22b244cc3328d2521621bd41ec83a5084a07740ed83fb07ee0b8c109852308123dc4778916b0df144ce69290faa13735946b185cf0cca1bdc2b784889c4719946aac5fd25851e861e7838e8a5f14bc8ac824109c2199424787a11aaa36161e883a5084a0fdc6abc3fd0f3935560038e231d0e33b614c91928f43001c72b83d1074a10943d0480b90161a925f2c0071ca51e861fb83fd09520e32297c1e9021a496c1d384690f42338c29747a1a4b610941fd852322b20904332848f0952120a120c667048114be1eb83d90dea07740ed82e30bfa10fc22185250cca14bc6b18d650b9e1504241856f0ded14be10991c08a4b42ac1098f6a891f42c467e9100878b129c95643bb8cca175a120c10d219633f4899419b8cca122a086c3c50f422f945e6810d0336090496a8425085a3ff41d283ab101a002480083d91c4d09061e287a117ca2f34086819b0db20eec2ec92d50346078c1fc852f0a4a11e42478495200a33a467690070bfa48f41bd8ffd084e1ebc3eb929d168a169412043c5878a04343d08bcd1ff506f60de82a703192f963d08bcd078a100c0868ffa8f431e84261810d25821e845f1c4b517c51e8608683c50986100c83784b524b610945eb8ffa878b2f943d083c5097310b41fb43c59aaa2f3408684b9078a3ff26aacbe5021a12e41e284c325812f9693a83fd021a12e41e284c3255a3ff4246819c897304341bf87a117ca12e46aa8bcd033640041fb92cd0c56082c8ad86a49aab04341bf87a117ca12e40cd8b5d0c0e2f3480083fd08f211f424683f50c62082c0c581910e5213061d5838c8973130c25c84c1210234c469a823b25812f965f28d55179a066c3d0810d07ee10941d283ab2002203632092cd101a179a6aacbe524e9354e35d8d5496bb076c0ee820b05c6063c14986a50c56189c5ae83fa97cb12d492d842507ee066c25a83a70756496c21287a1021a2f9430383fb0c5a14ec34b85e320012f9625a83a70756496c21281db07f6082c29d818b200206443944801a136354c6ab823a8f431e840868bcd24ba40123d0c19b021a0eec1e284c324ba42121e2c3cf19c60e9425a92ce83470fe40ee91c30c2106862fe8248821b066c0f481a103b6077417192dd021a100c1e287a105c612d426184c703462fbc7eb43c583d2076c08681dd05c60f143d0c20b031e0a4c5f243c583d2076c96e8403041646e497084b5098612e43d08d85078a43aa3d0c40324b60e9c0c58425075606441fd87290a76408a086c1e903b64b7420483fd04320434479926b096a130c67180071c0a0b2e5d08dee821b07a40ed92dd07fa) (q (ReplayFast.packedGroup 6 0x148c6988d3520de350431286650336122425a848d0d4a1a7c1c48321058614240048b810f7a0f1a405c4030c0e45d483746c18c5a09042508b5d0416086436083f725ba109421681ed1e963b2c837918300123902360c2410c5a12840868b5d08064bdc837462d848212845ae862d03b607b4360880187ee181c318462d848212845ae821910020fdc96e842d03da18b2400c40904820864250810d16ba20045d092f71d95200697b8f4a8d8310b4219862d9e962e8476544a189421b04086866516ba09040ef82e30c5a0fdc1fc84250a46496c6a084b50c4a45fa316c1db03da0df420186071d9218c421992ee89431284105818f0526090461f824104321b04086837d16ba102420192ef1d9108ee20183950c821ca42f283ab0a120e9411d84250e4e18b2360cb5d048220340ed81ed0d820fdc96684250866353c40546c1848220340ed81ed06fe12841ca810d16ba0ff43038631084a10c42198d4f074a496c1d584b51016178c6a986c1078a2002406c2410942082c0c78293101a30fe1fb8c3d884a18ac5ead25b179f12d4352480d8d2a043425082410416062c0c7819104320dfc1ca866516ba102440685d90c821ca42f283ab0a121aec1d2842507f618b429187270912129c400480d8cca202c1e78ce31a9e4ba423f86650912066c24e84a7074245642f6880b9e9e2e8476744a1821a2d7412084a1101a0fdc1fc8523179e077c1718d410c4a202a5e7c3f708661094105821525ba3d1c82e81ed1d8e460c0048e3c901b1284120810d16ba100c82e8d2b1a5e08540ed86070c621094218880d20e64bc42258fbc901b100c6948d2d072a30f2250c24116ba2f3c0ef82e309420fdc96684251a9e4aa483144a184822f3c0ed81ed0c0e18c4317842508621cdc4068d4f07fa04345ae860117aa3b3c5ae8601021a0ff45ea8c6f18d231ac1bf8241072a08ec27c911f09412f561d28cfd079a0f2c56e84a1a5c6128495b480d84822f3c0ed86070c6210cc5ae880d1e8d2f3e120810d0cca2d74105821504323d1c6938d23101a0fdc1fc92dd084a148c0f684891d8e128424e918d01524ada406c409075b2e84763410d96ba0904086880d20fe10b496a83ad20e120365ae810d179e41841208bd520e2100c96a8425074a33841d5880d21192f561208b5d021a0e5469c8d3d06fe2f54692908d0c824b343188425086230f61d2823b07561b042f14bd586fe09045ae810d179e41841ca8d391a7a082c0c5818f03220a4c5ea84b50d461a94315872707ee349484686c104752f5667183a7211a0eac3944bcf848208545ae810d179e41c420192d5259a1094670908c979f2d740868241042a076c692908d259a497c1fe819f0f3a390a5aec24117aa2d745e74be5a3f606225e7cbe50cca07a45e74be597ca07a40ed92dd0806102410a8ed921523624216819b096a4b1a5f2c1e903b64b7420184090432085410581dd05c630f43328f5b1db22f948568d651ac64aec1ec918322d6426421e8441099e456c84d4be583d21904003860d1c9e1bec61f4b5d97aa09045f281e903b635a43328b5d096a4be625484869ad307a496e8409043208546b492f7885a0fec291819b238712d48a94d699eba2e8476d4c3fa30645ac21292db0ded2f965ea824103d2076c96e83fd042a2f9461ecb5d0f2f12d43cb925a97cb001c25486650912121c8ae838d0a82133c61f8c3d07964ada5eac24103d2076c96e84030812086410a81dd05c604345ea90ab1ed63bac019922121d210b45a18bef1fb12f5612081e903b64b742048219021a2f545f28d4d885a0eb25f2cf7917423be25eac24103d2076c96e83fd042a082c0868bd516ba062c25a8191000e338c1d383ab07a21ca473d4bd58f3a2f92120c2411ad235348428bd525ee470c83b52f786fa4b542178f5325eb003400180331da54b3e1f19224a38709046b48d4d210a470c5ea4d4d9ad209045ea8665259e41dc6a88d4d0952199424492e30a460f2c6e152f189c2499c1d3846925e14bce10581dea5e30e9c0cd83d722b54b8e3328489090e133c8ad52d38876447a95bd15b0b9e13640cd424183d22f543328241179f07740ed82e30416062c0c88bcf02dd49ae18b871ca2b30b54369514f88760f4c1d24d69a5ce2f560868bd52122043492e914f20e133861d283d925d92f568ac8bd51943003c87d4bd5a2b207a40ed8007041639fc6c28bd5222931b621783ac97ab002c1d68f0b084a10bc8c18f88970b003c87b47c985261a8225ec5fd183d11561e883a6875b2f541cd4241a56e0904971840325aa0fe42128523097a199422a842f075a49ac7a983ab076239240068ed3014a460c016820b0f8b06440c043ada56e4b8c96a8455085e109c25e866508060fe4291857b084a09042fe92e5170a078c0f58d69052a0a5c1d6837d0a46100c0cd84b5073a0ebc3e48003006631a46368eb50a561f123e4cca1193a1ec48de85550c15115625e8665256e4b8c20183f90a464b542bd842519c2090484285fd170a078c0f58d691a6a34c41498297052a2e043e4826b09120b8c24691ab0712115421c4d698bfa4b4a25ed2e3256e3384120810d212241fc2fe92e51d9a0eb496a84271a7234f420183f90af635a497881e303d61f142958ffe875b0eb425e839ca5e310bc7a68425030a082c8c192ed8012) (ReplayFast.packedGroup 6 0x299e219842d1965295e10c82151949253e1db8a891b5925163a085ef0bda172c2e383eb0392040a3b3c741027a17bc0c892a9027a1d042f685ef0ece1ea42e592b50b72111c8c18d6b085a329410c8a89260e360a3d4c73f0b96171c1b9836f07d6073420b81fb0c411d9e09e85cb256a16e4223873f143e105c30c92ad0bf62e843b38cb31b5a10cc10c8a888ecf172c2dc8447085a1a062dc836906c24bf417b88e30b030dd4663413da56a04f42c085cb0b72111c34087a919821cfc1ba80350bf61d9a3d4d2b5027a37046d385810b9616e422387410e7e1cd42e0836900c22e8409289450026299c53b8025004e295c3d48add155a376c3dc87b70a96253c4cb8b7916f624f4473842b084e158c286930094ef1d042e085b9031635e456e8aad0f721edc2a58b3316ed29a61fe862094cf4ad45338d79031606cc52b4a678e8217042dc8add155a1ee43db854b16ee2de42ed8b5a94af3234520c00b1aa1251695a813d1b82369c2e585b9088e171c1b9836f06c20fc462880b9077202340a68945186e07524a2cdc1031635e49828add155a29a43db8a5691ef2d144094681a3a2160209ec13d0fa210b495a85c10b720da41b08cff260e49bc2a582f70a7e0bbc572413d8b96171c95a85b9088e04f43b283f10b020de439f837306d21a0447b85fb0c32186c20b81ff0bae199432f84ed1482085484c8a6691ef1a0410a85cb256a16e42238a5d0b8e04f43b283f10e8223dc0c585311b0629d453b48f78432083c2e592b50b72111c52e8013004a009c5718a750e82024c5f088f7128a119415d4aed954203ea571c2150432004c1b9836917b6331c6c18627230606cc64981ff1abe079c55e46818b96171c95a85b9088e04f43b283f100261d0439f8735160e2c045828b030d022bbc3238025004e237c49c815b059a14349838a6d15c60bfc19392b906ad29b61b4836105ed1a062e592b50b72111c340413d8b964ad42dc844707564c5c216813d14da1a0654493071b9104f698b842d0b020dfc2e592b50b72111c52e8aed0a62062c09e809317a24c6209ec6010e821184313868117c21fb428487bb0792004c09e53199b92024c38f845f1b892bb62e592b50b72111c52e9317085a0eac2c08aed07722d4c3138bd114ea2f6e1b9836918b2086410a8cc71b06460c0d98c9303fe357c0f38ab897a31d045ed83790e7e171c2dc85fb0c32186c12485d7082e199432f91e709da2cbc5e8866f0d2e377298bc3ab0b020de42e592b50b72111c3a08d9f262e29b45a983b70c4e2f6c98c85fb0492175c6d4865f0d7636aa98ccdad0e3e117c6d553178e7e1f4458c85db01262c6c9838dad26231b740ef53078e7e17ec4724b198fa21d0458c8625164148f62fd923c8b034c442e385cb07d24ad42dc84470eca120439f930707fa18840f09319085a16046c684052616460c98e81da8b03171c2e583e9256a16e422393110eca12045768a6d0b024c5c98e53198b8e172c1f492b50b72111c98887650902367c6c3931914da1014219930b230632ca983c5c70b960fa495a85b9088e4c443b284810e7e4c1c98a85fb2636460c472931d8b8e172c1f492b50b72111c98887650b82086498c8ca9075e32ea98dc5cb0e7e170420d8618a62b36b46cc83af1b914c1e2e385cb07d24ad42dc844726221d9424085c1262a4c1c98c8a89086632cc8c1841b0e0e2bde3128af6a633171c2e583e9256a16e422393111b3e2bb43b2848104321604659931783664c5a983c5c70b960fa495a85b9088e4c443b28481085a0ebc5448531260e08640d98cbb262f460c08153158972361a988d2b51b264c446a8800d24fa3232989c73f07fa101431081fb19194c4695a930f801e364a081c73f0b9617041b9836902054c360c58d788f174c243c58a98a6170dcc1b7836906c2321463f83af246d4c263e88ab90c4e2af2983c18b0b012bb652587d114c91d963b287d115da1894578530598a237040cf8d789a87349c6a18d51042a292a981c2d50da94c060ad87d70faa481455080a1069e03ea97fc571061e049297ec5650a954bee18c82049357287408289aaa5ef08c4119824f03194bbe19f814ea5d30f349124cad8c82183a654cca9195a173a963c6bb0bc94aee1d585f0a2bf457c1344c3d8d721a8a11dc20b031e062c1498191187a08ec1fb52b79d7e459c79f4cd999b633641bb52a9842a0602935c70d253a48c2931c43324bf0864400c80103b548e60da818ca3ff084c3e2518d8bd61a3a8bfc299030545d625a848d090d19ee956848d0cf5426e0f09262a13306cc0c550738bfa0eea831c313049a0dda767c1b302e919de37d86769a0710bc96a4c838df21bc42b4926a9903320c64083769a03340c68083769b1317f46b4c2270c71350635d85e88cef1aec33b47c58f8a35026b1c1db07ee07842128179074a0b5c6a9c3d103a9350693281749a7b07b40ed4d358812100c76c42818cce0a0491c4d2d84da05da691c287039205da67ec425230533860868c3f8cce18b6143862c96bb0a4c0c1480d83c20772405c0fd00551ef6261839c8dcf06d40c546c1a3fe1cc2316c17904d207848f044a18512099a214c4b524b50b0e373869084830eac25a83a683d712d41cf410d894204345ae82410c5a1b040ed81df03c607ac171880b259a0fdc1fc842d0852))) (q (ReplayFast.packedGroup 6 0x1b6c5bf862715cd10c639f8b0f0c4e10c457247a983c229a21dbc6d906c20da417b83b68eaf4a743d746bd839a4a521dbc09104d60edc09e818b02fa02441bd92b50b9616e413486bd0e861fcc3e891c911c51af639f85cb0b82106c8f386208c9f2e7c53089c2876f193c36c85c10b720dbc1b082bd076e08542a587f2876f04f41db86d90b8216e42a28d6d0a722df41778cf28c9f1b6409e85c10b720cac2a287f30fa21af2218c6270c9d0ede93384250d79085e93a83f682fb04f41bd80910bae17ec3c492b50e8217042dc837306de0da41b083b7031e1ac40be8dc11b8a37246b785310e3e04e414c8cd9164a15146d78539162d05f609e83b7031e1d0404886b106f6175c2fd873f086205f46f18d81042a232435e862526222c6a0bec431027a0edc0c7837b0122175c2fd878906e60dbc0be821711921c7c6ef8d8324da357c0e78199150a1a645244217876e10c4048813d031e0dec2eb85fb0fa208544a1417d8e820244358813d031e0dec2eb85fb0d762c6410b89450d8e063c3c4837306de05f43ab83a11496073c5c38d6282fb1ea40be869f048217a24a2c5fb12871af46c147a98e3e2a1a363cb190e822baa218d2b50e8202441db86b1027a063c1bd85d70bf6376c6eb916f1baa1aec35e8425074a1e241d583d1260a17a21dbc13d06f602442eb85fb256a1d041db832b0d5e0ac425a829308621b1c3238d828d8f10a46b68647842a0612218cddb1b6610a629c847c876f0a4c09e837b0122175c2fd8789256a0edc6e08ddb1bae45bc6ea86bb0d7a109421486a2876f0a4c10b813d06f602442eb85fb0e821cfc1db916d1bbd0ede09e809106f6175c2fd8293042e0dfc3a0873f0b8216e41db8ddd13821a3458e85390d7a096c2a28b0f0fa218943f943b78e3e04f435e842517a9085e09e837b0122175c2fd8789042e04f41bd80910bae17ec39f83b71bc61aec58c83f70d420ff431081e103b6189c2f183ab071d0ede39f83b718461af43e88b190862077c36386c505da191c36e86bf8c4a2c6a323c7350126007c32386450dfe1c043d846bd8e7e0fdc1fd83fd12a6203431043b78d761c7c35042178e6a30646e28dc90e3e024c00f86ff0e021a8435286bf0d7a12d45fc83f707f629f422e8533042e083c3d8429792a6077212fc6ad076d024639f85d10c32024412f87d10ecd0a5629d8d1e84bf198c39f85d10c320a5409e825f031e171c2dc836f0cd2097415784f1074e0f441c591cd018d0a5614a8091052e198c6cb871f0cce366214bc25f031e0a543a0801f16420a5c32e8d94852f19bc12e8ad684bf0a5409e87410b8e170414b801f1642199c12f832b0cae1ea409e85c10b721e242a28b17250e23263c487411642024c1b9836f1285097e3a082971642024c14a813d06e60dbc12f8d970f12250c6e2425f8cce0a5c14a813d11921e2412f49438bba176c5298d5315e1097e2e085b90cba19a42a28b1704be250c6da425f8e822c8400f866f0d762b5c6e4825f0fe523263a08b21003e171c2e0865d0cd21ea66ca84b316110a5e333829501221cfc2e8861907fa04f4331865d052e36646f18ddf0f12372435d8b1907ed0a5e04886630cd20a5c2e085b90a8a14e4588468195ca193e36e8b148b0b063c3a0837306de073c8fd83d90bd90a5e6db871f1b750a561bf873f0ba2186c30c813d06f6172c2e092ab0835024695a8c1d0c021d0439a85c10b720244149818f1af2198c333865d1bae376c6ea82950cd215146d98539052e1614049801f162e301411f87010d762e043f7864e8b0b0a5434c832d0e821cfc39a8b1318062ff40be823f0e022e043f785850c9e11842f440918cc64ad409e85cb0b721a042268091031e496c15783b78b8e16e433484f081231a0495a8cc10e7e174430c861b14b6172c2dc844d027a17041b9836f074a0edc3d48c8d08360f4462881d5260a1d3c04888c88f531cfc2e8861b0c324ad42e585c7082e07ec1f987a91aa11a0639f85d10c320ff45ef86808f5304f495a83d1261d1a0609e873f0ba2186c30c83a524b61a040c7818b0d6a009494c46b58b720d8404680e502991a0609e925b074a1cfc2e88619256a172c2dc837306c235e41db8681082e0f4405c808d155a2b740a687431bb603944d246818b96171c2e083f32306106a1dbc73f0ba2186c30c85cb0b820dcc1b792950f120f6420d81fb039904f695a813d076e1a043d4894514ee0de42eb8a7b0cbe198435a8dda94f719a46d98a7b15132f346894a778d020dcc3a0813d0bde0dbc2f687a9128a0f8c0e683b7256a369c53b8cc10b9616e422385d10bf645cc1b4836115120bdc13447a9876e4ad409e8da70d0229dc66087410bde17b42e585b9088e460c3d44a89a3ce460c5cc4a7794a24692340d2b5076e04f42dc873f0b820dcc1b48361176a35443408c8d03fe079c30d85fb0f721edc2a582f715491a061db92b50d022944660813d1742287a340d2b5027a2ed450f85cb0b72111c39f837306d229dc0ff84170c324ab45d085fb0d0129de39f86210ecf0ff41fb43b7827a172c95a85b9088e1cfc1b983690ece0edc5da81ff0c421e2c1fe84b91a6e079c63f43b7876e04f43a085ed0ece25141f18a7723490ede95a813d0e8217b43b3894507c629dc2e585b9088e0edc983894e94ef10b4623800518fd) (q (ReplayFast.packedGroup 6 0x1424122873f0e6a308c6d58dd723220ecc5ee85550c621f7419888150e5d14ce04883ab0b96171c2e085b91b460ebc1dc89c51b2231341fe841f244a492c65f80a50056038c25484ee83c7078c1d58dc30a65182e6e686bb1b9d14ce0488da3231227120f1c5db012614241d585d90e7e1cd42e585c70b8216e41b9836f06d20d8443f860b0c1a0ff422d838f0a66078c0f68403080e48dc1fd84250b0e16c45b583a50902361c00991a7014632a4052890090ff0eac1fc83fd0c120e3c365c40303b60fec46487d11b25157e8f086f08803100c6cc42458802091404986db0db217042dc836906c2152c17b8b0e8a67100c60a44618d9616c2200c73f048a1b641b4836108020bdc5bf44018e7e091436c895316562ffa1dec6db0dba024453a8425076e077c56a8dca848b0eac200809110fe306c230873513620ff42af89c11b960a5c12286510fda27146d1838f1b220ef43ee85331b8527161d58091075e27124e0c0910db2172c2dc86230bfe270447c844714ea2d4a4e0c09106f633e41fd85390bae19a46d849b181220fdc3908425074a23e243fc5db0c82181437e860310fe1b6c3e186d901221d042e585c10b720dcc1b4926d04022b1c5598419163a151243fc0910e820dcc1b48ad3040249b43e1c2971ba910062ed86d9075602443a0873f0b9617042dc89b1080219043038bcb083248943e18545180614e43908db28f8712342e585c101221cfc3a08bcb08322c7433a8dd50e430fdc1fc842512a64bcc31e44018e821cfc2ed887f075602444e08a410802373c19586611b46175c1d78d91071e45ac1fe924b197d10061d585db148200dc4e089b1048a1d0439f8c0f08c202442e585c10e421c7c32887ed08022f2c20c9225163a123433a8dcc88031f0c0488c1b0e6a0e4c33a8dcd163a36441de84010fb9290604887410e7e172c2e0841f19122f2c20289c5871e36424d8c7410e7e21fc6078091136227044e28dcf0e3e0a5c6e549c58db2024433085d7052e17fa4e0c6d901221d0439f85c10b7236c42a28539180526c6320861107fa100c1c788e59b260a5e14b88c983b62b6c1fd47a982e2080235acd7f15ba377a14ac73f0529178e0cc8180852b4584378411187561d0439f89b10bbe176c545409181221ad4605811081230244105829511924c1c6d642958f5223943da829502220eac2f187bf072e10b41d783b91b2631441bc838f082e32344e086151d9e29024e0c09106e623943da811107561cfc2e385b906d2186c2eb81ff0366270401789c50d5a038c27a48e58b9616e422384490bf223823d4c09106e60d843d4822e852b04441d58b4e82230244105873f11ca232414a81110f1217e42fd926f0bc5044652987a9022129ee21287668223044453d829501220dcc1b082330066020c64283a507a200146254a538222294a53dd1d1052b02441b98361052a178c21287b5046629ec540c033244129ee048820b0e7e172c2e0841b24ca188214ac111052a294e2f184250f6a1efa14ac0910e82172c2e3837306c217bc2f68295143e0fac11781c90f6a10943e4800f234a34da3e4d1a51b0d0a563a08a53176a17b41ec82950e8734bc0038c44852b1d045298bb50bda0f640078275801230ea088ca7b052a0da41b0811105ee024439f837306c2197c377852308be08bc8d487b482230a54048837306c21f2414a811108be294a088c7b5052a29ec0888a810e86176404885cb0b720dcc1b784490452073c13a931b06f246c2540c09104161d0422f86631b061ac4149818494f70a54048837306c229ea3a1c743093129ee2fc87c988be08ba14aca7b052a1ea63da86b5884a178e048820b0e7e1ea41fb42959192178c6ed82950d69178e4648a7b1b76178c9498dde8bc7232453d8de30122082c39f86bb03b617a42f181e1032218841fe83f7084a1ed46ed89c10c4a1f2253dc09104164c1a53bc5470ddd29a61bc8a5f8bf6467252dc1911a59292e2fc85d68933292c24c4a5381220dcc1b0822f045a17e42218636893312644a98a8294971d0439f8a4b12a61b6c5bf8b830bba297a525c73f161e29242ee8a810dba2962524c7410e7e300c36e8b7893830dcc1b0818d045d09d639f8274934b254c39f8b610db62d7a464c091041623224a2c8f70ca1250e6e083af1b4d238e35d869e86eb0ebc1cd417d8316360209ec45f1ad9040e2198aee8123040c2fd8091258604f2081c17d06ea040c6cc800f1abd0dd6081817d012204f41bd85d70bf636641ba818b03661af60048c5886eb04f4081837506f602442eb85fb02fa1af439f85cb0b820dcc1b78d83042a076c0f0862107fa106c0ba91ff07ee075467e8cc68d7b4a545da81912552360a35ac73f07f60fe43e887a8876f077c3e883fa86eb040c048813d06f64ad48ec8dda82074ad41db8103084a1b6439f836906c21edc3dc82f70e862df453a8b7a82074ad436c83b702060dd46604103827a040c92d83a50316063c1bd86b522ce2d2a081c8c902fa4ad41db8d93027a172c2e3837306de1d3c66083a511c64c4c08191830d7a0fca471c6d90b8216e42a5817d076e4ad4464874f1982238c36c836906c20bdc36c92b50f6e21f2471c13d06f6172c2e09167083523263f9873f07f21ea63d481da8fe7254c0ef43b7876e1b6439f836906c20bdc3a1843112a6) (ReplayFast.packedGroup 6 0x11e2522c8cd022217642e585c707d24a4c0488d91148a45e40078d48948b02442e385c10b72195c32c84ed16aa374c2a28afe9287100c4c748cd82221764048873f0b96171c2e088cd12862c7420c83e9131e270630386091749263e39f8b890c0a2e324a1cb3f119a19743a0873f0d1612340f4926d1a6e356c69f8901898611e2466c65d25261cfc08888cd052e076c0ee88c904160b8c291863d0de610946d683f7073210044808b34919b1d0439f868b091a04442e585b9088e21fc4668d9308060e22466c7410e7e49fa43fc5d90b96171c0ed820b0d6a0fc43b246b581220dcc1b4820b2612080410290992306295a1dfc7a914c5091697086ae8223091410b817d0222172c2dc8447077e0914363820b01221d0439f86b511f2190460492cd0c12076a35ac5090d8d0efe2e5817d0b72111c12283ab0bb202442e08da71286372c6c983b918a20e3c1fe841f077e18d66708dd6877f1d041b983610cbe1ac49258cc123060294117818700590ed6333873f0b8216e453b424582fa044412283ab0bb202443a0873f0b96171c2e085b91ba6309498a8dad077e0de41da83b3071e107c31a8545167e13b46f18b3517e62fdc56f8bf10c8215542be929e8c6b36b433489c082fb0eac122817d181a0efe0488dd307fa0e3c200417d82fa085e2fe86390c6e1094284417d82fa18d46d983bf07560e9421283a7096a4b5410b8d928c6b0efc0be811107560e9c25a864119f248b42f2820b0322062c10a8d6d179a33ca0bec3bf19c219946aa832b077e05f43208dd682fb0efc1bd8665065604441d585e50bae06442fe8dd719f248b4105821502f9178633287410e7e1a2c346847f04b61bca299c74f19810efe1d583a5084a0efc284c20b08c71cfc0ef92eb07f50f0639f81df25d611f21dfc23b07560e9421283a7031e0a4c25a80910e821cfc22f86671b9e4b6c379825b0d1a2eb46e6423b8122078a088c245012208ec0888dd303c72b746ba4111877e08ec29985db0126078c2be82450756176439a837306de14246128d8308c6075462c81110aaa0f02231c46318191426284832b15ba33cc29d8d6c8a132b746c0926d0d761ad2231c3fd0f3a10021e0c5090bc20f043ee8181030620541988a82877f14cc1d583a5048a176c11d85d906e60dbc0e785e106d202441008a45060e14cc1d58361077e08bc5278d4303d249c21dfc37306c2110c2fe822d0c710c1e048837306de0da41b08dd303d2357211dc5330bb6024c0f1857d0a12178412283ab0bb2024439a85cb0b720dcc1b78369074a18d411d81d7040204440c58a450aaa0c1c5468a73119a00dc0ad846304861ebc2d887dd253a2dac40a870d013e1aec030872b0c46113211dc6350a660eac1d2842503c6148c122823b04161cfc1df91610de50efe1d583be847714cc1d583a50b9616e443f823b089921fe299863507560e9421282450c7217f41dfcc59077e0fdc5c38d98847714cc0c783ab074a10941d3837b03c6148c122873f088608ec37986ad81220dcc1b4825b000605e4019820484770dec04887351ba630942ff8ddb0bae2004356823b1bc518d64c783ab0bb614cc1bd887f074a109404981e30afa142412280910e7e1cd42e585b906e60dbc1b48361040218d40158a8b014a113431186390bfa374c6128d5d03d22b3454a855506621cc440a87dd07fe0fda545c3730b9602d403b8002950f1a543974a838d321cba31ac98f075614cc1bd83a5048a172c2dc802b00fa113431a8a830bad2a1632f84f09507117c541498f875614cc1bd83a5048a263c0c7845f000626c42eb8a838cce19745964a73a4ee07a40f68c6e931f0eac2ed853306f60e9c43f83a503c6148c12280e304be263c3a0873f0d1a0dec2eb80910b9617042dc8003127629cc22680330bfe107c3ce845f0c162a0c0868ddc95071aec6cb800d192129ce048873f06e60dbc1b483610bfa374c6ae8ddf03d22b343378a9a948317041b48033024926c62e585b90c6a020c226498f81c6097c2e385b9017e122422f84f090ff02440d98175131e05da299c1e30a461d0439f887f13621bcc32f86b10a66096c346453390fe2cfc3a0887f1362197c35886af03c6148c2998a7314821222539c9b10e7e078c291887f0cbe1bbc2fe87410d5e12d46d491531ba9290643f89b10cbe1cfc0f185230dde17f41d58a411b4e29cc54183f7071e2d62541c3f50fa24b32539c5cb0122170425484189483172c2dc89b10e7e078c291887f0cbe1bbc2fe84470bc2176c1d583af1481294e10c8b009483024439f837306d2290452983f517ba29cc3378609165e1ea455c4a53975e0e3c9584a418122172c2e083fd083e106492584b9138b2e8466049b190fe176412283ab0122172c2e093151b5a0de4912848d071e0ff420f89b10cc227062eb924b22d6331a4d8cdad1b760fdc1cb847892032c7459f487f8bb6024c12283ab0bb221fc98a8de3244a1aec34b848d1bbe2c7423c8dba90ff199c39f81e30a46024437785fd10fe1aec4808da31b5249b408649018bfa21fc1dc83af0bb6024c34b85cb0b72111c39f81e30a461bcc17183ab0bb2171c2e08901138a2edc0ee81df071e07b410584811952460c98549018122172c2e083fd083e2edc1fb81df085a082c660918318a121fe2e585b9088e176c04981e30afa)))) (q (q (ReplayFast.packedGroup 6 0x2441b9836906c21d947679099040a2e844668cba8ecb09146cf80910b96171c2e083f1071e0ff420f8ba1249632ea240c091048a36fc6cf837306c207843f881ed190a3b3c2408ba119761d94466cd07085e08cc57d86370bfa3722240c5cb0b8e0fc404882451b7e170420c8d8d0902250a3a7c0910e82172c2e385ef0bda23344d181c907d6298c3a28ba11ad602446ba837306c208b46528947085e1d3c59c4a63919a35ac0488d7506c20dcc531822d194a251c217874f152d298e46680911aea298c2048c710e8217bc4d181c90b9617b42e38a7694c723346b581db041618f425c8d7893471d042f685ef06e60dbc69381cd07c6003c6b248cd90d22ed4466863d0c6e17f4105822913460c1c54c81e914c52a6654c8afb19dd268e1b48373012208044d18a9b186610bc62349a381221cfc1fb8ab9157a2aec30189a29537001c54ccd37085e328a466cbb510d22a6454d88cd085a001c6234a9b90d22ed454d4a9990d22ed454c8a9b98a2001c6a84a9990d22ed40488a991a92001c6264a99943e0dfc5da836906e60244100873f07ee0fec20483ff0a462a6417189530de60c1c98481da9533077c0ee823914ba07a49004a978e7e2c1454ac3f70c062c023b2c2451b3e32ec21785cb0b8e0fc42dc8449128e37043b28767071e1202432c09110c914ce52b8532951b2a6439f8a97012218e431e85fd084a0fdc98891771ba52a2e32f8d549507172c2e38025169629de5d083ea94eb2dec08289ba94d713842454a658122342a531c1df0122294e1778d0a880302442008dd2949f263c5e24a458a7e0fe24e2c10713a91e1e39f878693830dcc1b7836906c227042049237080627060488d91080a32224d1d3111ba5267e31283f6931f1d0439f8bcb0c0a2aca47cc40507ed23d6337860c91db485c3ea48cd885a34da464c60307ed21fe3a0873f06e60da45e58bc50c0a080455947f181221fc46df48659b9e07a46ad46bf803e1cfc35f8b048fe7024c301801e8f8704a40874783898e11f2362c5b906c20532069ca0713f6034c49446b58db62842284c6070c0a2da21dfc20100ad083e048873f0b9616e41b9836906c211341198cbf0d8e19040498bdd160229d41078a570ece2ebc1ff8407081218243c586b5040202dc47a809f0ea6062c94e8171165e19bc181870c8733375c1958db2848b04442ec85cb0b8e23e41cc82450d8a14243c186370bfa0efc1fe838f17420fc43e187c5198d1f0e31e837306c208b43e187c5885e0e6a3e1c29703c207a47678ca2877f18dc2fe863d04161f0c92583bf198d1f0e31b85fd0c7a082c11483bf1b060dcc1b7836906c21f145a681808f07142408886cb884a0e6a284c3990d8a091447c85d90b96171c2dc86cb07fa0e3c1f88783084a11240198509014a36b402d81e1052d1e0e31b85fd1b5a0a5c0f492691a6d1b2e1228bdf0c6e17f43908dac8d8b09141cc88f90d8a10941fb84090d96324c284c5fd0a1218e2365c0910d951b16048863d0c6e082c2fe86c50fa61b2e14b926914e51b1669e8c93077f1fcc1fc4245877e23e408880910b9617042dc8447048a107c36288cd081231fa362c37306d2024410285d90b96171c362842d0f061b2c46483f08d8b0dcc1b48091040a1d0439f8735191a219460e83f703da1c1c213842b156a1b1455942458b9616e422383bf073223e408885d90e821cfc2e380370f860fc41c783fd10fe1b2c60e83f7084e10bc215898f048a2ea430287031552015402989a311da270c3a991bf0fb509162ec85cb0b8e0fc460e838f07fa0fdc213842b131e1cfc1b9836f0d7617746eb824514d6117c0ea42458e821bf4937865f0489263e3a0873f0e6a024c5d28ba30d8b1bf438186bb0d8a3044395487f81221cfc59d8da7174a21fc5c847c381220dcc1b087c3131e2cec6d38ba1196608cc2198a52931f23241cd842f1389232639f88c8919b024439f8b3b1b4e2f1c5d7887f8dfa1f44966926e8f870dcc1b087c31b4e0fdc2198cb3230608bc43f81e103d23b3c69b47c386e60d8425c83f7085e33048c1820b045e076c0f081e91d9e35421dfc8cd077e17642e585c7131e0fc44668da9073223e439f85b907fa102464787c3088e3754464c641085a2f7430486b524591f0e6d4873f0c4631b46618033014a016c0f087c303ba23249758dde931f23341cc8b87077f0efc6d446cb8c8210b45c843bf87ee10942168dd50e4218dc2fe8dde873323e446681110bb202443a085cb0b8e170420c83e9073212d41df8d9508062e243838b8b0c821a5c6ea8ddd17be48aa1dfc5cb0b82024420c85c70bb20fa41df898f0e7e1b2c29181dd05c6254c37984008733044447c85cb0b82024420c85c70bb20fa4466899f077e100c6c38399131f1cfc4e043998d960fd41cc43bf81221d0439f837306d22e245c68b8b131e19bc2ee8aa7077e2ca24cfc39d1b5123e6088899f0b8e172c2ec8a4f07d202444668dcd02221d0439f85b9096a29141be86690d5e373c35d8bab1752175c1de8dd30bd217f447c8191088e2992527c111133e12d4522866925f129160488b3f16a9267e048839d1b45233604888cd1b46291458e8a4f14c602443a084b5133e2d52531c091163a36c43a0873f248e0e2c23e868b0a7219646e94a4f919a291458e9225091a02446d88b3f16aa) (q (ReplayFast.packedGroup 6 0x152c29944ff84ea0a5c2e585c10122026c1228789083215ec39287230c461d042f6873f0e6a0dcc1b085290a7e1b6c5e38bcb0c4e190c3128af9176608d404283a100c228745dd8155027e13fc23045338af6188c1b98361177a189c1178af484eb0a5c2e585c10122026c1228789083215ec38f87410bda0f645da853304ea34ba2bdc7f30e0d14ce1228bb50b961704048809b0f12106436c85b906e60da42bd82010a62151419585328a631cfc2988aaf1592180c562457b813609143c487410bda0f6429c857b065631240048d8a8af7026c12287890a67003c6cb453183c21cfc8aa8786852f14c433884030c160a5c2e585c10122026c122878908321b6439f85b906e60da41008533156a07a4432832b0a8a15ec69f46718c161d0412285ef06e617b404d83d906de0a5c0e6878908be365a305c741048a17b404d83d9052e1e243a18741048a17bc1b985ed01360f641b78297039a14c42e585c101221e2420c873f08061c1c2998bcb0d321a5c5a38bbb030e0e84007863d1aa114ce122829706e6026c29884030dfa4acc2e585c101221e2420c87070db61b642dc836904021e1c9498544852f14c404d82450f121d042f683d9176a49b4299860b052e19c437e800918a519c62e585c10122026c12287890832100c38386950e8217b41d583d90e7e0dbc1b08bcb0d321a5c5a38bbb057a00241c484e118a6125462442978e8209142f781910bda026c3c4873f1b2a359437e801f0302082c0c1863d0d3a1a6414b460ba4da09145da85310b961704048809b0f1210643a085ed07b217bc36c873f0b8e16e43058d971b2a0cac37e85450966362c29c8bc117fe300c5f386070ce22b245cc8b368c1714c493684030012172c2e08091013609143c484190e8217b41ec86d90e7e16e462a8c5306561bf42a28c490af714e45e045339b2600246284531848a026c3c4809109331d042f683d9189a00246c84481833e060214bc3a117ed091612282970a72148c4a9853f02221b6404d873f06e60dbc24081df03ba082c0f08a6d093226940c883d10bce075c0ea8179031e299430387290a121c841c58db304ba1222240c5cb0b82024420c82970a46254c29f86d914da21f43fb8d0a877b02446d884031b150a5e36c85c10b72152c1fc82450db20a5c5368b0f09020ef432084030c0e23921dec09114a60ef2240c0910fe6294c5be429787f20ff48c5809b01220ff424087f31b624ab424682968903026c1fe879d0a624a042404531848a02441b9836f077a0b8c24c8a4903ae0754936845f0c150ef61de86e28903120414a837306de0da41b082ef1a01120604d8297a29211da14ac1dd0c121b8a122c09b15fa109492d84b5048a0a5414b83fd255a123425484771b5d0a5e12283f8852b09140488dbf0db2172c2e085b906d20d8420c8d8d0806341c17b854b05de2d8a122c53f1a0d026e14a820b013605ec12282970a621d9431e4295848a0a5c14a8dc90e9e077a14bc09b0e8217bc0c88297041606021e1c2ef03bd0a5e2e082950b720f0c14b854b01362ab42e587410bda171c2f781c907d605ec04884810c46111c2ff8c1f0cc614cc8d2894e8a67188c3e8926f11de4642240c5c1052a16e42a5809b155a024439f8481084a18f43dc8dcb1bb61edc5878b7b0c060fe2240c29507860a5c3a085ed0b96171c2f781c907d602441fb83fb17421fa21e1c09b02f6172c2dc837306c21124116863d07850a5e1b483730122080404d817b048a1d042e585c106de018429982970bde17b424081cd00260f8c20c8b71138229cc54888d30e0e2ac411f862708ca169453080a0852f14cc1b483730122080412287f1052e109431e87be852f026c12282951b9202446df817b0af60a5c298457ba2ee0fda299c295013605ec122837306c208bc299857b02f61d041b9836f0bde17b48d281cd1a6e0f8c00787c88a67026c0bd837306c208bc14a82450af60a5404d85c10b722ab42a585328af71fc414b8dc88a670da41b980910402026c0bd87410e7e1cd42e585c106de17bc2f68481039a217c1f1841916e2270453988d3126a2abc3838aa315662ad4558815b08b2092c28682cd0af6155419382ff0f6112063a0837306de17bc2f6802503990f0e1e1848102f60dcc1b0822d01221cfc29991a5160a2a546d1448194ce294466043c38b9616e422482450f7e250a14acadd0137172c2dc8481088e112404d85fd11c218e410582950baa298a04dc09b119a360c4348bb518b2001c6af409b928e1d0446685ed0bde172c2dc8481089202441b983690db20f0c5da8a1f150608045d080910b96170420f86d90e7e16e41b4836105ee152c092809b0ffe1fa43f243c38e8223342f685ef0b9616e424084490122171c1b983691346072454183eb06f22e8400182050102020c1e14a63812235d42fe85d70cbe33846c049478e8223342f685ef0b9616e424084490122171c4a38745134600cc0e49254928f02445da8a1f174229ca466c481048a1d962e585b9089210941fb80911b7e100c2048d8d174232123a7c2ef1a0d1206122874f1ade23342408764928737040488dbf06e60d8465d823304322a5a3b2c091048a36fc96a8d8c890323342408091048a36fc39f837306d21d941008abb11922ae2466c2451b3e1efc217863d045232ea3b2c2451b3e) (ReplayFast.packedGroup 6 0x29cc3a286ad031d152625489c089ff27144be44998122172c2e0841f03c6344c375849907ed10c61b98369012208140f185cb0b82107c298809b0e82496c0cd86af084a040c29d86eb07ed040e0f18ce11b6d01761228c9301221f4c2e085b90a96347c2e5841f03c60dcc1b48361040a0bdc29881ed0a66042c551404d826e0154066824501361d042e585c70b8216e41b983610066013410b8a6d1a3e152c66381290206174421883a524b618f4105822d24ca14cc1838175176a3b3c0c3805d07e61ac41c5848909e110c62e88245042e17042dc854b1a3e078c39f8425136210c427f8d83042627bc46489ec89ff024449d818b02e209a2218c1e3086213fc299c95913ba04244e844ff8e7e07645058605141d10c60f1873f151a27bc30289ec820718e431b820b084a01c2026c03303c6026c0818431009a13fa218c10315ba026c2e585b9089a496c066873f0b8e1704239854709e21bcc171845f19e6329429d87c28207172c2dc844d048a1602026c09b0b9600cc2dc844d24b60dcc1b082330e821cfc56e804d0cb21a2c346810303461bcc936825b0b09068e2e085b908fe151a081c37306c208cc2e585b9089a1d042f7818b1ade329452b8102809b00cc1b983610466172c2dc844d00aa007c0f180910346013449d83b7041e1dd43138a96841f083c6528bb519750ede3e884330c4a126464d89ed130a0fd408283b683470dcc1b082330b9616e422681e3013602442e0878b034614cc2198419196e1e2419586cc83470dcc1b082330b9616e422681e31672297430483f6826f015400f81e3013602442e585c10b720dcc1b48361026e08ec5208431173a012c024854708e619946aa844d046604e492d847f255a14a43c5853303462dba299c7d122ee1262294c1e309fe026a218ca4100aa007c0f1809b0b820dcc1b48361024a012c02486670a62355411981390a7610c41fa849909ff33841cc44998fa22bda218c5cb0b7211340f184310252068c4eb44318b9616e42268091196e33048db8b6e83471cfc09487750c0a289a09cc37306c208cc2e585b9089a078c64d8d130866086459c878a826f17041b48125026e012411d41378b820da409282451a3e01540f1873f026e04e411d80330096331c09489e10c0e287209cc1370b820da409282451a3e01540f186030c0a08ec019804b198e04a44ea41378b820da409282451a3e01540f1873f047600cc0258cc7025228ec50c860913bd04d6052802a812702442e585c1083e2e8420c4055819a1b1200fc0cd0b720d8400f814d00a9007e2e585c10122078c2bd8419083e00dc049801f0c0a091404d837b06e60dbc1b4836123c60f4491280bd017e04d41848563012a1dc4403870d0cde4aac54e4135a556260202ac0910b9617040f1857b083e00dc049801f0c0a091439a81a300aa04e4498891f126e055418485630236014c3b78771237e225c9028807049611944e1870d026a04dc1ab86c90f5d04e602a81a30122172c2e081e30af6107c01b84190126007c30282450e6a0564166850d027210c409a8137093213fc184856302361dc48df83570c9a1eba27fc98100a622b224cc1e30fe6118e03283f688630dfc01b89e312ea014c1848563118e046c3ad8771142a201c1c5870d0cda28b209cc055034604e213ac11b138648143b741398b96170404881e30af6107c09c825f809a08ee910809a8273172c2e0809103c615ec20f80370126007c302809b06f62604184856302361dbc90289c30b52236a02ac5cb0b8202440f1857b08320dfc20f80370126007c30280cd01361d0439f804b00aa01444f1893711b6033c068875b02722b0c555825f07420e2c3458abd01122afc032866d1985068e2e585c10122078c2bd841f01360dec90185cb0b8202440f1857b0832024c122809b04762c7413a81a30d7619046ef8e231ba9068e04d85cb0b8202440f1857b08321e24049801f0c0a1fcc12281a31b9109d604d832b08e6172c2e0809103c615ec20c8789012609146f18dc50cca19046aa83988477007c12285c10b72151c11d82750cda10c42e585c10122078c2bd84190136436429d838b17d108ee066809b0b8e16e434a84f124b610945eb82450476199c6dd42758b8216e42a3801f048a09d429d84319b6e08ec32f8dba84eb26f44a582cd0a1a152211dc09b0b96170404881e30af610643c48093048a36ec6d78d550c8236ca0f1c091048a374c04d81e31b6208ec3cb8091048a374c0f18db10cca09d41e0c18f04d60ef6105916084eb09140488dd30136078c6d886651aaa372c39f83c10a461bcc0cd82e30bc207740ef8dcd03c21f4410c83bd07ee32fc6a48a7307fa09d21e0c2450122374c04d81e31b6219946aa8dcb07f20ff41fd84250fa210cc92d81db197e17840f08dcd077a35245398275800e2dc462641e38122078c5e68d0a83c702441228dd303c609140488dd304ea373c04d84b524b610942638cdd0d86118a1dec09104ea373c5da8dbf02220a5e35d85e924c21a8a13ac09101360cac6d882451ba6197c3a086af096a2a2c22f927107810916048809b048a1e2424c82970c46172c2e08091013609143c4841906e61b642dc83610af61c7c13a84ff236a0cac2a283bd0a7208bc536843089ff09d414b85cb0b82024404d82450f12106436c85b909fe))) (q (ReplayFast.packedGroup 6 0x26c1fb842524b6499c68f84b5179a36ea02ac05d03c6026c1bd80910b8216e41b9836f06d20d8400180930066081402a84090dd6270495684a90a8e320429d853080ab026c1bd80030126199c2eb821706e60da40488033040a29040f1805d0af60154079926722ae0204376845f18ce344c0f6810281e7015404d837b0006024c333927b042e0dcc1b48091006608140f1805d0af617042dc85470a62458c08181ed01e5040e4cf8ab08127085c04940f383c63384648409381360dec001805d00aa078c2e585b906e60d84226823315ba024c081857b0c4e189457986030d7d024e02a837306c208cc02e809106d22b7401a8093040201240798103986e35e2079c03506c216e40a783730466172c22681e30af60edc3ba820e8127170404d80550b9616e422692670a8e496c27581e300ba14c409c853b0205017602a80f30126026c2e581e30b72113402e925b09d6338466240f38b9617040488419083e12648d0405d8136172c0f185b9089a05f492d84eb0c69015600f823b042e337c02e8055012605f464b405d803e085c66f81e301360dcc1b084090806318c66980330f12126464b823319b610cc320877480ab007c11d821719be172c2dc837306c201540198c97089a08cc219821915e501560f1857b0b720d8411d814d01221d042e0837306d20814092813d149d007e11d801f01e61d0439f8055147e026c06683b502222fdc1b983690122078c02e8c090c0e2b4410283071aaa0d840198045034608cc4828cc100c62c7a079c3b50222078c02e840307fa007c066809b06f602443a0837306d2180c3048bf315960c1c1028d550bae03cc3ce8d9322d6068a079c09b019a0ed43a0801f022201740f1860317e60dcc1b480910c122b2c10283071aaa100c2e3836f239a0d140798c4507323142079c15901360dec3a0801f00ba078c301840708120ffc3f982450e6a03cc02a8a390b160ccc3ee85b1102a1dcc39887db0006068c52089be8863162c199924e876b01741fe801f03c609143a0873f0b8216e420092ad0952347c2a58dbb0a76240a1a2c7410e7e0ed2088c05d07fa091408884c7068a10048c58dba876b25343018950868b078c670811086570ccc3984111896a01741fe801f019a078c122809b0e82171c1b781110a0212ec1a2832b236a378c3c4879d086237148e6864112990d166dd84ff1b6d044612284b50222026c92d81e300ba1fcc2c1840708120ffc00f87410e7e1cd42e585b90fba1f5c40a92050e561cbc311834506660cc42268061013e0ed43018b1f00fa24121dac741147201ec47f4111984a13fc611405d80ba026c088843117c60ed227fc741243510c604d84730cca355429443b582220ed45448db2876b01742fe83b48223172c2e080910222106420f83999742068a183c5c70b72199454241a38c46007c2e585b906e60d8422682330d8d05f621987668223007c0f187410af62f140be8bb10c4a01740be91a10136496c3a0801f02224ab425481a322c62efa0bec741003e03342e3836f013604443ce91cd12820e3c2dc836107422ee4068814d1435044600f8741178a078c02e857b0222267c0f1809b1b2633845458d968223078c00f8741178a01742bd809b04be04442f68b8b02fa085c6e0425f8c4a4b52088c1e30e822f140048111026f109496a411183c6026c92d91a1096a314467083d907322f343b5405d803e172c2e0809100ba106408881e30e822f144c782451b321cfc5e5857b013630941b98369040a00dc5368b6705fe0c9c09b8dc907b21af209bc7410b9617040488419178a078c2bd82450e6a171c2ec86410c9619241f98013026e204c40b92051702028c4788025004629bc1648940826f1cc42c392d48223091404d87410bda2e2c0be8dc880bb007c0f180910e82172c2e0837306d2017420f8bc5040a263a02ec05d0222091400f87410b8216e495684a91a3e152c6dd853b177d044612f917280bb007c122809b01221d042e585c106e60dbc1b4843108321e24100805d1b920c1c0888aa907a2075c09b8a4680bb007c02e85cb0b8202442188419013613fc1d284998b9616e424c44ff86de026c2e585c1012210c420c878906e60f440eb801f00ba13fc1d091a106e60d845d0823315ba1b1c98644ff8136172c2dc925b09332e8410b844c8863007c0f1809110fd04de6e48c59034a357a02ec1e301221d042e585c106e60da420f8209149d007e00f823a809b269c50b810516c5007e09b8055003e0334026805d027b0dcc1b48091040a172c2e0841f03c61cfc2dc813d0de6148c2a3843108be27042a492ac88bf1cfc22f84990a122d9224cc73f1356181450c81051351117e551897d020a2752218c1e30dd60fe209ec217006a2b741b98369012208142e585c1083e078c04d837b0b8e16e41b086670bae1bb42988431027a08bc4d8845f09e2122424c8d1b0dd6319c34c810d03da1ab454f449988e60dcc1b48091040a172c2e0841f0932152427f449986e60da404882050b96170420f81e30e7e14a424c86090c0e0fd45ee44998e7e1df450c8107135104f61b98369012208140f185cb0b82107c298809b0932160429d832b027916061b98369012208140f185cb0b82107c29885c70b7213c424485b90b8e13c41b98369012208142e585c1083e026c1bd854909fe) (q (ReplayFast.packedGroup 6 0x1a0c47847fb82ba057c193813a8d8305742ad810502c6230443284fb02a6057c1b385c30ff61b041a182c1059a0b144fe8a3313f228c4232813b0e4e1a543558a2f0b061cbc40a87dd10fa240e342871c8e4f05740af81050276058c460846505fa17241b68153099a1b548ac887d146a1bcc2ec866b1bc21c344028807168a1f7439387348d830bac36046f78cce1bda360c55b020a058c0ae88c10d8223fe1258a3091e31c3451a46c182a6156c08287fb05fa26d455088650d8203ea477c01501f5238600e80fa8ff7057439e8a308d83156c0ae810510ca058c00a88c08ab7057c1b385c302c2156c4dd871d0d821cb6342868301951b060af8163115621944dc82cd136e092c39d815d12da0c9427d81530276162c1728b81102e45c4398455b82ba057c4b6832510ca1bec17f855b13720b3428686f30d811c0e09680f68d831ce40af8163115605744b684fb02a6374409d858b0e0626dc12586410d811c0e0ae815f12da162c39c81631156054c4db824b08ca2e043d887fb0e061b3a2adc2ff0e721bec0ae815f12da0c940b188ab10ca13ec2e4836d02a61bcc09d8dd111c21b5436b8dc7136e1a54335864104961cb44078817253a2e0438682c50ab62624472c687135d238627d815f02c622ac46d8c57003a006c4d085eb12f1236e0b181610f1617ac01448cd82c6057445b824b141523260ae815f141a041c4cd405d82ba057c02e489782ba057c0b08915020e24a243fc9b9020a28ca43ec1050ac628d2432c15d02be05844978105123513ee2e183670db21c6c0b1815d02be04ec42f87ff11ce219427d886984962dda27dc15f132e170c1b386d90e362dec2b1830902ba28242c583330e6e054c27d8b81102e1ccc34a8b7702a62e043f78161127a058c47385c906da119439a87b10bb2143436a8b7889f70574504858b0666058449e816311ce1cdc2e4836d02a60b2416082cd058a29645a08b79164e2ddc23288690daa1fa434a86ab16e61ccc5ba84fb182121a62ec85eb0b4a2d6c3f6850b0fb921962e183670db21c6c0ae815f0276217c3ff899716f60c24504858b0666058c47387370c462ddc313824b08ca01540b0893d02c6239c0ae8a0902a60dc41af822f046601840a08b41030e296400d82c9014248143a34141819e0b048c0814090bf05740af86e10dba024a3ffc15d02be1b6c02ec05d141d1fde63284091a110996158866304ce198c15885fd04ca1ac435b82db0fee1fcc37782f50b1a175c1be8547031e170c110809a8fef0ac433186b10d0a063415886630d621adc28986d70bfa1fcc17a82650bc206e42eb8637013648d41bd85cd08911fce15887578cc609aa132c2f30eae0c5c13243bf86e20d9c0af8163077d19b63f2866c8fe3055c0ad81551132008c4b147e985b61a1c36b47e5874e11a492d47d9825203523e9c65f0fa317ec37c47c98bf6196438986f68f7f123406445b9866a05e42dc81768f730bd4156826a8f6f0f3c2f847b382c6057c02c4797851205da3c5c16302c200aa3c4c65d0bad1e1e1d581910be51df60b1815d01111dd637e86108ee703dc55089b48ed70c243864765819e30d23adc65d04cd1d5e33382f30de101f6235807c8e9f0b5c167818c8e8b07ec0bc47438a7a11f2103c3d90749080e1018365040d1d0616781768e7f000412b824f01151cd612584650b4913de166850d01f2241c05044f389ee16d4279472b86fa0dec2c984490b8a13b2390c37906f616f42df83e88e0f144427646ed86f20dec2db85b507d11bae33486ed04d6472c19c814f09ba1baa376c669067a03940a786eb8b22122a366c5d10d93063c0c6826704d60cdc12782d7050a026a363c5170a1e0e9a362c54d0a96163c26c925a8d7f1adc35884d50dad1af62d985bf089907de0fc81f3013507c60f881f701351ab61cc925a8d470c5c28242c7858e1a4a34dc5130da10ad615a818e8cff131423c4671831a0cec167801e8cdf0b4c0c6466d87e60e9a329c5690e35193626580dc8c9706d416a818c80fb094403e80b48c931bcc37c86590e39190e2ca92ee8c6b1d5c386460b8a7211ea0e2c28d038a05da303c1b306251786114818e862705d418981768843119c226441d884216fc20e45cf8d621adc28986d68b970b7407345c78a720fea2e0c1bf031516e6168858481cb0cf4072859502a116a621983fa8b0b094c186809a8b030e84224457b82c605840d980288a93057c0b091d28a63057c0b080c48a53058c0b080288a4319a4243413989524ab4912848709120f842c681388a1316540a544ff873a1a6c0c144bba2b21aa48ec44998d56456222fc5130da9101e189830d04d110062d185ab0b5a1b74193926a876f138c3308486876b0b7c3d942bf86420afc9184399811a0dde2ca80e5067a05321b9c31b0c2e1c6a1b7c59517350da629086d686c319fc18b85d70bfa1c6a1a2c10107c200aa183c417071d09162b3856d091108ee2de8121094a032406282d92399085e038914701b9007e00f9062841f007c91741e3803e4bc20d1c01f25c504f600f915a8273007c3294111803e1f62081c01f248903ce00f85ce8137007c1bb409394ea28d202ec107133901565738ae90db62b9200fc055048a026c02e8401003e339c68f85c10b72152c9478dbb09c20246334848a80bb007c122805519ce) (ReplayFast.packedGroup 6 0x1b84521430582ba020c01f8d1d060a0d8635a8a08860b0574181c6df0dba28da041c303007e05742dd816306ce17341b8863514162894226808313da021c0ec8033040a277a041c16302be020c1fb83fd00b21fda181c03f02ba17342e1837106be109431a8d0f146228f431589ed07ea08cc1818a1880cf02340334303883e00cc3be4119a37e046204bc15d02be25bc0ae815f007e342404b8d0f12ea082631386251001025e0af815d012e08244b9406780ce3262104c5c306ce1c6c2fe871d02be057441e816106c20c0a04bc15d02be25b44b0803f0df61b7c68e85fd0ded00fe2e4836d02c605740a9815f06ce170c0b084fb060a025c0858109121622644b7873d04961194104803f0c4604ec31a83270e361cc44b9880f102647f42aa82ff253a2d143d6870d0b4a143433585d90dae25c2172caed0fa900fe104815f060a025c085816302ba042444c896f08ca092c39e8161121613ec1b385cd0b8600fc38e89730aaa0bfc09d86f3064e3744301896505ca141c285896922fa258a172c15d02c2057c48585c902a61eb43d891fd05820b34397895f12e21a548ac403f8412057c18280970216058c0ae8109113225bc232824b0e7a058448584fb02a619ac01f89730aaa0bfc38688070fba141c286896912e21a1c4ae813b058a100201fc20902be0c1404b810b02c60574084889912de1194125873d02c2242c0a9803f0d0a1a244b88969059a14342a887dd02760c9c1728356807f170c1b3820902be0c1404b810b02c60574084889912de092c39e8161121613ec0a985cd06e20d7c4ae82f9058a04ec1938357170227fc40b87310c4e256c1198061138600dc20f820512ca00fc29943038cfa032a04bc16302ba10c445b81710ec20c1444b8097119214340ae815f086225842ab8153041216c41668163116e005494480fa841314d418240978ec20574218830502be08241818097084715f409d430382ba10c40af8961060a225c2e4836d0a0e14042858a05140e280409d88cd0846156c36a86d70fd21aac34189f313f6017418182c5065a1f7a2adc8cd02ba282c1048163116e0dc41af85d90bd6272400d82c901461d544ff87810fda06ac2d2817b0c46189c11789e6884705740b188b702be25842e685c3006e00f43a58a02841305740b188b702e311945054097860a05740af843112c2155c0a987dd0f5e16c44038785237e4a24505830502ba057c21889610aae058c45b889709f617241b683670b9a170c125855b0cd61c7436b805d0bb2113c3018605140614cc3608a05012e27cc162877f11c200dc3a58a00812f05740af8961061205c401b809682e30d9c2e685c306e208242118171071617c2360c15d02c622dc0af896106ce0dc433987db13e600dc104816502e2272400d82c90359156e0ae8163116e057c4b083670b861dac507871d0d0a27cc16288ee88630c140af83670b860584218871d0ab61cb4464455b8b860d9c218871d0cd6058c0af8305020e227c4cc846502ba04ec39b857f112e1734166850d0d82176c4c8855b02be0c1408389990afe057409d873702c6227c23288970a1a13ec0a987dd102a0cac31381de8d83054c367852b11d9156e2a98551132645f44ca44318ab6058c0af8305020e227c4cc84650496057409d8737086215fc44b84fb02a6017437985551ba237643208dc70d822324166850d0f621f7438287f90d9d1b060b1815f113e236c62b801d003626442f589768ab7058c0af8305020e227c4cc84650496057409d8737086215fc44b84fb0b920db40a983670b86188c3988813102a2d142d285d90c6a1c6c02e85550fba1434464855b0dad18d61b385c30bfa19222adc66b101e4a7440a815302be155438687dd0606141c4c38687132910c60af815d120d0c162ad830516ed0cae2c5832a860b05842ad893d08622de428682cd0ec2057c4cb816311ce0574504815306ce0dc41258465126a04cc180830502262c9c552893f00361ea452c41338266119412587b106ae04544ff8749138604a407b4133849604ca020c24b0a1a0b341848041026704cc096877280830c242b184650496143416687b102560102218c7610ab6058449e815f132e058c473815d141213ec2e4836d02a60d9c2e189030d820b241628a59164e2ddc09d84650b1618d438e86d3076a29d434a8b5b0ac6142c218463582c224f40af899702ba28240a9866b0d0e1a145b98a750aba141c31a476182ba057c381c73702751b062ad893512061b040b0893d02be265c0b188e702ba282427d85c906da054c1b385c306e20d5c91889b513fe1d2494e87810e06296400d876116e61fec38e86d714ea17642b1844f035a2ddc0b284650c0a028c552803704111c0e2ad893512061b040b188e709f61c0c49bc46516ed24d60ae8a0902be241e199813a9207057c2ad899702ba28241b385c306020c24593890314e91c0e0b0893d02be265c0b188e702ba28242e4815306ae48c43a4929d11fe2d6c1da87fb16e6157428387030f6123fe3a4850b11c11fee335868314ea158c38646c182c621a4473455b89f6058c0ae815302be21942ad810505fa2304360859d0b56168c283850b0a1a28ac5098a330ff604ec478890511fe2e02482c5c902ba0b2416289cf13f21a1c1da48f18b920db40ae881710121cbc34a86d30cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb341628141164e04ec2c580410d0a1a1c0498b730ac6141c3888807126e1f72020c161127a0b340a082c102360d3c430803f0b920d9c2e184bb16ee1c640208092812b058449e8861007e17241b385c30cd60a745bd8719012a0b04166811b0976050204ac16311ce02545528243022601540a9812b0b56168c08e8771126a0d5a095c03f06ce170c335829d16f61c642fd816311ce02545528161127a218402a85c902ba057c3af8b5b025615842ae804d16e60e2c1dd84b28257058c4738161127a0254552875f16b600ec121866b0226057450480550b92054c08e8b310eda1dc400d8aa114b203dc1da812b02821cec1ab429d8cd6058c4738095154a090c14e40958cd6058c4738869012a024c14ecb770083158c39c816311ce058449e815d1412015401f86010b920db40a9815f008211940a086d7126a17645cf87ed0fde2d144ff829d14b20ed45ad813b0a16162c3eb40958226058c473803f0c2e2ddc5b1803d0ac20c043b780948603058c4738465049600fc30085bb0b9a48145a289c30ca201842198623089a2db2089c05506920d2c0898301164e2ddc20f816311ce11940b0893d007e18042e480a3127e27fc283850d0fda2dcc0a086550bb21fa220fc16311ce058400a893c8803092c23284c886670154200803f0cd618040ae815f02c204ec396815d02be2584199857f02c6227c2e4836d00ba1ffc2aa87090ffa20148fe8b450e5e1a5436a85d9173e2662200c03f0cd6015430085c906da058c0ae815f0212042c44c813b0dc215f4193839112e60bfc38587fd100a47f45a2872f0d2a1b542ec8b9f12dd0e460b0815f0e5909de0ae815f00aa04ec4b6832510ca19ac0a982e910be1a144c482c5246247dc13b436182ba057c4db810514610c160ae815f12f204144e7429d80360b2405181131701050602a814116f1024e02a815d02be024a104c3270e5d05060ae815f10fd046e02a815d02be2d044fd81071315046632f91d880cf1aec0d285e880ab015433387d1007d015602a8119256a00fa02ac1191a3a0d9c2e1811b0e9a1c640338141053a01543708208853b343c2dd836d02c605741b385cd06e20d7c10c8c99011a111c29c8d010cc2137c24541419a1e346438f81410413015436f8b228283343c68c871f06da0d9c1b8835f042a33c40c78539052634043348bcf0915019e68781411a321c7c58b806707f5050668a8d0f0cc6050458b821504d60ac467841419a1e050410c86808283057468787230e4a304c0a9816104120154504893d16f608f410a8701028233c41588b408413343c36e8b15042a1fcc67841199a3a0d9c2e1837106be046c3a6871925e60a7437082091a1e08cc38f8061023108261b385c30e9a1c649798d1d02360a7437086dd10f200fc2e4836d0bf2082460191b10da5082631183670b861d3438c92f31a3a046c14e86e102c21b744a482e705da304c01f860102a60b345ff824b08ca46ec10441198232346214ec2e705da057468a85c906da054c0b0829d1a321b4c18286df0dfe0c0c4a58c050d76143416683610c46300412591f086c3082c609815306e20d7c687823314fa01842c4845925210c1668c803f06da0d9c1b8835f02c2301c4aa8c0f0d760b341b0866906090d86441837106be09d40b089551826054c0bd826b030e2a3c00d82470f550a7601f8663053a1fcc441837106be09d214ec663007e0dc41af86df10f609ac1588275949608ba12fc6631495046634a815d1a3a0d9c2e1837106be05843a6871902320bb436e8949146a162c09f87790ef61e7c40a87330c4608bc0bd82b116a20b0414e411982ba057c68a8a09132e2dec199858b0ac61c0408c420984961942102c71f0d49046e68e816306ce170c102811b0e32197413483670b8634740b1820502360a2c38c42059a3a058c1b385c311ce23f436e88fb0e9a1c62041c2690a0a122201fc03f1a12020c0f4854919d5046e08d86df0db623aa08dc8e90dc22422041c08306ce0dc42a482008107081401b8209007e057c041816300be234446b889b07fa0c942bf825f0aae0bf408d87690f9a04fc04b86351a1d0816104803f1a12058c1b385cd0b860dc4632820503da107c3fb88d284bf058c1b385c30e36347436f88d8841300fc041820907fa058c0af87f700be078402c80331932018c0ed420982be00fc684808302c608240f081ed18ca097c02b4209807e020c2e685c304ea107c2318209193109d601f815f01060d9c1b88275040a25f45578aa30aae15fc19282fd08c6046609f81190eed09d63d9825f8066118c64c420980662f7c3be409788660fda041c401010600fc0ae83670b8618d432486f31a1e025c508862704be279a04bc15d007e342404184010c6a343c3208d0506ce025c0b1837106be0bf41b085570412231c1c8823300c209d401b803b040a278a1c8c15d06ce0dc44f8821503b233c44f186e70401082668482091a1d097e687837106be08cc12f877d00661fdc4cf425f9a12343c3208d050b860d9c38e85bb0b9a111c12f83cf0721097e684825f19ed0d866848d0f02ba082451b430386060d82200c15d007e3474200830302ba00fc68e83610803057401f8d1d0b860d9c38d8400860b14e468040678416058c0ae842500cd020e01f815d06ce170c041871b1a3a0c14200ca35141e) (ReplayFast.packedGroup 6 0xf6335801d00aa0104084810702ba28341c8805d0612155c01f86010e222024403815f02761cdc01d8153170200f4196811a807b1cdc0ae884b02c224a40b188b70b920db40a9837106be23fc5c08a01066217ac4f386d5030e195c13a403b8082015400e810702ba042450681611252058c45b803f02be272400d803b0f920e4409d87ff0a52315a01dc05500820074084816102ba041c4948163116e006c1238a0d109600fc30085c906da057c36981710126028c01d803d0a66280c30b86150bae017435486a70cbe0c0c06980ed19c9024e0ae8163116e0db42e486d702e2176412389ff0fda013632a8a0a803b010402a803f0c02058c0af8093066600740268897113e027c04a8465133102560b1815f113e25dc00d8247012a028204fc16302be227c4bb801b059205744b0836d0b921b5c2ec8601025226645cf87ed0e9203d204ac16302be227c4bb824706da172436b85d913fe1fb432a8998809b0db42e4804106661b5c2ec804d0d2a01540ae815f021602544b7815d02be0154020810b02c6226401f8601173e1f8c8fe813b0dc2082200ec0550082024c1b685c906661b5c2ec803f0c020ed404f816302be225c44f8999003a264204fc36d0b92010419986d70bb2015401f860102c605740af816102162264485896f12c600761258465173e142c00e87ed13fe1eec051800d07910256020805502ba057c211409382ba057c464810b12e1013602085c906da0ccc369404180aa058c0af8041132e22ac04f804c80c704a4098888101f101360ae815f008225b40b0891b132e01540268093025204141a482f9131202540a0850d01ee00fc0af8041009a024c030815d12da058c45580631306265c08282f9131202540a0805506c204ec08e813101f60c94300875d0ec647f45a2812b0caa1774182410582ba057c02a8041009a024c4b6813b0e6e04740988129132e0c940b0891b0b920db40a9812d0266050408287a7136a47f4550872f01f21a5428386d30d0626ba099c50d059a2ada096c15f0082058c4558161002a246a095c15f06e20d7c39787310d32188c4c68187046904760af8163008222ac0ae896d01260154094804d132e0c940b0891b02a60d9c2e186d905d21c6409d873704ee050428682cd136a2a8408ac01501f1024e02680fb02be01044cb805502ba25b419281611236058c455815306ce170c04986d905d21c6409d873704ee05041668747240a0054050409382c2057c020891b02c622ac00a804d01f6057c020899702ba25b41928163115600fc2e4836d02a602844ff8093022a05043698105099a1f244c48c2705f20d5a08ac15f02c6010445580fb014227fc026899702ba25b41928161123600fc2e485bb02a61cec16684f706ae033406780d105f60be44c689b312fe2624278861304ba45a2049c15f02c6010445580fb01421d448fe89ff132e05744b6832502c2246c02a86950126050427b812d0e5e04ea049c04d02be01044cb815d12da0c940a98105022a0d5c17c8092822b057c02a815d0e0504160b0815f0082246c1628093812a2622026c0fb02be01044cb805502ba25b41928163115601342cd81050276045408e80a10ea2024c8fe8a86823b05840af891b02c600544554093820a057c020899701260bfc39c815d12da0c940b0891b007e18042e4836d02a61d4c4ff929d06ae1c2c166866b0da6050208ac15d02be01044b6816311560dc41af806100c6260c119804102be05744b680550276041407d8997007e1804311832b128a0d82082c15f0082265c1778054809b057c02089970126057402a804d02be01044cb82ff0e7203ec0ae896d064a058448d8055007e18042e4836d02a61c3c3fe8807101247f45c082cd058a05044c4813b0b161cbc3ee86950a0e239436940fb82be01044cb81631156045402a404d8dba04ea020c055008203ec08282eb0099041602a80410e7a0d8207dc16302ba015402081051182027e1258360809b057402a8041020a0bf4432815302be0d9c2e1804d0b3a168c283850d0a1628ac0a08a13120a04ec5c088f10db2217c3418718809b057402a8041020a219401f860102be013416082cd058a27f40a089f902760254049887d10be113c403809f0b0628bc355872706c1027e0b1815d00aa010408288c102a604543ee4095807e17241b385c3099a1a143e98718809b058c0ae80550082041446082fd10ca00fc30085c902a6057c2e6874706ae2d143a488ff1426047404a809f0f6215842ae804d01f628ac009838b06c20fcc2ec8400813f0154020803f0c02027c3288360813f01840ae8055008204142dd85cd0c4610dc2268a22812b054c02082fd023a2e044048747240a058c0ae8055020a230401f860102be025404f859b007600f4299804d0c2e024c181870e823b058c0ae805500820414460811588ca0d82089c5f90f1102563a387b1240a045404f404182c224f404a81410a1a1cec020811302c6239c0ae8a0900aa054c0af8b77120e04ca04ac041012a044c0b188e700aa00fc30085c906da054c49a811d18421b5c2ec840116ed047602a893500820254089816311ce058449e815d141200fc300815302be04ec39b8b77049604cc5c085a30a0e20245b987110d062dea020c0950226058c4738161127a05745048055007e18040a9815f06a6)) (q (ReplayFast.packedGroup 6 0x18c2324cfc52142132c84243bb854609f4131408b810e0eec0454635898e4242318c66904cd186e2bb81248c2f15d409246158f2a205a309c0fd01d1181e0a6808c8c0b16e413446038cb6122218dc61d0c320c6c2b787188beb196c25384868bd317f437745dd880a0fe216ac2cf05aa1a321e9c3d30bd9176e10982192195172e2c48c2c85d7143c17545b18cc20a722d5c42f0611168e32c85fb2585167e38986ee8b3b10b41cd459b8e2647ca2c5c7130c35160e2618c5c8a9b0e6c2a681808aff1bec0f0861e8a5b1964296457d83d207722bdc17702f206c40f842b7856e08940c740d582aa056406a4563832217c22b0c1b502ed157629e919e8ab7072401d45578bf2187a2aac4c522a512ce29d84b308f5154e2168bd68aa310b48cb40b784ae02da2a7c2890e8915360c892ba8a6f00247254535805e00ac12b81ce8a67131c102452d8e261a4210bc129042d14ae2028ede8a53467c803450d8a721432293c197030514368a484288a1714e48cf450785de46aa27fc57b09fd141624a84308a030f640df85f089ff181c84c81b31d9e06340bb824d06761d3c04d44fb8886081a27bc6e7036a05dc338817489cb1d3c00f44d5888608a431e445f8d221a2c16d845e899b14ec8a544c9801a3b32260c1e903b51106220843d01e512fe272844124b512ee219911489670e1c1fc4499887e496a231c4330c6103e607c81d088b32f8c23c444f87b2436221bc33b045910c626384788247048c06543ff89aa0e9a051c2d50dad01c619c814c80db469c1fb852b0a6a0ffc5db806d00e212fc11e80a316d616c2211c3fd16e1107e2628bcc880306fc6b8417188060fe4921847502e10fce3c7821c833b12540ce43d78d96460a1ddc597029907ae21281ea876b00a42cf802e87630bbc14a43a189964a821c8c2930bc10e2e171810e86e708640ef4325884a0c921b4c4c508f90d86052802886af029402b4353898a490a1a7cc5d200d0d2e0c5818f05a2075a1a4c48d08f50d0e1fe84c086670ec41cd432d8b6616fc223432b83320694729432784a2026a192c20b23050c26262839e860b08a48c14303898a0e72180c2a1031d0bfe2d985bd09dd0bf62c792fc853f03f493c864301cd03e610381bf031a03e414f42fb8332065c70442eb8a2a1444062804300550ba616d86d685cb057c0b1805685c30cd404d42cd866a0b12164c40309710a9e15385cb03190b1619b818e857f06ec0c64121894a048406442bb82c2057c061429f874217d20fec4cf07ae0e9a0fac1fd03ea026a14ec2b104cd0a6e10a844a84ef0f541d24275842a178a123c2ef22a1090e26783a6846b134c24f848684130ebc3de41d38a4602420e8c3d9074d05c6201838925aa0e5c9214141898a317209dc73b0a6d04ce22e878c826311743fa412d85f20afa095c2d10e8104762fe91dc823712c4912411583a60dac0e8410b8cbe1ada084c66923a9041e28c87e8820b14741da40fb85c20da207cc513093103de2b9837281eb19a413540d38cd209a204fc4ff0bd1025629184b50915024e23580b48107153c2d9854c80c708840c7405d81fa49e41b780e680ab132c1ce404d8cc60acc13340418cba1a3a01fc5690e3100f6126822c807707ec0ba403981f20a7c14d875c803b05740af80550276007402a8041007204240ae816102be042c485850d02c6226439d803f0c02054c370857d007625cc2aa82ff0e1e201c01e87dc807700e419380410afa1b8400e8055021205740b0815f0216242c166816311321cec01f86010b92054c2e6803b0aa615444b289690c2e25bc299824b05f610045c085d90bb6205c4b187310e5e0e2c312869707d2259c1d0896a807700fc02a804100720424085804d064e15f4370801d02ba05840af890b059a143439d815306ce1eb42d891fd25121cbc34a869712d600ec0ae816102be242c0b188990b9216ec27880cd022901360af816302ba226401ec46512dd00ee33487d1010500e602080550072041c0ae815f027615f42ab801d112e0b34286873b007605740b188b702a6282c23282e4807705740b18015116d00e6020805502be058c44f8897002a05740af8055008225842bf8163113e007444b82cd0a1a1cec0a980391332092c232803c8073015401f80390f9201042968527022e36e201cc01d00aa010444b82cd0a1a1cec01f816302a6057c01d857f020e227c4cc824b08ca00e44bd804d007a15542a9805d0c2e264a026c15f0082015401d810702c6227c00a88968073010402a803b020e225c0318055008200ec083815f02c6227c4cc84650496007444b82cd0a1a013409480f90ec6481401c80a280c7057c0b18015113d01360b1815f113e119412582ba807b018c2d88b6b014100ee0ae8163116e05c402a804102ba057c09d803b0afa25842ab801d112e143439d803f0c02054c1b385c30fba201c227805d0e3217ec33386f880770d9c2e186d90e321ffa00ec04100aa00fc30085c906da058c0ae815302be058400e81070aae042445b8929141a00ec01e83b50dae28042ec81711416142c39e8b9f0fda108c3ee403d8082015400e810702122334335801d00aa0104084810702ba28341c8805d0612155c01f86010e2220145a287fd23fa057c09d87ff0afa058c45b85c906da00f41a1872f0d2a1b542ec81710099) (q (ReplayFast.packedGroup 6 0x24545cd859704b6247c31e891912261a9c31281671a9502b60ab815902b60044442882b02aa242c0218003067a011c0a789170b22165c48d83f5123101460ac8157002220ac0aa890b0086000c0ad8885005e095c924891103b224545cd85b70b22165c05a891b1232011c1fa8916808700440ab815902aa242c0ad888500e620ac001401180220cf402180ad062a054c167809b00a202ac0a785b3024901460288011062a05640ad825b067a054c167809b02661a9409840ad80a200440ac815b015a05b418781a903de06a40b6830f01a906a60b6830f06ca02b4028804300220cf40ac815b04e649240d4427380a2010c1da41ef903204c403f800281ab02b402880d5002106a60988173816a16dc0a7416d80a2010c2b84133849e00a206ac07900e6056406a4131911622240ec888e815b01440218011067a054c18c86a506d604ac0ff405182a600440218051067a0b4c06f815b06ee05240a685b30b22049405d80bd06320c3c18e84850de6487c056925300fe1fac001881f1052208c3548820815b004419e82d301be010c0a685b301760494187921f063a0c6405e85910b6e054c0288273004e05b40d981310c4202b2098c15b119e235c46a88d10d9e2362056c1ef1a8a079c643405181be0b4c19e8021029202ac03c809b02060c54139404380220cf402180df00a202940a440518022010c06f833d029a004402180df05a60cf40a9815b0b22165c2ca80bb017a047c0a484850136459c8c188250e7e209c4148823049a05e423a881f02622082021c15902b6010c05280331032000a021c011067a02b40218051029e16442cb800302b220d441d83f5106d035606a8003105e076441840d59066000a056c011067a05640ad8819029e000c2c885970096225444983f51121013e19d83268023035400881a902aa02ec09986d706320954027802123e9004606a815902aa004405d92128023035400880ad014a1b5a056c0d5002206a405e86d7015a008c0b681e102aa00840118173071a0d3413c82e10702213c00142e190a2000a13cc84d000506a606a815502b2484a06ac01102b2054c0ad8155006603540d48887015601d449281d912520c3c17086b48353035400881a900ea0b4c0558103006602b4011816d004201dc0f080fd020202ec05e8173071a07bc1398359173a04942d9857704f10d3663981e71a5109e63798155055a1a14069826909e21b4c35585d1074617cc30f8da11b7a0ebc6c74273a43a062c15e41ef83d207b463441a981aa0784008803302b605540d4830f063a0c5445b88c503b222cc07e81ef0fd607a40f6817318d107be0aa815b116e076445988b506a20d3407e80bd0fd622f4457867303de059c40191df04f106a62d685a706a20d340ad8155024a02ec05e85750aee22d445e88bb118a182433981ef1006477c3e782790936059c1c088af004e22e206ac011006605640ad815501aa221c45883190d910356008803302b20554055807701aa0c645c981ff173a06a4496892b07ea24ba0d4c021017605da06ac011015a00cc0ac81551246008c06a816d8aea106c05e922481ab05540ac8923002200cc14989d501aa03f462f8405071e333a008c155052606a436080110042008c07e80bb017a05cc139804302da274c4ec8385071a27541c08c73001634a21c2c46f0c2e0d9405a416d82aa0e140b68169138d0e1606a8cca84e71b040d48011004202ec0b980bd00460554099800306f22144422884d1092059c1c28d288267211c00140118022056c0aa86c1116206a4169829301fa02ec05e8133249222cc0ec88b7061e040c09282730aea22ea099c15502b622d44588159115e05cc0b38ce9193a1f64665401182b6055440e8011240622ea098c1671a7100460aa815b026222dc12d81a905a6040c3608037002602f445e813311660044139c15b02aa22f41fe8027036e22e41c68381194e084c6b0401182aa056c45a88b106a20d34457816704e61e6c1c38010826705540ad88b511620d3492488af1186059c1c3813282631b0401b815b02aa22c40d481d91166492445780bb017a22d445e816711860e1c09846c183520c6436086c900921b5e0ad8155103a000a364c5a706a20d340ad8155173a049405d80bd118215dc45a88bd118a19cc36788b7066a0bdc36c86c88d9f19cc2d38351069a1b7c364d2830e1906a60ac815b02aa221c0d486c18632013c36085bf024906a60ad815502b2221c1aa8351068e16840a9801312461b2449481d9124a492419d8251046608b4490862302f60a8404d8315124e059c0d4878124a633a440882ef0e6224c2364c15502b2056c443882d04b61ad402180028d83013c3ac46b5a5fe031a30bc0510c2d1aae4fa89d31396284c354c1670d0107060e081748c0b197414486048d4b0c6404d82530d491a9e12a825702e51a9612a802887cb128c301432f85a60f9209fc32f027d0b8616782e08d2f1974364468b843e468a343c7130bf61bc215ac2a504fa099a113c227056915c606180c70ae20492342c65d04d10f9628a8a70816702cc0e583e500611a0e341853b0a7e43fa341d02d0a724082340c681201614e47ff46818a7e47e233ec28304c519c633890d10a7e4042338c5390a764072244c66909110ede15986b681db0edc27182b3009a02fc076465184fa) (ReplayFast.packedGroup 6 0x78e00a81f683b300542dc41a3802a1b3209cc0150271058e00a8584803f005400f4161802a083a0afc01503c5057600a81a2827b005409e4111802a0442079c01501e5026e00a809a81d3320c90e40998a720fe202cc2b30ead00761bc811c803710b457d4015803600741aa83130a920b840b1834d03de076400a837902c248fc1a3853105160c74015827306a2175a00dc2e10b76170c1a38546802b0b841a385bb0b86057c0b1831306e20d342a48547003a0d7c02c8061045a03a41b685cd02c20aec062828b04b60c7401581cd013211340ae8213002a006c1d2827881330b8492e81ee80b3152418982e102c60d3420b805901d217242dd83670b860dc40b08385193e32f40038347186232d404c8cb109de131410081e91932151c29d8ac0870b152418982e1069a105c01983be82bb01640ae8cf11aee10cc094821913d10c4e2a482e100b20db40b1836706e20d7c0b083130016001c615834701321e2c64082e507090c4e170836d02c60d9c1b8835f02c247a40028c3901320e1417083471a7601643c582e587560c0a170c5cd0b8610dc20d841906260b9417044858cca476221cc66909560a2c34844378872058c0af831300be10dc63a4439801a10e41a6c16302be0d3223ac5230bb910e60078438886f002c21b44398a9231aa21bc5491a550f260f381da878f196c961435186260dc41af85fd06a208ca172c00105c90ed62fd824887471904558405981d20e8c630805903de058c0af831300be17342e18cc907fa488c66b8347083217ec0ec80010bad0e8e0748549001633321ccc3ab24490c762e485c323c9005600a831d0436313a1cbc19902dd0e1663e800b1a650dde2198bd681d303a400e815d02c2039c1aac25b05750c760b1815d063903a62dd85c301d2151a1a8c03305c906b614982e301e901660b1815f05ca06b402c40e982ba057c0b080e8869b0c4c02f434782be058425480c4864f084c0c04019843229f200ac16302c200644658015126500660b181610032005c4464279885e09e46d2401b82ba058449c89e900361d9218ecad911ba01944f243138a920c4a00dc16302c224e446f801b14990c4e0d6837106ce07fc100816302be016400082e183de17ec0ec85d684f310b42198cb081d303a423f80c483df16ec2e1854b03dd09ce1b6837117c9095632f85e883df00741b3835f05ed07662dd83670b860d7c33386690a8a0bdc00e41ad83c20ff40ee82e3255e00720d5c1a917d64ba407941a9895a12bc07941738cc6099a0b6c2df02cf094c0ea415b8cba12820acc59309e1055e28c920e808312c402041558262063c19f809a82a70244244850f0b2613d20a8c2b1026104ce38b871d0a8215bc2444131831a093c0c740e5843e062a071c2210c79036e18882f681ab0f5401640b98a260ba2056c66305390206288914480ff095c05c407d8a1e15bc0794077867a03ac0a5406b85e62f62028c043223614fc81740438a7614e481c401182b6055c008804305a60144035833d01be02b440d8077004e000c450807f01020e64452925b029a22a41cb859119f60244455853b1b3501de035833d00860b4c06f805100ee056c0088157015a206c8b382bd0d2a16b42d383470b42000c016807f010201f444e8399114a053410a88a90b6616dc2c888ab115a1ccc407920b07ea228c5cb841b114e0dfc23a8496815b055c0a9802100460294055807b00e6026c001837b06fa20fc4208313015a0e5c42185950a2a13ba056cc7b001634c203bc15b02ae0044021805100d601dc0bd80df000601f619e80610b5e0d541a385a102ae056c03f808100e622741bb814d115222942c88091115a18ac10e87930f221f1c40984390e66130c2658cd480ef206c0108079031501ae028801102ae056c0aa8899107a01ac03a800280d7055c00881550086056c44c802112ae014405287f1002625bc0ab815512b620f40ad88990b5e16b41aa83510bbe01f40d582150b4a1fb43dd83c9000601dc4b389750c7a01ac6458d0d01271014522407d8f021f9c5ca862712e9014602180110b5e0d540ab815b02aa004c02880ad11321fc4010895712de177c06a8967012601f412a895b12b2036c3c087e7172a195410c81ed18b5036e1aa8351035606b410981e718b503560aa815712ea177c0aa81570b5e16b41aa835102b20a4c31285a50fda1fbc3dd9273078e06ac1cb896b01c6036c96b8c9480d716bc1aa83470b4218942d288f70e610146021805100d60cf406f859702a101ae021801102ae056c0aa88990fe200844ab806b0bbe25ba035c15700220554021815b1132008405780230fe20144009806b02f610dc4ad82130be232e2035c15702aa255c2d785ad06aa0d440d587850f021eec3f383c7072a08dc0ab815512ae188c5ca896e80a3010c008815702b6055406a80e500460e9406a806b02ae0554008804300a2259c4b580e302aa0564149842f01b63252035c04300a201aa072c89901ca22a206ac4b524b6010c008815702aa02b43f88967072e01ae657804302b600440aa815711320084035820b0426062c6b340ad8086014619e80df0291010e008804302ae05640aa890b067a056c442882b000601444878255008a05ca028c15902ae00440aa890b0086056c4428051004a11c448680ad016a2474128891103b2)))) (q (q (ReplayFast.packedGroup 6 0x1d148f586de804b11c401280b68dbf4ab435186208d4b0abc07542ff8d6e1ac417f86a50b2a144c07946dd88560e4a36dc20b07851b5e2c9863e8dab164c31b46cf842a3dc2366c3af03323502364cf931ea63d8c7978ced1f451b1e19c86f8864307a4766412d864204b2242c4850d8e430c26290ce8d8f131c26590b88d1f084c10c90d282af055c369419b827a066a2dec337003d14b6145852c803310d400c44e38566138c27a45b18b620ac434744f58cd21ada178c58d09ea16f42a5428586f60acc33182f10bad09fe13f828501351b0610d844a88b310cc96f85a88877102465640478d6a459c79280491f9636147e6843b0f8a0eac1c78047244910ee35a8002808f4aac0238179018702fc0154049801a3aa40078fbb009249f47e84049801e3eec143800f1f76003475480091c2e1ad40bc817708b23f3c09091671e4a100c92592631f9a3f4c91080490192030c3638027074e0e9426c843a88b3003c7dd8179001a3aa435a91671e4a100c9258fcd2442116402487be854b09fc152923e8d6b0df47e783791f9612cc7d546ab8066029404546a983920f8c2f845038a72469a236c6e10c650d161be8661149502d61f08345020202d40db802e80f70dec03d844888b7116c2ac846c8727156428187d70f820e4a353c669055e1a3c13346a58b6e171427741078a32041c98182668b3f19642fd859e8d2f18c4347c68b01e9180e253860282db0a448d7879702da1a3a345c30b059a04c43454695850601aa345c74f013511fe32d86e908fd1a1626b84e901e505661d38159074919ce33485788cdb03f40734657a4f203f42ed84410e0e4892328c43f0875185e17b82628adb15b40794615851601322dac28b0eb50506143866302820a1c90e456185162b3c34240ad815a15848eb82870a8a05e416281af05520abc0f192fb0a3515860568431a3ae0a1c10782a905890ade08f851a853b19a4316414183b2099a056c00f0012389c0a0829d015a003c257803300123904700842f056e389a14ec29d001e002405684af1c4e00cc700843124b6109415bd2d5056d10c6270823b0a4a3924219821910020ade57d8e47068e393214ec00f001202b42578e27006638041bf8e45053a390415b84b509c2385409480dd05260634098865103ad0ade33685bd0b6a127c3f0429d801e002405684af0066185c700428f82524822056c009001e02b4713800306fa05062598e42815b002430a8561092a48841478141015a10c473b41418ac20a3c0a08614815b0a1c056428f8cae15849108615092a0a740048e1b001207dc70f83af12021f147128dfd056e1a2c1474657800617548e3428fa3ae0a3a2b0c0090ac246b432ace1d0c4f475c14382af0589187e1be91668ac346b42b0461b8b1a152a2b0d221001239b414380ad0ac23a0c1d08e7a8c2b186c148829d235e07ec0f0820f0c2a488400480030ba635a430f81a71a063a3230fce7124c639ca30dc0090c2a07dc0018e8906f639d430bc42f06e918568d6829d001200547068e8103ee2a047448e750d16475c1d787bd1d260adc147c20f051e026a304c42f24bd0a760068009244237bc0fb8df3075e000c2ea837d1be21ef46fc82870539070e04d81ef038605d2302c2bd035e026a2f9c35d055207522f4d04319c240f22efc42f0ece4ab203ac1bf00e9176e33182b5015a0ac40a8826b0a92063a2e6c4df0acb122c17cc48724b61f942c785650d8e03ca178c5d10d6d04b617c812d0f460bc2287c58f08ce03ca237c51d0da50d560e892cf0f3a081c287856d0b260d540794251879e137c1d3407583160de41f188f3005a11bc0018075008e09422e4c21f03110d6620b88f2845b0d641b2822c8b871b1c91245bb8cba1a4434285a78b4e032212ec25b04ba1bc22dcc3a524b60f3427380f28b670b740ea43e981fa00bc014847107d116be25a829681db1bac07645ad88121dd22d3c3110c35147e011851e843b1ccc30a821c84670d641b2823284a3094405a45a58b1e11322d0d19b0f6e0b7c9658ce28b230cd40b140a18e6a29840504015802a056a2c2c65b0956121a236c503070248321efc3df2449092e1258eb503da400a232c56d08da03ca050c465014115ee2bd908303da3b2a2bdc1e903ce3bf2082c5eb020a1b5432b86908aef41647da8299202d15be2ed8f5e8a930c2c19b809a84f30abc13c42c582f205dc13182c502c515160c5818d02ee05d4139c33b04e514c63a782af050605540734525a29e07f407984d9093113de0f68bf509cb1b7c0ee44af801200346f444a183be082c206449b8df219c223fc47f0d21125e2ca84ec890b3f347ea84c31f9d11062ca80e709e510ee21d80f2886f105c956441988ce016a03bc077029d0efe0f38ede871307a4828424b83ce07a476040a1849602821c2c58f24b50dc607e80c300920c642b8436d800247120afd26709c2057c17e43678b22165404841bb836e06ec04d435f8cbe48621aac46707b60e3a17ec48705fa122a1a8c65b094e14921a6cec500663d121a3c37d09090c761b182d70ae10c4e28784ec85c31a0c1fd42bb875e0e2200ac0150c0909e600a869684e70054272404f802a013a0d4c015035101f600a807c835700540d54155802a0552107c0150af507de00a84f683eb005422041f1802a07d20f7c01503e1) (q (ReplayFast.packedGroup 6 0x1e168b38f3485db0bb43bbc00f1ffd0bb600782ec8ddf0614346c20b25690bb6334837d14961a320f2c215085a29f209dc1e505da04ea346d005042a458407a44758a461e7a1ccc777073211d48068ffb0d9a408a23ac3990eee1e1434683990eee003c14990010f4e0dec7fc810d25ae199c8018f350bf648f480384950d762a0433a8eb50df611d4377468d87321ddc3468785a012412c80d86cd8526464a346c3990eee1e6c346879b05261b343c287908d9b17ec366919520211b362fd86cd23391ece79d91671d751b361bd837d207640bc36690408d1b1a343c882930f0b04348c990468d1b1964389868d04b61a1a1ccc7770f0a0e64815877b201a40ac14985fb0cce4b0c80f84c3187a0f121ccc78d001e043480187811ffa130c1cc839e8f0b1e143c547b18c8e413a0fac1f5074d1dde3bb878a8f1b003c80447778f1a1ddc3d7cff9001e40323d6c10d208d1e9e7fd900104123ff23bbc7850eee1e9c3bb87ab801e1dea3d3c00f203e130c333826b05c6077c10a839f204e10943da47779ff63ff41a7c78709860d3c3bb852c8f0b1e9c3c247a987564a6a3d3c00f0f351e8e086903c8f3f12d4048479b9ffe1e561a387868f271dbc79c4791821a40523c7d1671d7d1e363c5837b0f1a199c8ec877a8f1b1e0400787868f1740243c4c00f20551e1e08690028f0b40841a3877a8f030dec52f477f821a413a3bec1e923311dee08690248c87039c32180ea8197032c0bc42c7852246bc25882c68563131418183ab257d05461588663031a05446c281d705be1ac23a0c4c30e8104ce8f781328ef3062c0c6820b052629f48a382048eef1234480467b852246bc08d8027019513ae3ba86fd07fa19ea142c4eb05091ace07e84b10516031a065c4b101964ab2025c37905161d3425880c9061e4ab40258002815f02bc0e58028839f202c0e7929687c30a1c1f0450f90164a5c28781cf84ae0b440e7450fa44249e433684e700e5120e07e82bc878b0e743c381828167134c24586ff01fa02ca121c483078a090c287925a8c0b137c26c84cf094e117c1e580f285030a0404d41f583ea0e92251c66905f3138417c8a6a85131cbc8a784a283b318c40ec80d282b70a2432e815b0d1a17cc1578605062209a2335c63101a60cd415e82d105a600ba240c6610b990f861b88178873310943da842d200903ee07d842918ba11e48058ffb091a0e641f040fb896a13147d4877701f649e471340fb898a1ddc7d484b50cd617641dc839b0b3a109421790051e6a17840758ff901f612042e886b28eef0acc7d4477389862eb21f0c3e11ff60de42ce87bd200a047480443e1892a11ec15dc2bb07ea0dd213bc0f30ca209da1eec3e107b91dc61fe84b88edf459c75c45758d16099a2b6c4670ad904fe034813e809715d402581248373026c0dc82bc82af0d6c3b7833502e61d6c0ab476f86b648743a681568edb002c77f41f5899e07d23b5c1e723311da62178f428e5332b45e187288d5f0f5407940a38d5e028c35b476783ae0d6c97b47659ca639ec0cc8e428e9719a42b245178a2e1444290471b81ee1d2c38d47639f1e1bf47c54483894e196c241432186423c240f3908e864307b4190476184a631e23afc12701191d760fa911f01e5117e32d845f0ae60f121e5c3cb24491d6632f8c1e87bb0f740794757879e4b422a0c6650a82461a3aac27d25951d4e10585c08e970c5c0bc440f881e0f741c747498cb6292a3a3d28b24451d0623c92330f79122e33280f3027a1374245473985de1ce239ec6610af114d61e8915d017e14d239dc00f0012385239cc53d0dc90ba6331826705d21ac231dc26b0616099a264c00f0991120631d84808e6f1cdc00580051c7d1cde76480071bd91cd600792ec8e6707b40f48ec8835f06bc0d8809a8e630de48b385ba848335041208bac8e5f19740d1845705420aa404d827f04d20c44348421d8c560872396d0b70a7242aa06fc0df010d1c9e0f4816e8a33146429040b981721ac2391c723005d106e233841a864f0664193412385061294091414f802230a2039c0fd101600bc12b8073039e0d6c0a7472584261202391c10102b11c5e26c84a3894603ca099c27f0e0501ae099831700d509561af825505e604ca2ddc28b0b7517262618742836f06dc2e44711885e465a387c4c501b90fa611a83e88e1b10441c6467784da19dc12e470b9f3e10bc894418785a2061a384c337061a164408892408a130d74284461d8bf21872382c1bb0315015e40680568e0701ac91f82a101351c062168b428dff1a5404d827d054648fa337c2ef06e50f3617787c284870f34121450984ae022a1ffc3cd07fd052e284814b0b2e496a20ac2dd0cdd0d2e119834a835306a4079841507191bde0038e18887707b421d46e98672021a373c3fd2445032e5c980ca8d9f1b9c3678f5a8dcf084c10c90b08b5f496c1d585ae8d1b1a3434885192605118e10d8462813f0ee40cf809e8b03164c2c043319d3a079c7a64187849e061c0e642c1875e0aec8ba839c843b0cc410e4039858200e205ac5c50169181616886048b870f342e146df8dbe05e21dbc663076d17ce1ad85f28b7712c42dd407b8b2e01ea257c00f095d1b8614881d8810311a40404041851601022c8c2d10b21159e22183a48a1f159c28744658a2e119205bc41703f6) (ReplayFast.packedGroup 6 0x3c805848104190ef68b38ec4871310bc5db835f88ea0fea15dcec1254e1e6a106c37d1ffa400c96a8ae1085e18ba0f2d04d20921e7c81841198122027c0078118826f411481f879f205d04668058fff09023ff43cf83452009027e04881190576027a096c6cd0b6903a60cc81e90302060c1068397025a077204fc1e5204a04dc0f4865f06be027c2fe81dd05c603a21afc1e90016001c75c8e2b051615842da804d1e720ab40ed82a584161aaa0f2c13706be408c0cc84730cbe0794152800700160c9c0c181811c563ae479c8293041600cc052808701720bfa152c5fb0cbe04dc34382a505ea002c75c81f10b150d7e2fd865f2586407c176869b204d0aee0488119001e04da125c3892332415a09bcffb026e400415d90030806092c7fe83f7097210948d090048497400c1bd811d200a190410a846303b63cd4540824a857704dc1af900108f6079415d8ffc83cb17ec32f92c2826f04dc0f28ffc876f1a1493c435f891a1254296900683cb079480192d515c20024212842f085a148c0068e271e6a401475a9183077a0d7a0f2c2ed0d36401209bc65f06f6476480180091c4e04dc10341198232180a05cc04d056602e41db41198122079408c837d20e6003c8118275204d04667fd81192006100c2e68ffd06fa41cc25c90048b9b197c2e6411986fa04620f2c1e50c051a6e10a842d0a990bb63da92b5084a082c2a641e581220bb41be90730d360d1c0f2469b801e027a302c19725510bb67fd83472006100c1be9073200a0bb425c8ffc85db137c0e882ec8c071ddc81045f5a07a1df481f41e5801e409204fc77d204d0246048809f03ca40442fa901d2036180c3d3900e8c073fe434e92d88beb027c048901b14d21e421cccd851c5106861e787be813f068404f905b201202441bc839920960fc482180071c721a7481b919305261e347db8577898a10a21ccc6732086001c2ca8e3885f34ab41fe8098813f068404f847301060be404883790732012c2fa80070c0614e4302869b22fe11cc0c181810526082c3c68faf232e1544212863d0aed1e36001866d24f201cc28884968d3706643d390308c0b04547168e370dde38c426181990d36238a301c3791c7640e482687bd19da0eac7dc81cf800601ce0e780728beb0be41cc80910342027c2fa86030c0a1a761e887be8c0b002c3dd46039c7641341e8850f19da3ee22fac00705f111de04c92850c150e6604f82f9034202446928007073214e42ca84771c5916563e392ce89a748942f685f1095a44ca1ccc7412071027e17c809103420e6404f837907e240ec82081991a8245fc1d58fb11a4240bc0c183b9052638bc00180738cda49e42ca807287e3117c33484a9236e148417884d309ba152c2df82450ad60e3460b83f088bf19a48c584a9236e091429084d90a95027e04881a105f20e642fa845f207640bc0cc8183013e0a6471786b31f6117d609d8d8507c7001c71743998c0a0e6433990410bea40f437e80071c5e0f8c967848d0cea1ae42f645f5800e38bc1ac856380163af21cccd250c0a0de432e85f5000e38bc1f188f307fa0e6481e84e589ca0fe21ccc56314960e622fac65d094e180c2fa92cf0b1a12d42a58245071a0eac003839d1c591816339904485f30684048900b05f214e42868ffd08ef130c3de923308ed179e1bc8a4a88bf129c2fa860308be186a17ccfff03cb19cc04841a181220de40f286050342412c0058ec322ce0c9c7a141a18c0a079404882f903420fd43d681991a8245fc1d585e7021a3ecc193800b01fa3d0409a8ec085f329a404841a186f2068491e85e71b0a0be2322c0071c610f2e81d8199079518160f280910c0a349481b8c6d1e86002c319cba11d8518160488a691a4a0de48e782f9821a0be22f3c007021a38ca1fac10d20a10f2e0d08399a55240fa17cd033209e454c21682150f621a743194243879605720f2c091201229a43c3413b8c0a090a089c37923b102461cc8113205640b47fd900d01220be481181e50a7206641bd87bf075635042f390290cba04ec8138a4b204a0c9c3c6413b8cba33d43208b490c8a0b8c135829302750be6816902b000e38ac3db81e58f4e407a048c113205640341cc8ffb20420be480f900d20423fec1be902b205a19a40f290250f92148c04884b5073e0fd4272c1e909ca18423e4d1a70f1b3ce41fc852788121dba0f2ca4b03ca409a17cc527204606648bf8fad05f213841d3865b075635048144527a05a19a42518fad05321e342918091096a133c26c8527040a38ac813918704ed1e362518fad0532149c71591a9040d044e089878c8f8f123430547c184160612089c00f02251efe0bf83a68f7738c46f38a81064e37fa34dc6990d3a29fc34d8a788f6f07440bfc4b50851044e1cc817f08e6402c34081131ffa1e9e261842882270dec8cf900715c2400c2ee8eb515023cd42d4811320091e7e216821503be11b41fd478589120bc429046efa32638c2176c0091c4d05fe1cc82ed02fe1e7a350c37d0f4d05fe0bf877705260df4007900b20064b5c570862f89ee1e1475a417f85261edc32386ef207d04ee38f821523321a8431781df027605fa3dbc00f06fa0a4c32387a720090bb6176879e8f4f19a4525479f801e3fe2176c2ed0eee0df407a866905c64a9c0ee824b001e1e123cdd1671e81))) (q (ReplayFast.packedGroup 6 0x3c81584c303fa1a0c23e41fd8122027c0ab81e5001e04dc7d68309084a10b4217800b000e409c79c8eb9060a38aa0f5c21f064507960ab809f1ff640241a787a72015055e0ab81e5001e407a0f2c09f001e40ac0f2850d205907963c0877a834714e42d441a18cfa026a0b9c1e11a2d055e04f8ffb1ffa40240ab90030806338404c900a82af0dec239809114be1a04294837b14be402c32e92c304f2292c0d18fa9200a0a4c299409f8c06027c2d88090813f027c30141378cce0abc2ba8bee813f027c3c541198d4e1e12074c21906e616a4219846c813f03a404f80910232055c7fd902d204a04dc80f837d0d4e3eb42658bb71e72149c27241378122408c3a58697096a0a4c5d681372051055e0748119013e024400790032016100c0048e27200219a40ab82c11ff9055e34b829320021d2c25a84d9099e08145d69005200e09dc95783e4823303a404f8091023240b48118157203e05cc3538fac82e70df42658701176e409c79c87490bc240a41498bac82af0df43a58697096a0a4c1028bad204e1d248144119812203a404f800f0231048e141811f024209dc28d41199ff6402c80086a71f5204641d08ffc823319a41be874b0d2e12d4149820514964012074c78b068e1eac3c3409f813e055c074809f012205cc80f8119204a130410585c124b10466815837d0cd21a9c5258fad0e02409a074c09f01d2055a07cc26d04c503a604f8789012204640b980e901f240b43a58697096a0cbc14982a105520814813845702461492074d02d078e1d2c0d181a1096a03a481341238246026a0d0d14f078e07f43a587170e5d05ce007809e826f045c21c85690d89046608c809f026e055e0079020826f0d1c97381372056414c81b82c920b104de1a387aa8233027c0488119026e1e042f441378f120d1c3bd834701f204340048e328233027c3c485a30f55027e0488ffb20123ffc04f900b023204dc7fe8157200a1a8480184030012492c71384011e69055e2168a7d0666082c2e08e26826f02447fd80f9015904668058fff06fa024432d85d702323ff409b9003080600249258e271e6a10042ff4137a0120df43a490050d4e1c047d4411986fa196c2eb9009012204648028779037e02b208cc65b0aca13640fe828881f70df43a490050e961a5c25a80e98526081204fc7952011024604f809101d203ec23b901c821710b42e34091813e024432f80e90226405407d8ff903d2042c807800709820774714820b05c601647d584c50612002c5db84251d6e460c79b410b813e3fe40748007073103ee04f809101d21cf480840e9813e1eba06dc3790f31028e2fe818303020a4c105810b03d618fa04fc0a30232027c0488137092a036c33180e901f60664331824a81f73ff407d900681d30de4818904d0a7207941fd83f90bce10bc8238f3f08121e3a06dc66302260de408e8173034206640c0800b042a03a415d404189620104145874d02ae036c34842c3896210dc2dd425589620a2c161874c83433ff48019005042a067e216880082e74004823877d209104de04f8d850122198c0518119013e04dc0b9804b000e06843774173a0023ff407d804b200d04de09b804b0cc60ad400386ef05261afa09bc6632002389c0cf804b03060a4c15a86be8147046404f80910cc6118c051813702e640ec0cc824b8306068614982b50b9d05ce08c80910cc6027c0b981a103322d7427a84d105d1068681884a9236e121c25a84db073a152c1d58245071905ce04886630232027c1bc8113034205cc125806b0cc607a407485fd0abd03a636c8d0d1a2203a2125c06b0cc6412481882550bfa148c37882e322ca469c95b41a18cc6044c3be8275208d05ce08e904e826f198c1a883cb026e40f495287311e79028e048809f0232118c331804b014640ec0cc818305260ad400381730a6a38ba051c66309be148424e80a28233046404f8091049612540d083790cc63494172825f06720de400392a7070e165470985771c590e1e00583bc8673013402c82b306160b8c17b8007067219b471b8e3b1c6614e458642e5834234943318387009a0164159830b05c60bdc19c866d000e454471a41a188e6402c340900703423ff41bc869b200a097c8018b0d07f20b8c1fe80591f520b941c744958096027a125c495009634943318379023a092c1c3c379070e4a9c00582b10f65092e331811306f204740268059056609b417186b10d72001c125867903be123410a92cf1c691256331811306f204748029003042a200434d84251a9e3ff208cc091013e118c08c86631a4a1cf48228137092a40f209bc5e7026d0ef61de8f44892b139400383fd11e638ba231c73d1ffd04661bc865f023a044c08c873d0be90e1e7d7869b1f6904661bc811d1ffe4014128869b1ff9027e231809f023202441c38ffb205a408c331919308520a4c25a86b688c7027c08c8091070e3fec8168463203e001c71584950aee3eb224ac663009a016407e830b08eb0fbc17b4463800e1edc71543878232027c007900b041b02641c3860a82330464048809f1ff60834231901f20460664810837d03060a4c27a84b5176e3ce4005876e88c71204810420da0423fec106837d1ff640b481281e909ca4a8c2048792841b0df43308a4b204e085434d901f09be07445f68e2a82331ddc04f81190122) (q (ReplayFast.packedGroup 6 0x1a5433382ed04063bbc6708ef5056a0b2404d81cb0156088c12c42d59cce0af41b48fde8597003c020807705963494540844f0e6d0b2e003800b05aa0d3416542d58d2a001c005800f0cce3ba472f9167014a0af416a82eb070e43b467090f307330ad416483990d550e1e34a86670bb201843008387056a0b241d0c4510733088c04d438788e643cc27984c7104e193c43a42eb801e43bc144c28925510b5672f8fd7057b199c07e83ef0dfe072c14bc0ab005105ce20681730c3909462da874d05260cd43e086aa84970b5415e42438426092a11ac579222905860868eee80ef01dc020412d85324b5a07dc42f04261532068c42d07f502ce2618bcc80ef001c00780b300ee04b433285791e4e058414b86eb072a05ec311842d01f608548af823704620e1c05f915301a224e2059c12d0a82199411a848b02c201dc375811709c6003c00580b305d6383c70682fb1c12380c6f284a90e1a07461d58d40816719942bc80b31c0505860038077025a003c00581611c0a380c0ae8de482c3003c03b812d06fa05ec0e8816100060e640af8f6d0d9e178a0b0c00f0cca05820e8c00f0cca05ec0b0824303a20d1c7b784d9099e150413b81e90d9e076a0b0c5791ed1045e08b85850e9a0a2c23f407780ee04b400780070cca15e41a392a51cc90576254816108220572121c2510486129c2d043998cca0db21c6c37d023901de03b852f02590e1e11b82310d9e27a2175c37d02f6184c17581cf09ba0f72175c3950cda0fa41498b5680ef0bac096807702bf12a41214077a42a01dc0af800f02f61b3c19391011fb60ce62198b3c82bf19940bd815f07b2074426784df09b2150433580f305161d541e942eb801e04b433282eb02720ce2175c6eb0cca05ec05985791fae084c09492e7046e08c4877843313d101de3328a6b09c203f40ac854300ed056627086128167150433280fd07de02cc309412d800e0c440968e0700163a740078f6b02b23de41758f850332199c1bc830503063e241498387023a3cac14c8f8c85d70de447983fd239e12e47c4415982f60f441aa92210a1e3e1413a8f89003a0562096c311000e003c096928f1c0504b6188800b001e0bac947812c87170fe41fd847b08a610ac2ac845b073a12dc906412d9d3232ac29d8667071a3db40cc812d1ee60fe41fd847b0302060c24984910526107c2e5838b04d504b60968f6c871b14ec05783691e4d0bae188800f0a760bac1c68ba71ef6066413a8f7f069f17f41a7438d899a3da2175c34d089e3da20d4c455087e0bac0d4424b849606021c3c5fd06f2000c93c866d006a0bac3ac8496817316d405c434f87f635640c0434d8dce23ca19cc32721d5056622a82eb02b1041e3338106815f199c07e83ef015e1bfa0cbc17b032e1d92199c65f02250cbe0058ef8864741ec0068ed4860b085418243118cce4a9a182c64722f6077a17cc2f91cc212b41ef42f987ce040409a42e5801e1bda164c6670f710b0633281388577178c7764297a5ce3dc2144c169233109e60058e9c80bb0acc02e8058849705a495141fd801e002c77641e58d2a0a2c3a685b50ae20bd4169848280631c1c01841a1a2ce3be2083c7130a5a041c8b6413b82763cf20abc3b90b39054621c81170e9a0544188865282a310e408b85850e2a186a09dd1671d7903ee8e18520813f0e940ac85930b8a1132033c43314f9010e69281508083055c0f2809f0082019c0219009206e416c2e3800b0c661da2048c2af044e063c09885e10416190c0ef841505c60682021c09f012203ec09d83790086130c3888429070d010e02187831f5d04ee157818f04160de48e8813b03be002c171871104c60d3429880bf05f104ee157818f008604ec81a85e10c8603f40038e2c827716a400587b282330abc1e040fb88e63ff43408a9280cf01040f2809f012203ec033904281f701040f2809f012203ec033902f02323ec42658bb71e7a2e842b14119855e063c636820b1e7a0f245d08ebc81f701040f2809f01223ffc033c4a9023101060f2809f0082416c22f90430d3a40240038e388083024404f8067008234940f280fb1b0a34841d5813b0c8a001c71b8e13098e0a5a09dc2af031a04c40eb835b06c60bdc1dd404183ca010207dc2890083027c32e804080cf019c0f2809f01f6092c22f8d25208a40f4820903b03d21bf435d861107fa19d4003848d1b3a38ba07dc13b1b0a0f8c7ff4067813e079407d82791a4a027c1448d851a420eac0fe80670a72171c27e8425091a453492d40679c76019c82642898122027c80590071a4a40042e384250b5e348213cc2c3013d0956263842881f7079404f8d850496024407d82550ce634946908e2f20760eac033425588be4102125c09f08be3ffa07dcd8501f60f8c09dc757027503ee7ff80fb201506ae0d584e7093107f60038e3683cb079404f8379012204dc0fe824b201240dc7db800b1d86459c3b483088497027c048813703fa199c089810d04f240ca0fec09f01220794239825503fa402409b869523de001c71c83d103761c8a0fec667022604dc12584c70cce044c69281fd05260f0212ac09f0493199c12a824883cb027c33381130bee079213cc379239e199c089877f0e02092e0868fb283fb1eb45d683f483cb1e8c821409f813e055e2ed8090813f027c239815703ca) (ReplayFast.packedGroup 6 0xf261468176862f3f1418b8fc8878f17fc2eb421b8cd24a9a033c06704363f7a1e2c68d08950c5e219821b14f9097615082a905d2026c18b825c86cb07a40d3434b86ca0d2a140d1db05010ece910812300690ebe04d82210e0909a6134867704d50e9e1d383a5099e1942120c18f03160a4c0c88240872734d41fb43859eae04347a841d3884a12820d6c1ad096a074c2d4434f884a2bea0adc1b502b50b168eb82c4832f05940cb41b985a206e218ec11b09a508762c3821c85f3093c28442dd85ba0c72175c5730e350ba68f7870285bf16341c242cb8cf61e5a09fc589027d0ad62578736852f11a42c0407b88d601ea144c663056901ce0b28072820b0b7c0824205855e195a033cfe11fbe019c7f141ad840a06b41b941ff8a7e073e1778b48805301f412280290c4101f620381f103fe093438240298ad201f4244401d80e600a4848801d1e9a086c020845922a1007633380730052424400e85d902f62a0476684c922be001483882eb1c85057e72180051d9900a690a801d80e641fc00e9071075e00a42ce9090805301cc83f801d20e20ebc264873500e600a43e28f4c805301cc0148fc10732015484a401d80e641fc00e8d4d21210076039801d212a41fc1448fc100e641fc0bd815f212a0de42ec8ba11d9a001472186950492073c3c680fd21260eac15182ab1a82026c0c8829685130a642658073175a0924849415f98da3d32057d28f0081028e21e911e80ef459c6f8407382be0b2c039800f0016028c2fb807306fa01dc8b3837d19da09d477a811d1de1028e1be80770cce02bc174407380ee01cc057800f0016001c0d08199051233b47418275014639fa144c077051200cc8e88073001e002c05781a1019a33b487e839904ea43ea144c07700e6003c00580af03423bac1bc8ced1e1e047413a8f0a83433c1c5d090f682bf068417c815f00ee2a04007800b242a0a2477842f980ee003c005837d0cce459c2bc8ee8834301cc03b800f0016001c0d08a811dd637c41e8856705123c2a175c27d0a6906860d0837921d10b2e165866500ee0bac0058579001e0df48b38eaa85d70b2c332800b0af20bac007819909c60df4057807702f6045c8b38ef31dea350400383ab039e37b2175c66506fa02bc03b800f00160ba68b385791dd90b2e03980770596002c7578033001e47447ec42cb80e602bc03b817b05960ba40cc800b05d6003c00382f9174200a473042f99dd637c41bc81cf0e6204741d58f0d1a823c3a175cf0b17423282174c07700e602bc0058f070052001c73d42cb84ea01cc057807700163c1c5d08b8483fb37bc5d08e5e83cb459c77d40a180163bea039c0a100e604541bc807722ce07940cc825900160de414481831dfe0a6408e8f0283cb02bc03b811506f2459c003800b1df637cc1e8856705123c52050c0730142045626280b9979a0102050c077001e001c16580cd00820284540825105d60e6487940a18016003c2668ee880e701cc05080b903320de403b80410a7609d408a916700160d3c7584115808209d429d800700160de403b8ba10e8204546fc811d1bed04560208199015e045402c82b305c619b4093810e822b0de41ca847302f62d743c640b98082002c05780770aa614ec1bc8ba11e2a04745498f16814301cc03b800b0142001c05c800f1c32333c7558cd1008214ec2a98fdf07323f843de83b303f902e6039800b014201dc1dc800f000e06643338395015e05ec0f2811507da1cdc6208c4322ce21541d981fd017239a20fec4c3021a11e48cb86dd07f1079602080730016028403b83b9001e06642a981e5005302948b380330cce03f41f780290dfe094c39f8a7b00b5079663b8c731de21a5407e857104da0fe41fd847b08a610ac051872707261ef477a40a188e602bc03b8061001e001c0fe8fdb1cc60ee48b380fd014a010409a85530dda1c842a38829014221da039c25903ca0de4003800b015e01dc1748ba11df637bc0cc92a91dfe1acc08e807285d3459c756407382f62e848e88f031df637bc7808073033207420f2c00b001e01dc0f282e9050a2a0475542e980ee003c00382cb03ca02bc7eb82b301fa03ac2da84d705d1079603b800f0016001c16580af02f60be454081fd1d56079477a81990a1e074477943bb88f60ee629d804085f302bc03b90eb1fae43cc72f8199021a03f400590ed1dd2041c09a81d121e10966266804081730acc05c4251898e2f32057c25900ee02bc3328579001e002c03b8259015e0df48b3800704a2199404a92e71de109461be82cb22ce3ba41ec854103e902be003800b015e0de469281a106f2473c1288d4d1cfd09461bc88f322ce0ff425c8f0a815f001c005800f1dd6398417c91670baa2a0487480af0d2a094415a82c90732026c35590fb049a108c25c42519fb22a04874916721fa13cc14c84cb10ba09448ac83c486d3459c6fb4095885a454c04a83fa85db06443d442d5821a3a0a165c7371502397a12cc04100ee002c00382cb04b20de48e78553069a2e846fb42598596001c005800f008201dc29d855305aa096417683691c31022e111808a85db0bb47328ce11cd20b2437f822308a109660208553072a11cc2ec8061057a09648b380a505da0e6427983b9098a209c050887487733f746708fe087331a543338398870f130c2628fe084b3))))) (q (q (q (ReplayFast.packedGroup 6 0x20c215804108ae08a42f08d71055e13cc10e8683087e116c8798fd7098e08e643991670471116e15785db070e21cc8b3800b0b923bd221fd0f5221e465c212800b07d2460c77b421d9ae2178415782290bb605ec5d0845b043a2e846b885e104520bbc005843f0472131c1c1423985de14f42e38b75084a1644206857b15810876030853d05de002c2e48eb3098a171c39c8b0b16ea08742c882391581116e22d800b1e09116e059800b1e41115e04185db251e1a0c231845721de07fc87944578bb6115c8b3845a88af175408c84f308ae11b6262887288c743d42a9910c88bf07fc77f445b8bb6002c2e4810b1e3d10ae04185db0d02116c020845f0bc20abc279842b20de107c7de442b8082176c5d085e1055e0bbc21590891d9629548b28b75210609842f3442b8bc20abc2bb842a88bf01042ed82df210a07fc844445ba14e2a4c84544598aaa3bc222bcfdf0aa23f82229c5051e01113e16f907e889b0b7c842444b8a7e0bbc38f8afb03be18a4600444180163c4221fc2290afa4ad47f343839e062e8487942cda2ce00cc052886100ae0b341c1443d82163a42215cfc90b923f1a210cff51fe2055c70e406780ce17c21fac10d21290fbe33383c087db3f1c6708fc2839f14f40e743d5855e013c61b43c786b60dac151827e86e31a043c1435f86123f1a16fc3c705be19a41af8f5307aa176c1b843d5878e0b7c1af8f530cd20dc41e3835f1ea60b7c21783950d4e19241cf435f85be0f1c1af837d25ea41da1e9d16705690f1e18982de87070c3c17b42df85be42441af90770966401216fc35f05be41c421684b907060e6a1dcc4b300810ece07e847484ff09fc3ad43a785c61d321b8d2a720cd0d7e3398d4d21224a3c8024313885a0d7c8a94205855e176c07e820524f21104189431789521dc495642df885a0a6e1dc83fa85031bf43064277a2ce3b2a139d0a705de4022120c4b5236508ee28684cd1c75081e2e5810e8403008c0078eea83eb07a41908ba11f0d06e60f381a68337079c0ee415d80163bda0acc671233d0546340847c803b0074039908c82470dc400140238946008a014cd350a55008e2408673053a00a409180231502003c1914123805241ec0118a81079504860f685ac80530a74014410985de4592014c02900462a0415a40e587820a840dc80e5013500a60118a810052042427d8207084a048c0a8812111f23a9a090c8f90241054683b829b1f79048e01184fb1502003c0058eab05363bc2090c29b1da50426084800d021200a4011800b1f7a0a6c0909076821300a40118a810212003c753829b02423b4a084ceab1dda33b47644029824600a4084800d0016417209ec12f216d0426011812300522a04763800f1db100a6334874b0d2e042426c82a1055216fc014412380462a04091812d87de00340078ec6824719a401192c309aa04242a085fe8243110c56a844a822f100c65641098aca136426780230d5e07d2078c53f0dc9038e0718a7d220648b488340e3a20a48b488440d98432077c171810881af475c14040c5a0fa003476b40c3a5e60902033c46f0bdd013e09887670319008e1fa802302ba117a011c481053a013c03384a300464b241f280c5001e030c39d40c58046013c03383e5018a4b241f480d584260f0c02040c5a592128c0398b8f0187030c004812d1c95030e096907a80cf008c251823b0cd21d2c1e083a7099e136415482a1052e048c071809a809f0a74027802307ca4b24334848100ce138453585210a460b7c97e85a900e6108a033d2c90186003c003807300ce39a43608e6681872e3c21186c107a501f608b8150809f008c334874b078218b40568119096a0a4c1f2804107da012609480dc80473614011402b85de2c32011c29d009e1bac0ac8669008200ac0118565099e136413b9187094a15ac06280f100fa01240618f23001e3c9a061c0c3001e141c7e440c38a0e3f8a03ec6690aca12d4240807d07ce02f414c80d8817b3d5c0078f7480fb19a42b284b500f9008e01586eb02b212043348565099e13640118489230e030c07940238cd2159426c84b50056013c02086eb02b2120497e854b048a15ac35e80c5040e0e94078802300be078405e807d0092019c00783171f8d02f61f391990d9101f609480d680571bac0ac86690e960f0426784d905520a8401583b3075d00ae33483c105420aa43a584d9099e013c1bd80d50912461c07983d501620e941e3802b0ada01f405e805e81ab19a41e082a90e96136436292fd048a15ac09086bd018a0a0c1d280230e0a09cc02f404f8dd6056424086950a82013c09e84cf09b203cc1ea866b050e1bac0ac84810d2a1504027813d09b2133c07983d50cd602c401580bf01aa122209ec4810a42127c0cd80c387aa02c4061866a81ab150c34a8541009e4b9c3758159090219a42b284cf027a0f54058866b074a00ac01680bb0842017c12983470401013e334874b078247bc26784d905421c140dd80f3009e0352211d07700123922208c71d0de5101e219840184322cf21fac03524410fbe82e800b1db10fb637b8b8e87d341f40038e6a87cf3d1c0078f5a87cb0f94700800f1c050f9600380091e9101260248fca87c714fc1e643df9cba001477343dd9c52001475b43d9a16a003477243d38a6e41ea1e5c00b1de9059e0bb816702f1) (q (ReplayFast.packedGroup 6 0x4dc712810d1c4102d626280070e82454c748409f84322fea021c4cb176d007e15781168007010c001813321d2176c879801f00f243d412a84291fae12d407e86a4803f3da48778377203d000e003800300ea39b403a801f06f2473c04f4045898e1d0a00fc0751ce6176c03a8e0506f2007c0d18e78803f297c00f40038bb6001c0018f791cda08148178fe5008a01e488d8051079901167bc911502321002001c003000e0114028928c813f11dc73c40458cce044c03c801f83ea39da001c3790016027c001801f1f023dfc7c181ff0f65007e10280410536041a001c09f06f2002c0018f81040a1ecc29d87831e51000e05a809f046e0de410280030d2a47bc2798041029206ec083812904ca2734510816902d6276c4fb804504fa007c45f89ea816b027c11b800b1d363bfc78181890b7602d4102814508661b442798ead0d76131c5e9409f800e39dc7028e6f1ce606dc100824903720b8c3338e750bf609a2021c043013e3dac05ec4cd1e71027e021809f017a0964810807921fe1a0c17783fb03be01a408740798cce47bc1e082a100f102f60038e61099a38aa04fc043000e027c28082591cc1027e2ed81550086027c7b58f391e4e094405e409f84b243ec7ec821906720102021c0071b0a010c12c8e068087010c6c28d25000e027c90a82171d0639ec7428e2f00960bbc0618e80831b30dc1578221031a075c20a874f054e1a941b78262842f001c11d409f9a4a010c003825902aa027c0278e1d1cfe0a4c10c82170081037626380dd0252010204fc3d1013e11520aac3d5186e0abc15f823302aa19b214dcbcd04cb0ddc263912a84bb171c8534239885e0a6a101c4a9086d080602885a88313002c0c480751df507f632885b883eb04347384117822e06320dcce7306ca39c20dbc3731ce50626007815d80163ba20a2c1b91e01013e027818e8267003c0038e5e823312ec7bc411782620b740eb410786ee3fa2072c00f0173002c75540a3801e057203bc00f079500b608c802d0f02176c03b802d06f6028c05c800b22ce080205cc0a300ee046401684d5211e41c48488667026e0fbc2018a810d2a0aa41018321083a03941d1908c814709640164077805a010c01680771b0a028c05c80eb800e39f205cc119005a361400382d4814701dc08c802d211e010c1fa4077823200b433383c1054247bc6c28ba10146010434a809b043e062c03f86ad084a2f5a018c00f047100be00580071bdd00b601680eb023100b605c844f0232045c2fd866723de176c083825d005a444488c9117001606dc77c8ba104d243a4171800903be0a94736402d8bb602e4227802d005e04cc007870121f500be0168119022e02e4227802f00620512017c1190bf6097409b8420805b02e422781190bb62e840c48077005a0eac02a800b1e1d00b68f792250d2a06ec017802d017e02ac17441eb8016001c6f84189974202e4227811900ee00c40058eae806347bc3338bef24ae0bcc018407786f2002c0038076822f045c05c81191ae21784154813704520c040c481eb001e002c15b8eea83d7497408c418984ca0fd484741178172045c88980b90232176c0869118822f176c05c844f022e44f489c842d0f4a3c3c5d08133801e43f208bc0b9089e04640c481170266132c08690f9254244c2099cba1023211040058f08822f02e42278117026605160078fd8826704dc08c411780c22e840fa81171fe63fd4757842d0f49045e08c91e117dd02e608c80eb028a04cc08b8119020e176c0db81eb017244b400581cf070502e626380b883d73fac0058ead1742073c7eb41b7801607aa08bc1450bb604cc08c81890082002c0f581b7179a131c08b838283d747bc3338bef24ae0bcc0078007006207f20dbcfed021a3f9a0c4c1eb0231051608c844b01d708a422840798d2a0eba018c2af0bb606dc0dd809b03120b6415380eb028a01e4018444b8232176c21f81370082107c2a98ff6888307a42be82e303b62f64105826d1ae61c9a21fc4c3017107ae8f7866703d60f0415086950135097633381eb04ba0f02099c119087e176c844810d2106041c8438667026e044c52a8c5d20dd041e2ed813303d6041a21fc2df023208a422882de859b07a43084239800e39820e7c19d0081045e893912b224607a408b4119839e046454084d5047201042ed80830882002c785844b1e1d08e60e780410106046426a90972122176c22590948233073c0208239023208a42f082af1ae20c0415482b7065e073c02082390bb6046411485e1055e35c418082a9056e110417784f30106018429f800b1e1e3abc265800f16ea3bac13082f7061a179c0fa8ac0823310fc041845722ce175408c83c105420aa48b382ef0a7e0b34430825b05ee0c3c28d445785de115c0cd8ef888af0bbc0cd801b1e1510fe2208ba1001e43fa1a7c01b1cfd08e60e78041010641fc84b844f0d0208a42f08d7106020bbc2ed82af055242542798fc1056e132c766887316ea45941308a4b211d08761a784a0839f096410e85db039e08a42f08d71055e003c11c42b780661aac17c809b05060ada11cc4f30082020c340843f08ae422452a823888af115c2e4916708da3f1a22bc37f0f4e0c8a21fd08b06a63f220e7c21d0bb6003c16f90891ffa42140e7908a843b096410e442ba14e1e0c7e4421d8bb6) (ReplayFast.packedGroup 6 0xe741a183f88033005c00c8f4909663cd201ac1d30b8d006600b928f1e69005e00c8035002e41fc0019061008a1e04847806b20e2100c04b90910bfa4612035c01d0cce12f43d0817d2121011600c8017212e005c00c8003008a4182027d2230081005e00b8003006a096482f40178ac20c4400b80d5214a073c83e4017809e01ac6c28e4d042606043928017213a01bc1e7842504824afa035c50d009d018e20987ca809f00d423b908a809315ec8cc40358032000c01a80490ac24182024c00300c600d4027804920ba10bc96a90650a5a167c246852308f5012616f85fd01b60122027c0630006140c83640358032000c01a804f20c203ec00e404f809e000c031905d20d206747fc4063862200d2027c03500870de48e782de806b006400180350086418484b804584260112021c663085e171c953906c806b31b4001801900861c448309071085e03ec1ba803480931c448354043a12a140c85340358e22423200cc3890046000c00c401f8e7a422200cc21b20bd000e00180190bb6007a00cc6730007000c01a80191e9a008c7a582df00864b9c7ac4043800600642ed80351e9a008c7a58f351eae1a9c79184cb1e920bbc9508f4f0012077c3a98e008033176c01a80030086013c024806320fe006461b92150416011484b4063800600d4021804f0d4e0122027c003006a013c83885db0032018c7ff90970d020f32027c0430006008c02790850432008c19c8ffc809f008c837804f00c6422a027c02307c63ff2021c5db006a000c02790710d4e3ef4021907a809f000c16f8035009e0e240488fc0809f000c2ed804f05be010409480ad0d2e0a4c3268079214e09cc147404f8006176c01a8043212901267e080231f7d00d62ed8003006a3d2479a80491e46013c1a9800308e6006490a8f4a809f000c01a8f571e923cd40248f23098e1d0c7ac4049800604dc1578f590782157432e8f54806b11cc00c8003006a013c02485ab1f8d013e844837b008201247e391cf009d018e03c80ac809f14ec08c4049844e04dc157813104fe013a01ac23908e600d400180410092018c056809f099a3efa031d07d1f7a1b0c1e1404980060dc401ac019003e000c03c85fd242203b200fc003003e3d347ab80351eb201240838f4a8093000c00f8048806b000c33381130709007e001801f006a31b483f404583be0bbc7ff40358006007c01a9089085e097409b835e806b007c1bc8019000601ac8e780450d020374157822700c606f48e8809b006a0a0c08f8349019101ae00f8019008a497408b8003040a01aa08bc0030032007c022818d01bb1c447df406b9f7e3ea42e48fc8808b007c001806b0b563ff4022908a80d70de48e78018803f00646928d8500d64854001909700820f8c00f8fc080d701ac6c280191a4a000c06e8fc7003f045c00f40dd800601ac020853b01ba046613987c281bb485400c406b8032000c8e8803500d6037408b850d1f91045e96981aa81bb199c089813707d901ae26381510cce0f0414980dc809301247a64019800600647a682df1e96012600184cd1e69006600182df00920064001806b21223ffc04f84071f8101ae001806b231d027e157809e81db02b483740198032000c07680ad20e103b60018019084601ae1bb8040809f41ec85390090aba428a00cc003009e361400c404f85be012683f8ffd06ee421200cc003008234940aa804f0696052c149801901da496c3f286bd0b4a0124025806b022e18d4850411786e60b8c08b86810b51045e089841081db12d4024c04900d73f141bb8fc08033199c13080190d02020c0948a0905de10ac84b4019899a3f02001c00300d600640208117023203b40078f7705de15f410e8f6e823301ac00c811900f20f9208cc0030032045c03580ed8cd203b208bc00300460064035800f1ed103b600780951ee101ae3398002803300641c480028033000c2d8806b00061a9c0118019001e3f5a00cc00300321a9c011806b1fda19a42f38fe703d204347f780b5825e0102035c00f000600649738669004602d403583e3008102d600181e90afa0b8c26080d3041609b46b9816e80d743d42f391288033003c001802300d6006405a811701d23fa4076912a822f008c89780ed1fdd02d60018023016a19cc87740b580d6000c33981168033000c03580b50082008c00c85db2255006633780230031045e01181ad21e902d6001806b004608dc33484730dd6010405a823521dd02d60948023086628a438f90f51cae16a2035c003004601ac87786690046001c09c8e7280d719a410c85a903be148c171848901a61bcc37c86890bf601aa001c00f0005027e14f8c368033176c8974003800602d408b8f6b003210bc018807905c1006600180b5022e3dac2ed809f21fe43f400c90fa813f43ec04f804321f9027e04f8fd8822f02d400181170232176c7ba41198aa23dc41f28079020e3dda08bc2390005041e2e48040816b000c1ca80b500ea041c08b8f850bb60814020804b1f1a3cac7c584cb22a62eb47c4829300f2063c36d8f8e822f31b40014107816a08e42ed810700f20e5410287411f4e15dc798410780821d042a98fa2816b001c05a8c6d1c0d030e2658e1c816b001c05a87410bb6383a05ac5db016a001c92e87110a063a5205ac0b5000e1c4421e8e94816b0de452f80b5000e))) (q (ReplayFast.packedGroup 6 0x146022802f005603741bc817b04be014405a8395018a002c8c98f0f05260a640038eaf0f1a37c2062d1371e0e079c097903a816b0de412f809f0bf2018c00580b51df1027e07981e706620c9c78340518056011401780dd00a20de412f817b013e0e5415880c50016464c14980db07561ef4759878d000e37e206dc379071e0ff404c806124460ef2062c0c507561ef40058f16818b0e3c1fe80992446413204fc2c306f2097c2fc8063013e066400580b51e0a3c0c78080991786350205ac3a90ace041c28886d509e1027e050837904be17e403183a90ace041c28884f10dae082c02081db0786079c78c405186f2097c031824300a2027c05a83fd071e0eac3de800b1d4502d600580991d4901460838d8505f6002c0c18ea305323a5a022c02f01ba01145d08051016a3e247c782471e7902d619391ab226e0bbc81d405180a200aa022c02b086e0b0c20b85f9063500be05a802b01ba00bc02280c501b623cc1fe80410972041206dc0db001608545f68df081b7001c73f40c5818a03561a68040818b001c062800b021637ea062c00b1bed02d601580dd005e011402883590082001c1a78e8480a310dc24683ba808b01441d586cb0f6900be06e802b005e01141ac8355065d011606e8d25000e39b2017c02f259e12341aa804480a30de412f831c805f00ac06e8051005e1e841fe8099000e036a028c437091a0c1c1e7804580a211ea015c04502ca00ac062409f80163a6a022c045013e03741bc80eb016a44c400583271e12459c7c340b581ba027c02280b501d60de40bd80f900160c9c8c9829301aa459c78d80f71d8103561bc8f9f01aa01743c640f986f2450488e85c7085e3e448b3800b1e2503ae02580eb03d2012c1bf92a501f2066489b91351f0a16b40d040eb83d20de495280f90332064c0ca80eb098215f48cc821103d20de407d812f0b8e0b9c04c842708121e3c7ca8cb9237a0a0207dc3791f2e459c0058f1881d744848928f7b0b5a079205ac045013e037405a80eb032e03e60c1857d05261c9c17180f8816b02d407d83790202171c21780071c16002c8b38df48203001c74740fb800e39c205ac1e9000e13042be919904160b8c05a8e8b1d0e47042e340b5a3260e5c14980f8808b012c05a88f3008a0ff406e8041069a03ec522913a81f715f400582ef1e2102d602280dd01f6001c6fa8e8f03ce02d207dc00703d202d406dc00b1bf5011604f80dd06f201148b388f307fa036c08092a50ec60b3206dc8f307fa036c04c870b07ed036e952809901f501160228ba101b604067c38c6d222501165d0804501b6090c7be8f9902163e7a06dd2a501b6001c10a819f1c09011631180db008a198c020811901ef14f43a340db8bb207a495280071c1a384461782810eea13ac260845d047e09c41378340813f036c06e82590642027c1e880f30ace46640058f0a81e74a8c13c40db9502349406e825901b63e1c193913081b7096454080dd01e6488406d81e9254a46647c440f3a54a001c70340db87a24b4c0d483a4808b4a9c0038e0a804f018c00c828702f207e438c81770322078431685d10282036c27980b7004e011420781c503c603dc07981252452186424683fd0202353481f8105948a44fa080c67f1a9a488c7da40f781ee4a8c795917f1f1903ce0418571020203cc0a384450b3103de9518477022d01161438045016e03da013c28702ee05e40fc8045016e04142b88051004e46241c7404581b61aa402280b700c60a1c0bc851b03f20492091c29300c6103c1db40db81b602dc1bc828702f204141438122820b0a1c07bc17b0209006625891af02361e5c9268291058e03dc00c40db808a0a1c0bc81e103c60aac06d40d59f0e04c47be40c5818a0a1c0bb819102f20de48b3876101a9046689d9143225202cc82a40c5850e031408c41318aee3cb208cc0cb02823e1c7be8f9d09862f347a041179e6645fc7d34107a5a6170c0fe40dd820e03740158117023211dc227907f1f821a041bc83f907fa0e3c1d5805504be425208cc0dd002e1a0428683f915020ff43ce809e822f423c7e185770a1a420a083c0dd002e00ac1bc91670d0216ec02080cd020e018c08b928d089e17e41778a4507fa04bc2bf86e2822f005c02081170a1a091c848411788864b4c2dc41079a8e423c84f82ef0c1629142e381df09261244103402b81da00aa082c17705ba059a07dd28f1e8903b6143817903c248ec0c88b5d01b7478413140d596ba098a065c17b1a4a032a015c0170e62035406d802b212e422c3a090a681bb425c340928c81b7035406d802b80821a043a3802b2125036e00b909721160ac47e4805917420b8c8b28ed681ab010434080d507620fe206ac4cd212d032e6c280ca80df46bc3cb806f04a616ca065c28702ee059c168835b06c6185a064c4b102361e5c92682910bd60bac34940c582f20784951402986fe00a2051c1b302b5027e0f5815e812f028c062409180060f9a03cc02302a501be14880ca80d700b48304045838e0f22016c02d0005006628e8104802f01ac00b80191e9a0df4022866500463d2c52582de80d7005c02280191e9a008c7a582df06fa3d44086811d1ead011600b8f5900323d340118f4b05be1a8400b8f51008a3d242018a451e69011600b80191e9a19a40118f4b0952121c8db84b50a46) (q (ReplayFast.packedGroup 6 0x144005802704863a62028c01b003a01340058051004e01cc77b80571de208543db82ba80af05fc1d44051804e001c0058dec809b006c00e804d150203b402080730046009c87f85071ed50136011800b004e3baa00ec01b003a03b412c401d8036008c076802720e2005c54084c88037006c00780ed00360074026907f01da014402b908700c601f407d8615078e4224086908303e2166c1fe92c080fb03b402b908700a2199c00b817b0b6a0a2c3a68041066a489c8af9083089a1c4c045824a80c703b40068eca80af03b495e919e80a303b4845850b210e422c29c85dd1d96005c01980090b6a1d34720833505c6029402b811f05ed0136076801b003a0df401ac017001a09da00ec01b001e0072018c74d051610e425585a6803b006c0188035009a03b41dc80ed002e0b7c045801d212a01441e282bd1f81013601a80ed009901460768734809b0b7c02084b301f2425a01ac0ed0d420b7a018c01b006203b401a83b9211d00d607682df002e05c40048e43006a4b9400e82bd1d9a0e641fa40358d022b82018c01b01da0b7c1be8017001a00c48b38ed080630dfc006837d002e100c0208a45006a459c0184035802e459c76b403186fa043408e83228037006c01380ed002e090c7b480ed002e01cc7bb879f1ee23ce407c80dc803701f40138051003601cc87a803121de091c80f4031803643a403990f50a720fec04c842507fa00c40b990ec806301cc87a80db203d006e00d803502f601340318083006200cc08280a52216465c2129183011203f419f822f049e0d82041c073006200cc8b380a50baa049407f826a806301cc076800b1dea130c0184063803600d40768073000e0fa43d38e68809b006c01a84f3070e01cc026806322ce020c4398539221e046c7f1406380e603b404b800b01ca095477a404d870e01cc076842907d100d6331801b00e600d403180a7009a0164185847501fa016417191510de9029e33180a704d60a4c05580a8814f01cc17180a70152041488680990b8e0c0c1fe842507562dc48c18709253502a600382e50aaa399a031c66300e603b4031804d00b20c2c23a80fd0569029e8a88fde80c7002c22c80e4806b006c03980ed00c600d4026805906160b8c053857d0151029e0198118806b198c01a921d04d60a4c15680ab04d60a4c167807301da0b941f482830b8e026c3878425014e088c3af403581720b8c2be807301823f8c01a8fdc81830b8c0ef8325061102e6171857d00e603b4054c00707d200d473240638cc601cc031804d00b20c2c23a80fd022d018e03980ed01721314018c429012d006e03990ff00c600c487d801b204100c603980a90062459c2ea8123018209ac092c293015503068b385d5014a00cc17180c10afa43e407f82a305ee07c4187810081ff18ec07f4123a1fa3f6408dc299015502a603990ff01521e7c87d4119814a03fa054c663015209ac14980310157060c0c881852536082c1d583d6815301cc87f80a901f24082054c2e30afa43e2031c07321fe3bac0f3806280a3009c03e805101da41c4837843f20f50146013807d00a200cc07681250cc641bc055804d0566016418580a9014a030407f86b105b60e8207fc2f7018308ac37440a981da0494045805905c60134185803301da198c0bd847505b2185405d80ff00ae029c054809b039a0fac2f880c0815703b48388fbd01da15dc83e808b85921a5414483a080a303b401381250cc641bc03e9071022e0464045804d0566016418583b30d620b6c30a82bd00a1022e00080ed1f7a15dc83e82c90d2a0a2404d80ab0115046607690711d92049408c805905c6046c08e907c8237459401a9074823303b4838906f022a3ef208bc0ed056901f603e8669022e0df407680270236459c091813114960104039800b0231048e039813302b9046e334837d01da41ec092811b021a292c83a411b81da04941be91670246046c020411781da045c039802720de03b4039837d023a0b7a099c76b0f3e3bda08bc117004e0df4076812522ce04c4020800b048e3bda098c00b1de1049616f906e824703b483c907520fa3b2439985ac822f187c330837d1496045a08dc0ed01f241f208bc07d004e03b40208117023303b47778ef70e6604ba08bc0ed012e002c0769079024241d2083c1ef038208ba082c42d042a0e6c1768180820300cc1ab40fb85ea0aac8f640f985de087207bc40909ee0fe2079c1e10dbd03ae19b80c481bb3ddc7b78f3901b70bbc29f82951489032e0ec827b0385031604d81ef0381030615685ce816b10bc21990ee813f0a3416e817680c704bc810405f83de05d2028c65f0b9d010e1158143010d009e01385f70086014401380af0039010e013807300a2010c69280af20fd010e01380730086014661f8026805f196401784b1059605b2022c073187e005a012c0c1004a017a017c4b102361e5c148918c804f19cc013402b97861dd2013c02f0056032c013402f805e00ac06e804500a2018c1bc809f00c2002c09d8f11048e3c2a031c0b5058603140cc800b00c609d406d8f1d03a23c7a031c00b00c60de4331800701e603ac158830523260da40918eb081d703ac77f8247008103ce25f83ff0eb903ae6fd8d851e0903160058f191e2a181408580991be6355c77d40b5816a002c19384771d4902d6121800b1d3d) (ReplayFast.packedGroup 6 0x1c60078069a51e42a2032c021000e394201fc6a3007e1222031c06b0046417a030d19f0079017e32585ee80b70ff4079404389723b8201ec043219a00f485984b3203100f680c805b21b60de401e90e1239e036c873405b86f200f487091cf00b64334021c043053a41a202dd0e700b643041bc803d21c2097c87285c92031016e6c28e59008641a405b80051dc5010e007800b21663b8c1bc8043218231b48b380248087001c6c28e58807b00f48348043000e3962021c05b2182010c6c290b28087011c866805b2182406429d85a90086009202dc047219a40642599019008e43346be8d7b0a760e2a029cc6d0049011e01e9069008e003c859404780460c5c860403d987e011c866802321820c5c859803d004a439c0048e59004240640498ee2808f00f40128047050e05040bc817721ca094c2a890c11b0a3494540809f03a9011e8738539007a0094859814121ca1544860804395021774771403da1ce00f48668023218210d457d9018807b068c873403983d20efa017c02f019100868b380018102071404080ed06fa01141bd85d3007200f402184f3090a017c0128001067e008431c823680430dec2e9886b0c7e02e2000c08101da0df4022805f004a0dec01c8043090a13cc01e804706f2214c094800110d601a40328859104e0cec42e80cf1072147c010886302ee05d405f805310e2219c1c0900c80030df4022808101da00e4023805f004a0dec02184f3090a214c09483790002018422480b108ce016c0fd9015201a340c807406186f6017c11b837d0072010c2798045010203b424285d50ba6163c439849b017a18e202fc0a5007a029c030833700bd0186052803d014e01841bd803906fa011404080ed008612142798001006e004c8c1808710b2051c03d862300e2171422340438282020201ec09d010100e6040809d007a0204076837d008a004c18f804300c60cfc19e9279004a03341be837b0ba61cac07084970c7e13e428980b910da21bc42d88370d3200e2031c2ab0cd9017e2ea826a808702940a180a701de02b428a80e6807b000402f80a5007a010c04081ef018a03040bc403d80be02940408001007a021c0a1809c807b017c03180a506fa011401e8085014e19b2042c08106fa01140834063814a0204000918301120cfc04e405f810203b41be804506f6009402f8063046e08c405c809110ae02ec281821921c5018e042808100c602760f792070189018e2ea85d305721adc031863e810b02041be8045045a031419f808480bf17542e9805f017a027437c405f88a20204076837d008a00942e985d506f608dc11880b5017202ac42b852301760dd434781c900be0ae4363866c817b02041be8045045a03aa04ec52301020df4022809d01561144116833f018902ae076802506f602aa04ec52306fa011404080ed004a0dec04e8451015702e41fd409d86fa0114040822d018a021615c866c80c70dec274829700c6112203dc37d06f613cc242882710ba08f404e832907e61d4201ec37b00020cfc03d80850b2e00f420c844880e302941be80450baa0dec00085d32306021c196859709de02ac0388547090a1be433888728177086485f40b9885e10cc85f40b584620dec11b802506f21b3c05a8856815b0df41bd8001011203bc2c984ec81570df42ea837b000202943558087014e0bfa040c01b008202ac040801706fa011401280ad017a0b8c1bc837b0a76003c854842f232e043c85a8127056619b2056c02506fa0de405c837b06f21ad42d580ac810302ac02080dd06ba0344040825b01760d8406f824d0dce2dc205dc36b06ba029400082f9049e058c39f80fd010e2dc42cb813508ca031a040c0ab01ba0d741bc85d50002099c07d811105f21cfc0e580bb24f2020409a40fb86d60d741b080bb0b7a03f435540d186fa0342072c403219102ee05d810081bf029400080df0d5503762ea80dd04ce039416982d106c1039619a810301360c3408040dd814a000418580dd0a921ba404d40dd85b20b5c1b040ab86fa02ac068c0bd00d5030618a8100817b0df402283790173003c85540ab86fa01141bc837b017202ac05640a78002029a055c37d008a02ac08a86b481730df4022804106f202e2055c04106fa01141bc80ab017312cc82e40ab86fa01141bc837b015602b600790a8815701641be804506f212cc05990b4814f0cec19e808681230df41bd82370ade215a022c4ff005900960558f5b008a3d7c05380250122142c7b34091815630fc04840a7814e02ae0228f5f251e3cda053c0150121020e96585190da501f600d804500770a740014025804a3e54053807c804b020c05680ab010602b47c580bd01da3d942a280b9010600947cd80ed1eca06441438179041e07846c487291f4100963a2803b060e105c0fd8025086d02e605c807d01da13fc7b240bd88ee3e9205ccea1000a3832056c6690c5a01f2055c02d004e3d92054c00f002d029e07681f71ec9020e7b9807d01da3d9427f80ac80fb000c00d8f6480df0a7400b40459e6e01147b3853f0cd2008c7ae85791eb62b840688f610d423d8a031c46b101501160228057987e000a022c04500463d7433292e7012a3d8a028c6a700590136773800d216d00d6165806e803b003c01a401b803a003c00e801b009a014401382430179014600d8a81003a)))) (q (q (ReplayFast.packedGroup 6 0xc021801d80de002600d861f000600fc14e80091dbe002c83240098006007c14e861f0012008c017810d003a41aa011c0031d8e0d44090803c801300fc001861f00720a740208009025e00ba004c00900060a74086861f003a4b94772401f80060a7401a401d871a0022001c0090d4e16c414e80030452007431e8669015900769738009803e03d4318868b0ce60a74004801d008e01cc0194009803a011c039801f01ea0bd4334863b0012008c06592c88047007402380730052008a023c03f0bfe19a48b440438ce600ee0078080803f007c00d86730076007414e92c505bd00ee00d801f0ce6007414e8033806642c40118021016100ce05d801c80470074011803f014900a600e803f005200340214023a1620034770401f806200ec2d882a10106002400f800305521a9c0118075006500ee2d882a10012007c00182a90d4e019c0df803a803b011c34b801c808f00742d88009003a0a8402381bf0062019a023c01d0062002400e82a1003e000c15486a70046020c023803380ce061c02480ab006601e42c78446809300241ed85ec808f007415082a9003e000c353803a80670234047803300fd00ee041800900ce061c2f680230a2e0fac23484710b6e181a00fc009002a017a00ec023003a006c85f401d8036007401190c3003e00ec862803f004642f414e810c8077008c86181ad004a019414e905e803f007c01f8023217a3b6c0f6840925ba076a00fc0ed007e008c024401d8036008c01f90bd0cc211cc0a08063001e15e404040098cd218b400d802300ae002400e90bb2102033c050401d8036002402b8023003e00ec00e801b0046015c00483510c8201dc02380c103d206941408e510582022203bc03f0046015c00480cf0af62f2400e403b803600fc01180570076002200ec01b007e008c02b8009003a00ee85e9083019e002c77e401d8036008c02b8009003a007e85f844d019e1db200ec01b06a2008c00e803d210e033c0058f00803b19042f28023258e007c0f488f50e4d002600e803b0c3e015c011800921de003477f400980ae00fc011800921d643b421d8ee88013007402b800d0046003c76584ff001237ba00ec01b00ae00fc01180b5217642fc85e8641003a3b6c04581ed0c1d0076011801b003a00840048e50803b008c00d90bf00fa0364011837d0039015e334809300ee015c05c4093817201dc04980bb007e15e42d8807d043210d40714077817201dc04b85b107e1025e2fb80778cd218b403b80bb06fa0b7c04b802107a5025e01f809703d2002c0978eb8812f002c7774077817202ec14e82df017a008404b80bd004200fc2d8800b02c201da05ec37d07a502e604980bb007e006c05e8673215a42bc25c8157017234d205ec01b0176024c0128435007e0e6c1d58609091e42ba058c2df004a086401f84c1017a42ba04ac081215d024e33980bb01260a7416f8003000e399c01081308127006c85840518126396a01fc6690af2031c028801b0b6200fc3348345012a42c2028c0b101a213fc00180c900a208a4069840c8193034406680b109fe00fc16f8673018e002c0648ef081630334063867300363b64005829d0161034e3348347015b02b417e40d18ce6033414e82b4819f2e8400140cd819a187c03e40cd871200fa064c313007d031e334837d149600fc05dc29d001e0b7a01fc01b053a031c01f861f000500fe06385b10cd200fc06982e3053a01042bc86a100460d1c05d80c92116003c87a40c9804614fc00590891692113205dcf0508be3c0a01fc283018e00c401f91e7053a032201fc29d00060d1c01f86690d4e0f043a780c9055202ec04d80ab0af2188412b808d048a106a064c00303161d3c05d40c788e60a740318023068e43140058edb00ca01f407490bf01f2403a062c01b1db50306239802700c502fe177819a817b12a42ef40bb843e089404d40a9806a02a205cc0211c9d02d6011801b215102c600d905c815b008c178807881570d9c0a640a785520b1202fc05f036a019a052d0af085a0e4a01ad2c9004204b200cc019006901b6094842f00d9027e0ce900e81270084772405f8362017a045cedb081642f2026c3dd0a76394c0028edc805f0224026808b013a41b404490b7005e008c8628093004a10bc1ba92d521ae156c86f409d8112003c85b4089811600bc01190c518da00940108ee70112002c836408b805e008c8628e5d001242dc636802517420f7a017c08b20da0224017408b805e022c8628c6d004a2e840058ee68117022c017d0b721a2003c017906c812700840048e5c805f00bc048c015007900be23981588033006401740318e9a16d4370802d06fa00c48b380028113407414e8088811740740118089a51e4342042c02d20bd00661da801880e703b403982de80bb40342668001a152417400080250b5610bc8cb92c51f96017485a4001a15200042a990b08003000485b80b3011642d2000d05d010a000407c90ae810b042c8584081810200540424081810a403404090ab007a30fc85b808785de14f45864085a0ba00048064081853a04b49648021004a008c1c490a8800307a40b2812d259204f4010802500021b64040811d034e42c2040d0b5021a42da038c1e1025d0186038900f0a76020403090a880e301c42a7905e80e301c48074081840642e403dd28f201d) (q (ReplayFast.packedGroup 5 0x433a010c01100060e540f481dd05c6001c00580591dba007477287110049004600181e9237213040ee82e3009600f4008802104d6001c0058293029e3b74754870f061219fc20f813f0b12109c248849308c1008600184c104160e542e886630cce121404e9153073e03dc4d68ee08023000c0f4804b007a0e5400886630cce121404e802b0739004600181e903ba0b8c8dc816504d6001c02080111ca6107c70b4011800600dc0108011004a10bc0368bd71f9d007e0b2837f01510036001800d003600a4016801f0016031200fc01b0006003401680290062007c01183a7007900c6006804100060034016928f21710036001800d007e00c47748c3f1e0a11dc77c40318006003401f80ed1db6176c7818ef90c4e00c42298eac801b003400180ed0072010c27f80051cbd010e61f84ff000a000c73c84771cd900d60768034807f10c400180ed007342e48078069000603b485c819d012100d661f802e8053000c042401d8006006c00e802d0052394482f802100163b6a014c003003a00b400d8029087e41ac00580508067012c01e401d806600a400d801d007e010c01a80391c9d010e010804307b24a3c80d4043898608245e6900d23a20ac41f08faa807f006c00e80291ca2008403d8042803b00a401f801d0c4e39dc70d84c7179a38b201fc029003a00fc71c928f096639a201fc02909862f340148033003a00fc00a8e371c6a0e443b9403f8aaa189c709403380660074019803f0052006c02286a9251e404a022c01b007e00cc010802900860f6400a803d0b06348c85640439db60034854403f800600cc0108029003600b401f8edb217603548548405009d00fe019801b005200fc020853b1526000c016834d21a900fe00d80290082000c016800189660002019c0030052006c019802d007e0ee4727403f800600b401cd28f1c5100ce014801b0066396c72884c3179a38a201ace5b0b060242019c029006607dc7374033806607dc7438d710bc217cc15780d71c3e15dc74540338aa600cc15792391c6100ce2a985551c2500a6001801b0052394c736802d006607dc73d403380063a0c01a80331cfd00d6001802d1d0635c42f080a305260abc74080c3175900ce001802d0e021952014c003004200a400e8edd001a42aa014c0030052199c00e90cf19c2044c864402980060084014801d1dba40440178109148a04bc02d90c88053000c016806b00823b7405f802e8047000c85c80610afa42f200fc0032152027c85c401d80060112007c003005a002627f91d70c4e0a1c0bb81790a360c6405381ae8007002403e801d0486000c01f801d0ce6007c00790ae803f) (ReplayFast.packedGroup 4 0x263a0801b001e005401e8e5b000a3b9405b8c3f21ba406c043802e800f002c00480068023496c006400b800e002c008801f01da30fc85b800301da0b8c8558287028205e413190b503e607e4095825501360aac7e5401f800603b461f90b70e5a000c85581dd03be02641fd86e50dc607841fe862b0df6155c85840118016001c07680948017001c01a80070006083436c80ed202219c452282ef01e20f0c0978afb07fa0394371862b03c21bec2ab90ca800f000c016801b01524172000c165003e001c00580010081002e00f8165015d001e011837f003e05941dd800b091a008400880071b0a37ac21b8e54803f000c00890c9003e42ac1bc8031060e0eac01490cf04be432c015859d001900ae001801121922a04199802501d20272014c003003e42ac0148fcf006200448648417060e00cc00183ab00aa00343d0802b218d00c600180308053000c014800d003e42ac0058edd1742014a014c003050a433c00f90ab005200f4692800300224324863802b060e00c60058edc8057000c1d583d106563502014c003003e012c85540238042059405440218006059402e90aa802300ec0108011001a059412c40218006004400680071b0a394a008c01103d200845d0802503ba0b8c02c8165085e010400181e902ca04bc04e810d17ae))) (q (ReplayFast.packedGroup 3 0x433c863925114b63502005c00f01da00bc3e392ac8013001c8e883fd17be001c002800d001617441fe86370011002e0018007000a003469283fd01da003c01e800b096a004486790c707f20fdc35d869f0026432c315862503b6426c2f24013800603b4007836d0ce1004600780ed07fa00441b68099005d00461fe8008801700140084009800603b40078d8507f200240128a8100990026001800f07ee03b421990cb099a405a002c0070012001400980ed072a003c00e80528013001c01380030082003c03580b320d50016003800f0036002400b8e3d000a0eb2004c0030036003c0048287187e40440bc8071005d) (q (ReplayFast.packedGroup 1 0x16003802700060024002800d04b201aa004c007001e0064003800f000a0034076803d00120e3c95687a1075612340088c3f0015004600180ed001e) (ReplayFast.packedGroup 0 0x36003c000800302820012001c007004e000c00380af00d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40436 : (runProg 6 (evenMask 217) (s40436,get4 s40436 0) p40436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h85 h89 h114 h115 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s40436 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7405 u77 77),(R u65 Z30 65)⟩,⟨(R Z1143 u85 85),Z5258,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1929 37),(R (R Z5865 u120 120) u127 127),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2734,Z6734,Z2734,Z2734⟩⟩,⟨⟨Z341,(R Z4728 u127 127),Z7533,Z341⟩,⟨(R u89 Z1338 89),Z5410,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2121,Z6074,Z2121,Z2121⟩,⟨Z2982,Z6866,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z606 74),(R Z4899 u120 120),Z7755,(R u74 Z606 74)⟩,⟨(R u32 Z1531 32),(R Z5562 u120 120),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),(R Z6322 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,Z7006,Z3165,Z3165⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z5101 u127 127),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1723,(R (R Z5749 u120 120) u127 127),Z1723,Z1723⟩,⟨(R u48 Z2406 48),Z6444,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3510,Z7143,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z184,Z3992,(R Z7446 u77 77),Z184⟩,⟨Z1181,Z5286,Z1181,Z1181⟩,⟨(R Z1975 u101 101),Z5943,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R (R Z2786 u114 114) u120 120),Z6774,(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩⟩,⟨⟨Z378,Z4758,Z7562,Z378⟩,⟨(R u89 Z1388 89),(R Z5453 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,Z6115,Z2167,Z2167⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6898,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z715 74),Z4921,Z7784,(R u74 Z715 74)⟩,⟨(R u32 Z1573 32),(R Z5585 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6349,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3223,Z7036,Z3223,Z3223⟩⟩,⟨⟨Z1002,Z5152,Z1002,Z1002⟩,⟨Z1796,(R Z5778 u127 127),Z1796,Z1796⟩,⟨(R u48 Z2460 48),Z6581,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3589,Z7167,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z267,Z4160,(R Z7471 u77 77),Z267⟩,⟨(R u32 Z1212 32),(R Z5311 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z5989,Z2021,Z2021⟩,⟨Z2841,Z6797,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z504 74),Z4779,Z7602,(R u74 Z504 74)⟩,⟨(R u32 Z1419 32),Z5494,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2201,Z6156,Z2201,Z2201⟩,⟨Z3060,(R Z6941 u77 77),Z3060,Z3060⟩⟩,⟨⟨Z749,Z5026,Z7836,Z749⟩,⟨(R u32 Z1627 32),Z5658,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2327,Z6377,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7077 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1027,(R (R Z5189 u120 120) u127 127),Z1027,Z1027⟩,⟨Z1837,Z5809,Z1837,Z1837⟩,⟨(R u112 Z2479 112),Z6660,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3675,Z7313,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z300,Z4536,Z7494,Z300⟩,⟨(R u89 Z1293 89),(R Z5372 u127 127),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2047 48),Z6038,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z6841,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,(R Z4837 u127 127),Z7627,Z545⟩,⟨(R u96 Z1458 96),(R Z5531 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨Z3121,Z6967,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5062,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),(R Z5716 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6409,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,Z7102,Z3434,Z3434⟩⟩,⟨⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1859,(R Z5836 u127 127),Z1859,Z1859⟩,⟨Z2648,Z6710,Z2648,Z2648⟩,⟨Z3764,Z7360,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3879,(R Z7409 u77 77),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1147,Z5263,Z1147,Z1147⟩,⟨(R u37 Z1934 37),(R Z5869 u120 120),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2754,Z6742,Z2754,Z2754⟩⟩,⟨⟨(R Z348 u67 67),Z4736,Z7537,(R Z348 u67 67)⟩,⟨(R u89 Z1342 89),(R (R Z5414 u120 120) u127 127),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2134 u73 73),Z6084,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2991,Z6871,Z2991,Z2991⟩⟩,⟨⟨Z628,(R Z4903 u127 127),Z7762,Z628⟩,⟨(R u32 Z1535 32),(R Z5571 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),(R Z6330 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3179,Z7017,Z3179,Z3179⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5122,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z5757 u120 120),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),Z6541,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,Z7154,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4032,(R Z7450 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨Z1193,(R Z5291 u127 127),Z1193,Z1193⟩,⟨(R u37 Z1980 37),Z5953,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2797,(R Z6780 u77 77),Z2797,Z2797⟩⟩,⟨⟨Z383,Z4762,Z7588,Z383⟩,⟨(R u89 Z1397 89),Z5470,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u74 Z2171 74),Z6130,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3029,Z6919,Z3029,Z3029⟩⟩,⟨⟨Z735,Z4926,Z7790,Z735⟩,⟨(R u32 Z1577 32),Z5608,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u37 Z2303 37),Z6361,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3229,Z7059,Z3229,Z3229⟩⟩,⟨⟨Z1010,(R Z5161 u120 120),Z1010,Z1010⟩,⟨(R (R Z1817 u67 67) u115 115),Z5786,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),Z6592,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3615,(R Z7293 u77 77),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z281,Z4204,(R Z7475 u77 77),Z281⟩,⟨(R u32 Z1219 32),Z5328,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2025 u101 101),Z6004,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2852,Z6802,Z2852,Z2852⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4785,Z7613,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5501,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2208,(R Z6234 u77 77),Z2208,Z2208⟩,⟨Z3068,Z6949,Z3068,Z3068⟩⟩,⟨⟨(R Z771 u77 77),Z5049,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1632 32),(R Z5679 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2344 u77 77),Z6384,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3335,Z7085,Z3335,Z3335⟩⟩,⟨⟨Z1031,Z5197,Z1031,Z1031⟩,⟨Z1844,(R (R Z5813 u120 120) u127 127),Z1844,Z1844⟩,⟨(R u112 Z2483 112),Z6672,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3688,Z7319,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z320,(R Z4620 u127 127),Z7498,Z320⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z5378 u120 120),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2061 112),Z6045,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6846,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4857,Z7734,(R (R Z560 u67 67) u73 73)⟩,⟨Z1476,(R Z5541 u127 127),Z1476,Z1476⟩,⟨Z2234,(R Z6293 u77 77),Z2234,Z2234⟩,⟨Z3141,Z6992,Z3141,Z3141⟩⟩,⟨⟨(R u2 Z895 2),Z5066,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R u96 Z1651 96),Z5723,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6414,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3451,Z7128,Z3451,Z3451⟩⟩,⟨⟨(R u21 Z1102 21),Z5227,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1865,(R Z5846 u127 127),Z1865,Z1865⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6717,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3829,Z7366,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z3883,(R Z7416 u77 77),(R (R u2 Z61 2) u10 10)⟩,⟨(R u21 Z1159 21),(R Z5267 u127 127),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1963,Z5882,Z1963,Z1963⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6747,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z354,Z4742,Z7548,Z354⟩,⟨(R u74 Z1353 74),Z5422,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2139,Z6096,Z2139,Z2139⟩,⟨(R Z2997 u114 114),Z6879,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z671,Z4907,Z7776,Z671⟩,⟨(R u96 Z1549 96),(R Z5577 u120 120),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z6335 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3184,Z7021,Z3184,Z3184⟩⟩,⟨⟨Z989,Z5138,Z989,Z989⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5764 u120 120),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),Z6552,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3540,Z7158,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4068,(R Z7455 u77 77),(R Z192 u67 67)⟩,⟨(R Z1197 u85 85),(R Z5303 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1991 37),Z5958,(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6787 u77 77),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z392,Z4769,Z7593,Z392⟩,⟨(R u89 Z1401 89),(R Z5477 u120 120),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2182 74),Z6134,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3047 u115 115) u127 127),Z6928,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z739,(R Z4936 u127 127),Z7818,Z739⟩,⟨(R u32 Z1581 32),(R Z5631 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2308,Z6365,Z2308,Z2308⟩,⟨Z3235,Z7066,Z3235,Z3235⟩⟩,⟨⟨Z1017,(R Z5177 u127 127),Z1017,Z1017⟩,⟨Z1822,Z5793,Z1822,Z1822⟩,⟨(R u48 Z2471 48),Z6636,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,(R Z7300 u77 77),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z288,Z4228,(R Z7480 u77 77),Z288⟩,⟨(R u96 Z1235 96),Z5337,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2029 u101 101),Z6016,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2864,Z6809,Z2864,Z2864⟩⟩,⟨⟨Z519,Z4802,Z7617,Z519⟩,⟨(R u96 Z1444 96),Z5506,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z6255,Z2218,Z2218⟩,⟨Z3099,Z6954,Z3099,Z3099⟩⟩,⟨⟨Z775,Z5054,Z775,Z775⟩,⟨(R u32 Z1637 32),Z5700,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2349 48),Z6388,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3392,Z7090,Z3392,Z3392⟩⟩,⟨⟨Z1038,Z5211,Z1038,Z1038⟩,⟨Z1848,(R Z5824 u120 120),Z1848,Z1848⟩,⟨(R u113 Z2515 113),Z6686,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3712,Z7327,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4652,Z7524,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1325,(R Z5389 u127 127),Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z6052,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z6851,Z2962,Z2962⟩⟩,⟨⟨Z565,Z4873,Z7738,Z565⟩,⟨(R Z1489 u25 25),(R Z5550 u127 127),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2238,(R Z6298 u77 77),Z2238,Z2238⟩,⟨(R Z3153 u127 127),Z6997,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z920,Z5070,Z920,Z920⟩,⟨(R u96 Z1655 96),(R Z5731 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),Z6429,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3456,Z7133,Z3456,Z3456⟩⟩,⟨⟨Z1133,(R Z5234 u127 127),Z1133,Z1133⟩,⟨Z1869,Z5854,Z1869,Z1869⟩,⟨(R (R (R Z2677 u114 114) u115 115) u120 120),Z6724,(R (R (R Z2677 u114 114) u115 115) u120 120),(R (R (R Z2677 u114 114) u115 115) u120 120)⟩,⟨Z3859,Z7377,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z155 2),Z3976,(R Z7420 u77 77),(R u2 Z155 2)⟩,⟨(R u21 Z1164 21),(R Z5281 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1971 u101 101),Z5930,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R Z2781 u114 114) u120 120),Z6769,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩⟩,⟨⟨Z360,Z4751,Z7553,Z360⟩,⟨Z1380,(R Z5430 u127 127),Z1380,Z1380⟩,⟨(R Z2159 u10 10),(R Z6110 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3006,Z6891,Z3006,Z3006⟩⟩,⟨⟨(R Z694 u10 10),Z4913,Z7780,(R Z694 u10 10)⟩,⟨(R u96 Z1559 96),(R Z5581 u120 120),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R Z6342 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3207,Z7026,Z3207,Z3207⟩⟩,⟨⟨Z993,(R Z5144 u120 120),Z993,Z993⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5774,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R Z2453 u127 127),Z6568,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3566,Z7163,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4100,(R Z7460 u77 77),(R u2 Z259 2)⟩,⟨(R u32 Z1203 32),(R Z5307 u120 120),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2002,Z5974,Z2002,Z2002⟩,⟨(R (R (R Z2835 u115 115) u120 120) u127 127),(R Z6791 u77 77),(R (R (R Z2835 u115 115) u120 120) u127 127),(R (R (R Z2835 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z405,Z4774,Z7598,Z405⟩,⟨Z1405,(R Z5484 u120 120),Z1405,Z1405⟩,⟨Z2192,Z6145,Z2192,Z2192⟩,⟨Z3052,(R Z6936 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z743,Z4971,Z7825,Z743⟩,⟨(R u96 Z1601 96),(R Z5646 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u37 Z2312 37),Z6373,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7072 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1022,Z5184,Z1022,Z1022⟩,⟨Z1828,Z5804,Z1828,Z1828⟩,⟨(R u112 Z2475 112),Z6650,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3656,(R Z7306 u77 77),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4400,(R Z7484 u77 77),(R Z295 u66 66)⟩,⟨(R Z1250 u120 120),Z5368,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u48 Z2039 48),Z6028,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z6815,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4811,Z7623,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1451 96),Z5524,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,Z6270,Z2226,Z2226⟩,⟨Z3105,Z6961,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5058,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),(R Z5707 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z6392,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,Z7094,Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1044 21),Z5215,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1854,(R Z5831 u127 127),Z1854,Z1854⟩,⟨Z2628,Z6698,Z2628,Z2628⟩,⟨Z3760,Z7355,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z334,Z4704,Z7528,Z334⟩,⟨(R Z1333 u10 10),Z5403,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6064,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z6855,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z590,(R Z4888 u127 127),Z7749,Z590⟩,⟨(R u32 Z1520 32),Z5557,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,(R Z6312 u77 77),Z2242,Z2242⟩,⟨(R Z3157 u127 127),Z7002,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5083,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5744,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2402 48),Z6436,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3463,Z7138,Z3463,Z3463⟩⟩,⟨⟨Z1139,Z5242,Z1139,Z1139⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R Z5861 u127 127),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u113 Z2708 113),Z6729,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3863,(R Z7398 u77 77),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3876,(R Z7406 u77 77),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R Z1144 u85 85),Z5259,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1930 37),Z5866,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2748,Z6738,Z2748,Z2748⟩⟩,⟨⟨Z342,(R Z4732 u127 127),Z7534,Z342⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z5411 u127 127),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2130,Z6076,Z2130,Z2130⟩,⟨Z2984,Z6867,Z2984,Z2984⟩⟩,⟨⟨Z616,(R (R Z4900 u120 120) u127 127),Z7757,Z616⟩,⟨(R u32 Z1532 32),Z5563,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),(R Z6324 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3175,Z7007,Z3175,Z3175⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5110,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u2 Z1725 2),Z5750,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2407 48),Z6448,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3512,Z7144,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z185,Z4000,(R Z7447 u77 77),Z185⟩,⟨Z1184,Z5287,Z1184,Z1184⟩,⟨Z1976,Z5946,Z1976,Z1976⟩,⟨Z2787,Z6775,Z2787,Z2787⟩⟩,⟨⟨Z379,Z4759,Z7564,Z379⟩,⟨(R u89 Z1389 89),Z5455,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2168,Z6116,Z2168,Z2168⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6899,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z716 74),Z4922,Z7785,(R u74 Z716 74)⟩,⟨(R u32 Z1574 32),(R Z5586 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6350,Z2295,Z2295⟩,⟨Z3225,Z7054,Z3225,Z3225⟩⟩,⟨⟨Z1004,Z5154,Z1004,Z1004⟩,⟨(R Z1812 u115 115),(R Z5783 u120 120),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2461 48),Z6584,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3591,Z7168,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z275,Z4168,(R Z7472 u77 77),Z275⟩,⟨(R u32 Z1215 32),(R Z5312 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,Z5991,Z2022,Z2022⟩,⟨Z2843,Z6799,Z2843,Z2843⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z4780 u120 120),Z7603,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1420 32),(R Z5498 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z6160,Z2203,Z2203⟩,⟨Z3061,(R Z6944 u77 77),Z3061,Z3061⟩⟩,⟨⟨Z767,(R Z5028 u127 127),Z7848,Z767⟩,⟨(R u32 Z1628 32),Z5661,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,Z6380,Z2333,Z2333⟩,⟨Z3331,(R Z7080 u77 77),Z3331,Z3331⟩⟩,⟨⟨Z1028,(R Z5191 u127 127),Z1028,Z1028⟩,⟨Z1839,(R Z5810 u127 127),Z1839,Z1839⟩,⟨(R u112 Z2480 112),Z6664,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3677,Z7315,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z308,Z4568,Z7495,Z308⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5373,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2048 48),Z6040,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6842,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z548,(R Z4848 u127 127),Z7629,Z548⟩,⟨Z1466,Z5534,Z1466,Z1466⟩,⟨Z2231,Z6288,Z2231,Z2231⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6968,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5063,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5720,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6410,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,Z7103,Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1099 21),(R Z5221 u127 127),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1860,(R Z5837 u127 127),Z1860,Z1860⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6712,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3826,Z7361,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3880,(R Z7410 u77 77),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1148,(R Z5264 u120 120),Z1148,Z1148⟩,⟨Z1943,(R (R Z5870 u120 120) u127 127),Z1943,Z1943⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6743,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z349 u67 67),Z4737,Z7538,(R Z349 u67 67)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5415,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R Z2135 u73 73),Z6085,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z2993 u114 114),Z6873,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z634,Z4904,Z7764,Z634⟩,⟨(R u96 Z1546 96),Z5572,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),(R Z6332 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3180,Z7018,Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5127,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1749,Z5758,Z1749,Z1749⟩,⟨(R u48 Z2411 48),Z6544,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4052,(R Z7451 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨Z1194,Z5293,Z1194,Z1194⟩,⟨(R u37 Z1988 37),Z5954,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2807,(R Z6783 u77 77),Z2807,Z2807⟩⟩,⟨⟨Z385,Z4763,Z7590,Z385⟩,⟨(R u89 Z1398 89),(R Z5472 u127 127),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u74 Z2172 74),Z6131,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3035,Z6922,Z3035,Z3035⟩⟩,⟨⟨Z736,Z4928,Z7792,Z736⟩,⟨(R u32 Z1578 32),(R Z5616 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u37 Z2304 37),Z6362,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3232,Z7061,Z3232,Z3232⟩⟩,⟨⟨Z1014,Z5163,Z1014,Z1014⟩,⟨Z1818,(R Z5787 u127 127),Z1818,Z1818⟩,⟨(R u48 Z2466 48),Z6596,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3616,(R Z7294 u77 77),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z282,Z4212,(R Z7477 u77 77),Z282⟩,⟨(R u32 Z1221 32),Z5330,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u101 101),Z6008,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2853,Z6804,Z2853,Z2853⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4787,Z7614,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1431 32),(R Z5503 u120 120),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,Z6237,Z2209,Z2209⟩,⟨Z3075,Z6950,Z3075,Z3075⟩⟩,⟨⟨(R Z772 u77 77),(R Z5050 u127 127),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1633 32),(R Z5686 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6385,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3337,Z7086,Z3337,Z3337⟩⟩,⟨⟨Z1034,Z5198,Z1034,Z1034⟩,⟨Z1845,Z5814,Z1845,Z1845⟩,⟨(R u112 Z2484 112),Z6676,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3707,Z7322,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4628,Z7499,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5380,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),Z6046,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z6847,Z2946,Z2946⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z4858 u127 127),Z7735,(R (R Z562 u67 67) u73 73)⟩,⟨(R u21 Z1480 21),Z5543,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2235,(R Z6294 u77 77),Z2235,Z2235⟩,⟨Z3150,Z6994,Z3150,Z3150⟩⟩,⟨⟨(R u2 Z897 2),Z5067,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1652 96),(R Z5724 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),Z6416,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3452,Z7130,Z3452,Z3452⟩⟩,⟨⟨(R u21 Z1104 21),Z5229,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1866,(R (R Z5849 u120 120) u127 127),Z1866,Z1866⟩,⟨Z2674,Z6718,Z2674,Z2674⟩,⟨Z3830,Z7367,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3884,(R Z7417 u77 77),Z141⟩,⟨(R u21 Z1160 21),Z5272,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1967,(R Z5895 u77 77),Z1967,Z1967⟩,⟨Z2769,(R Z6764 u77 77),Z2769,Z2769⟩⟩,⟨⟨Z356,Z4743,Z7549,Z356⟩,⟨Z1360,Z5423,Z1360,Z1360⟩,⟨Z2142,Z6100,Z2142,Z2142⟩,⟨(R Z2998 u114 114),Z6881,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z679,Z4908,Z7777,Z679⟩,⟨(R u96 Z1556 96),Z5578,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z6336 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3189,Z7022,Z3189,Z3189⟩⟩,⟨⟨Z990,Z5139,Z990,Z990⟩,⟨(R (R Z1763 u66 66) u114 114),Z5765,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),Z6556,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3542,Z7159,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4080,(R Z7456 u77 77),(R u65 Z221 65)⟩,⟨(R Z1198 u85 85),Z5304,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1993 37),Z5960,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6788 u77 77),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z398,Z4770,Z7594,Z398⟩,⟨(R u89 Z1402 89),Z5478,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2183,Z6136,Z2183,Z2183⟩,⟨(R Z3049 u115 115),Z6930,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z740,Z4940,Z7819,Z740⟩,⟨(R u32 Z1582 32),(R Z5637 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u37 Z2309 37),Z6366,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3236,Z7067,Z3236,Z3236⟩⟩,⟨⟨Z1018,Z5178,Z1018,Z1018⟩,⟨Z1824,Z5794,Z1824,Z1824⟩,⟨(R u112 Z2472 112),Z6640,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3620,(R Z7302 u77 77),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z289,Z4232,(R Z7481 u77 77),Z289⟩,⟨(R u96 Z1238 96),(R Z5339 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z6020,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z6811,Z2865,Z2865⟩⟩,⟨⟨Z522,Z4804,Z7619,Z522⟩,⟨(R u96 Z1445 96),(R Z5507 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨Z3101,Z6955,Z3101,Z3101⟩⟩,⟨⟨Z777,(R Z5055 u127 127),Z777,Z777⟩,⟨(R u32 Z1638 32),(R Z5701 u127 127),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),Z6389,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,Z7091,Z3393,Z3393⟩⟩,⟨⟨Z1039,Z5212,Z1039,Z1039⟩,⟨Z1850,Z5825,Z1850,Z1850⟩,⟨(R u113 Z2516 113),Z6688,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3716,Z7328,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z328,Z4676,Z7525,Z328⟩,⟨(R (R Z1328 u10 10) u25 25),(R Z5393 u120 120),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2083,Z6061,Z2083,Z2083⟩,⟨Z2965,Z6852,Z2965,Z2965⟩⟩,⟨⟨Z574,(R Z4875 u127 127),Z7739,Z574⟩,⟨(R u89 Z1499 89),Z5551,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2239,(R Z6300 u77 77),Z2239,Z2239⟩,⟨(R Z3154 u127 127),Z6998,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5071,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5733,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2388 112),Z6431,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3458,Z7134,Z3458,Z3458⟩⟩,⟨⟨Z1134,Z5236,Z1134,Z1134⟩,⟨Z1870,(R Z5857 u120 120),Z1870,Z1870⟩,⟨(R (R Z2678 u114 114) u115 115),Z6725,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3860,Z7378,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3980,(R Z7421 u77 77),Z158⟩,⟨Z1167,Z5282,Z1167,Z1167⟩,⟨(R Z1972 u101 101),Z5934,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2782 u114 114) u120 120),Z6770,(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩⟩,⟨⟨Z366,Z4753,Z7554,Z366⟩,⟨(R Z1381 u25 25),(R Z5439 u120 120),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2162 u10 10),(R Z6112 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3009,Z6892,Z3009,Z3009⟩⟩,⟨⟨Z695,Z4916,Z7781,Z695⟩,⟨(R u96 Z1560 96),(R Z5582 u120 120),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R Z6344 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3208,Z7030,Z3208,Z3208⟩⟩,⟨⟨Z995,Z5145,Z995,Z995⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z5775 u120 120),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),Z6573,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3568,Z7164,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z261,Z4104,(R Z7468 u77 77),Z261⟩,⟨(R u32 Z1206 32),(R Z5308 u120 120),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2009,Z5976,Z2009,Z2009⟩,⟨(R (R Z2836 u115 115) u120 120),(R Z6792 u77 77),(R (R Z2836 u115 115) u120 120),(R (R Z2836 u115 115) u120 120)⟩⟩,⟨⟨(R u74 Z497 74),Z4775,Z7599,(R u74 Z497 74)⟩,⟨Z1406,Z5486,Z1406,Z1406⟩,⟨Z2193,Z6148,Z2193,Z2193⟩,⟨Z3054,(R Z6937 u77 77),Z3054,Z3054⟩⟩,⟨⟨Z744,(R Z5001 u127 127),Z7826,Z744⟩,⟨(R u96 Z1603 96),(R (R Z5649 u120 120) u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u37 Z2313 37),Z6374,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7073 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1023,Z5185,Z1023,Z1023⟩,⟨Z1830,Z5805,Z1830,Z1830⟩,⟨(R u112 Z2476 112),Z6652,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3658,Z7307,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4484,(R Z7488 u77 77),(R Z296 u66 66)⟩,⟨(R u89 Z1281 89),(R Z5369 u120 120),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2041 48),Z6029,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2927 113),Z6816,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),(R Z4812 u127 127),Z7624,(R (R Z537 u3 3) u139 139)⟩,⟨(R u96 Z1452 96),Z5526,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,Z6272,Z2227,Z2227⟩,⟨Z3108,Z6962,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5059,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5712,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6396,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,Z7097,Z3399,Z3399⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5216,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1856,(R Z5832 u120 120),Z1856,Z1856⟩,⟨Z2645,Z6700,Z2645,Z2645⟩,⟨Z3761,Z7356,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z335,(R Z4708 u127 127),Z7529,Z335⟩,⟨(R u89 Z1335 89),(R Z5404 u120 120),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6065,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z6863,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z591 u10 10),Z4896,Z7750,(R Z591 u10 10)⟩,⟨(R u32 Z1521 32),(R Z5558 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),(R Z6313 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,Z7003,Z3158,Z3158⟩⟩,⟨⟨Z936,Z5091,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z6437,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,Z7139,Z3465,Z3465⟩⟩,⟨⟨Z1140,Z5247,Z1140,Z1140⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R Z5862 u127 127),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R u113 Z2712 113),Z6730,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3864,(R Z7401 u77 77),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3877,(R Z7407 u77 77),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1145 u85 85),Z5261,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1931 37),(R Z5867 u127 127),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2749,Z6739,Z2749,Z2749⟩⟩,⟨⟨Z346,Z4733,Z7535,Z346⟩,⟨(R u89 Z1340 89),(R Z5412 u120 120),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2131 u73 73),Z6080,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2985,Z6868,Z2985,Z2985⟩⟩,⟨⟨Z621,Z4901,Z7758,Z621⟩,⟨(R u32 Z1533 32),Z5564,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),(R Z6326 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3176,Z7008,Z3176,Z3176⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z5111 u120 120),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u2 Z1727 2),(R Z5751 u127 127),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2408 48),Z6533,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3514,Z7152,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z186,Z4024,(R Z7448 u77 77),Z186⟩,⟨Z1191,(R Z5288 u120 120),Z1191,Z1191⟩,⟨Z1977,Z5950,Z1977,Z1977⟩,⟨Z2795,Z6777,Z2795,Z2795⟩⟩,⟨⟨Z380,Z4760,Z7565,Z380⟩,⟨(R u89 Z1390 89),Z5459,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u74 Z2169 74),Z6120,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6900,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z721 u77 77),Z4923,Z7786,(R Z721 u77 77)⟩,⟨(R u32 Z1575 32),(R Z5597 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u37 Z2300 37),Z6351,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3226,Z7055,Z3226,Z3226⟩⟩,⟨⟨Z1005,(R Z5156 u127 127),Z1005,Z1005⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5784 u120 120),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),Z6586,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3593,Z7171,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z276,Z4192,(R Z7473 u77 77),Z276⟩,⟨(R u32 Z1216 32),(R Z5323 u120 120),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2023,Z5992,Z2023,Z2023⟩,⟨Z2846,Z6800,Z2846,Z2846⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4782,Z7604,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1425 32),(R Z5499 u120 120),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨Z3066,(R Z6945 u77 77),Z3066,Z3066⟩⟩,⟨⟨Z768,(R Z5035 u127 127),Z768,Z768⟩,⟨(R u32 Z1629 32),(R Z5671 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2342 u101 101),Z6381,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3333,(R Z7081 u77 77),Z3333,Z3333⟩⟩,⟨⟨Z1029,(R Z5192 u127 127),Z1029,Z1029⟩,⟨Z1840,(R Z5811 u120 120),Z1840,Z1840⟩,⟨(R u112 Z2481 112),Z6668,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3680,Z7316,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z309,(R Z4588 u127 127),Z7496,Z309⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5374,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2050 48),(R Z6042 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z6843,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z557,Z4850,Z7630,Z557⟩,⟨(R u21 Z1474 21),Z5537,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2232,Z6290,Z2232,Z2232⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z6969,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z883,Z5064,Z883,Z883⟩,⟨(R u96 Z1649 96),(R Z5721 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z6412,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3437,Z7104,Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1100 21),Z5223,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1863,(R Z5842 u127 127),Z1863,Z1863⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6713,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3827,Z7363,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3881,(R Z7413 u77 77),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u21 Z1149 21),Z5265,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1950,(R (R Z5871 u120 120) u127 127),Z1950,Z1950⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6745,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z351 u67 67),Z4739,Z7546,(R Z351 u67 67)⟩,⟨(R u74 Z1347 74),(R Z5416 u127 127),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2136,Z6088,Z2136,Z2136⟩,⟨(R Z2994 u114 114),Z6874,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4905,Z7765,(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1547 96),Z5574,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),(R Z6333 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,Z7019,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5133,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1759 u114 114),Z5759,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2428 112),Z6548,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,Z7156,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4056,(R Z7452 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1195 u85 85),(R Z5297 u127 127),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1989 37),Z5956,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6784 u77 77),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z386,(R Z4767 u127 127),Z7591,Z386⟩,⟨(R u89 Z1399 89),Z5473,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2177 74),Z6132,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3041,Z6923,Z3041,Z3041⟩⟩,⟨⟨Z737,Z4929,Z7794,Z737⟩,⟨(R u32 Z1579 32),(R Z5624 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2305,Z6363,Z2305,Z2305⟩,⟨Z3233,Z7063,Z3233,Z3233⟩⟩,⟨⟨Z1015,(R Z5164 u127 127),Z1015,Z1015⟩,⟨Z1820,(R Z5788 u127 127),Z1820,Z1820⟩,⟨(R u48 Z2467 48),Z6600,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3617,(R Z7297 u77 77),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z283,Z4216,(R Z7478 u77 77),Z283⟩,⟨(R u96 Z1229 96),Z5332,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u101 101),Z6012,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2856,Z6805,Z2856,Z2856⟩⟩,⟨⟨Z512,(R Z4795 u120 120),Z7615,Z512⟩,⟨(R u32 Z1432 32),(R Z5504 u120 120),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,Z6238,Z2214,Z2214⟩,⟨Z3077,Z6952,Z3077,Z3077⟩⟩,⟨⟨(R Z773 u77 77),(R Z5051 u120 120),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1634 32),(R Z5692 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6386,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3339,Z7088,Z3339,Z3339⟩⟩,⟨⟨Z1036,Z5202,Z1036,Z1036⟩,⟨Z1846,(R Z5815 u127 127),Z1846,Z1846⟩,⟨(R u112 Z2485 112),Z6680,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3708,Z7323,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4640,Z7500,(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1307,(R Z5381 u127 127),Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6047,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z6849,Z2958,Z2958⟩⟩,⟨⟨(R Z563 u67 67),Z4865,Z7736,(R Z563 u67 67)⟩,⟨(R u21 Z1481 21),(R Z5547 u120 120),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2236,(R Z6295 u77 77),Z2236,Z2236⟩,⟨Z3151,Z6995,Z3151,Z3151⟩⟩,⟨⟨(R u2 Z900 2),Z5068,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u96 Z1653 96),Z5727,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z6424,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3454,Z7131,Z3454,Z3454⟩⟩,⟨⟨(R u21 Z1105 21),(R Z5231 u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1867,(R Z5851 u127 127),Z1867,Z1867⟩,⟨(R (R (R Z2675 u114 114) u115 115) u120 120),Z6721,(R (R (R Z2675 u114 114) u115 115) u120 120),(R (R (R Z2675 u114 114) u115 115) u120 120)⟩,⟨Z3831,Z7368,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3885,(R Z7418 u77 77),(R u2 Z152 2)⟩,⟨(R u21 Z1161 21),(R Z5276 u127 127),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1968,Z5914,Z1968,Z1968⟩,⟨Z2770,Z6765,Z2770,Z2770⟩⟩,⟨⟨Z357,Z4746,Z7550,Z357⟩,⟨Z1369,(R Z5427 u120 120),Z1369,Z1369⟩,⟨Z2144,Z6105,Z2144,Z2144⟩,⟨Z2999,Z6883,Z2999,Z2999⟩⟩,⟨⟨Z680,Z4910,Z7778,Z680⟩,⟨(R u96 Z1557 96),Z5579,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),(R Z6338 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3201,Z7023,Z3201,Z3201⟩⟩,⟨⟨Z991,Z5141,Z991,Z991⟩,⟨Z1765,(R Z5767 u127 127),Z1765,Z1765⟩,⟨(R u112 Z2434 112),Z6560,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3543,Z7160,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4088,(R Z7457 u77 77),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1199,Z5305,Z1199,Z1199⟩,⟨Z1996,Z5966,Z1996,Z1996⟩,⟨Z2829,(R Z6789 u77 77),Z2829,Z2829⟩⟩,⟨⟨Z403,Z4771,Z7595,Z403⟩,⟨Z1403,Z5479,Z1403,Z1403⟩,⟨Z2189,Z6142,Z2189,Z2189⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z6932 u77 77),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z741,Z4957,Z7820,Z741⟩,⟨(R u96 Z1599 96),(R Z5642 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u37 Z2310 37),Z6367,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3264,(R Z7068 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z1019,(R Z5182 u127 127),Z1019,Z1019⟩,⟨Z1826,(R Z5795 u127 127),Z1826,Z1826⟩,⟨(R u112 Z2473 112),Z6644,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3653,(R Z7303 u77 77),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z293,Z4276,(R Z7482 u77 77),Z293⟩,⟨(R u96 Z1241 96),(R Z5362 u127 127),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z6024,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2866,Z6813,Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4806,Z7621,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1446 96),(R Z5508 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,Z6265,Z2223,Z2223⟩,⟨Z3103,Z6957,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5056 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),(R (R Z5704 u120 120) u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2351 48),Z6390,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,Z7092,Z3394,Z3394⟩⟩,⟨⟨Z1040,Z5213,Z1040,Z1040⟩,⟨Z1851,(R Z5827 u127 127),Z1851,Z1851⟩,⟨(R u113 Z2518 113),Z6692,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3758,Z7330,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z329,(R Z4680 u120 120),Z7526,Z329⟩,⟨(R Z1329 u25 25),Z5394,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2084,Z6062,Z2084,Z2084⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z6853,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4879 u120 120),Z7740,(R Z586 u10 10)⟩,⟨(R u89 Z1505 89),Z5554,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2240,(R Z6309 u77 77),Z2240,Z2240⟩,⟨(R Z3155 u127 127),Z6999,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z5072 u127 127),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5738,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),Z6432,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3460,Z7135,Z3460,Z3460⟩⟩,⟨⟨Z1137,Z5237,Z1137,Z1137⟩,⟨(R u37 Z1873 37),(R (R Z5859 u120 120) u127 127),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2679 u115 115) u120 120),Z6726,(R (R Z2679 u115 115) u120 120),(R (R Z2679 u115 115) u120 120)⟩,⟨Z3861,Z7379,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3984,(R Z7422 u77 77),Z159⟩,⟨Z1173,Z5283,Z1173,Z1173⟩,⟨(R Z1973 u101 101),Z5938,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨(R (R Z2783 u114 114) u120 120),Z6772,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩⟩,⟨⟨Z374,Z4754,Z7556,Z374⟩,⟨(R Z1382 u25 25),(R Z5442 u127 127),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2164,Z6113,Z2164,Z2164⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R Z697 u10 10),(R Z4917 u120 120),Z7782,(R Z697 u10 10)⟩,⟨(R u96 Z1561 96),(R (R Z5583 u120 120) u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),(R Z6346 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3210,Z7031,Z3210,Z3210⟩⟩,⟨⟨Z997,Z5146,Z997,Z997⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5776,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),Z6576,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3572,Z7165,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z262,Z4124,(R Z7469 u77 77),Z262⟩,⟨(R u32 Z1209 32),(R (R Z5309 u120 120) u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,Z5978,Z2010,Z2010⟩,⟨(R (R (R Z2838 u115 115) u120 120) u127 127),Z6793,(R (R (R Z2838 u115 115) u120 120) u127 127),(R (R (R Z2838 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u74 Z498 74),Z4777,Z7600,(R u74 Z498 74)⟩,⟨Z1411,(R Z5487 u127 127),Z1411,Z1411⟩,⟨Z2197,Z6150,Z2197,Z2197⟩,⟨Z3055,(R Z6939 u77 77),Z3055,Z3055⟩⟩,⟨⟨Z747,Z5007,Z7828,Z747⟩,⟨(R u96 Z1604 96),(R Z5651 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2314,Z6375,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7075 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1024,(R Z5186 u127 127),Z1024,Z1024⟩,⟨Z1832,(R Z5807 u120 120),Z1832,Z1832⟩,⟨(R u112 Z2477 112),Z6653,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3660,Z7310,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4492,Z7491,(R Z298 u66 66)⟩,⟨(R u89 Z1284 89),Z5370,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2044 48),Z6032,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6817,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4814,Z7625,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1456 96),(R Z5528 u120 120),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2228,Z6276,Z2228,Z2228⟩,⟨Z3109,Z6964,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5060,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5714,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6398,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,Z7098,Z3432,Z3432⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5217,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1857,(R Z5833 u120 120),Z1857,Z1857⟩,⟨Z2646,Z6704,Z2646,Z2646⟩,⟨Z3762,Z7357,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z336,(R (R Z4720 u120 120) u127 127),Z7530,Z336⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5405,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6066,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2978,Z6864,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z593 74),(R Z4897 u127 127),Z7752,(R u74 Z593 74)⟩,⟨(R u32 Z1522 32),Z5560,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),(R Z6315 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,Z7004,Z3163,Z3163⟩⟩,⟨⟨Z941,Z5093,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5746 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2404 48),Z6439,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3467,Z7140,Z3467,Z3467⟩⟩,⟨⟨Z1141,Z5253,Z1141,Z1141⟩,⟨Z1924,(R Z5863 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2718 113),Z6732,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3873,(R Z7402 u77 77),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3878,(R Z7408 u77 77),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1146 u85 85),Z5262,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1932 37),(R Z5868 u127 127),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2750,Z6741,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u67 67),Z4734,Z7536,(R Z347 u67 67)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z5413 u120 120),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2133 u73 73),Z6081,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2988,Z6870,Z2988,Z2988⟩⟩,⟨⟨Z622,(R Z4902 u127 127),Z7761,Z622⟩,⟨(R u32 Z1534 32),(R Z5565 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),(R Z6328 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3177,Z7016,Z3177,Z3177⟩⟩,⟨⟨Z967,Z5116,Z967,Z967⟩,⟨(R u2 Z1730 2),(R Z5752 u127 127),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2409 48),Z6536,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3515,Z7153,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z187,Z4028,(R Z7449 u77 77),Z187⟩,⟨Z1192,Z5290,Z1192,Z1192⟩,⟨(R u37 Z1978 37),Z5951,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2796,(R Z6779 u77 77),Z2796,Z2796⟩⟩,⟨⟨Z382,Z4761,Z7566,Z382⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨Z2170,Z6129,Z2170,Z2170⟩,⟨Z3028,Z6918,Z3028,Z3028⟩⟩,⟨⟨Z724,Z4924,Z7789,Z724⟩,⟨(R u32 Z1576 32),Z5603,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z6352,Z2302,Z2302⟩,⟨Z3228,Z7058,Z3228,Z3228⟩⟩,⟨⟨Z1009,Z5160,Z1009,Z1009⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z5785 u120 120) u127 127),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),Z6588,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3614,Z7172,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z277,Z4196,(R Z7474 u77 77),Z277⟩,⟨(R u32 Z1218 32),Z5324,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u101 101),Z5996,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2847,Z6801,Z2847,Z2847⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z4783 u127 127),Z7612,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5500,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,Z6168,Z2205,Z2205⟩,⟨Z3067,Z6946,Z3067,Z3067⟩⟩,⟨⟨Z770,(R Z5041 u127 127),Z770,Z770⟩,⟨(R u32 Z1630 32),Z5678,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6383,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3334,Z7082,Z3334,Z3334⟩⟩,⟨⟨Z1030,Z5195,Z1030,Z1030⟩,⟨Z1843,(R Z5812 u120 120),Z1843,Z1843⟩,⟨(R u112 Z2482 112),Z6670,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3686,Z7318,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z310,Z4600,Z7497,Z310⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5376,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2058 112),(R Z6044 u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6844,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4854,Z7631,(R (R Z559 u67 67) u73 73)⟩,⟨(R u21 Z1475 21),Z5540,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2233,Z6292,Z2233,Z2233⟩,⟨Z3140,Z6970,Z3140,Z3140⟩⟩,⟨⟨Z894,Z5065,Z894,Z894⟩,⟨(R u96 Z1650 96),Z5722,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6413,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3439,Z7106,Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1101 21),Z5224,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1864,Z5845,Z1864,Z1864⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6716 u77 77),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3828,Z7365,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3882,(R Z7414 u77 77),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u21 Z1152 21),Z5266,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1962,(R Z5872 u127 127),Z1962,Z1962⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6746,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z352 u67 67),Z4740,Z7547,(R Z352 u67 67)⟩,⟨(R u74 Z1350 74),(R Z5417 u127 127),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2138,Z6092,Z2138,Z2138⟩,⟨(R Z2996 u114 114),Z6877,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4906,Z7768,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1548 96),(R Z5576 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R Z6334 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3182,Z7020,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z5137 u127 127),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5760 u127 127),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2429 112),Z6549,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3536,Z7157,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4064,(R Z7454 u77 77),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1196 u85 85),Z5298,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1990 37),Z5957,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6786 u77 77),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z391,Z4768,Z7592,Z391⟩,⟨(R u89 Z1400 89),Z5476,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u74 Z2180 74),Z6133,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3046 u115 115) u127 127),Z6925,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z738,Z4932,Z7796,Z738⟩,⟨(R u32 Z1580 32),(R Z5628 u120 120),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u37 Z2306 37),Z6364,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3234,Z7064,Z3234,Z3234⟩⟩,⟨⟨Z1016,Z5173,Z1016,Z1016⟩,⟨Z1821,(R Z5792 u120 120),Z1821,Z1821⟩,⟨(R u48 Z2469 48),Z6632,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3618,(R Z7298 u77 77),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z287,Z4220,(R Z7479 u77 77),Z287⟩,⟨(R u96 Z1232 96),(R Z5336 u120 120),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,Z6014,Z2028,Z2028⟩,⟨Z2862,Z6808,Z2862,Z2862⟩⟩,⟨⟨Z518,Z4800,Z7616,Z518⟩,⟨(R u96 Z1440 96),(R (R Z5505 u120 120) u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z6253,Z2217,Z2217⟩,⟨Z3078,Z6953,Z3078,Z3078⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z5053 u120 120) u127 127),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1636 32),(R Z5697 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6387,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3341,Z7089,Z3341,Z3341⟩⟩,⟨⟨Z1037,Z5203,Z1037,Z1037⟩,⟨Z1847,(R Z5816 u127 127),Z1847,Z1847⟩,⟨(R u112 Z2487 112),Z6684,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3710,Z7325,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z4648 u127 127),Z7522,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1322,Z5387,Z1322,Z1322⟩,⟨(R u112 Z2071 112),Z6048,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,Z6850,Z2959,Z2959⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4867 u127 127),Z7737,(R (R Z564 u67 67) u73 73)⟩,⟨(R u21 Z1486 21),Z5548,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2237,(R Z6296 u77 77),Z2237,Z2237⟩,⟨(R Z3152 u127 127),Z6996,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z5069 u120 120),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1654 96),Z5730,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z6428,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3455,Z7132,Z3455,Z3455⟩⟩,⟨⟨Z1121,Z5233,Z1121,Z1121⟩,⟨Z1868,(R Z5852 u127 127),Z1868,Z1868⟩,⟨(R (R (R Z2676 u114 114) u115 115) u120 120),Z6722,(R (R (R Z2676 u114 114) u115 115) u120 120),(R (R (R Z2676 u114 114) u115 115) u120 120)⟩,⟨Z3832,Z7369,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z153 2),Z3886,(R Z7419 u77 77),(R u2 Z153 2)⟩,⟨(R u21 Z1163 21),Z5280,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1969,Z5918,Z1969,Z1969⟩,⟨Z2780,Z6766,Z2780,Z2780⟩⟩,⟨⟨Z359,(R Z4750 u127 127),Z7551,Z359⟩,⟨Z1378,Z5429,Z1378,Z1378⟩,⟨(R Z2158 u10 10),Z6108,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3005,Z6885,Z3005,Z3005⟩⟩,⟨⟨(R Z692 u10 10),Z4912,Z7779,(R Z692 u10 10)⟩,⟨(R u96 Z1558 96),(R Z5580 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R Z6340 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3206,Z7025,Z3206,Z3206⟩⟩,⟨⟨Z992,Z5143,Z992,Z992⟩,⟨Z1770,(R Z5773 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z6564,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,Z7162,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z4092,(R Z7459 u77 77),Z247⟩,⟨(R Z1200 u85 85),(R Z5306 u127 127),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1997,Z5968,Z1997,Z1997⟩,⟨(R (R (R Z2834 u115 115) u120 120) u127 127),(R Z6790 u77 77),(R (R (R Z2834 u115 115) u120 120) u127 127),(R (R (R Z2834 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z404,Z4773,Z7596,Z404⟩,⟨Z1404,(R Z5480 u127 127),Z1404,Z1404⟩,⟨Z2191,Z6144,Z2191,Z2191⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z6933 u77 77),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z742,(R Z4965 u127 127),Z7822,Z742⟩,⟨(R u96 Z1600 96),Z5645,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2311,Z6368,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7069 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1021,(R Z5183 u120 120),Z1021,Z1021⟩,⟨Z1827,(R Z5801 u127 127),Z1827,Z1827⟩,⟨(R u112 Z2474 112),Z6648,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3654,(R Z7305 u77 77),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4392,(R Z7483 u77 77),(R Z294 u66 66)⟩,⟨(R u96 Z1244 96),Z5363,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z6026,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z6814,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4808,Z7622,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1450 96),(R Z5520 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2225,Z6266,Z2225,Z2225⟩,⟨Z3104,Z6958,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5057,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),(R Z5706 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z6391,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,Z7093,Z3395,Z3395⟩⟩,⟨⟨Z1041,Z5214,Z1041,Z1041⟩,⟨Z1852,Z5830,Z1852,Z1852⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6696,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3759,Z7353,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z330,(R Z4696 u120 120),Z7527,Z330⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z5396 u127 127),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6063,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z6854,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4882 u127 127),Z7748,(R Z588 u10 10)⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5555 u120 120),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2241,(R Z6310 u77 77),Z2241,Z2241⟩,⟨Z3156,Z7000,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5077,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1658 96),(R Z5743 u120 120),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),Z6434,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3462,Z7136,Z3462,Z3462⟩⟩,⟨⟨Z1138,Z5241,Z1138,Z1138⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z5860,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R Z2680 u114 114) u120 120),Z6727,(R (R Z2680 u114 114) u120 120),(R (R Z2680 u114 114) u120 120)⟩,⟨Z3862,Z7393,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3988,(R Z7444 u77 77),Z160⟩,⟨Z1180,(R Z5284 u127 127),Z1180,Z1180⟩,⟨(R Z1974 u101 101),Z5942,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨(R Z2785 u114 114),Z6773,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z377,Z4757,Z7558,Z377⟩,⟨Z1385,Z5445,Z1385,Z1385⟩,⟨(R u74 Z2166 74),Z6114,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6895,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4920 u127 127),Z7783,(R u74 Z714 74)⟩,⟨Z1572,Z5584,Z1572,Z1572⟩,⟨(R u112 Z2286 112),(R Z6348 u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,Z7032,Z3222,Z3222⟩⟩,⟨⟨Z999,(R Z5147 u127 127),Z999,Z999⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5777,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2458 48),Z6580,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3575,Z7166,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z263,Z4152,(R Z7470 u77 77),Z263⟩,⟨(R u32 Z1210 32),Z5310,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2020,Z5980,Z2020,Z2020⟩,⟨(R (R Z2839 u115 115) u127 127),Z6796,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩⟩,⟨⟨(R u74 Z501 74),Z4778,Z7601,(R u74 Z501 74)⟩,⟨(R u32 Z1414 32),(R Z5493 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2198,Z6152,Z2198,Z2198⟩,⟨Z3056,(R Z6940 u77 77),Z3056,Z3056⟩⟩,⟨⟨Z748,(R Z5020 u127 127),Z7829,Z748⟩,⟨(R u96 Z1606 96),(R Z5652 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u37 Z2315 37),Z6376,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7076 u77 77),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1025,(R Z5187 u120 120),Z1025,Z1025⟩,⟨Z1834,Z5808,Z1834,Z1834⟩,⟨(R u112 Z2478 112),Z6656,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3672,Z7311,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4512 u127 127),Z7492,(R Z299 u66 66)⟩,⟨(R u89 Z1287 89),Z5371,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2045 48),Z6037,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),Z6839,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z544,Z4818,Z7626,Z544⟩,⟨(R u96 Z1457 96),Z5529,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z3115,Z6966,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5061,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5715,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6400,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,Z7100,Z3433,Z3433⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5218 u120 120),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,(R (R Z5834 u120 120) u127 127),Z1858,Z1858⟩,⟨Z2647,Z6708,Z2647,Z2647⟩,⟨Z3763,Z7358,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z340,Z4724,Z7532,Z340⟩,⟨(R u89 Z1337 89),Z5409,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2110,Z6068,Z2110,Z2110⟩,⟨Z2979,Z6865,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z595 74),(R Z4898 u120 120),Z7753,(R u74 Z595 74)⟩,⟨(R u32 Z1523 32),Z5561,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),(R Z6316 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,Z7005,Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5097,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1712,(R Z5748 u120 120),Z1712,Z1712⟩,⟨(R u48 Z2405 48),Z6440,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3509,Z7141,Z3509,Z3509⟩⟩,⟨⟨(R Z1142 u85 85),(R Z5257 u127 127),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1927 37),(R Z5864 u120 120),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R Z2731 u85 85) u101 101),(R Z6733 u77 77),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3874,(R Z7404 u77 77),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40436 ok40436)
