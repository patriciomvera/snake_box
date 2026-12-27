import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s20191 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 6862972507520915324956) (lf 141841429446666) (lf 141841429446666)) (node (lf 16443154597) (lf 1157559260223012968) (lf 16443154597) (lf 16443154597)) (lf 8389369885) (lf 3473689)) (node (node (lf 7674638256168252850316) (lf 8855419026968287068190) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341807) (lf 9224110705267177717774) (lf 4228341807) (lf 4228341807)) (lf 16443547845) (lf 3227987)) (node (node (lf 122058542678175) (lf 9298122900026426048596) (lf 122058542678175) (lf 122058542678175)) (node (lf 1044953874766045380) (lf 882795691481792538) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1675407239156768820) (lf 981863889644052496)) (node (node (lf 12550791341) (lf 10805198868) (lf 12550791341) (lf 12550791341)) (node (lf 64327135043605) (lf 11140743206) (lf 64327135043605) (lf 64327135043605)) (lf 14020102025499227619420) (lf 963886874261880867))) (node (node (node (lf 900812294652559497) (lf 9371783744745506291740) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655833) (lf 111059801817096) (lf 3825655833) (lf 3825655833)) (lf 8523603999) (lf 3211559)) (node (node (lf 1252047979033116695) (lf 8043708253324154880046) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819226783) (lf 213012) (lf 12819226783) (lf 12819226783)) (lf 128108474212521) (lf 3228003)) (node (node (lf 10773132750418941878306) (lf 725157614459142152) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14631420107) (lf 1044942872669356058) (lf 14631420107) (lf 14631420107)) (lf 66528440148023) (lf 918820090991370268)) (node (node (lf 1548461) (lf 141303753916438) (lf 1548461) (lf 1548461)) (node (lf 65426781003799) (lf 9224281871739832057924) (lf 65426781003799) (lf 65426781003799)) (lf 2105473) (lf 8043483056850111528976))) (node (node (node (lf 112710479126669) (lf 9372080982320913285148) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622825) (lf 1098955282677186572) (lf 16711622825) (lf 16711622825)) (lf 1056857) (lf 3408175)) (node (node (lf 32437673615371) (lf 9371846809433940754486) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105535) (lf 13556596756) (lf 2105535) (lf 2105535)) (lf 16174915757) (lf 3277173)) (node (node (lf 127005875314855) (lf 88520081457164) (lf 127005875314855) (lf 127005875314855)) (node (lf 8117504253868195217548) (lf 1108019656671526938) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805189939383) (lf 963857187447529502)) (node (node (lf 3288703017) (lf 747687708901818404) (lf 3288703017) (lf 3288703017)) (node (lf 14564384969) (lf 1108013059601662034) (lf 14564384969) (lf 14564384969)) (lf 3293443) (lf 8043483061248158040088))) (node (node (node (lf 113811198828687) (lf 7822257243650597011486) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074925) (lf 9224281840953506480140) (lf 4094074925) (lf 4094074925)) (lf 1712289) (lf 3522881)) (node (node (lf 85837127663781805736230924) (lf 9371927876426256826426) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459208065542299714) (lf 11006148630) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 1648379043382935598) (lf 3391869)) (node (node (lf 97318121824421) (lf 738668412871671822) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965201) (lf 111061680865316) (lf 7583965201) (lf 7583965201)) (lf 69827377979451) (lf 1135006070465789987)) (node (node (lf 12550856885) (lf 13557309514) (lf 12550856885) (lf 12550856885)) (lf 138003676356811) (lf 3375377) (lf 6862900449926877265948)))) (node (node (node (node (lf 40134926016521) (lf 6863008536317934354460) (lf 40134926016521) (lf 40134926016521)) (node (lf 65424633159703) (lf 747672307484491784) (lf 65424633159703) (lf 65424633159703)) (lf 14832853149) (lf 3277083)) (node (node (lf 46731190542357) (lf 9372026940224896368670) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309023) (lf 9530130446) (lf 4228309023) (lf 4228309023)) (lf 15638257831) (lf 3391829)) (node (node (lf 270367) (lf 9371927891819419615318) (lf 270367) (lf 270367)) (node (lf 1044953874766045320) (lf 1098968476816801818) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 139104933028053) (lf 918817891967852568)) (node (node (lf 1523884) (lf 141303753916436) (lf 1523884) (lf 1523884)) (node (lf 134705007206597) (lf 909818389697478694) (lf 134705007206597) (lf 134705007206597)) (lf 14020102025498824769596) (lf 981902372551442467))) (node (node (node (lf 1812062219) (lf 8043708243428550230044) (lf 1812062219) (lf 1812062219)) (node (lf 8120639541) (lf 9224281838754483224584) (lf 8120639541) (lf 8120639541)) (lf 14967070879) (lf 3326247)) (node (node (lf 84628054252200188107194376) (lf 9371909855430677545006) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 747687700647411732) (lf 516153) (lf 516153)) (lf 136904835670185) (lf 3309929)) (node (node (lf 99517413531813) (lf 88519813054472) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249052440094493409292) (lf 13556596762) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 136905775538391) (lf 981870486713819164)) (node (node (lf 11142112670088899641358) (lf 91270269943834) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 135254830153943) (lf 127556905664586) (lf 135254830153943) (lf 135254830153943)) (lf 1056881) (lf 8043492064049366286352))) (node (node (node (lf 112160656195725) (lf 7527046288075924013086) (lf 112160656195725) (lf 112160656195725)) (node (lf 1414164371881811994) (lf 738667310205927436) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1827033) (lf 3391797)) (node (node (lf 10404224882845128286218) (lf 9372080996614564446262) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105533) (lf 16509747220) (lf 2105533) (lf 2105533)) (lf 16980222125) (lf 3277175)) (node (node (lf 126456052383911) (lf 1157515273583230988) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912858300559) (lf 91270471270436) (lf 114912858300559) (lf 114912858300559)) (lf 9372058511608756486326) (lf 1134993975837745182)) (node (node (lf 7583703081) (lf 90170758676516) (lf 7583703081) (lf 7583703081)) (lf 14564270233) (lf 3416479) (lf 9371765728147973521432))) (node (node (node (lf 113261375897743) (lf 9150422816960100646942) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107757) (lf 9529622542) (lf 8389107757) (lf 8389107757)) (lf 194620672196642) (lf 3342661)) (node (node (lf 990895282853224588) (lf 9372081006510169096264) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907840344261) (lf 1125990074983677974) (lf 125907840344261) (lf 125907840344261)) (lf 1153054011328954544) (lf 3506557)) (node (node (lf 101716168335497) (lf 909815644944941070) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 135250937036836) (lf 14027448465) (lf 14027448465)) (lf 69827243499579) (lf 1116992771199516707)) (node (node (lf 1990837) (lf 15570575464) (lf 1990837) (lf 1990837)) (lf 137453719216330) (lf 3490065) (lf 7822131141761518780444)))) (node (node (node (node (lf 92919001391241) (lf 7379535384781250838556) (lf 92919001391241) (lf 92919001391241)) (node (lf 16577405111) (lf 1107960283042889736) (lf 16577405111) (lf 16577405111)) (lf 16980353229) (lf 3490077)) (node (node (lf 1243039678521868309) (lf 9372026945722454507560) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8523341855) (lf 137448483930126) (lf 8523341855) (lf 8523341855)) (lf 66528037642313) (lf 3408225)) (node (node (lf 1319071) (lf 9372063014101892137072) (lf 1319071) (lf 1319071)) (node (lf 50032947060747) (lf 11140382746) (lf 50032947060747) (lf 50032947060747)) (lf 9298276040563618513108) (lf 1134990677302861848)) (node (node (lf 1351112876781576204) (lf 90168610816022) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 134154915848388) (lf 1125991174495682598) (lf 134154915848388) (lf 134154915848388)) (lf 2089087) (lf 1117012562409111587))) (node (node (node (lf 24740957888523) (lf 9298113862040845713436) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416639157) (lf 909804095509004300) (lf 12416639157) (lf 12416639157)) (lf 17114587343) (lf 3506473)) (node (node (lf 972878685320454280) (lf 9371765743541136310324) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 466993) (lf 1125990074983677972) (lf 466993) (lf 466993)) (lf 9150666052578913616040) (lf 3375473)) (node (node (lf 125355869667493) (lf 88519813513224) (lf 125355869667493) (lf 125355869667493)) (node (lf 13758980293) (lf 16509747226) (lf 13758980293) (lf 13758980293)) (lf 140204444672183) (lf 1144000075715076124)) (node (node (lf 11745419407) (lf 111061479538714) (lf 11745419407) (lf 11745419407)) (node (lf 5973401685) (lf 15570108498) (lf 5973401685) (lf 5973401685)) (lf 2105585) (lf 8855391997673941401616))) (node (node (node (lf 918828892453732493) (lf 6862999530218191224862) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564859) (lf 8560036924712169029644) (lf 1564859) (lf 1564859)) (lf 1810649) (lf 3473719)) (node (node (lf 1286173) (lf 8043708259921224646714) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 1099005860212703252) (lf 1450145) (lf 1450145)) (lf 138554572898476) (lf 3449251)) (node (node (lf 57727112241189) (lf 1157559254048997388) (lf 57727112241189) (lf 57727112241189)) (node (lf 999913480378728590) (lf 9002758795676143108132) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905775554793) (lf 918828887084392492)) (node (node (lf 11879702673) (lf 11141390374) (lf 11879702673) (lf 11879702673)) (lf 51133398278171) (lf 3547567) (lf 9372026936926361485336))) (node (node (node (lf 44531361882121) (lf 8043699237328807100446) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 882783596853805070) (lf 12685107357) (lf 12685107357)) (lf 16242229476) (lf 3539273)) (node (node (lf 52228882915351) (lf 9372062994310682837068) (lf 52228882915351) (lf 52228882915351)) (node (lf 125358554284229) (lf 13556596758) (lf 125358554284229) (lf 125358554284229)) (lf 16846348531) (lf 3539327)) (node (node (lf 128105521160357) (lf 17247158292) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174948497) (lf 1107975676206137380) (lf 16174948497) (lf 16174948497)) (lf 140204713140443) (lf 1135009369000722467)) (node (node (lf 1482805) (lf 16778535034) (lf 1482805) (lf 1482805)) (lf 6241869901) (lf 3277077) (lf 9150296715071022415900)))) (node (node (node (node (lf 92369178460297) (lf 8043618171436002656284) (lf 92369178460297) (lf 92369178460297)) (node (lf 1107989974287311014) (lf 747672310437429256) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6376087631) (lf 3260709)) (node (node (lf 47830836387863) (lf 9372080991117006307372) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 91262015422484) (lf 17114325179) (lf 17114325179)) (lf 1621357445551554600) (lf 3514795)) (node (node (lf 303139) (lf 88520082333708) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 1125991174495322138) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9298276040562678857908) (lf 774704902311346204)) (node (node (lf 12684992677) (lf 1056790) (lf 12684992677) (lf 12684992677)) (node (lf 65426915254355) (lf 134153572876356) (lf 65426915254355) (lf 65426915254355)) (lf 1153061709118619838) (lf 1144052852273938467))) (node (node (node (lf 42334217805837) (lf 9150566931048665137180) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 9395421196) (lf 12416622761) (lf 12416622761)) (lf 778329) (lf 3457325)) (node (node (lf 50029859676187) (lf 9371909858729212428340) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 91264968343572) (lf 1564861) (lf 1564861)) (lf 16980517093) (lf 3482023)) (node (node (lf 1324083581899038754) (lf 1125988426656464904) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 13758980237) (lf 137447141425178) (lf 13758980237) (lf 13758980237)) (lf 135805995245751) (lf 837756396002107422)) (node (node (lf 3288719405) (lf 141303619682330) (lf 3288719405) (lf 3288719405)) (node (lf 8120901705) (lf 134155988795496) (lf 8120901705) (lf 8120901705)) (lf 3219847) (lf 5829873772398985314328))) (node (node (node (lf 9961448981879765196810) (lf 8043600158137004769310) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094124085) (lf 127552744914956) (lf 4094124085) (lf 4094124085)) (lf 1777873) (lf 3408193)) (node (node (lf 33537051025421) (lf 9371900854828492554298) (lf 33537051025421) (lf 33537051025421)) (node (lf 565315) (lf 5503139862) (lf 565315) (lf 565315)) (lf 8523751503) (lf 3187075)) (node (node (lf 89464347826477860678582308) (lf 88520215674894) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7583965261) (lf 7453367401470543560740) (lf 7583965261) (lf 7583965261)) (lf 9445854496202495295672) (lf 981880382318559267)) (node (node (lf 16174686381) (lf 107762944720964) (lf 16174686381) (lf 16174686381)) (lf 50033349713947) (lf 3244301) (lf 6346391615862070296604))) (node (node (node (lf 82209907429036952849072136) (lf 8043735266125826129950) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 6125057700878335901710) (lf 16980091061) (lf 16980091061)) (lf 15638241445) (lf 3391821)) (node (node (lf 86441664369572614550798358) (lf 9371909873022863589454) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12101532535098593320968) (lf 16778215446) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 68727597867093) (lf 711647908310794256)) (node (node (lf 8560081976655523119240) (lf 141300398063636) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1744981) (lf 107763280150566) (lf 1744981) (lf 1744981)) (lf 1144052860663316666) (lf 1144026463994478627)) (node (node (lf 12416622757) (lf 1126010968322555978) (lf 12416622757) (lf 12416622757)) (lf 8389369941) (lf 3293463) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 1122313) (lf 8043564128240474112028) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 1126035157578367094) (lf 134702591025317) (lf 134702591025317)) (lf 14832853205) (lf 3490073)) (node (node (lf 7674638256168252850312) (lf 9150566932148176764958) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341791) (lf 91268994875406) (lf 4228341791) (lf 4228341791)) (lf 16443547813) (lf 3277139)) (node (node (lf 999903581619609742) (lf 9371909876321398472788) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 972891882211803272) (lf 11006148634) (lf 972891882211803272) (lf 972891882211803272)) (lf 1675405039931916340) (lf 1143993478645309456)) (node (node (lf 12483674284) (lf 17247649812) (lf 12483674284) (lf 12483674284)) (node (lf 102762974726248130400632852) (lf 134151559610406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020102025499227619388) (lf 981901273039798307))) (node (node (node (lf 1006739467) (lf 8043681221830785957916) (lf 1006739467) (lf 1006739467)) (node (lf 8120639543) (lf 9127477256) (lf 8120639543) (lf 8120639543)) (lf 14967070935) (lf 3227943)) (node (node (lf 13745439023113) (lf 9298086850338686091310) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 134148203429908) (lf 17114325167) (lf 17114325167)) (lf 136905372803273) (lf 3260771)) (node (node (lf 1315075283132653602) (lf 88519813005320) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1679437) (lf 1098986069003108378) (lf 1679437) (lf 1679437)) (lf 69826975031351) (lf 954848888546943004)) (node (node (lf 1417357) (lf 137449758998550) (lf 1417357) (lf 1417357)) (node (lf 65427317907479) (lf 1126007667170099268) (lf 65427317907479) (lf 65427317907479)) (lf 1056895) (lf 6346391609265000529936))) (node (node (node (lf 112711552868493) (lf 6862945487022662680606) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622809) (lf 1125976880844062732) (lf 16711622809) (lf 16711622809)) (lf 1056849) (lf 3440943)) (node (node (lf 50029859659787) (lf 9371900852629469298742) (lf 50029859659787) (lf 50029859659787)) (node (lf 1548473) (lf 671764) (lf 1548473) (lf 1548473)) (lf 16980418765) (lf 3309941)) (node (node (lf 127005875364007) (lf 88520081489932) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 1126034055449444378) (lf 1695823) (lf 1695823)) (lf 9372063017957968363734) (lf 981871586225446942)) (node (node (lf 3288702993) (lf 747687706754334756) (lf 3288702993) (lf 3288702993)) (lf 16711885015) (lf 3318163) (lf 6198817661073102192664))) (node (node (node (lf 95668115996815) (lf 7896044219945569435678) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094074909) (lf 1044912086343893004) (lf 4094074909) (lf 4094074909)) (lf 9445732885817342951584) (lf 3547567)) (node (node (lf 103364831715468) (lf 9372026955618059157562) (lf 103364831715468) (lf 103364831715468)) (node (lf 1459212463588810818) (lf 90165456699414) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 1974385) (lf 3416479)) (node (node (lf 101716168335525) (lf 747675612126429198) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448525) (lf 11006525476) (lf 14027448525) (lf 14027448525)) (lf 68727732002875) (lf 918834384642424867)) (node (node (lf 1499317) (lf 17248632906) (lf 1499317) (lf 1499317)) (lf 122060556427466) (lf 3408145) (lf 7379409283991684235292)))) (node (node (node (node (lf 40134926082057) (lf 7527091322972686172188) (lf 40134926082057) (lf 40134926082057)) (node (lf 11437260579666835849238) (lf 9126969352) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832804045) (lf 3391773)) (node (node (lf 46732801155093) (lf 9372080983420424912926) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341879) (lf 127552879132686) (lf 8523341879) (lf 8523341879)) (lf 16577781927) (lf 3539285)) (node (node (lf 270365) (lf 9372026971011221946454) (lf 270365) (lf 270365)) (node (lf 8560262142083443753096) (lf 1107975676205760538) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104933028021) (lf 954846689523687448)) (node (node (lf 1523886) (lf 137449758998548) (lf 1523886) (lf 1523886)) (node (lf 1098999269854716100) (lf 9002920926362240368678) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 16980599029) (lf 1117010363385823267))) (node (node (node (lf 5033287691) (lf 7896161312436369653788) (lf 5033287691) (lf 5033287691)) (node (lf 3825541145) (lf 639588114645499916) (lf 3825541145) (lf 3825541145)) (lf 14967038159) (lf 3375401)) (node (node (lf 119309428007049) (lf 9372062977818008420398) (lf 119309428007049) (lf 119309428007049)) (node (lf 516145) (lf 882795691481792532) (lf 516145) (lf 516145)) (lf 9150666052579048063176) (lf 3162479)) (node (node (lf 125906229502117) (lf 738678858701897736) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082885) (lf 671770) (lf 114912724082885) (lf 114912724082885)) (lf 136905775538359) (lf 981870486714081308)) (node (node (lf 11879702695) (lf 107762944606234) (lf 11879702695) (lf 11879702695)) (node (lf 16510550231) (lf 134153975529546) (lf 16510550231) (lf 16510550231)) (lf 2105599) (lf 7822230214356251344912))) (node (node (node (lf 112161729937549) (lf 8043555122140730982430) (lf 112161729937549) (lf 112161729937549)) (node (lf 1414197357364871227) (lf 7231871351402665394188) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1827025) (lf 3359031)) (node (node (lf 10404368998033204142090) (lf 8043681238323460374586) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515697) (lf 16778215444) (lf 1515697) (lf 1515697)) (lf 138554573095116) (lf 3309943)) (node (node (lf 126456052433063) (lf 747686058225090572) (lf 126456052433063) (lf 126456052433063)) (node (lf 122609439694991) (lf 7453232293481722200100) (lf 122609439694991) (lf 122609439694991)) (lf 66528440393833) (lf 1144001175226703902)) (node (node (lf 7583703057) (lf 1157552658589745188) (lf 7583703057) (lf 7583703057)) (lf 16711884953) (lf 3449251) (lf 8043618169236979400728))) (node (node (node (lf 1187857) (lf 9297996769550045495326) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 738668406630432782) (lf 8389107741) (lf 8389107741)) (lf 1892581) (lf 3424585)) (node (node (lf 990895282853224588) (lf 8855392030659290234956) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1026937276964864197) (lf 11140382742) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16577896691) (lf 3539325)) (node (node (lf 128104447402121) (lf 88520216166414) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948557) (lf 137449960325156) (lf 16174948557) (lf 16174948557)) (lf 13946306041455445885018) (lf 954865381221548067)) (node (node (lf 1532087) (lf 17248878696) (lf 1532087) (lf 1532087)) (lf 137453853434058) (lf 3522833) (lf 7895918118056491204636)))) (node (node (node (node (lf 110511187435657) (lf 7527109337371195686940) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292327) (lf 6125057697579801018376) (lf 12819292327) (lf 12819292327)) (lf 14832738461) (lf 3359007)) (node (node (lf 1243039680132481045) (lf 9372080988917983051816) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325111) (lf 8560199055398266290190) (lf 12819325111) (lf 12819325111)) (lf 66528037642281) (lf 3440993)) (node (node (lf 1319069) (lf 9372081028500401651824) (lf 1319069) (lf 1319069)) (node (lf 58829040082955) (lf 909818389160312858) (lf 58829040082955) (lf 58829040082955)) (lf 9298276040563618513076) (lf 711654505380560924)) (node (node (lf 11068316686594672459788) (lf 91270269943830) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 134155184283844) (lf 111063828348996) (lf 134155184283844) (lf 134155184283844)) (lf 8523833463) (lf 1135026961187029027))) (node (node (node (lf 24740957921293) (lf 9371900838335818137628) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 76971317035020) (lf 12416639145) (lf 12416639145)) (lf 14966972575) (lf 3522857)) (node (node (lf 972878685320454280) (lf 8043618184630142189620) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1056825) (lf 882796790993436692) (lf 1056825) (lf 1056825)) (lf 1007723) (lf 3408241)) (node (node (lf 125356406538405) (lf 1157552656710696968) (lf 125356406538405) (lf 125356406538405)) (node (lf 112713566560397) (lf 16778215450) (lf 112713566560397) (lf 112713566560397)) (lf 136905775440055) (lf 1144000075715338268)) (node (node (lf 12819226767) (lf 141300800765978) (lf 12819226767) (lf 12819226767)) (node (lf 5973401625) (lf 16375513170) (lf 5973401625) (lf 5973401625)) (lf 3162371) (lf 9371900831738748370960))) (node (node (node (lf 1171471) (lf 7822230222052832739358) (lf 1171471) (lf 1171471)) (node (lf 16845889723) (lf 107761535320076) (lf 16845889723) (lf 16845889723)) (lf 1810641) (lf 3391803)) (node (node (lf 15944730714125) (lf 7896161328929044070458) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105521) (lf 90162369609750) (lf 2105521) (lf 2105521)) (lf 138553767592108) (lf 3473785)) (node (node (lf 57727112241161) (lf 1125988426924900364) (lf 57727112241161) (lf 57727112241161)) (node (lf 122059751022734) (lf 9076545771971115532324) (lf 122059751022734) (lf 122059751022734)) (lf 9445854497302812360888) (lf 981879282806915107)) (node (node (lf 16174686383) (lf 17248337958) (lf 16174686383) (lf 16174686383)) (lf 67626206978075) (lf 3211529) (lf 9372062965723380514840))) (node (node (node (lf 44533509398537) (lf 7896134291938117009438) (lf 44533509398537) (lf 44533509398537)) (node (lf 16980091067) (lf 9529671694) (lf 16980091067) (lf 16980091067)) (lf 1908965) (lf 3195211)) (node (node (lf 34636696870927) (lf 9372081008709192351820) (lf 34636696870927) (lf 34636696870927)) (node (lf 125358554316997) (lf 671766) (lf 125358554316997) (lf 125358554316997)) (lf 2023667) (lf 684626310546522128)) (node (node (lf 128104447385737) (lf 10804740116) (lf 128104447385737) (lf 128104447385737)) (node (lf 1522263958689046594) (lf 1125990074984054820) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 139105067032763) (lf 1144016568389681187)) (node (node (lf 64324987297813) (lf 17249026170) (lf 64324987297813) (lf 64324987297813)) (lf 8389369947) (lf 3293461) (lf 9297870667660967264284)))) (node (node (node (node (lf 109961364504713) (lf 8855274910680699322396) (lf 109961364504713) (lf 109961364504713)) (node (lf 1515577) (lf 9002758780282980319240) (lf 1515577) (lf 1515577)) (lf 8523604059) (lf 3309861)) (node (node (lf 47832447000599) (lf 7896026214343152943150) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 180244) (lf 12819292335) (lf 12819292335)) (lf 136905372803303) (lf 3539297)) (node (node (lf 319523) (lf 134151224172660) (lf 319523) (lf 319523)) (node (lf 120410416455883) (lf 13153894426) (lf 120410416455883) (lf 120410416455883)) (lf 2023543) (lf 783712101566103580)) (node (node (lf 11611185293) (lf 2105366) (lf 11611185293) (lf 11611185293)) (node (lf 48934106587159) (lf 135253084520516) (lf 48934106587159) (lf 48934106587159)) (lf 9445881521099733975230) (lf 8043465042451602014224))) (node (node (node (lf 9887797121270329483274) (lf 9298140883638609985564) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416622745) (lf 738667307118837772) (lf 12416622745) (lf 12416622745)) (lf 761945) (lf 3506477)) (node (node (lf 32437539397643) (lf 9372026952319524274228) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564857) (lf 1098969576328445972) (lf 1564857) (lf 1564857)) (lf 16175112365) (lf 3506545)) (node (node (lf 1324087979945549858) (lf 725157614727577612) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 14027432133) (lf 1099005860212703258) (lf 14027432133) (lf 14027432133)) (lf 140204310323415) (lf 837756396606275614)) (node (node (lf 3288719401) (lf 137449758998554) (lf 3288719401) (lf 3288719401)) (node (lf 5973286937) (lf 137455463252086) (lf 5973286937) (lf 5973286937)) (lf 3227907) (lf 6198808653873847435288))) (node (node (node (lf 9961593105864873598986) (lf 7379535385880762466334) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094124077) (lf 134149814779916) (lf 4094124077) (lf 4094124077)) (lf 2105561) (lf 3440961)) (node (node (lf 51129237069837) (lf 8855419042361449857082) (lf 51129237069837) (lf 51129237069837)) (node (lf 614467) (lf 127550328356886) (lf 614467) (lf 614467)) (lf 8523751471) (lf 3219847)) (node (node (lf 89464347790445215167578120) (lf 88520215707662) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 5436448785) (lf 882795692421578788) (lf 5436448785) (lf 5436448785)) (lf 2056315) (lf 1144009971319816227)) (node (node (lf 11879653521) (lf 1157552660737228868) (lf 11879653521) (lf 11879653521)) (lf 67626072694811) (lf 3326221) (lf 6420178592157042720796))) (node (node (node (lf 82209907429036952849055752) (lf 8855392005370522796062) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 90169483231246) (lf 12684992669) (lf 12684992669)) (lf 2007269) (lf 3457357)) (node (node (lf 86441664369572614550765582) (lf 8855419053356566134862) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135754527527676485861384) (lf 111056177938454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68727597867061) (lf 774698305241579536)) (node (node (lf 8560118005452542083208) (lf 1318932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 64327135158341) (lf 882796791933206566) (lf 64327135158341) (lf 64327135158341)) (lf 1135045111048782010) (lf 1144026463994478659)) (node (node (lf 16443187381) (lf 141302814277714) (lf 16443187381) (lf 16443187381)) (lf 6241820701) (lf 3375385) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 22541666230281) (lf 6862999529118679597084) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925860) (lf 78074452492296) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832853197) (lf 3522841)) (node (node (lf 7674638256168252833928) (lf 9298140884738121613342) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341883) (lf 107761669537806) (lf 8523341883) (lf 8523341883)) (lf 15369543845) (lf 3293523)) (node (node (lf 999903581619609742) (lf 9372026969911710318676) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1044949476249731208) (lf 909817289648668698) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1675407238955171892) (lf 702645107102547992)) (node (node (lf 12483674284) (lf 141302814277652) (lf 12483674284) (lf 12483674284)) (node (lf 102762974726248130400518164) (lf 135251071254566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 114852675792889672658288700) (lf 1135023662652096547))) (node (node (node (lf 1812045835) (lf 7896125283639350624284) (lf 1812045835) (lf 1812045835)) (node (lf 3825639465) (lf 134149546344456) (lf 3825639465) (lf 3825639465)) (lf 14967070927) (lf 3260711)) (node (node (lf 84628054252200188107210772) (lf 9371873826633658515502) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 135247849275412) (lf 17114325151) (lf 17114325151)) (lf 136905372803241) (lf 3309923)) (node (node (lf 1315079681179164706) (lf 141296371138568) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 42336231399437) (lf 1107993268392067098) (lf 42336231399437) (lf 42336231399437)) (lf 1684415537855774774) (lf 963856087935901724)) (node (node (lf 1433647) (lf 90170758299674) (lf 1433647) (lf 1433647)) (node (lf 135254830153943) (lf 9224480030123436720196) (lf 135254830153943) (lf 135254830153943)) (lf 1056893) (lf 6862900443329807499280))) (node (node (node (lf 112711552966797) (lf 8043537107742221467678) (lf 112711552966797) (lf 112711552966797)) (node (lf 1531963) (lf 6125057699778824273932) (lf 1531963) (lf 1531963)) (lf 106390194915959185433296928) (lf 3457327)) (node (node (lf 50031738740763) (lf 9372026953419035902006) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548465) (lf 15570108436) (lf 1548465) (lf 1548465)) (lf 16980418733) (lf 3342709)) (node (node (lf 100067236446375) (lf 141296639623180) (lf 100067236446375) (lf 100067236446375)) (node (lf 5302214671) (lf 1126035154961088538) (lf 5302214671) (lf 5302214671)) (lf 9372063017957968363702) (lf 981871586225709086)) (node (node (lf 7583703085) (lf 11007172644) (lf 7583703085) (lf 7583703085)) (lf 14564368585) (lf 3326211) (lf 6862900447727854010392))) (node (node (node (lf 113260302041231) (lf 8043618172535514284062) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107765) (lf 1098955282677645324) (lf 8389107765) (lf 8389107765)) (lf 876611) (lf 3178821)) (node (node (lf 120957017759884) (lf 9371864833728054919240) (lf 120957017759884) (lf 120957017759884)) (node (lf 1459212463857246274) (lf 1098968476816801814) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 7584161841) (lf 3441021)) (node (node (lf 92919941079177) (lf 10805690382) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448521) (lf 127554355527716) (lf 14027448521) (lf 14027448521)) (lf 68727731871803) (lf 963870381587218467)) (node (node (lf 16308953269) (lf 1318994) (lf 16308953269) (lf 16308953269)) (lf 137453853442267) (lf 3440913) (lf 7526983236581629083676)))) (node (node (node (node (lf 1188972293469110281) (lf 8043600157037493141532) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11437512784544570728486) (lf 9127018504) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 16980353237) (lf 3440925)) (node (node (lf 46732801187861) (lf 9371765736944066543656) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243487) (lf 134149948997646) (lf 4228243487) (lf 4228243487)) (lf 135255501365414) (lf 3318163)) (node (node (lf 270361) (lf 9372081014206750490710) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 1125990074983677978) (lf 1663051) (lf 1663051)) (lf 136905641074869) (lf 963853888912646168)) (node (node (lf 1417261) (lf 10804740118) (lf 1417261) (lf 1417261)) (node (lf 120960776315076) (lf 9224281855247157641254) (lf 120960776315076) (lf 120960776315076)) (lf 16980549853) (lf 1144031961552699427))) (node (node (node (lf 5033385995) (lf 8043735265026314502172) (lf 5033385995) (lf 5033385995)) (node (lf 8120639529) (lf 6051171644292049518604) (lf 8120639529) (lf 8120639529)) (lf 17114587351) (lf 3424553)) (node (node (lf 101165808427144) (lf 9372080992216517935150) (lf 101165808427144) (lf 101165808427144)) (node (lf 499769) (lf 11006148628) (lf 499769) (lf 499769)) (lf 9150666052579048063144) (lf 3285391)) (node (node (lf 98967590600869) (lf 10805641224) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027432139) (lf 15570108442) (lf 14027432139) (lf 14027432139)) (lf 140204444672231) (lf 1116978477548199964)) (node (node (lf 11879702671) (lf 1318938) (lf 11879702671) (lf 11879702671)) (node (lf 135254830153943) (lf 135253487173706) (lf 135254830153943) (lf 135254830153943)) (lf 2105597) (lf 8043618164838932889616))) (node (node (node (lf 918828892453732493) (lf 6862972508620426952734) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548475) (lf 7453232280287582666764) (lf 1548475) (lf 1548475)) (lf 2105567) (lf 3408183)) (node (node (lf 10404369013426366930954) (lf 8043699252721969889338) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1515681) (lf 1126010965704917012) (lf 1515681) (lf 1515681)) (lf 138554573095084) (lf 3408249)) (node (node (lf 1384489) (lf 882794047046451212) (lf 1384489) (lf 1384489)) (node (lf 122059751022794) (lf 747687703600218148) (lf 122059751022794) (lf 122059751022794)) (lf 113643749955258445950812216) (lf 981877083783626787)) (node (node (lf 11879702701) (lf 1098968479837356068) (lf 11879702701) (lf 11879702701)) (lf 9150562459341049888920) (lf 3482023) (lf 8043699234030272217112))) (node (node (node (lf 9346855575561) (lf 9371783745845017919518) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 9529638926) (lf 12685107381) (lf 12685107381)) (lf 1990885) (lf 3457353)) (node (node (lf 17044242358287) (lf 9371900864724097204300) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561924391109) (lf 909818389160312854) (lf 116561924391109) (lf 116561924391109)) (lf 16846332147) (lf 3359103)) (node (node (lf 97318121808009) (lf 1098966829294845966) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948553) (lf 909817290185850916) (lf 16174948553) (lf 16174948553)) (lf 13946306040904549089338) (lf 981886979388424227)) (node (node (lf 1990839) (lf 16510099574) (lf 1990839) (lf 1990839)) (lf 1810525) (lf 3178773) (lf 8043492070646436053020)))) (node (node (node (node (lf 110512261177481) (lf 7600896313666168111132) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577454263) (lf 90169080578056) (lf 16577454263) (lf 16577454263)) (lf 16980353181) (lf 3178789)) (node (node (lf 1243039680132513813) (lf 8043618180232095678508) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325103) (lf 1745010708) (lf 12819325103) (lf 12819325103)) (lf 62129453998121) (lf 3473761)) (node (node (lf 1319065) (lf 9372081032898448162936) (lf 1319065) (lf 1319065)) (node (lf 58829979607051) (lf 91264968343578) (lf 58829979607051) (lf 58829979607051)) (lf 9298276040563618382004) (lf 711654507528044572)) (node (node (lf 11879686309) (lf 270358) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269854716100) (lf 13154009156) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 8523800671) (lf 1144034160575987747))) (node (node (node (lf 42333143965709) (lf 8043744272225569259548) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 1098955282677137420) (lf 12416639129) (lf 12416639129)) (lf 17114587295) (lf 3375405)) (node (node (lf 17044376608779) (lf 9371864822732938641460) (lf 17044376608779) (lf 17044376608779)) (node (lf 1056817) (lf 11140382740) (lf 1056817) (lf 1056817)) (lf 876619) (lf 3441009)) (node (node (lf 125356406571173) (lf 1098966828892192776) (lf 125356406571173) (lf 125356406571173)) (node (lf 14832738507) (lf 1126010965704917018) (lf 14832738507) (lf 14832738507)) (lf 136905775308983) (lf 756691601501478942)) (node (node (lf 855780697969049742) (lf 10805198874) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8120901717) (lf 16509747282) (lf 8120901717) (lf 8120901717)) (lf 3187075) (lf 9372026932528314974224))) (node (node (node (lf 25840603766799) (lf 8043591150937750011934) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056379) (lf 111060070252556) (lf 2056379) (lf 2056379)) (lf 2105565) (lf 3350935)) (node (node (lf 33537051025429) (lf 8043735281518988918842) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105505) (lf 107756703137814) (lf 2105505) (lf 2105505)) (lf 8523751531) (lf 3506553)) (node (node (lf 57727112224777) (lf 88520215658510) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 9224119724561060380708) (lf 5436465169) (lf 5436465169)) (lf 9445854497302812229816) (lf 918829986596020270)) (node (node (lf 11879686313) (lf 91270270304294) (lf 11879686313) (lf 11879686313)) (lf 67626341195803) (lf 3326217) (lf 9372080980121890029592))) (node (node (node (lf 82208726765350394861289480) (lf 8043708244528061857822) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058221) (lf 1098956382188814350) (lf 12685058221) (lf 12685058221)) (lf 16443580645) (lf 3244363)) (node (node (lf 52228882915343) (lf 8043744299713359953998) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 15570108438) (lf 1646665) (lf 1646665)) (lf 2056435) (lf 702640709056036880)) (node (node (lf 6789194545579406164104) (lf 90170758299668) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1522266157712302146) (lf 9224471005331995918372) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 140204578660539) (lf 981894675969933347)) (node (node (lf 11363464596172608667668) (lf 111061479604298) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241869853) (lf 3326229) (lf 9371657643955939688476)))) (node (node (node (node (lf 109962438246537) (lf 9150422815860589019164) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825655861) (lf 107761266884616) (lf 3825655861) (lf 3825655861)) (lf 6376087583) (lf 3326245)) (node (node (lf 47832447049751) (lf 9150404811357684154414) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292319) (lf 90162369609748) (lf 12819292319) (lf 12819292319)) (lf 132506789404841) (lf 3162467)) (node (node (lf 1351717) (lf 137449759055994) (lf 1351717) (lf 1351717)) (node (lf 13826097355) (lf 909834881834975258) (lf 13826097355) (lf 13826097355)) (lf 69827109511255) (lf 819740897712562204)) (node (node (lf 1417381) (lf 10805198870) (lf 1417381) (lf 1417381)) (node (lf 65427317907539) (lf 137452107808836) (lf 65427317907539) (lf 65427317907539)) (lf 1153061709118423230) (lf 5829873768000938803216))) (node (node (node (lf 9887797121271134789642) (lf 9371927859933582409756) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16711622837) (lf 747674506507796492) (lf 16711622837) (lf 16711622837)) (lf 761937) (lf 3522861)) (node (node (lf 50029725442059) (lf 9372080995515052818484) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564849) (lf 1107976775717404692) (lf 1564849) (lf 1564849)) (lf 16980517069) (lf 3539313)) (node (node (lf 1324087980348203042) (lf 88520081440780) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 13758931085) (lf 1108013059601661978) (lf 13758931085) (lf 13758931085)) (lf 140204310323383) (lf 918821190502735902)) (node (node (lf 3288719377) (lf 141304022384666) (lf 3288719377) (lf 3288719377)) (node (lf 8120901657) (lf 1044946171204354122) (lf 8120901657) (lf 8120901657)) (lf 3252619) (lf 6862891440528599253016))) (node (node (node (lf 96217938927759) (lf 7527109338470707314718) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124061) (lf 135249326424076) (lf 4094124061) (lf 4094124061)) (lf 1777825) (lf 3473729)) (node (node (lf 85837127663781805736280084) (lf 9150566947541339553850) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 134148203429910) (lf 680003) (lf 680003)) (lf 7583948847) (lf 3244411)) (node (node (lf 89464347826477860678582280) (lf 738668406630522894) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965257) (lf 9002893903664964468772) (lf 7583965257) (lf 7583965257)) (lf 69827377979499) (lf 981883680853491747)) (node (node (lf 16174686377) (lf 1157559257807093828) (lf 16174686377) (lf 16174686377)) (lf 67626072629275) (lf 3211535) (lf 6641539521041959993372))) (node (node (node (lf 79724190736521) (lf 9371900839435329765406) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091037) (lf 738668409717555214) (lf 16980091037) (lf 16980091037)) (lf 1876165) (lf 3490125)) (node (node (lf 104464343359630) (lf 9371927887421373104206) (lf 104464343359630) (lf 104464343359630)) (node (lf 114912455598217) (lf 127550328815638) (lf 114912455598217) (lf 114912455598217)) (lf 66528305913909) (lf 783705504496336912)) (node (node (lf 8560118009301034123400) (lf 2105364) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734814781461) (lf 9002893904764476096550) (lf 46734814781461) (lf 46734814781461)) (lf 1144052310303523002) (lf 963883575726948387)) (node (node (lf 12685058213) (lf 141303619682386) (lf 12685058213) (lf 12685058213)) (lf 8389369933) (lf 3408153) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 40133852274697) (lf 8043591149838238384156) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 74768535683080) (lf 1499191) (lf 1499191)) (lf 16980353243) (lf 3244315)) (node (node (lf 29139004497941) (lf 9371927861033094037534) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309039) (lf 111060204470286) (lf 4228309039) (lf 4228309039)) (lf 16577798375) (lf 3342675)) (node (node (lf 1318945) (lf 9372081013107238862932) (lf 1318945) (lf 1318945)) (node (lf 1044953874296242312) (lf 90165456699418) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104664576181) (lf 711652306357305368)) (node (node (lf 1425580) (lf 141303619682324) (lf 1425580) (lf 1425580)) (node (lf 134704738771141) (lf 137450094542886) (lf 134704738771141) (lf 134704738771141)) (lf 14020102025499227422780) (lf 1144030862041055267))) (node (node (node (lf 5033271307) (lf 8043699236229295472668) (lf 5033271307) (lf 5033271307)) (node (lf 3825639449) (lf 135249057988616) (lf 3825639449) (lf 3825639449)) (lf 17114587355) (lf 3309863)) (node (node (lf 84628054252200188107210760) (lf 9150548926545760272430) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516157) (lf 137447140966420) (lf 516157) (lf 516157)) (lf 132506789159081) (lf 3342691)) (node (node (lf 1315079681447600162) (lf 88519813021704) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 12249052440094493458444) (lf 1126007667169984538) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 140204444672243) (lf 963856087936163868)) (node (node (lf 3154436111) (lf 90168610816026) (lf 3154436111) (lf 3154436111)) (node (lf 14899937495) (lf 13556662346) (lf 14899937495) (lf 14899937495)) (lf 1056889) (lf 7526983229984559317008))) (node (node (node (lf 94568470151309) (lf 6862963501421172195358) (lf 94568470151309) (lf 94568470151309)) (node (lf 67624193450011) (lf 90169349013516) (lf 67624193450011) (lf 67624193450011)) (lf 1827037) (lf 3506479)) (node (node (lf 50031738707979) (lf 9372062982216054931510) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548449) (lf 16375513108) (lf 1548449) (lf 1548449)) (lf 15369609389) (lf 3252619)) (node (node (lf 126455515512999) (lf 738678858970333196) (lf 126455515512999) (lf 126455515512999)) (node (lf 6375989263) (lf 7231871364596804927524) (lf 6375989263) (lf 6375989263)) (lf 9150697582724241866934) (lf 1116979577059827742)) (node (node (lf 3288670225) (lf 17248321572) (lf 3288670225) (lf 3288670225)) (lf 16711885001) (lf 3350935) (lf 8043492068447412797464))) (node (node (node (lf 113261375783055) (lf 8855274911780210950174) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094009373) (lf 738668406630416398) (lf 4094009373) (lf 4094009373)) (lf 876579) (lf 3293509)) (node (node (lf 120958896832669) (lf 9372026963314640552008) (lf 120958896832669) (lf 120958896832669)) (node (lf 117111747322053) (lf 1107975676205760534) (lf 117111747322053) (lf 117111747322053)) (lf 13577380161131920359472) (lf 3473789)) (node (node (lf 128104447402149) (lf 17248141326) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948559) (lf 134151425392676) (lf 16174948559) (lf 16174948559)) (lf 69827243630651) (lf 981884780365135907)) (node (node (lf 1532085) (lf 2105426) (lf 1532085) (lf 1532085)) (lf 1126021967399051466) (lf 3457297) (lf 7600770212876601507868)))) (node (node (node (node (lf 1188989886728962057) (lf 9371765730346996776988) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416639143) (lf 1098953083653931016) (lf 12416639143) (lf 12416639143)) (lf 14832803997) (lf 3473693)) (node (node (lf 1243022086335823893) (lf 8043618178033072422952) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341871) (lf 135249460641806) (lf 8523341871) (lf 8523341871)) (lf 1908841) (lf 3375457)) (node (node (lf 270353) (lf 9372026973210245202010) (lf 270353) (lf 270353)) (node (lf 58829979623499) (lf 882796790993436698) (lf 58829979623499) (lf 58829979623499)) (lf 139104664330421) (lf 981868287690563608)) (node (node (lf 11068316686594672459788) (lf 90170758299670) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 134155184308437) (lf 1098969576328806438) (lf 134155184308437) (lf 134155184308437)) (lf 9445872513900345000124) (lf 1080983764853276707))) (node (node (node (lf 1155085) (lf 8855392004271011168284) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 9395404812) (lf 8120639513) (lf 8120639513)) (lf 14967038111) (lf 3457321)) (node (node (lf 118759605141657) (lf 7822239241346715402292) (lf 118759605141657) (lf 118759605141657)) (node (lf 499761) (lf 1098968476816801812) (lf 499761) (lf 499761)) (lf 9150666052579047833768) (lf 3342703)) (node (node (lf 1026919682631073957) (lf 17248092168) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 121509793849541) (lf 16375513114) (lf 121509793849541) (lf 121509793849541)) (lf 140204444672215) (lf 1134992876326117404)) (node (node (lf 12819226791) (lf 2105370) (lf 12819226791) (lf 12819226791)) (node (lf 16510599383) (lf 137452510462026) (lf 16510599383) (lf 16510599383)) (lf 2105593) (lf 8043681215233716191248))) (node (node (node (lf 112161730035853) (lf 8043564129339985739806) (lf 112161730035853) (lf 112161730035853)) (node (lf 16845873339) (lf 747674509460684812) (lf 16845873339) (lf 16845873339)) (lf 1826977) (lf 3424567)) (node (node (lf 10404369013426501148682) (lf 7896134307331279798330) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105529) (lf 127550328815636) (lf 2105529) (lf 2105529)) (lf 131956697825452) (lf 3424633)) (node (node (lf 22542605918217) (lf 10805673996) (lf 22542605918217) (lf 22542605918217)) (node (lf 999913480378728590) (lf 8560036937906308562980) (lf 999913480378728590) (lf 999913480378728590)) (lf 113643749955257345633878072) (lf 783720897659125804)) (node (node (lf 11879702697) (lf 1157559255659610148) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 3514795) (lf 9371909843336049639448))) (node (node (node (lf 26939175854093) (lf 8043681222930297585694) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107373) (lf 738668406630465550) (lf 12685107373) (lf 12685107373)) (lf 1990887) (lf 3490121)) (node (node (lf 34636696870935) (lf 9372026965513663807564) (lf 34636696870935) (lf 34636696870935)) (node (lf 125358017413317) (lf 13153894422) (lf 125358017413317) (lf 125358017413317)) (lf 2007283) (lf 3383707)) (node (node (lf 101716168319113) (lf 10804707348) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399313) (lf 9224281854147646013476) (lf 14027399313) (lf 14027399313)) (lf 140204713140467) (lf 981886979388497978)) (node (node (lf 133053390700724) (lf 17248993398) (lf 133053390700724) (lf 133053390700724)) (lf 6241869909) (lf 3227925) (lf 8855148809891132719132)))) (node (node (node (node (lf 110512261243017) (lf 7822257242551085383708) (lf 110512261243017) (lf 110512261243017)) (node (lf 16577388711) (lf 7231871349203642138632) (lf 16577388711) (lf 16577388711)) (lf 6376087639) (lf 3195173)) (node (node (lf 30238650343447) (lf 9372026947921477763116) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 90162369576980) (lf 12819325087) (lf 12819325087)) (lf 66527500509225) (lf 3490145)) (node (node (lf 1319057) (lf 88519813898248) (lf 1319057) (lf 1319057)) (node (lf 99740291233316286277107722) (lf 1098969576328445978) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 9298262528114529304756) (lf 756690503801831452)) (node (node (lf 1450157) (lf 1318934) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 127556503011396) (lf 1761367) (lf 1761367)) (lf 115457138711704186634616894) (lf 1144050653250650147))) (node (node (node (lf 42334217707533) (lf 8855419025868775440412) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 738667307118805004) (lf 16711622839) (lf 16711622839)) (lf 778333) (lf 3391789)) (node (node (lf 32437673631771) (lf 8855392017465150701620) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 909818389160312852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8255266891) (lf 3457393)) (node (node (lf 1368103) (lf 1107974028146950152) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 135247849734170) (lf 121509793849485) (lf 121509793849485)) (lf 140204310421719) (lf 819741997224189982)) (node (node (lf 1450033) (lf 17247649818) (lf 1450033) (lf 1450033)) (node (lf 5973385241) (lf 16778215506) (lf 5973385241) (lf 5973385241)) (lf 3195139) (lf 9372080975723843518480))) (node (node (node (lf 43432789811215) (lf 6863008537417445982238) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548349) (lf 9395912716) (lf 1548349) (lf 1548349)) (lf 1810593) (lf 3375425)) (node (node (lf 51129237069845) (lf 8855392020763685584954) (lf 51129237069845) (lf 51129237069845)) (node (lf 9445588753034933305504) (lf 213014) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 7584178223) (lf 3539321)) (node (node (lf 89462576903014139050622984) (lf 141296773791758) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436448841) (lf 107763145932836) (lf 5436448841) (lf 5436448841)) (lf 9445854497302006923448) (lf 963865983540641827)) (node (node (lf 11879686289) (lf 13154656324) (lf 11879686289) (lf 11879686289)) (lf 67626072694859) (lf 3178765) (lf 6198817663272125448220))) (node (node (node (lf 82209907429036952849072140) (lf 7896161313535881281566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 1125977980355690510) (lf 12685058205) (lf 12685058205)) (lf 15638241477) (lf 3342667)) (node (node (lf 52231030431771) (lf 9298122896727891165262) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259970569) (lf 16375513110) (lf 57729259970569) (lf 57729259970569)) (lf 2007157) (lf 702640711203520528)) (node (node (lf 8560118009301034123428) (lf 91270269943828) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1522266157846519874) (lf 9224480012531250675748) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 1144052860663513274) (lf 981896874993221667)) (node (node (lf 11363716799950966136868) (lf 141300800831562) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6241820749) (lf 3277079) (lf 6862945485923151052828)))) (node (node (node (node (lf 109962438312073) (lf 9297996768450533867548) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655849) (lf 9002893888271801679880) (lf 3825655849) (lf 3825655849)) (lf 8523604055) (lf 3162407)) (node (node (lf 1252047979033067543) (lf 8043618181331607306286) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325175) (lf 107756703137812) (lf 17114325175) (lf 17114325175)) (lf 128108608430249) (lf 3195235)) (node (node (lf 29140078370853) (lf 725156514947497992) (lf 29140078370853) (lf 29140078370853)) (node (lf 14631403723) (lf 107757643005978) (lf 14631403723) (lf 14631403723)) (lf 69827109511223) (lf 837755297094647836)) (node (node (lf 12684992653) (lf 141302814277654) (lf 12684992653) (lf 12684992653)) (node (lf 52232641470487) (lf 909834882371895364) (lf 52232641470487) (lf 52232641470487)) (lf 1153061708849987774) (lf 6862891436130552741904))) (node (node (node (lf 95118293082253) (lf 9372026939125384740892) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524441) (lf 9395453964) (lf 12416524441) (lf 12416524441)) (lf 729169) (lf 3359023)) (node (node (lf 50031738724379) (lf 8043618185729653817398) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 13153894420) (lf 1564833) (lf 1564833)) (lf 16980517037) (lf 3178869)) (node (node (lf 100617059377319) (lf 141296639574028) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832738445) (lf 1126027458379579418) (lf 14832738445) (lf 14832738445)) (lf 140204310192311) (lf 954849988058570782)) (node (node (lf 7583703087) (lf 747687700647411745) (lf 7583703087) (lf 7583703087)) (node (lf 14564384981) (lf 1099005860212703314) (lf 14564384981) (lf 14564384981)) (lf 3260675) (lf 7526974227183351070744))) (node (node (node (lf 113811198713999) (lf 7600896314765679738910) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 137448349712396) (lf 8389107771) (lf 8389107771)) (lf 2105553) (lf 3506497)) (node (node (lf 85837127663781805736280076) (lf 9298140900131284402234) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 747687700647411734) (lf 1613893) (lf 1613893)) (lf 8523472943) (lf 3375485)) (node (node (lf 89464347826477860678565896) (lf 738678859104550926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436416017) (lf 9076680879959936892964) (lf 5436416017) (lf 5436416017)) (lf 69827377979483) (lf 1116991671687872547)) (node (node (lf 16174686353) (lf 1126007669787672644) (lf 16174686353) (lf 16174686353)) (lf 138003542139083) (lf 3244303) (lf 6715326497336932417564))) (node (node (node (lf 6493974569610265067656) (lf 8043744273325080887326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341815) (lf 9002749776382260445198) (lf 4228341815) (lf 4228341815)) (lf 1876133) (lf 3162451)) (node (node (lf 122056529404046) (lf 9372081009808703979598) (lf 122056529404046) (lf 122056529404046)) (node (lf 128106595131529) (lf 747687700647411738) (lf 128106595131529) (lf 128106595131529)) (lf 68727329169461) (lf 918813493921603600)) (node (node (lf 8560118009301034107016) (lf 111061479538708) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 64327135158293) (lf 111061815083046) (lf 64327135158293) (lf 64327135158293)) (lf 2072701) (lf 981897974504865827)) (node (node (lf 16443220149) (lf 137449758998610) (lf 16443220149) (lf 16443220149)) (lf 6241755165) (lf 3424537) (lf 9297933718055750565916))))))
set_option maxRecDepth 524288 in
private def p20191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42c1de8087014919b62d685ab0b62244c2d78911005e230c3e8810d077a08bc4e588bb185e19b4620c45505aa0b240734c3f8902144a61bc10d0802021c6114c2f8b6216ac46187d11876222404c890b185e116c22685450751272e2d585b111861f44617854503c630dc4e58044931326244c345458b5e16ac245821709e61512317c6b90c5d273e08689ce939716ac2d785b11222116c22689a10752272a61ec2b7014e196c2ffc6d10bfd30ee22682d505820402336c83f0802021c611866d014930e632d82b6985f16ac2d888c30fa2266c2d689130b5e244422a82d5059230dc45d84fb185e261c04380e7107d30be461899b0b5616c43e88c370b5e16b422d84550a2a30bc2898481071930be2d885ab08b6113416782c109d608641d48c2e986f16c42d5844d05aa0b040f180450202025c4444c3583c222ea619c10d015201ec618c5ff0da21792617c90b01360112325c6ef0c95309e34c8602984709ac07047c989f61f224eec44513b717fc36886928b9b17342f346138dde184a4e7c0a90cda03823e9c0850f69120e24181328f9f1f4c29087ce9397148448548f18b5e16b42d589150a422432477c2ff05dd23962d885af091205ac25645d18ba217aa45ac4ef08e11dee22f82d505a6005404247798d3a11a2095cc2f116a07c42d685b109a206342d587790ef616bc47888f311de117c22d812b09f2273c611847308fa272c248830111c9272e4e58c2713b5273e2d685b1033a1342095c8b50b5a16c426885ab0ef21dec2d788f111de273c09584ca916b16b42d884d10b561de43bd85af11e223cc47788b5185e13ec0ce89cf8b5a16c4268818d139e308c239847d14022774248849305c222c40914c2f8b6216b423d84ca8cdb182c37185fc8963173435b44af896211ac25745198a9e0bec36986b90cd9145628c846d0a292fce17d82df072927de2e88632918f05cc09848c388b60b5416780ae895716c42d785ad08ea144423784aa91830b9c1ca438b83960d8403d40458b5616bc46385ad1192116c22a838b008a11f4239847b140213e41ca88c2808b16ac2d788c70b6216b422d8455099601141da83b911862304462c2e7071922361ee89f6901f072c1b084e68f9309942c440458b6216b426584cd0b56115416a82c917e61f24022880e8f930e2c2d585af118e16c446285ad1192168422d82d5059e10041358589185a1b84158822d045e172444687c90d6602cc273801706ba23025f9c5ab0b5e231c2d688c908b6115427b84f917e530b613584010a9e1624615c6cd18531b8c3704c2785ca19a430e81269163186c333c68d0ccd1a0e1738300871716ac2d888c50b5e231c24888c10b5a309c1c584cd099622c419e82e70b5a16ac46485af118e230c27c8682916316ac2d888c50b5e231c249888d059e0b2445889fd825208121c5cc270b5616bc46385ad1192116c22a847d0716230c27c89fd18522772302c5d10c0922c62d585af118e16b446488b109f627f422d8455071627744618c2986fa261a613c5ab0b6223142d788c709222304247845f08b60c042d885ad08f6132c2d588c50b5e231c24888c105ce13bc28849899312152c4c2466588d219944dcc6d90d39254623f84cc8d0725442d589b90d06203a4dcc45505aa0b2407546839372034c4c345bf80021a0c35685be984b07cc0934c238b6216b42654c21894a156260fc1d5025205d23ffcc1f04be096c3ff4c1f8ff609a440f4c1d888a165c376868e983709dc60cc11301cd305e2768470869f0d942128c13069e118c18d8c15878a0bca609c403080a0bca32cc659056d0d3e1b2834e8d2f174434d45cb8b961b3a31bc6e30c6d03a60898413008b011407446898dc61a222e7c5cf0d2e11120c9c3fd03260ca431d867d8d3219f2376c6ef0dd92dbe5b983d916dd19263718648878f0f1c2ab46078d8e181a608c47705e125262548558928f25244a382d6981f13c42384c0d88e611c2605c27503aa0b5a056c115015903f608880fc8f87044408a87c2816304541e480b098130454058467382220a5c07e45dd8bba1b6c339462380b6188c603c6c70bbd0e7e0d28c0487370e7c1cd8444980b09540c54c03856e1adc35c865c98031a0436ec6c70db92ffe0cd804697fb120c2384bfb89e611c2310c62102711a7e34f84688bef189435685f697f3115422683e48c3f2f4c30f46298b76181a2e3c5c70c512fde2df800097eb0b942dac6650b6a16ce2d9800097e70e3c4614bf18b5a16ac5f8846d17b518762e3861c97e32fb45f7c4f508e12fb62d685ab08de2f6a1bac2dd06e92fae5e7867e979300945e44be18b6216b45f04bcb80022f2c09345ed8db217b25f4c02501a60332342c68d0d091a8e351846897cf11a41ba86a38d462f96356868297c706042664be1833a13325efc1b50315188623486210db61a7a5eec33109952f6e12a857697b3054409d4bd781a602525eac6a308d12f4e36c86148baf1b642eb45bb8d8e16ea47ec07d00cd22ae29188aa8ceb23f418c45bd862e19d42de8bd18b76000247ec8fd0ce92f3e36c86648b7316e431045c388d21a942e0c5c30b8200025e6c0011797185436c85b29793034c01e45b98b7216de2db800091fb16f4350c6a108d123ee47e84db11f52f1e1d38542978b1b6c310413d823604f25e1c13f02ed) (ReplayFast.packedGroup 6 0x1edc3ea810f06c201e411785e70d721804054808901cf039c42042c1930a16ac2d68229120e0d74500837f13f508a61ae822882e711f4178416b8362062a028c47f17c1004e1ae85ad0b560b5422f845b08aa0b4c16782c90026020c3db8051016603ac3ea884102d602241c7890682d724fc492806d12ad0416199804880a316b42d58c41108200bc22f82d305aa004c04187b70b5e245406e845b059e02cc3ea810505be05ac4748173000a224c028897c82e7004c497416b877a0d840e5810f0922001c03d82fb0bd6198c33841058b5616b416a82cf08b602cc3ea835d08be1154181839511d2241c00380891249004e2d685ab0b5e245406e82d508b6113416080030026124424988e9112612bc00b80150faa1edc086822f077a0d840b5807b0bce1ae430080a7020a222c04c851880a30d742d685ab059e0b244208089010e241c45e82e7040a04a4028416b8b5616b406e85af122a004c249889302d605941c5416b805e03742d585ad0b5e2454009849111d2124c44980170faa123c16982cf02ee05ac1ae85ad0b5616bc48a8545131105ae1ae85ad0b560b5422a82cf059203ac1028841010e22f2009c5ad0b5616bc48a816b074605ac25789eb05fe004c2d585ad000610fc35e86630c661adc35c86d30b5e24542d083591126005c0b987d5077a15342a7443f81ba1684273435982ba04dc1c5404181120fec4e7401380060d742d685ab0b5e245406e82d508be116c22a82d3087e10f41b083590f6e23cc04080150026010c020802f11261f5444c8841045a099c4e78089095912be06e85ad0b5607240e58893002a1eda0b5c9eb0b5e16c4257816b0717117c22682d305820e2a2a6c35d0b5a16ac2d7891508b6115416782c9040a0e5445e84fd120d12b61ca890687170d4c0da85ad0b5623fc1c580dc87731a642f4439b83960d8403b438b89ba22b21aec39b091e11ec27b85ad0b5616bc48a85b10b42116c22682cf05820ee4472835d0716230c3ea822f077a153c36786d10d6a15343bd84ad090e0eb410c87d08a9b123c06e85ad0b56168440787b6871716b42d582d508b60b3c2a6802f0772000c1cd848f09ee16b42d585af122a03742d0810d045e0ef42a786cf0da21794301838b0f6d180e2d685ab0b5e24541de822f0772000c08684f70736123c2d0854f0daa1a6430180a706ba11ec2d882d508b61134160807d002a0414256888b090e02641d6890c86bb16b42d5835d0957230c3ea435d87360ee42d785ad095616ac474800309ee245406e85a108b61154117835d05be0e321dcc5ad0b5616bc16a82cf08b602cc3ea839b08f611341d384ef0a260ee430581e311910ee62d785ab090e150a1cdc2d508aa0b24073839b0b5616b42d7891501ba117c22d89eb09220c04474439b8b5616b427b85af122a03742d082d508b60b3c16f839b11d20ee4001835d045e153605787d4877303742d685ab0b5e2454248898505aa116c16780b312661f54051899e873716ac2d6884108be116c18485ad0b5616bc48a839b074708b41178893002e1f521cdc00309ee16b42d585af122a03742d0845b089a0ee43ea83bd0736124c44980150f6e072c1b086930a9a146c1d2890d074623cc1738907011225f21d1c10b07fe00d403d85eb0bce198c35c869b0c0211141d180a68d2703741b081cb0b5a16ac2d78915077a042c36786d50da21a642f2860300f602a401a808911e60b9c483439b8b5a16ac2d7891507721f541de8003021613dc06e85a108b611344c289fb0a9e022436786d5120e1b4434c82e70d26180c47980a706b20ffc1cd8519874e24321dcc5ad0b5616bc48a80dd002e224c24989ea86bb0d7424883b90a311f4e0c6804e8fa3182c46447cf89d611d43dac48708e1127e24f84708dc3100461186e10b11182e2d685ab11e2182c48646e18dd2184634c86108cdb16bc2d587ce8c17026c4d045c988f611c2095c12b107a208406287f4825704ac43680b911c114e606289bc8327300c273412b817e02dc44340dd8b6216ac22a82d5059219b406e80eb107d0376095866d0b6216b42d5844d05aa0b0408088890326243c05c841d128a230c3e88097008a037404388bb0a7226f40f085788a7316b42d585b1122615940f088e281bb16ac2d785b1122208bc1de85ad122609ac200810b0cda168422f82d505a6037430585c90bfa1a440548445000601c43e941938b5616c422d82d5059e1b842d585b10582113409582d5020222242d6845b08aa026404b890b008a064c1f283a90a7215da370c0af0fa1064e2d585b10582113409582d5020222242d689130b5e24442d0845b08aa0ef41178099012e242c02283a907ca146c2ad819309f630d20c9c26b08021614615854c825704ac2e486e10b5a16ac2d8891304d610042d789110b421ed40c989049123121417847b58256172437085ad0b5616c4489826b0802168411484f70b1108a622d8455071d064e27c8588825716b42d585b1122609ac085866d0b5e24442d0845f08b6115416a82d30bfa1b3411488bb11861f441de822f014e02940018089010a24143da8005000e22444738c2f023a04a444b803302560c2c4e583948257070c16f82e702560d6c0c94c2f8b420b4c16782c9040a05fc4e5c4f7091e153a114c5ab0b5e16c448885fd0452230c3e842298452)) (q (ReplayFast.packedGroup 6 0x212c05f884690db01f400d48418622170a332c1190cc920fe16d8be69077237c05b883a907b0f641ba4821805a0c62407c1a5030d10fe2c9843e876b0e841da47f590c6215c04d87c48fab157c43647d18032128400d47c9833604c23dbc51b0b2d1dee0a881388ddf07cc092461f82a2048c30f81388b7b0b6c2de46e38966170a370c1a702711b6e0d181868db311fc23846d3985216c2368c3d706ed00ee011803a8d9f135423446178c2e2f1409d46c986720c72363c2370aad01860c5831d00c20a84081406980d201940e880848d8330a432c46bf841204ea35cc275039a0b5a35bca330702299235ac4ed0a1e15ea356c37b0a091a9e1bd8aba81430e8405046a5879e0dd2351c2ff18211a765e681228d371874091469987de0b9234bc2370aa91a5617088b1024516d62da82e08d270dfc1b940a1841202822edc5db0cd11a460a781228c8b082409e40dd81ba1912347c47708e11a362a585028cb7196c23444838406058c241467b8ade11c233cc41504fa03aa338c3a115c119be1bd837f155519b65ae837d155d19ae0a681228cc71a1430d466186fa195a01dc06d17a2176401d465f890a0bca32ec2dd0001196e34283728caf0dcc32acbeb05c9194e2768bfc8c9f0f641bb46458a4a0ddc2c883cf0af910fe16e843e86670d7c1994015821a0052085c10b0dc118fe2d28c2c80830edc0204359876e0d62167c5a5059d18f62d387c88b5f16bc61046398472302a319c5af12910b9616c82e48a9f169c2a740df8216037a070c10b01c1165e2d1859680eb043c03a42e385b20b8a170c2d905c1160e2d2858282470464091412582320492090c119024101ee087807a80ef043c03b44e78b52139a054c10d0151029608680a4814f043405345858b4a16122c4c5a50b1116062d285808b0f16942c3431785b60c5a18cc2db063118b6331863c8c531a6433740018caa00022fac6550be9176e32a85da8bab19542ea45f98d1a17e22f9c68d0be5188635c867a8c2b1ae4322460b8d7218e2304c6d10cd5180e368864e8be31b8c33c45eb8dc6194a2f4c6ad0d81179e35686088bbf1ab42f845d98d8e17622e9c6db0ba5171636c86be88d31a9423444458d3611122ddc695088916c634884448b5b1a3c22242b78cbe0ada2d5c65d056d00062e2800086e70b741b9437785ba0dda07cc10901f101e608780788277046c09d4139823604e207dc10901f50c162d58304878f16bc1e34307822e0c1a1cdc10f073516862d4880e8b3f0464612459d8472307a042c117010901fe08b807e8107045c0414081822e0202072c11301c9038e08980e28203044408044e98b6213a2057c115015d15662d785588b3716ac2cf45578b5e155a2aac5af0aa9154e2d7855281ff044407f41038222040a2ccc5ab0b39163e2d5859a8adb16ac2cc454d8b5a163a178c11705e115162048c1a81d309ec0744539856e196c28cc6d10c5913f615b84450d2e1982257c657056d12b615b86630cc112ae03e804a88bf046c5ec445b8dde18fa009cbf1002612ba22ac361088a1a5435c86b7101d11360d8806886bb06c413281eb03150c0e0d1818884cb06c40a54013802616bc2d5845b089a0992022c119008909962798bc6824f00a41ae40dd8d5a1b22028c119024d004e22d844d00a2122c1d2845f0026014c1a98bed06062fe461d832101ba12ac467887304ca14e447a430397da113422f801300a60d4c23585b10b5a11541f2832101ba0c0c5f185ad0b56229445188a10abe27ca181c44d08aa0f942d885ab13e612b447d426588aa11341f284fc81bb0d144f1401388de16b42d58bdb00250116093846913721852009c96700a206c40c580510916116c22683a5026e07ac0f388c313de0c0c009859313e5004e2d585a100260374022866d037e0a1c08682210352191435c865d0ca20adc1058265013622e2289c1f10a2512b6256888d136d12b61ed83d71365014623785ad0b562f6c257848708d616c42d689f313a627ac4f384b302360b7423484cd00a21a740c689c70db212b227ec5ad0b5623dc47c855f11e912be2d5845b089a0e945fc89f313de279c4d7899b0b260f6c1d08908895b18540a88122895727bc4f383a1133510fe2b68c0106ed0ed63518376860716bc2d58303076a147c28e889a876b16ac2d78303008a148445443a38d4e11a21c5c11b0c410d76076805b000216ec2ef43598216022411580a88667001c0e1803318650c1e0eb8080860b109c2cf4303913a22ac45342f186e2077c04142d5860a116418342d38b5a08f4285855481d7044c07542cf84d6161a164c4f10f690b0623b88ee845311f417741e388fa0bca073c3c108560d9423140b38216099c01980e0802f000431480c8802b08bc1de844513b60292009c5ad0b560b5422a82c901ce004c1ae85ad0b56116c22a8395120e005404484aa802b16b42d5835d08b6004c22a8395120e261c4bc837b1305004e00b801306ba16b42d585af122a0b5422d82cf002a261c17f80b30faa08a448384fd117a078c61d88c912e2025c4454017802616b42d582d508b60b3c00a82ff01661f541148907011231044204015802611dc1ae845b08aa0e3c17840138026014c2d685ab0b5e245406e82d508be116c22a82c90452241c1da82c10922124c47488930612005400b8003095e) (ReplayFast.packedGroup 6 0x2d762e086ce910718142e88b5c81ef03dc1b081cb09fa0adc06b80db0772309c1cd80ed014903de0e580f6802b072c1de822f04d6005407bc0f701ea03c415b83b9184e220a00ac26b08020d840e583bd045e13f422280f301de17441cd80d300292f86088886502260a44144812b0a6222fa5e3cc2707720eec5e34bcd88ba04441158227108a215428686328de3117416681110de21bac2cb851b0aaa13dc2848bcc8a5f113c15f852f0b35280e088811304fe0a1442c85958a6204aa2c2c111022602dc298812b022e1ea41b0825d08ba041c169869714ca22142bc84f71406161437485950b9d14c622782bf0a62166a5edc44f057e2f662cd8aaf0b312f362c28884978f001c1af8b5d8152034c03d4aaf89e215ea555c50d10592a5e08b81110f4a072c4334a678222044c43480b91039207e0888113103d1ef60888113022a1ef405c87c491070e6c06980a4907320e405b888294cb02dc20088849467044408981150f8e02dc3e04a018222044c2b48561107521ae08881130abe207e40f886a92b3023417248a7854606d4245859a8cdf256454b466d8cde19b214ec409114d0a5e219810105720aec14e829713f708140f745bf8b7e0dd24f9c607019527be0d8814693d708f4286855893cf075c0424389805200021c3c3870712118a4f1c331063d19d625a802b0ce9276e27585c893a713c42be49cb863e0d8c19049c789da162c2bd49c186ce13a233ac2db068a19d24dec4350b1d26e60d981ad05ad26de288823d0a2d26ce1be8374935f177c30c466585b219924d4c4a1084a0c7a4d2c4870d1d2686276858b133f15ec2bb82a30609266e108899383f607ba4c6c2dd17cd261e22b844f130e0f8a21fc3a1087d261e4c3831b131a263e08b8113009126364bb89ac9137069444d49878d92261a4c4c1b51809261e08b811100ca26164c280230052250a21fc4b3087d261649d802512b5260e2598bd492fb121c2798c0c92f3045c08a801892ef00944a74973822e04440328971889e11841a643ad88ba113c24583ac92df0ce42688573063d247e1b4891e92cf08e4118814886df0f6c1bb4307881203aa00fc019003e0dbc183495994ce03b454e43af845e0ef40538c3100f10eae1d784490755255e11981cf027e05f24a5c2d905b62e4a4a4c3db06e9251e23681e90269251620483e49283073416b493f8916303a499c5f50cd124be20a8c188e7b1cf4099492b83360622494c2a5086a040a3c5c1810f15249e0c4818b03320654492c1af05ad1e2e23c878a8f2f066c3cb492188f20b223cbc18703121ae43cb491f83a2017c040491586f62322489c5610ad21e4a488c19d031115d621385750b1d243e151829903151bd614d86f492170a8c218465f8cbe0c72448c42308c60f041df889081cf039c2158891077e118a32fc4850cbe0c7c17783c5084a100c1b284629213067423f84d28f931ae40da479783361f243cb89090269224e0c48187026204d4449826d121524261368908921b06240c3890b852a24260e782d6920f104c0754893826a08e4098468d91261a323cbc19b0f9208e409a478b82ce04c23b9c19903111d8e13681888e7b11ac0a445d58baa19a2384c73d0ec6025c38444318862166a3b4c7690f16148c3cb470380aa1c0a382c169028905060a0818704de1c140eb82d68e631cc405b877284df062c1378186920b10c42cc48ff84f6062247dc1190236001411585398a72055a47cc6db010114962c9852491ef164c3ca48f58682133a11bc2370d8e156429585c891e70684478c24f031123be3a485610e95239e0d18303009a17761388c188527061c149823311c50c66473818a80b70d1418c85dd00b523a60d7818a91cf061c471c1d504de0b5a462c3750bea1a1a382c1450deb0a4c0c546f3832a061a1d3c45d089e045c0888113022a046408d86f3135225dc4e0899317fe252c06987050e2602641d387248de7117416681170222044c163845705a20afc08a811911ca1bd447186f312ea26944af892b01da006c389870701a602244a3873f118a0122471c98f11c6249a37ac8e5022e044c08c88e7131e26344b7895917fe1bd44a048e791ca044408a81190de625d44d288e912bd238e08b811511cd1bce089811717fe045447288e70de51bd6069806d0de91bce08b811511c625cc494895b1286028c03686f291c7044c08a88e3127624844aa80d301461c12471c111022603b438988e3123e034c49148e382220454076870711c6028c49e48e981da028c38348e782ca0062472c11702222382471c117022203b403686f89193232417248e18362018a467c32305c923265f5837491870bd401044cd899a133c13c84110a9922f61b381d309d122ee266836b86d613a245cc42b08c522b614b8429020122ae16d8674915301f42558049114f09ec60c48a5846e1a5c2ac852b0a663032319c2410c65228e13f821d0cb1228631b819089430cc418e43cb879602ba24fc4a1093d1ae60c382950311004e00986b881cf004c073434f80260d3a31cc0130c71118e009846285af004c16b489d89d2074c0cb8186913709140c54899879e0c8241dc83b1109207e05c881e912f14141ba88938d0a1b0a446c66306e9222e16c85c2911306340c3487388420a4460e46658cca0b92425c82710e202dc46648478fb2))) (q (q (ReplayFast.packedGroup 6 0x156c50085090a99002e08889ad002a02dc519811300ee0884117822710b2202442a85310256029441d8a650af2280416786e90dbe1bb4059841f10fe14d400585850b1d02ce08b8111135a005405b87a9020e173c1b085970b1e146c00540a588ba0b1c22b82d30a16274c2a64077822e04444d68015016e1ea412e8a3308ba041c08984610cb20adc6138bc710de029403b80b309fa29941ff80d707f6212c0548879097a000c173858f0616123c0c940d5894e13a2059c053022226b400a80b7089e11841a3835310e901de083801504ba196405284ad0dd616ac2e68117022226b405b87a9089e044c15f80db00ee10dc0198035108e212c264883b0b0e156c3ea40a5822e04444d68015016e1ea412e811306b60d84425858f0982211c01988a0802b26b408b8111020e044c23082d1022a21943e587ad01aa029405980d91012169c1de8015138e221c095829101ee038446d40db8b5613f42e680db00ed005608a87cb01b220241de85a70166035408b87ad022221944d6810702260b1c22b812111b600540e5836101ee237c14880f301de0a34144854d02560ebc44f867b0ade000c0028007111e232c24f89568243044443289ad089e044c23082d1057e0484148812b09d216642cd82b3890e098e2788c0c824304543e580d910120ef405980a501aa045c3d6810708c20b44070c0e10217123c27440e18b4e18fc2a788df0dae12fc25681c31129036605980a501aa045c3d681150f9626b422e82cd020e2f8406c891b0ab2123c0c988db0b5e128c4478021000a24d206cc9ad17c202cc05280d5022e1eb408a87cb022221940838113138e221c09585a301b2236c0e580f7095a10ec1db86eb11aa162428488de81b3044408989ad138e221c5fc812a8167029406a81170f5a04543e5811110ca26b408381130566088411782270cf62024459853102561084059850b0a1a20ec46a8401076e02242c4810b0dd200cc01a85cf112a212c1b084c111b502ce08a87cb045e2024110867b08ba2292052c1150f96117427b80a5044208bc33d88a51011029622b84f7022a1f2c22e80a501120e3c46a40a5822e1eb406c88950386035408a87cb135a041c052844108760ef405988090c222f8415b40a588ae13dc08b87ad01b2225408a87cb135a117408881130666232c05283ff07f6212c46088d4814b045c3d681150f96036444a8333119600cc0e184f701aa044443289ad08ba041c05989cf0c1a184400285ff111e029431980ef1012169c15b40d989ee045c3d6845d059a0b1c070883b01b2071c0e5888f11b616bc40484fb13fa22ca06cc0e11076100408b87ad0222219422784610242236c26088cd06b600d413185cd0c4201dc193805300ae0362131c1170f5a038441d812111b613044668035022a1f2c16682c70c1e30dc5f688b2824310042d280d5022e1eb408a87cb022221944d6845d059a041c089801506c220242ac8be1091e168435d86bd09620ee42568bfd0442223c33d86330a62232c09583bb084216ea070c0d5022e1eb408a87cb097e132446d88cd006a0ffc090860f01c2098c04388b284c70b341638bec8243045c3d68361089e11842e6862107360c9c029834501b30c341a888d081ab26b40888865016a045c3d681150f960b34163845705a20ab4157826701b2098c06a826b112a22cc46f84bf11b6141c0018005000e048444788cb09ee04a42a6817f09ea127a283c1170f5a0d8408a87cb08ba01ec61983b9076e0ef435d88d51012139c24789ea8243225445981170f5a04543e5876f074e0b341688003000a001c44788cb0b8204a430d817f0242127c28389cc8c0b16241ad86d28327072c1b081928be3044c08b87a1103226b40e181cb0ffa12fc2c745b1897a21aa2c0c35b006a16c42f8832680e3044408989ad138e20dc1c180b911ba04ac20d85a3022e1e941fa87bd09ee041c284850b10c221441db8089044e01c21c1c9ad106e1ef44e384f7022e044408381130f3e1f8446e841d0256168c2c085090a16205c40283ef076e089c045807193160f741ed897f07062fac3458689127a18142d880710151160608881130fc20a4420e81170f3e1ef422e82cd022a207c43583f30b021b7c37386ed0962165c28d8557091e168440d84a5094624e43fb4837938e13dc4d6845d059a045c0888113022a02fc062879d0f722374095856908360a1441b87f304be160c36f86e70dda12c42cb851b0aae123c2d087ef094a128c49c87d6906f044408a81130f72142428587e90fba1ebe045898a8b1f04440898837016e2202005c111022626b422782bf0b1e04ac22e82cd0aae28cc08b8115094a128c0108bff126e001400587ae97ff044408987f9016e21125fcc9db17f12ff6002822b00f603642564bf988ba0b342ab81170f5a04543e584a50946223c49cc021000a24de49c8593126d276e23082d10aa213a246ec44f057e163c29689da901326b440488dc907726b4088811310752fc61428596917f06740c2485797ae20e62f685b29013044408988388cf726b40888113117e215c05c88088987130c33d44318af615e4278843097db06741024bdf857e0b445ef4beb86720c7a5f3c36100f1221e22782bf0b311f562cc85658faa15942b088868fab1f544324be38226044408a87b907660ef43f5852f0fe1) (ReplayFast.packedGroup 6 0x123c4d683a7022e04440838113022a031c062879d0e2a1ee43f787e30b520d842d083bb000e1aec258862905f6000433480d50b760fc434c40d5801626b408881130836105c095852f0fd50296088811314ce03143f840778016117416683830aa901d6005845d059a044c03a881d070616ba03ac00b135a11741668111022603143f888370b5d002e4d6845d059a045c089800b10321e8403b81c703961fe42c78075101216bc25289db0aad01d60058077135a044c40c81170f42072c2c780a50be220ec0e187fd0982209c1fe835b0976071c3fc81bd10060ac415a81110fda04543e082cd020e0afc1de8075014e025c04c80f1101a20d42e7813f0dd2086431e880703ca15042384075801601dc2f8883b0226045c3d081c30ffa26b440c81cb0b1e130441383fd055e17f461480750b0d02ce07680f513ba029a052c113022e1e840e387f9022a1f0423082d1000e035441140778222044c00587ed022a1f0408b87a1103226b416682c705a202cc06c805301da015402b880310520ccc06b82ad04b609643fe8807014a20241de8077014e000c00280070ff2208c094817f040a13bc24f40778226002c05980d900a604443f681170f420154401805710520ccc40c80d704b2201c0528809135a096c3fe84bf0b1e04ac16980f500ee0a0c2fd86010dda12c418484e709262ffa06bc111022626b400580b301b2014c3f681170f420154401805710520ccc09585a305a603d40768819050604543e0845d059a041c07b83471012035c2578c390dda17fc2cb80a70a360edc2aa850910590d1e1de822f18790cce227846105a20afc453859906a2089e261831e81ef0b4c089800b02221fb408b87a101b2015440189ad01ea014c059881901820a0c08a87c10e560e9c22782cd020e0b440018005000e1fe441185c101ee20242d3822f095e30e437685cb044e0c24095856f114e127c36c817e8613044c16882bf0b2e147c406813f03690b4e089800b02221fb44d6881901821cac1d382d281b3044c0058819135a04443f680c10e560e9c06c82d38ab6221c09585670b850366089800b103226b408887ed018204543e081170f421cac1d380d9000600143fc85c10c360b4c12d82590ffa048c403859d025205ac4af42d3822a044c00587c10166045c3d080d9000a1fe4003882301ee202411785a7103226b408887ed074e030439585c100060a0c22e810708c230e42e58227056e15bc24f8308856f13d42be4227822a044c00587c10ff2208c07b8809045e0ef435481110e5626b41d382c708ae153427b88870a9e04ac090c6cf093103de08a811300161f0422e8633138e142c28488070f5e20b206cc0b300ee044c005881902221fb414181170f421174166810700f20ee406c80f71012155406b82d3138e201c48e8259056d03de089811700161e8403b81110fda04543e0845d089e0ebc04c83a910690366089811700161e8403b80790bc21bb41dc881902221fb414181150f8226b428d80d910120ebc04b809901e2203441a85970a7e04aa06cc0b30226002c40c81110fda0a0c08380d701ee0adc12d82590ffa201c26280a50a4e036207bc113001620644d681110b52168c48e858f025615bc25c80d98a5a11c206bc1150226002c3e08221044e20344038531014902ce03b8113001620644d681110fda030414181170f4220ec059843707fa0fe4425882d00ea2f6c095857901ae03dc03c85e101b21bb43db40f7822a044c3e081170f421cac1d38007104616d4070c2e713bd036603a81130016206441d825f0b4a04443f68283022a1f0422e82cd020e178c1dc8c29056e160c11784f70aaa202206bc1110226002c3f681170f42113c230805300ae0d4c41440b3907602cc03ac55b089e0afc0888113135a20ec0058075103102ce089800b1032097c2d2807702221fb414181150f8226b422e82cd020e161c36f86e90dd61bb42568221045e089c4068809100e14c409584210b2e173c28d83b71556155203bc1130016206408887ed050604543e081170f4226b408382d1088610f41ad836106aa212c2c78829098212f441d87ff00ee161c37584ad045608bc3fc8809094a270203bc9ad089e044408982bf0ab601d62b080158b3204aa005c9ad074e045c0888015146602dc3d4874500ee02cc00582a9048e0a045018809077a035c41d8a65059e1b9437386eb0bfe173406c80a91106029c0698355024e01d206cc9ad002a02dc08881170f5228cc03b80b300160aa412380d714ca20ec16786e9178e21bc37384b10502213c13f8859000600144228957091e129c2d0858e81af26b400a8a33016e01dc059800b0222044c142812b0502213c13f8859022e1ea412e80d70b1e036442384c5089e0afc06dc5990b3614f460740d986c200cc0c8863b0c6e0ee4359807b09ce000c002848f12ae211206bc44f08c20b4415f84b909d21664164859a8167045c08889ad002a02dc3d481130b5216942c78885097a12fc438804d006a246203bc117022226b400a80b70f52113c08982bf0386072c423858f097e2f6408b8111135a005405b87a90396163c08981c3108e13044388035097e20ec2bc85650606254a005c111135a005405b825d1466041c08982c708ae002c21c843b07660edc1de83bb10fe21e4404886f0a5e2f3409584ad0de2)) (q (ReplayFast.packedGroup 6 0x444059805300aa015c400881506662d7409540d98226204c38f81170f3e0e9c00388110b6a0b9c4ec40b3822e044c3cf83610396117422b807907721aec2d08491072a0b9c40840a7822e044c00589ad008202e43cf801510360d840e5871f083a030c03887bd045e0ef42d383a7020e036422a85ad088a1fdc247864b0ba2029c05980f11002135c2e140b3816601e2078c00b135a01c43de822f059a0b44001817d12ae04dc33d80970415029e03889ad00161ef41de81170226010405c879f002a206c1b085a7083a041c22285d108aa123c11780d90fee072c079828d051201e4400867b0006255a00ac113001626b402080b9083a01c43de83bd0b4e113c0888107057e03c405387f701ea11142dd85cf0ba21884374815d0ff6047c40984bd01ee005440f415d81e2044c16682c7097e207c31e89fd1009047e08b81130f3e117423081c3006e01ec1948003000e0b7c40884a7061503de0788113098212f43ff8587103d03d600589ad008202e408980a70fee045c3cf835f1022129c03a40a7935a002c05c80f1022e044c3cf841d00e21ef411783bd0b4e113c0888107057e03641ad8813097a207c05380158ab6157c00a40a78172044c08b879f020e1ef420e80f101b20d6c40984bd103e13043ff8005038e01dc2c380ef0dca17fc05340f182260fcc1f8881f097a204a06cc005038e035e05984450ba201e203bc11702261e7c083843d06b6204c26084bd0ffe207c25686eb0b0d010603889ad00161ef4117845d022e044408984570f4a1f8403b8843000a03c409580d901ae0d6c1b0885d10ce130425e88470af2099c019895300820cf41ca886081e3044403b8843022e1e94038800b135a113c15f80f106b60d8442e88670b36166425e8aae81e31ef408881170f4a00140e381130fc20fd411783bd0b4e113c08382c708ae0afc44186eb0d7a11141ea82cf103e15342b780a910ce01d460684870b3502a624985a080ef044408b87a5135a044c23082d100ee2a5c0e18847098221741ad80d9015213a203bc00b0222044c3f083f5022e1e9403889ad0f7a08bc1de85a7020e01dc095841b01aa216c06380d701b20d6c1b0835510ba219c42f84c1097a22f4423881f109a099c2c3828f0d8103664d6800b0222044c09580d708361f841fa80710f7a0ef42d38107058e115c2e786e9059e207c15b854c81af0b1c22b855b0a9a21aa063c111022e1e94083848f094e031a06ac00706be0296441844480ef002c08881130fc20fd408b87a500e226b43de822f077a169c0838077014a123c05480c788aa219a054c44f057e12742cd82630b31029608881130fc2045c3d2846105a202942748866814b113c166810705a20afc1b084451106166c2cc800309e205f40bf848b0db101de088800b089e0afc20c841710be218c2cd859912e214dc29d82270af501d623082d109d101c600589ad08ba0b3408b8111020e044c08a807501720fd405f87a50f8a21a405280710c6615642d7885b091e01dc4338a97077616a42d086bb178e173c110841b0b2a19ea038c0a5001626b403a80b9022202fc434846105a201c454b84a509d101c627b8075135a002c05f80b9022221a4038881f04d60fd42c486e709621b7c3768113138e221c095886b0836029408b87a508ba0b3405482a90b2e146c2ab848f094a01dc2738866815313dc03a89ad001602fc05c811110d201c440f826b07ea162437586e90226271c443812b0b46029408384ad01520a2c33d40a9822204543e281170f4a11741668bc710b612a42ab8533046d029600589ad00ea02e408880bf10d204543e281170f4a0fd40898843000a029427b89c7110e01c4095881f10d609ac2c486e50bfe0d64430850d10a2021c4c540a5935a002c03a80bf022a044405c87c5022e1e9400281c710d2117416681130aaa15642438077014a01ec0198035108e21742648c0d103e149c295852909e215943fa89a2814b044408b87a5059a11742ac8077091e04543e28005038e115c2f283b90bfe182435d835909ce218443384a310b60eec5f9407786c20d7c43384a310b501d600589ad08ba0b3408b8113014a0e0c2ac807500ee1ef43cf80c701520d841af881b09462042054c11702261e7c3fb8005038e02a403c40c7822e044c3cf81110fc2014c02b8815089e11841a940a9822e044c3cf87f7000a071c08887e1083a0b3422e8559091e041c22b81150bca0ee42e886090d76139c40d84a30042204448b83bb05f6111416f83ef072a205a03bc2cd08ba002c1c18559091e01dc28d89ad022e044408982c7022a03143ce87b901aa1f5c11581c7000a031c3f784a300421f8c49a83bb06be035c318815f02ba047406c80790bca17fc05481f3040a1f7206cc1370222044c16882bf00a6069c0da87da81af044c08b81110f3a0d7c08a87b9077618a417c40c78222045408989ad001603143dc81170f3a00140e3822b0e2a031c1d381070b520d842d086b10d761af437683b913ee01ec0af8bf717a2177c2ec80d717c604ac2b48bf081af309c11585cf01520fc41f78bd7023e00f203ac9ad00160294166845d0706156424780750c66035c1d381170222041c08987bd0f3e1c7c3f0881b1022030c20e85a906c216841dd80070d7618a42e782fb07e20fbc5fa40d7859a117400583830ab2) (q (ReplayFast.packedGroup 6 0xcce23581e712ce062413a8204854f09d43b14227854e089a194c3050aed0c46268804f061709cc49743098642272c45c42fb885203fa17cc1d101050bbe2f48502844f089c54442ed896a11a2113ca8d14f6046416c82ed150e12d411342ed94f611cc5f583cf14d22a2c0f989b30cfe0b9e5e98bcf0b8a049417184970a050b4e333868502830b940a0837482f30b64234866702f201c2167c119074618740a78691046e0e2a163c4690746199c41f82e50622197215bc3df063d0ad616c84690cce26340bcc3cf02f10ac6201840b063d0abe1d082ad0d0e193a156c02d00010aae12a8302855325b41c08954854f2a341c08a6884d7053c3488139046f0634407422f82320b64113c665108226320f2c677062d072e172831106e9064e1c98451072106461eb898c82ff0c3c18985be82fb046c0bdc3d7096e26320bcc8cf063d05860cf88f082bf11241f2415d863a0c8419183cf119105061e78323063d034604a859f01a21f4a09ac321063a0f3c19189148257045c0a0412185ba196a08fc2d90b69042e0878192820f043c47d40f7821221ca05cc47f017103d612c88a281e704642e0408986c60222078c331135103860d586f281b705ec165817881b313bc4cd40d788020b3a06ac2a51379031e12183ca817f0a642ba40b9833a04d2059c2f705c502a60a4814b02c6058449240a7849a07f40f740a5847e02ba044c45308b20d9417782ed09020e3a03bc24d137101ce1f5844707d101c61bf898c80af0b0c1628bc28083101c2a6401583ba12744e0400b86ca0c72003c44f0222044c15f89ad00ae04ac5ec8111022626b402b812b0016001c06280bf0082005420b87eb00e2221c2b78471098a0622038c44f057e14ec2cd40418ab6221a00ac111022626b402b812b00e2002c00380bf022a03143dc83bd022e1e742d3844f020e0afc03982a704fe1f7c03b80150fe6161c37485cf06aa1f9c2188598802b01c42d389ad0016001c05f80c50222045408987b9077a01cc1538057025609fc3ef8077002a18b415581170f3a113c15f80410fca022442384c501b5022601b819080ef044408983f307e21fcc3f2844f057e16642cd853d098501ce0888113135a01c40058007017e045406287b9045e0ef408b879d0b4e1174083846100ee0224423825b002a0fcc1f883ef0fe61f943f484bd00e61fba00ac6eb0222041c08984450b0e00543f940898226045c088879d020e0224222835b06c21f9426087ee8113044408980a480ef01c44d6800b000e02fc0888115022603143dc822f022e1e742d381070112211c03b80a587e60fc43f984c90fc901de4d681130222002c00380c5020e01c42d380bf022e1e7408a87b9045e0224423805702560ef422782cd05a20afc03b87f3002a16ec25884bf098a1fbc0e58455015213f424787d704b216642cd87dd0ade04a4238848b02ed022612d81c3095901de03889ad0016001c05f8111022a044c06287b9045e0ef408b879d0b4e041c12f8587095a1ba40e581c30b9e1fbc423835b09821f9202bc071135a002c00380bf0222045408980c50f7208bc1de81170f3a169c083856908360a1402b87f307e6097c2c386e90dd6173c256835b06c2070c3f287ef0982211a02bc007050a002c03889ad017e044408a8113018a1ee411781170f3a169c22e810708c2015c1f883ef0fca1fa425e84c90fde211c12d80738326123c24886830fc5015e4d6800b000e02fc0628015050a106c2b480710222045408987b9077a169c08385ad0dda165c28d851d0fd6117422783a4802b044c08b81110f3a0d6c1b087e5097a1fba003c0710b4e002c4d681170222041c08987bd077a08bc00a84f7138e015c05c83f50f4a221c095841b00e6001c1af80d500ee173c15781c30dd2162442384bf103d01ce0058111022626b400a89c700ae02e4443812b0836045c3d283f500e21ef41de85a7020e01cc2c083dd13e101ce00589ad00ae02e40888113002a271c443812b083602f41fa84f700e21ef411783bd0b4e1184168885d00e601dc25e881f021618fa03bc111022e1e940838867152e0d8405240738222217442d873b022e1e941de85a7074e11742308003000a210c2e085b5018e01dc18586cd05ce1a2443080890709015e00a89c7135a002c3de83a7022e0444089879f0e3e1f840618057000e204403983f107de0f4c40985b501c2205a039c00b135a044408987e1074e045c3cf87bd00ae030c38f85c1000e001400a89c7110e04ac148841d09ee01c411783bd0b4e041c03980770daa1b5c2e784ad06b60d84409881b098212f43ff40778d5208bc1de83a70242153a039c113022e1e7c4d6800b0f7a015c0038811000a1fdc08887e1002a271c443812b0522107403883bd0b4e041c0e581bd00e6206c40085ad094e192c07840578222044c4d68015138e221c095800b0fc2107408b879f09ee01c43de822f077a169c0838057014e206c03b82af03861fec26084bf1026181440f40778226041c3de81170f3e04443f0841d014e206c14880d706b601dc2d88812814f072c1b080d680af044c4d6800b07e60fc440f8813008313240c440158226002c4d680410172030c3de80a707e20fbc1e8881701b226b400580a707e6207c02080b902260fc440983ef102e045c3cf801510361c7c0618071074e) (ReplayFast.packedGroup 6 0x3b420e8bf6818b1cfc3b580c5016e1e0c4a28722845f07c404940c181820002113c5510a8507b607685930e95072e4b3801282f30a642cd405982360162065c1ed128e0664054400f801e2a6c0078ad7001e11b42358af306fa11cc36c847b15ea2b8457b81f305ce19fc4d9894901960f3c57c8af1063e131c1d7412386460ba202bc11902a2015a00bc2d902362fd2007c47f002e003c5b140d184e2038a057c2f7023d005e00780d1165604740328ac314ae0094057800f002d03460078b2b158600a400b80af82320b642d985ed0b82186c1c083f517ea0eec52b40578b721b8200bc47b1765003e00b847f08f6034400780af06f62c0c065867f179e015a057c00f015e11ec23f8122801f005c14b800f06f6072c08c82d905d9003e23d801702f2046406880af08e611ec00b82d9001e0cfc08c80af08e611ec16c837d06ca0ecc55d400f82320b6459d8b1714ea2a8c209837d001e06345fa8a0f06460c942558a4082f300b459740d181a20dec00b802b015e11fc21c82d902f22fd2068c47f08f60344057812396a2046c00b82df0cda048a068c01700560b6408c80010d0e03441bd837517ea0c3c11740d1802e00ac08c82d90b8202bc239847b01a2048e16c83fc81a30df41b28237157502be068847b08fe005c057812306f60fac065867f179e089a02bca7b00ae291c19282e4844f04dc172832507aa0a4c1134123815e034409b847b08fe0fa2057c05301a211ec23f801705be0b645818b6707b203b41bd8aad0326048c05740d188f611fc00b80d1005a00ac01382930885034617d838b002e046416c85c117ee2fd419f861b0bbe0c8c1928a3f01a22a8217dc47b05f6005a1fec33f09210e2e23d801706f60bee14b802d00560a4c53a42978232005c16c80f305d9072e3338685039505e6000817f074504d608c888a82471e0c17d873e802f11fc00b410b82a2048a00bc2d9002e042c5b0847b17560dec0328ac116520fd452a410b85be0b6403283f1071611ec239819302162ab45818b6716ca291c53d813501a60ff40128293069205e45a4889d105e00042e084d70cd2189c09c849505c5042e16f82d908f6064c239838b00ca11b424b8499026a07cc16982970c361b0c377859f0a0a140c0c682690b4a08b40c4818703d6079c45e891f115e214c45b87ab0512124c085449982322a3452d849117720a4c01283b31705125e1c58a69158a0a4c19b8ab4887712cc5b5433785a608da00bc2d9002e2d845608b2908f611cc08c837d00522eac5d485b303e60b9a00bc2d9093211cc19b83f108762c0c523802901a6005a21dc37d05b2046421d8491165a125c51f4499955a2a8408c843b071711ec1c5449783e6008c17385b2892311ec5974445875e11146024455875e30145498445831a069430f4443844e28aa220c23716590fee1fd82e48277189c09d443d81da1cfa21dc2d9005203b45fb8bf50bce0c8c18f831d079e0d0c067889b024d10e608d8119169110de03e8048883f0b645fa441d8bce033a20dc6850d9510661d081208187030c1bb441786fe0dd2209c1510d39102e1ec84b513190ffe31085ba87930dec09040cb86f620f200bc05301da005c38982fb01fe10cc190401781da2fdc00b85e7048a032c0c583cf07910ff606983810e450fee2ed803c87f310cc08043f5804a04640f9885687e7009400043f181c60fbe13888fe87d70a4c537436586fa0d921f4ca7f05262d421eaca2d052629121e9c37d06f628d21e8cbf500020c8c34386a5063d0f2e01285c087930c840d28343024d0ef60d38126866f11cc3648beb03460c0c36d8425117a0cdc4b783e487770c8c06843b78c2e049202cc0290b85007609c8059029a01ac00e4337866e0c7c204804e8767170411bc1510c36189c091c123046e1dea1c9c1a50c890d961bd8ad08527239423581b104ca27bc149816a869b054437743118036006417a814d0d290ba603e831f072622a2032c36508f6015e188805708fa0192059c6630ddd0196235894b03260ecc1db811900ca0ba40598ac715420d3455f40b387762c6c56b80b308e62cb21ddc119077602bc57b43bb823202bc5cc80b308e62ee2174ca1d144a282c50682e907b226cc33f85ed17a62f3c46780d0876f252c5b0866d155a2b845818a1501460cfc08d870b169202b411f89ee8767252c5b18ba715862bcc5958a2317662e5408c80a3005a07cc1c08839012501965608a2115e22e4c05984731751015e032847b00ad0ba61be837f143d019603284470896112445480a505d211cc18040a580fa02921d7c2550311015e236829700ad0d361bd833f87b200b42df40af87b200b41bf85be814b21b4052801c80af11cc188846d00fa018c1a684c7067e0d8c02382c304ee17740f78057015d0d361a688a8872b068c18186db049a017c1b1434d888e114c1a640af815e0062188c6c906920c421c9c40900910c46239833903460c0c44e831087230f6c259898c82ab085c13240b386fa003e0aa80a305ee02cc2ea800e81a307cc068438b86f60df45634385817a02520b0c16104aa301406c89b880cb01f447e806507070a84080415d86fa05721b2c36508fa2a121b2c47b044d02be05680af079200721b1c0470096104c60c4359896a0e8a1aac61d0b3d0d460898117008d0d1e18e842507c9))))) (q (q (q (ReplayFast.packedGroup 6 0x26bc5eb40bf802e2a6c1be8075001e02ec16483af15d62b8457a818d0282054434d40bb802e2a6c1be807504aa0ebc57083e9031a05041aa8af6806315fc0c684d2802f005c16c803115422ca405d846706260c3a05dc01715420df400782d901762cc41d083730d0a11a408c81908177005c0188b2915420df403a800f017624fc58840bb8236024e16c82c68063005c018800f032100c600b8aa106fa01d40a082d300622cbc251800f059224fc2208b1080631b0c30e85f502320df400b80750ab60b642cf81f30d5a025413484010b0e1ba430880df0062000200bc01701760e54049807506fa0dec5568ac7090609544bd89268127024c05d80bf0742005c1ca83ab00ea003c16f82d906e61a1c27a8255180a2fbc0b581af028603f40f780c10326143c19486b48183234c43b8781018102ee049807501760df41bd84a3158d02ee06b83a101760464049807505b20dcc33f868717a60e242518123075e09540c6816b0b3e29a2091ca8d0362301206bc0bb0232024c03a82d915920df412a816b151e0c9c1c4814081770464049801700ea0b645c283af04aa0abc55a818d16fe0df40a0861d07d2167c5c14093802e01d4007893f01ae003c03a893f002e2ad41be83af031a301412a89d105b204642058b7f028218741c488f30b3e2a0c4dc80d91705005e00b837b06fa04dc03a800f05b2024c24780bb005200945638c17091a25ec517816114d102ee08d85c1046e0572049c01706fa01d400782d90246024c0168ac081270b640078075002e0df41bd8123004a00a408d830d012602ec24b83928247046c2e0862707760e4a05dc093175a024c1f58a5c81270b244f48a8b14b205845dc4017802e00940168075001e0ad404989e114aa1e5c2228b608127005c012802905a6048c03a84f1001e0b4c31382b5002e0cdc12a8c05034a04f409c820703de07c40ae8093064619841728933045d024e2478075063a0c7c45e83cf07c20dd4030867f0bda2f3c17184950126025404b80bb10cd0ad600b802d00ea003c15a8ba905922eb41ce82090c4e0e7c09e42b5802e0094014833f073a048e3138075001e048c60281a50c8a0ad21cec2d90cce1a1417283230739048e03a82d30282186c31385f509ea0ebc6028393031a069411786910c8a195c5138a8f024629721c9cc0507262b2219fc075001e0b241f58a58845f095460281a5027a081c04d822f03dd005e1de82d902360004343801706461704007833f06ea0f3c18f89e1046e0d945b043bd85b2003c03a80170646046c0008687077a046c03a800f05b20cfc4d9839d079e0b2418f8ba8877b0e741ddc2c915890e7608d833f06e60dd41d083cf063e2eb2189c37d062a0c4c1dd40bf801e02fa1cac00f01ad0506334868702810e4616c83f285f713ac2a88510856b2da44f6879714b906464d68365160505764bd83651559035e4e883651691030e27987b4817f27b406b407580ea02fc20e848b090e057203ac37d001e02fc27980c308e2122c243807507162ca45888b330236064203ac37d05b20ad403a8438856b0cfc1c88bae818702fc279800f08e2122c24380c302bb003c16c8acb15422ad44bd8ac50966046c234869f07460f2c5e2861d145e1e5c0858aac818702fc00784f308e2122c1be815d1622030c599415d817e003c2798471091605741d383650871057600780bf09e611c424582fb02ba0d0c1be82d9056a12cc5c383bd1522110c1ca8a5e85f70df45758af90187046c17d40bf817e2b2405f80c316620c9e1be800f13da2eb4193840a87330df41e840c3817e2b2405f800f13da129c06183278232035e1b28b68817f02fc1d582d901ae2a840398a9b07420c9c3c483db07b22b32193c3a107fa0abc56640d7817e0eac1be80d715ae0e840398b2916660f5c1c587890831035e05f807307560df416c80d707420c9c3c484a906af0f6c5d743278742048425982af175d035e1be800f0956265c08c836515c102fe05f8aa1017e2a6c1d083ab05b22b2c1ed84b3076a164c3c4878d121e0c1205fc0d715ae035c0ae837d061a0eac00782d915f226644ca89490cfe2f3c17282e306460d5c18f842507ca0fb41588407081212b44a48be5017e0c9c1ce839907fd12b64cb81190e462b84069879714710c9e4a486810c0e2f941ed8bd5064e034c5f48563106102fe3c0890110562f5406980be81af05741be83ab05b20e84330837306462f9418f842507ca0fb4158840708121e04480882b01ae260c59940d786fa0eac3c0866106e619fc5e782e306ae0c8c18f830d01a6030c05fc3270cfa1ba406b855d0ac6240c05f88d287fb0ff41b744ab95f205ec57844a987b21e2419f44a789662eea252c4b3170d128e12a83e8893b162c2654499978a2f4c08544978c4e028605085c0861f00041be82d90d0e19a41d189b3061e0b92248c11b02322bfa221c02507a30b641e8441d801e2fea209c3d910410ff65f2898287d7068c1818beb067215cc26943cb85b20f2a050c3a10bf21a1405043e99342062a1eac58b0a2d0eee32a89b2813f028c04f4075801e0d9403a800f05be0d940ce845708c20d4447a43b3896629da1c5c4b509662cd21b2c19d11250bee25982b485ef0dec4c642e987b22e32173c5c70c3a042a14cc3931809030e1be82b48143030c05042978052) (ReplayFast.packedGroup 6 0x1e443ca80870a3e2af2002c00500db0e9c0aa4055849a1dca023c199128e029a01fc3a7019607ba008c1f901710016075811900aa29ac02a811914de1d0c4b0811b14f2257401f8011000a011c1d380ef00da0b5c10d820f0ece025c3878243047608fc3c8875d0e9a01ec12c82610eda06043a9407b8232046c2d58659187218bc324860302b207dc2a5820c80db015408c8a6f0e8609343b680b707de1ca202ac03f008e0e9c07d8055041e0b5c1538047007e0e9c07d8055041e0b5c002813f0e9a085c008875d044a03f4126876d04ae04643a18109050601ec32c85eb00da092c394855b04fa15b4489879480f7269c076899080ab00fc0088005008e0e9c08c876701d61d0c084828900aa09340c082d70ea6086c0bc86510c9a192c317860b0c9201ec3ae8261095e063c0fa89a7005e034c07c407b84360a2408c811b047608f411c870f0f221d3404b85a702ae056403d800309261c04178878e80ab03ec07587430ece00fc0088047074e046407a82d700aa0524237848b03de0eac11e87890f2202742908ae681eb1d9c07a879501fe0a9c0f740ff89e613d42b640f584ae1db43a182890212046c2d180ff0eba087407a8c390bd6180c12480ed041503fe3b68743023207a413b82790af61ca448980b7161903ae01f80fc8107046408d821115be0e845a9406f882a153201fc0050232046c15081af0e8629e424880ed15bd004600281190236004438081c30ea600fc04181af14f201bc0d18a448107004438081c70e9a00140e18753030200fc02a876d008e0e9c16b827b033e1ca408c80fd0e8602dc537806f1475015608c82bb058608fc11c870f0eba03f43a1866f010e022c3948783081e306201fc0110e02070c0ce87528023001402383a7023601543c781c503921d4c3a6803f033204a40cd875d010201fc229844b002205bc0b2870f01fe0b5c075874305361ca43b38087012e2a6201fc0050302011c1d3811901f604fc0d786390eba07bc27780fd0e8619bc01f801102d21c3c16b808704f61ca201fc07f010600fc22984590e520e3c046878281f7046408d8a79000a2b7c24880ed0e860a8407e4055808e0dc4040830305e2011c00283a70232046c1268251030219cc16b87530e8607043a68011046605a40b7870f0ece025c56f40058eb200140df81bd0f1e040c38040058eb2056c02383a70232046c07d870104561d0c02a81a90c861464301810f049a094416b821b02f21d9c11982350e9a1c3c002815682f3086c08d820b041a027404b851b0f121c3c12187910a3e1e542168178821f1d6408d815b01f61c04115874300aa06a432085eb08b6043c02383a70eda01b4394818504b61e4c2d2825f095e086c11082d6830b09ec0c242218eb2056c1158743023603ec3808055035219042f5876d00da1ca422d810f057208b43b3876d04b61e4c2d2825f095e088c1108791018e1c3a12dc415060603aa116c75901f61c04115874300aa046408d8213117e29e2115c6730315056e147828d0f2a24a43a14103808e040a07dc047180a1d6407d878f02070dc447c40fb89b613743ca877f121e2412036c0b704ba0922023c06d0e02077c3c780470eb20af426d84dd0f2a1dfc602890480db011c3ac82c5036e046c07d874d03aa07743a9878f00da1d0c02a828d0352191c1dc839b005e00cc01b8729120e1dda07dc2bd01f6040c494830d0f2903ee1658009029a011c3ac81b70232046c3a18055051a06a432386430772146407d8a7900f2056c0ab814706be123c116848b0eea0f1c3c84009800a002438740fb808e1d6408d81b70e86015414681a908b6043c16281950ea603844b180fb0ece087c11584ae81f71d4c0238759023606dc3a18055051a06a422d810f12c603ec0f0875d04c2073e11284ae81f7011c0c1406d808e1d6415e892902061e5421984df0efd011e15e81cd008e01b43ca83af0b3103e6071872880db0af402381cd03a21c040e7874d03a61e3c2d481030e860a443a9806d01f21c3c04b81070ece098412d830f0eb903e60e681d10e02073c3a681d30f1e16a4087875305960b140db822b001202c411680c70f2102c608c811b0a710026001800901621dd2036c42105221c040878753058a06dc08c811b045603e43ae8225095e16ac309862f0c1603ec0ab806d031d03e61628753036e1c0411580f90e520d8c07140f988420a4408781190066063c31a86370c26196407c821f016e1d9c187c1e10ed908ae13482670f2624bc394407b8232046c002822b020e055c130825b0c561d743b6864b03c2082c3b34047888e074438081d30f1e0d840e781cd058a01ec60c804680f7112422387530e9a0b2c16281b7023203ac394803304ce063c31d83b900f6000c0028c090e1d0c36219877f09be1d640e984d90f1d0c263868765012e1d0217dc3bf06110bb61eb84b70ad50b4e1ed8296858f13bc2e442b588ea22d2065c46f01950abe16d8358855b0b6c176422f85b60ab2083c1c7020d03de2d180f683230c341c5415d88ea0bea0aac47f06c90506264831e8177122c0aa40178176005c56b41238b16134a06fc11b02322b7a05dc0bb00eb01d41d7818d04aa005c5788a9b005a0df41818a3901a60c941fd40bb80ea02ec06bc19d075d02fe469882b016e21da05dc075001e02fc49f80ba8183)) (q (ReplayFast.packedGroup 6 0x46403786710efa1e3426f875680df00142118429084e007c128824d074e04640d582d7041e19c43a0878d0eca147c3b482430e1a025c570404186fe031200fc0410ab600140c5806f00f6244408c811b003e29e456f8aff169a01cc076801703122d1c0e681b50546037c041c40701e20f92020c9110232046c00f804116a9017600983ae8083046c0c58911003e046402e8b5109ea0104151858b0aed01760c5891109ea13dc02082b905760a6c4fd4041831601ec02e801f831606bc0d583a701960b5c1078079000a01bc03d89110232007c2ad80b10082020c4b38545047a122c18283ab01be19bc03f808b014e0dfc27c876916e1022e08c80d48107083c03c811903de11bc07f814901be090411f866f00fe02fc3b0871101161e1203fca7f15ca03b4584407989de264a00fc18b035e06ac1d380cb05ae083c002806f00f6244408c808309ea0ebc0f781f112ce18e42a2823b047a122c18283ab0aee15fc181801f00fe03ac33780e3161201e458340e382321cc4071871d0e5a1c9404e851f15cd03ae39c874b0e261cd438386f9050a168c12e8106810704645408b0d16e62dd457480b101062ac206ac0d50e5d038e0698a3701a603b451640df91de1ce206ac7990ee202dc2c98b0a819706840c4408d82321d2439787850ec2023433740bf814e13fc27c875e8163100c0af838e814f1dac2b08786807f07e4107803e810f021c5bd8b7d06fe2aca043c0870d4e2ae2043c38106fa2e3a041c37f087901ee0c581b10232046c0368b4880f30dfc44b407786fe02fa037c18b000a10a41c1406387ca101418e405d836a07340c440098b261d6c381874a800b00140048910808f018c1fc80668013011c0f080b9000b011c00283a70232046c02e806f04a209540048077014e08445a94009808e01bc0f0875d04a209340028053074e01ec10882d7030e06dc1d381190236238c0eb81d90e9a1c043c7822500120d840ab8079077218c203dc06f04aa094402e81190236029c5a9406f80ba011c08c811b00f60a6c14f8215180a01ba03dc00500ba011c08c811b010e06b45a68017168e01ec1198177043211dc061407b8236017408c8005169a2aa42488087008e0e9c3a680b100f626e4108808307561e2203dc05d0232046c13d807a8163032c3ae82250232017408d8aa901be12443b68259138626fc0238753075e07045aa80a7048e2d4c05882110006028c056870e8197021c02383a70462004c0c440878eda001408c811b00ba270c4df804700a60e9c3ac8c0503060a040538b530422021c3a681bb0352191c22d83b901961d7413a82d703ae0764380878f00122f9a065c259039d021e023805d0236046460280a716a608440c183a703aa0b5c2488aa9030a01ee0cf872901a6291202ec0050362062c0238213041e0e9c12682d7000a02ec0d88c050ada1e543ac84df09b61dfc3c781df07f22382023c005074e04643b3804700f6301402e80bb028a062c0c3825111c60eac2b6823f0f121e54387852301362b9a02ec07b180a011c08c811b00ba13cc0c58b5304a2029a02ec04700ba01ec60281ef04a2021c053c51b023604645aa856d11ed021e3b3807b0eb20a1c02e875d043a011c00280530232046c5a9820d09e6194430a81a9169a06dc0df81bd002e1e3c3808b4706e22694274407b8ece01743ae821d008e001408c811b036206cc0d689bf138601ec0f78adf048a09540658181169a2d543a9801704c22d1c21f8b53041a26943258b4f095e13940e1878f01c61c0203dc119023613cc27a80ff00df2d4c47b8b5480bb011c3b380050232046c03d81b1137e270c037876d04fe2d34043823900ba1d32043c07b000a0e9c15389b880bb046408d80050362270c0f8823b03f61c3c5a88aa906fe225c1ba825f0cfe041c2f68701012a01743a180b7092101be00283a7049a095406580770302086c11d81fb04721d4c387874d014e070432584af04d2099c3c9806f0e5101ee023800500f608e41d3818b04a20c6203dc7670eb20a1c029811902361d340dd821f0352190c28c860302ae082c0a28087047601ea043c0030232046c056807b9552028c38740478ece001402983a70232046c02381fd03f208044dc8759180a0a1c03d81a90c86146430180870e9a087c0ab815904160834001848f0a3602b42a9870f0f22025c06a4087800a0e9c0fe81f9137204a40c3407b837606e43a681290ea5011e3b3800500a60e9c023807b04a2032c043870f01de190c07587591372060411f812c81d70e9c08d81a901d606dc16b40ef810e1c3c3b3807b019609543ae821d0236180c106851b01de090c0bc879101ab1d0c28f80d50f2903be03d80870e1e094402383a705ae0654096816d0159021e3b3807b019609443ae821d008e001402983a70236043404389b905ae1d640db819503521d4c096845b04c2077425785a90f1d021e3b3807b01961d7410e800500a6046405386510c9a185432480eb0eb206043a9812d04c209040fa81f70f22021c27d872906161e4a075c2cb023606a40dd81bf037a1d343c7870102e2038e1b884e881970954128828b05121e543a184350b31029e128811b02f2082c3a1809b020210bc3c4407b808e1d743b38005074e046c0f7803f08da13cc0c5892b026626e40d980e3047e090407f87290e1e) (ReplayFast.packedGroup 6 0x68c026418f80f60d420bdc01902f5054e23e84708033063c23581170222054c23082d1003213a4470845d059a04544bc897302ee006c180819d0662133a0c7c01902a6045c08888e108ba0b3423082d1022a25e40bb801b060212145f740198032054c27a8117022a1f44238401982a611bc08b81150036127c00c4185811a08da0a9c1531259028616e80a082a7265c08b811111c2274412a8c05000e06944c389e505ba023431381390c8a054c0a789ed13d224844e24183800e113c22b83e282ff0094046417b84aa2f7a0bcc255000d05d61a284b5082505c64d6816f92f6034c4a7416985ba05a20b6c47d09a505a60ac837682cb0cc4114415f89121a3a0adc4b5020d03de28e80f682b3000434340f38002079205ac2db13c101ee191819d031a01ec0ac82d1059a05d400b82d90226045449889c9130227544ce89b50146053c34887c30f76186c05a80f282b3005c16c818d022e0444089811511c224c44e4898112d626744da80a3024200a40768669023e25643dc407b802e01ec4e4411b85b20e0408d403f85b2045c08a80a901f60bd45e9866b00410016002803e82af00141e44093800a024a0a5c005073105260028390814300140504141800a0f2a09fc00502f502be00280ae8267001420c412d800a0aba095c00505ed04a600283b4824f00141564121800a0e2208fc0051795046e0028bf4823300141174071800a01c2087c00502fd043600285c28213001433a4107800a22aa081c005024103fe00285bc81fb00142db40fb800a16ca07cc00517a103d60028bf681df00141d140eb800a2f52074c0050ef1038e00286a081bf001423440d5800a1a7a000c0050001032e0028126818b001437140bf92ca265c05cc005052d00ee002803a8163001416940a9800a047a046c0050b810216002841e80ff0f3c122800680f7045c08a831080f3058c0fc873c80ef076c042407588f2231a037c3bf081a118a036c2790a99018e02e8b2906ae2e9a02ec05d176e0f74595405d87b20f5c599404388d6132a020c5d90bdd00fe16e85c0803f0dfc4628bd68023162c4e38577084e100c1f14009801200441ec83db174100465d183dd173d00265938b1f07ae2c72002c00500120954008816b007e01b400f403f80120ebc27a8005079e09540a0857a802301dc0048005079e095427a857d074e004401f81ef053e06244a0818a807f00246028011001200141e7825509ea15f41d382a300b90046008800905760b2c4c4401f8232046c2488b4b07b22d32008c077001213d400283cf04aa15ec2be83a7023224a400881af03560b5c01f820f00f207bc199823b075e259c49f88a71216111c2248321034613241c782f3003e2c1c00b8b00803f001408c801f16da01d45ac401f82320f645718a4916b60c943844011980a002600281190022002400f8b0d160e0f5c582401f96de0f741ed8b6c8013018c00283cf06420c7c4e5808b001206c41a5826f030e007c08088e0803f0e9c02181d713ce0b5c1078704801300141e7832100c6022c02089050916122400f89cb002204641a9844908660024037855704862d8c08c807b15d20f6c569407b82320c243388b688013018c00283cf064201044e583530866022c482848b002204641078143025600245b44077849a032a037c11900dd010600283cf003e018c04589cb063e0c841d3807f031606240b580770992072c158890500f601041a98449071e0e342778c3e80ff00141e7801f00c6022c1908011074e046412681eb029609940a48905035603f403d82d7048201be0378b0307b62d8a03bc005079e007c031808b063e0c8400883a70232062c0c4816b01d213240e580fd120a023403d80410a2a01fc5bb8b0d16e62dd4558867100ed010605484490082155434b82410291010627782b50d8e07ba00fc063011600141e7831f064200441d3842b003e040405c80b1031606240b580e90992072c482808d00820f0c1d484f3042e07ba020c1190a2a01fc5868b7316ea0104558407f8a2a046406f80bf00fd02e624583aa816300141e7832100c607ac21582650153272c1a9406f82322ddc5868ae9150203b4037408b84a223a2037c7370e8e147c3a540638022001408c811b09222d541ed8b4c807f022c01f401180220e9c0378911049a094416b80e100c6153410080b880c700141e7811b08220c7c031406f833a01541d38951030e074c35c82d680c7018c5c88b1507ba2e22031c06307b60f5c589406385d22c6200fc2b105f50016037801f04aa001403180a7880e0f92031c0a7000a007c12a806f00c62424202831b07cd018e037801f04aa00140318072814f10e400f8005115a007c128824d074e02a40d888e1014e083c09582d703b627ba053c0a911c211341b481b1003e094412683a7028a076c16b81870e0a029a054c01f00de095400283e508a610141a9831d00e5002608c80a914d6002457440a982322c0c5b581ed14f5029e36d89e680df01bc008801f00de094412683a705ae065448681e70259022e128824d074e038416b820f04a209341d380e105ae058c0fc808b08d604ca045c24d074e02a2037c0050846109c21c806f00f713cc10b848b0a9101be002842908721094213801f04aa113408c806f14fa2c1c5b88b7303da2b8a037c11916d200142118425084e))) (q (q (ReplayFast.packedGroup 6 0xde16d82dd006e2e9a03dc2db05ba2e9a01bc2d905ba0cc45ca4033811600f200ac015006600d43a840158e4200dc38c400785ba2cac16d82dd174e0b645ca833102ca0c7403d80f1074a022456183f114ae034c2798165074a0b745b182db174e0b645ca833108fa11c44d2848b17622e040a88717002a036c0ac8169000e0bca005c00b05d505a619d82fd045105961e083bf02e6058616c82dd172904461d081f306fe1a34349403f866a0cb401f401b85b2006c170404b8662012c4f182f3182604441c7405385620f1401f4013835a06cc0098052829b12dc07741478c36189c13540c5852a0312096c34b007d049e00b8b62817b00b409340b58dde198c3494065805a0b6c0c24021804204b2007c47d001d014e05a8188801f02f4007817102c2014c0b7800f163600a4577816505ba11ac08d8b9300ca02540b48057029a06940a38b78816702cc20b4053801e014c032c47f16ad014e0078b1b023a003c02980bd00ca0b74529802502c2003c149818516f105c623d8b9882df003c54241698002032c34383431132105a093c2db011a049a0b3c3d9082d02f60078b94812b07cc377861b0be61a141bf8417012a02f40024165801e2afa0b0c473001e2e5a008c011022901be014806e80b700ac02d40f389d603ca0acc47d17b9043e16d810e82ab121c16a414983a21f220a0c49b138104ee15182950aed04c62bd84270aed048e487859a822b04541d784ed08f6162c288823d024504a60ec84e8824709d40cb803d04a615dc0c582a3002501fe16e812880f701d4195832f00fe01ec190411b87b2042207fc1fb03fe00f2037c1a700dd012e198847d182a0592018c04b006222342cf4019864600b400c4027804e03fa08bcbd70a0a17d4362411589da11ec1ea411385ba03a2088c0f101320d24250404b86fe07cc44b404980920a74025405f86d2017a082c017143101e6107807880b712d402d40fb8966037a079c487044d039e1ec8375005a0b740ac40cf867a0b0202fc05f05f102265f586c9084a0ce40b2847d0112078c1e28c13007d033625b83dd01fd02e615280b8819300b40128a30818b09cc01e40bf84a600f205cc435020102d6136829500790136250847d13c601340b240b186d201da028c05111620b8a056c23b015901be32280ed0c45001e003806e815f001c0aa40a9800e058204cc007070d025e003892680ff001c448407b800e039a03ac0070cbd004e0038012809b001c1a7403f800e118a01ec00705ad0086015800080372f3c074401987b203fa003c997000e006400d89ed135a278403189e5005a06a200dc019089e006c22b83e513c500664d680190036044c08b803f020a265c088896501da00840b78714804300fc00d8113022e0414010803c807f006c01f833d131d00fe0bc80b5130e006401ec9ad02e200f44b2402180322612003c00702f6006c23e893e800f001c4d6801b022e044c01f8025004204144a74021848a25cc010403f93ca27c416e80c48077122c5fd4021816a0084058802d12d100864d8802b12b5006e01d89d700f6008423f81310042013401d8339129e26b401f89d70646053400d892d015e27a44be816700fe27b200dc9d7007601ec22e811708c2045403a8301003500864d6803f059a0b444e28099004225f404b8176804302a401f89ad0132275c01d8323022e0454010892d015e25f44f440a9807e275c01d8323032902664eb804d00760ce41918117022a27b404c814d012e2744054814f118624b204cc9d7129e01fc04bc04d0076275c03d82d9089e045c08884610312238412280bf06a6226203fc99713a20504104813a807f26b4026803f12ed0136230845700760d040c789d6807f0ce401dc03b13ad00f64cb80f50bce00f201dc04d0076113c230831d00320d4a01dc117022600ec067803b00fe00fc19289b080ff009c4d8403f809a00ec16c80010cee05e44d883cf096a0c5a01dc2d9009a265c166811102260afc08a80b9004a03e43038019007e0c9401d807f12aa034c08d87e50f7e25b404c80970ca6209440583ad037101fe4cb80ed01e606740d0403f804a265c4bf896901a600f607680c900fe066201dc2d9004a03ec2eb81490cd200ec4aa82e501a60aa401e818d019900ee012899705b2044408980ed01e61f9401d80d3124600fc4ba40f3822e044408980f30fca00cc3d340f3822e04440898039006e1e72066c47b024502e60268019019a265c16c898f127602e41e78178819b09140c1404d822e044c066804d129d033e0268942819b06dc0668027004a26c2066c1b7033e0b6406689b113760c9425b80f307ae26d2066c1b70336067c088844f08ae0f9c16c8997022a03340b481bb13fe0f6406741bb896e06ea0b4c19b033e06dc227845707ce03344fc89f5132e044408a83db019f05a443880990f9903364cb82d9022e045419289f901f2181c4fa83db02d20334067803501321e6a0dcc541043102c64cb80b113ea06e44ff40b1932e02e405883d913f106ee1ee80f283730f7405c41b7935a067c16c802501f2181c18f802f03360f3c0b780cc833f277c4c7894d033e26ac01280c483530e840b441a1822e044408988490fb200d43d1419f85b2275a0cdc245000d066607689f301f1001e003844f08ae0f920c7c18f131d065617a80a8809b) (ReplayFast.packedGroup 6 0x3c063800f15e22fbc12a8c050742069401d401d811a051a000c0490042012400e8027000200b40228a8a8003012400e8027005a000433b817500ae0d140d3809315f9009e22a8029013d00760138049003a02ec01b814f151229a453683d900ea02cc54787cf151900de5448a05006e2a1200cc4b5003100de01b86a2804f012400e802d000219dc0ba80268177005c5448017004f2bcc0d38345012500765438029004e02ec00e40c785922eb200ec029011a03bc3138c071726288457882ff01da069c00e40bb802e2e9a04fc057175101be2768010803f07cc00f403989ea00e2024c04900de02ec583404980922cac037c06f013e02ec00b8b1a8097003c02540bb80de012405d809f16ad02ee0248126814f0e1420b409d811a189c04e409f810611ac0254005800a189c27a8255075e30140c681a5013b04f4103809d03dd01be09b806e80930124041409b97d60ce436483030db6068c2b980da80df13d404f40498176029c04d846b00de0094024406f8096294a024c0bb014e11ac02580c708d6029c0258487017611bc0248b9b00de0c7c57783cf0351031e0228b968177005c02440a788de04dc04fc255075e30140e681b505720aec37a813b03de162c102409d83e203f2024c0830092295c04e8025090e2ed46028af3034a0484322406f84aa0ebc60284c9133d0126041809d090e2ed419c831f056e0c741a1806f180a017c024406f95e601bc4548a88813b11145d8409b88d60faa02ec38101f1009e0a781210dc100265958b29096a0084004846b1666017400b813f16360de41798323004e0cf451f408188de050c0d780ff03dd01160468236804300245948021160611bc25a8255075e30140c68b11028607bc0f88044804300842228b0280770824322862508de2f9406e4021965a00242448b1100122ca4581803b0322121c5988b33165603c40108b1a8077121c5948b31096a02d45e2829915ad008607b816f1419002600480210057003c01d4021810200845948b3100ba2cac539802b03522b5a040c35d0011008608680210102002459480bb000e29c2040cb2b16522c6c04080f1166502065988b29096a2b5c1d0813302ae0de408a8b2e80130024588407b83e603f2039cbc50215002603d800909e6054a004c09f01022cac039807b165200845808009164e2c8425b80e317ca02d45e284f315aa117c3688207013602741cb85490a8e02e406387c6813f0204595807b1652027c0048b27096e03540538b2281ab035459340a780e22a7a04fc081165601ec59480a7013e2ca41eb84b701961a144d9812a814f029c06ac4b70196035434286dd027e1b441bc839702ba03cc2bf859105d904ae0958aa2813f027c5a1412982a22cb2090c08d0c4d020603d8b2b0042020413184451641037e05a849901bd008600b8b2a800f001c01040fb800e03ea08fc00702fd015e003805680b3001c02c410f800e048207ec007023d03e600383f481eb001c07e40ef800e03e2075c00701e903a600380ee81c7001c07540df800e03a206ac00701c5032e00380de816b001c06a4001800e0002049c00701950116003804481032c040408093165102061bc837b022a2c2203dcb11000e2ca4087807b168a12dc58580b501022d040a68b3d02a204a20a6cb29166e05341eb814f01662a920a6ca110d460de40be407b800e043c5958159016a2ca40b0808100f6053430e85c7165a054435f816480f72cfc0a8807a82c32cac0ac810f016a2ca40b0816d166612dc1eb80f702e6283a07bc0f70d4505b6003814f02e2053430e816c82e701c45034171829e01ee5a1807b154d05be00380d5178a053c35f8ad682db2a843778b2e82cb2b6c56e834d1529058604080b482b3043c05a8b29161a2c1c1eb84b701022c240388a9c825303bc30e86ef1549045e00382ce821f02d4086c4f502a502d658d800701062cac59480b5014d03de1bc813e81e3001c05ac3d7096e03ac5f289b31541029e553837d01250236003808c813f0dec049c093021e021418a88c88107003c5f74081890222d203dc37f03e61bbc05a83b70c32148417740758742082404f85f70d7d004e009818a80730954008403786f2039a00ac10d000f01ec01c803705b20b742328b950102001c0ac84e3025a0c7403a80f1068622f45b18353058213840d88a230d561abc5c08bd30b8e09aa003c2dd165600dc16c8b9502c2005433c857f031a020452b80070106156c2c58bb3063a0c7c03a818101e2247c2b88b6300c22b0c069859f03e61ccc39086f70e2a1c9c30c811706b617a41fb83b101ee1402041c2d905ba2e5401b8083063d005616e816114ae029c00a867905ba0b645ca803702d9005601b8014814f02040b08037123e0c72040c18705b20b745ca803701020b0401c875502c2295c05386fd006a1c6c13d830713c5029e05389e6810300dc01c875505ba058452b82d9172a11f40948159099e0c7433c871b006a1bf40eb836900960202094c88905ba0b645ca812d007204a43a7416185b20b740448b9481b7134c06d84d0825b0d9c25040db88e622f2053c3690639014e1a4812c80730b7416d8ba700a605840ac82db05ba2e9c01b8161034a0c7c0c580f10ae6029a00ac0150dfe1bdc01c86fa80a7058401b822905b60b745d3803702c2078c1b680f100a5)) (q (ReplayFast.packedGroup 6 0x12c00e8bd300e62e5a00fc01f0116009c0578029006600e400a803b03e618740058125009e04a2019c017006500a600b80290067007c55f4029802e007c013837f12fa02bc01f803d07422f945928b5f129200045d24027800e007c00b8b78803f01640148035006e00cc0038b8300a602bc0138b7f169e007c5284033806a001c5c1803706fe001c007803301862e1201bc007156900d602c800f0032015c02980af00b2003c01c800117560dfc04a814f006a03e4514803714c10186050801480af016402980270192002a013c2ab004d00a602c8029001e001c00c805316fd00a60018056800f00a4003405980a60156057800880a30c8c1928b7f0b16163403b404d81f62e42001c00301bd012e00181128087000c02c40418006199201fc003020500f600180e28077000c0744035800601c2019c003026500c6012800a8043000c09a401b8006006a00ec0030169005600180ca801b000c08b400b802a000e25a80af001a00740058003000e0084041809b09ea095447983af180a0fc402981970062243c05c8035007a06d4034857b02460f7c10881550a7614b406c803f03de064c05683cc804302bc003801d09490036010800d003a00a40324021801a00740038064801b0084003800d004302bc00e8aed00162adc0518b4b05562934594809301a6177c047809103e601b200ec0af0072000401080af0039008625a802080470de408a808680430004010401d8046129400e84b31665007621d801d0046017c01284b314bd007600e800a8053038402a80790065008e00380e1033a11fc0c381890f16008c0628163025e080c026402388fe067445d8908801702bc00584b3176e00ec2598023008200a4025814b0085012e01d84b300a6002c5ce4041896601040058a90804712cc025800b00a201840118a4280c3002c02083b280a300ec003805e809700ec029803b00162a9c593814b1671010e0058aca808300ec00584b30096027a01dc00b096a00862598bae8017002c003800b001b01e407080208017003400580af0091002e006809b01ae002c029825509ea30141d7803b007200c41d7818d180a073427a808304aa014c479809b121e00f40da803500f604c41ef8305007e0acc06c853b0a7a14b422c80ab010e064c0f7889d079a07c402182f5064601445258b0f00822aca01ac4c90ae20c7a018c09b0aee15f42c584c9097e0f840438193063a018448f803509aa20bc43d88eb11ae00c43d8403591da20cc3d9887d11b200c601a80b71479002e00680d71426041450b833108fa278c50c82b7079e002c12a80750061008604b824f017d0036057800d096a001c5a5825505560ebc0108ab7149a01bc5c4818d1716167c0f9837f018101ee1908579121e10c203bc347063d01b61bc81151715017e36d808106722fac364840711ce027403e805e806328240188a1a80170cc423e8459025a002c24e838e80d70f4c35b4057815e00e2020cbc900822f5a027c37f014d013626684e906d6114c0368908808f0b9c52c4037819e02a2015cb4d000f011c003402788fa0cf418181a305e6013c269840f04e21532003c03900562a240158007004e00a45954027804e2eda003c02b000e0b7c01b83af15860634595802900f500de058808a8057005c003c007150a00ac5478a8914e629b4029806b150d001e02b8037000e12cc02680e8800f001c5d74057806e014c5ce84b301d2043c58d404d821e002201bc04d00ae00dc27a815e80af013402b803797262e541a284b5172600dc010405780ee120402b8bee80ef01dc04c80b280ef043424580770176008203bc0210052043c00a867700ee05d45d48bad02222b02059c0b301d102ee08d8af08167043c010404d809a1224041404d816602c402640b380a62e5a058c08300af095402b8c04809b020c026848b157e2bbc0458b9502222e6a054c169067a068c44e84ce814f17cc34280a6813f2edc00b8b9c8117022c5d94099896a2e9a045c017173101fe54480171509007e1ec801e80ef12d45d5403b8cf2034401d857a80230694008407589da04542c581310131011e0d8808b0316061c023826f03d6075c01e81450e0a1b6c0d88047016201dc04f844c80d3112c1a5806880b708241d0836f0836149201cc03900b600345a4405b80ea2d8401c8b6304aa05ac5818ae114f60f64076839f00b500e65b5807f00722c0a04fc44b020102760d183390db605244734093804a03aa040c6c90db60ce40d180da80e30f6c038407f96c201d65b18053002e2d5a029c04b009900fe029803f063901ae1ec84b500fd019e2028409086d019625a84b31719015e0d5808080170cac005403b88120392000c11d000100c61bf8030807300b4013c08d01f500460358066801b0004006804916c100360008aad001a0124010800100920464343816700722d9a006c00116c50016051800c80030124010803b000a009c0008011088a2ef45678c0514c600b41d781a5011a063430d86270b3e19145df80a9178100460248021000a009c012808d0c36111427a8acf04aa0ebc0c6859f00222efa01dc005004e012457e8ad900ca2bea002c03b0092008401680048077111401380491751009e013804909ea095460283af004206940c6802d013900de1ec802d020d0066073837900320bca013c049174e) (q (ReplayFast.packedGroup 4 0xc8c057804900ee0c7c16f80150016003402180251446295c033807e800b000c0048005001a288a002c001000602bc024801100ee0ac418f840708a60c74212800f003600bc00284ef0a2e26dc009835280370024001845105be005400d804305ea01fc0528a568023000400a80090672002c003c02514ad001600a800b0082009403540038002001c02f800700122ae4057802b000200540078a4f004a014c5bd800300ba0c8c5c7831d09de0b1c02884d3099606340cb80fd0282144a001c00700120054527800100a62dec08f8025010a008c0264001815e001c0008009170100060048039174e00540168009000603d42e9808d0c4e00045618063144604240ad814f000a2a241a180110271000e00a802d000600240008bb7019a0c8c16080211729000e004801d00062ef200ec015005a00240228bb0802b2cac004c015015e005c00e8007161e014c004401d802a005c00380bd16fe014c5bc401383ce004a00ac0af0072009c00e801f09de00540448029134a00c4023803a8053007400a8089004e0184005802514b9005600f80290f9e009c00e800f003200540508bac8053000c013801d001e00645d44027815e0024029801d802e2c6c0138017003a016c5cd4027815e00e400e8017000201845d2401d802e02bc01c801f0f9e) (ReplayFast.packedGroup 1 0x2000c00b8aef00a601540018001001e0064578400395e6000605780390006000400a8009172a002c0448006800700240008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20191 : (runProg 6 (evenMask 217) (s20191,get4 s20191 0) p20191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h35 h50 h51 h55 h57 h69 h73 h74 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s20191 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5104,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u89 Z1342 89),Z6664,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u48 Z2364 48),Z3436⟩,⟨⟨Z403,Z5303,Z403,Z403⟩,⟨(R u32 Z1574 32),Z7094,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2556 113),Z3701⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5841,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R Z1865 u99 99),(R Z7401 u77 77),(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R (R Z2968 u50 50) u57 57),Z4029⟩,⟨⟨(R u85 Z1070 85),(R (R Z6206 u74 74) u105 105),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2156,(R (R (R Z7598 u35 35) u99 99) u105 105),Z2156,Z2156⟩,(R Z3179 u54 54),Z4649⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5147,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1419 32),(R (R Z6848 u35 35) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2411 48),Z3500⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5561,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R (R (R Z7193 u35 35) u74 74) u77 77) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2670,Z3769⟩,⟨⟨(R Z905 u50 50),Z5958,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7447 u77 77),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z3009,Z4155⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R Z6288 u75 75),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2205,Z7747,Z2205,Z2205⟩,Z3264,Z4763⟩⟩,⟨⟨⟨Z288,Z5192,Z288,Z288⟩,⟨(R u96 Z1457 96),(R Z6943 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2466 48),Z3538⟩,⟨⟨Z632,Z5671,Z632,Z632⟩,⟨(R u96 Z1647 96),(R (R (R Z7257 u35 35) u74 74) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 Z2776 118),Z3847⟩,⟨⟨Z971,(R Z6038 u75 75),Z971,Z971⟩,⟨Z1972,(R Z7486 u77 77),Z1972,Z1972⟩,Z3045,Z4229⟩,⟨⟨(R u32 Z1212 32),Z6350,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2273 112),(R Z7821 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3325,Z4916⟩⟩,⟨⟨⟨Z346,Z5261,Z346,Z346⟩,⟨(R u32 Z1530 32),Z7015,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2485 112),Z3619⟩,⟨⟨Z697,Z5746,Z697,Z697⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R Z7311 u35 35) u75 75) u99 99),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u55 (R Z2810 u51 51) 55),Z3874⟩,⟨⟨Z1016,Z6115,Z1016,Z1016⟩,⟨(R u48 Z2050 48),(R (R Z7531 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3109,Z4461⟩,⟨⟨(R u89 Z1281 89),(R (R Z6570 u35 35) u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2335,Z3392,Z5062⟩⟩⟩,⟨⟨⟨⟨Z160,Z5127,Z160,Z160⟩,⟨Z1380,(R Z6751 u74 74),Z1380,Z1380⟩,(R u112 Z2378 112),Z3446⟩,⟨⟨Z472,Z5309,Z472,Z472⟩,⟨(R u32 Z1578 32),(R (R (R Z7138 u35 35) u99 99) u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2605 113),Z3708⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5856,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1869 u99 99),(R Z7408 u77 77),(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2984,Z4085⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z6228 u74 74),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2179,(R Z7605 u105 105),Z2179,Z2179⟩,(R Z3184 u54 54),Z4673⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5167,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1426 32),Z6862,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2431 112),Z3506⟩,⟨⟨Z591,Z5576,Z591,Z591⟩,⟨(R u32 Z1628 32),(R Z7202 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2674,Z3799⟩,⟨⟨Z920,(R Z5970 u77 77),Z920,Z920⟩,⟨(R Z1950 u54 54),(R (R (R Z7453 u35 35) u77 77) u99 99),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3028,Z4169⟩,⟨⟨(R Z1169 u21 21),(R Z6298 u77 77),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7770 u35 35) u99 99),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,(R u48 (R u32 Z3284 32) 48),Z4779⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5213,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1487 u21 21) u25 25),(R Z6952 u105 105),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,(R u112 Z2473 112),Z3564⟩,⟨⟨(R Z639 u9 9),Z5707,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1651 96),(R (R (R Z7263 u35 35) u74 74) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 Z2780 118),Z3855⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6048,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2007,(R (R Z7492 u35 35) u99 99),Z2007,Z2007⟩,Z3051,Z4245⟩,⟨⟨(R u32 Z1219 32),(R Z6374 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2286 112),Z3331,Z5001⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5265,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R (R (R Z7044 u35 35) u74 74) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3641⟩,⟨⟨(R Z721 u77 77),Z5788,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1750,(R Z7319 u75 75),Z1750,Z1750⟩,(R Z2891 u119 119),Z3878⟩,⟨⟨Z1023,Z6138,Z1023,Z1023⟩,⟨(R u112 Z2065 112),(R (R Z7537 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3121,Z4501⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),(R (R Z6578 u35 35) u99 99),(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,(R (R Z2346 u77 77) u105 105),Z3397,Z5066⟩⟩⟩,⟨⟨⟨⟨Z184,Z5138,Z184,Z184⟩,⟨(R u89 Z1390 89),(R Z6791 u77 77),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2388 112),Z3456⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5414,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z7144 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2645,Z3759⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5870,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1880,(R (R (R Z7414 u35 35) u77 77) u99 99),Z1880,Z1880⟩,Z2993,Z4113⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z6239 u75 75),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7617 u105 105),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3211,Z4697⟩⟩,⟨⟨⟨Z255,Z5176,Z255,Z255⟩,⟨(R u96 Z1440 96),(R Z6909 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2435 112),Z3514⟩,⟨⟨(R Z616 u75 75),Z5597,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1636 32),(R Z7214 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2680,Z3826⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z6002 u105 105),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u118 Z1956 118),(R (R (R Z7459 u35 35) u77 77) u99 99),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3032,Z4185⟩,⟨⟨(R u85 Z1186 85),(R Z6318 u77 77),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2243 48),(R (R (R Z7776 u35 35) u99 99) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3310 96) 112),Z4885⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5236,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6965,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,(R u112 Z2477 112),Z3577⟩,⟨⟨Z671,Z5727,Z671,Z671⟩,⟨(R u96 Z1655 96),(R Z7280 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u118 (R Z2784 u117 117) 118),Z3861⟩,⟨⟨Z993,Z6092,Z993,Z993⟩,⟨(R Z2027 u119 119),Z7498,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3080,Z4335⟩,⟨⟨(R u96 Z1235 96),(R (R Z6414 u35 35) u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2302,Z3339,Z5053⟩⟩,⟨⟨⟨Z366,Z5280,Z366,Z366⟩,⟨(R u96 Z1548 96),(R Z7072 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3660⟩,⟨⟨Z737,Z5815,Z737,Z737⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R (R Z7362 u35 35) u75 75) u99 99),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u113 Z2930 113),Z3886⟩,⟨⟨Z1030,(R (R Z6172 u74 74) u75 75),Z1030,Z1030⟩,⟨(R u112 Z2076 112),(R Z7550 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3134,Z4545⟩,⟨⟨Z1307,(R (R Z6598 u35 35) u99 99),Z1307,Z1307⟩,(R u48 Z2350 48),Z3417,Z5070⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5143,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1411 u75 75),(R Z6811 u105 105),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2403 48),Z3493⟩,⟨⟨Z519,Z5508,Z519,Z519⟩,⟨(R u96 Z1602 96),(R (R Z7175 u74 74) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2651 u50 50) u51 51),Z3763⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5879,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1897,(R Z7422 u77 77),Z1897,Z1897⟩,Z2998,Z4131⟩,⟨⟨(R u85 Z1126 85),(R (R (R Z6259 u35 35) u75 75) u99 99),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2192,(R (R Z7738 u35 35) u99 99),Z2192,Z2192⟩,(R Z3259 u119 119),Z4729⟩⟩,⟨⟨⟨Z267,Z5184,Z267,Z267⟩,⟨(R u96 Z1450 96),(R (R (R Z6923 u35 35) u75 75) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2457 48),Z3531⟩,⟨⟨Z622,Z5642,Z622,Z622⟩,⟨(R u96 Z1643 96),(R (R Z7220 u74 74) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 Z2771 118),Z3830⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6026,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u118 Z1960 118),(R (R Z7473 u77 77) u105 105),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3041,Z4209⟩,⟨⟨(R u32 Z1203 32),(R Z6340 u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2259 48),(R (R Z7784 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3320,Z4904⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5253,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1520 32),(R (R Z7003 u35 35) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2481 112),Z3615⟩,⟨⟨Z679,Z5737,Z679,Z679⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u55 Z2795 55),Z3866⟩,⟨⟨Z1011,(R Z6106 u75 75),Z1011,Z1011⟩,⟨(R u48 Z2044 48),Z7523,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3104,Z4401⟩,⟨⟨(R u96 Z1242 96),(R Z6542 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2313,Z3375,Z5058⟩⟩,⟨⟨⟨Z378,Z5293,Z378,Z378⟩,⟨(R u96 Z1558 96),Z7082,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2552 113),Z3672⟩,⟨⟨Z747,Z5827,Z747,Z747⟩,⟨(R Z1843 u35 35),(R (R (R Z7369 u35 35) u75 75) u99 99),(R Z1843 u35 35),(R Z1843 u35 35)⟩,Z2958,Z3981⟩,⟨⟨Z1038,(R Z6196 u74 74),Z1038,Z1038⟩,⟨Z2136,(R (R Z7588 u35 35) u99 99),Z2136,Z2136⟩,(R Z3155 u117 117),Z4617⟩,⟨⟨(R u89 Z1335 89),Z6626,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u48 Z2360 48),Z3428,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5110,Z141,Z141⟩,⟨Z1348,Z6710,Z1348,Z1348⟩,(R u112 Z2375 112),Z3437⟩,⟨⟨Z404,Z5304,Z404,Z404⟩,⟨(R u32 Z1575 32),(R (R Z7098 u35 35) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2557 113),Z3703⟩,⟨⟨(R Z774 u77 77),Z5842,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1866 u99 99),(R (R (R Z7402 u35 35) u77 77) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R (R Z2970 u50 50) u57 57),Z4045⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z6208 u74 74) u105 105),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2159,(R (R Z7602 u35 35) u99 99),Z2159,Z2159⟩,(R Z3180 u54 54),Z4653⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5152,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1420 32),(R (R (R Z6849 u35 35) u99 99) u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2428 112),Z3501⟩,⟨⟨Z567,Z5564,Z567,Z567⟩,⟨(R u96 Z1607 96),(R (R Z7199 u74 74) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2671,Z3771⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z5962 u74 74),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1924,(R Z7450 u77 77),Z1924,Z1924⟩,Z3018,Z4161⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R Z6290 u75 75),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2208,(R Z7753 u105 105),Z2208,Z2208⟩,(R u48 (R u32 Z3274 32) 48),Z4769⟩⟩,⟨⟨⟨Z289,Z5197,Z289,Z289⟩,⟨(R u96 Z1458 96),(R Z6945 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2468 48),Z3539⟩,⟨⟨Z633,Z5692,Z633,Z633⟩,⟨(R u96 Z1648 96),(R (R (R (R Z7258 u35 35) u74 74) u99 99) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 Z2777 118),Z3848⟩,⟨⟨Z980,(R Z6042 u77 77),Z980,Z980⟩,⟨Z1977,(R Z7487 u77 77),Z1977,Z1977⟩,Z3046,Z4233⟩,⟨⟨(R u32 Z1215 32),Z6351,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2274 112),Z3326,Z4921⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5262,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),(R Z7016 u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2487 112),Z3620⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5749,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7313 u75 75) u105 105),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,Z2840,Z3875⟩,⟨⟨Z1017,Z6119,Z1017,Z1017⟩,⟨(R u112 Z2058 112),(R (R (R Z7532 u35 35) u99 99) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3114,Z4477⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z6572 u35 35) u99 99),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R (R Z2343 u77 77) u105 105),Z3393,Z5063⟩⟩⟩,⟨⟨⟨⟨Z161,Z5129,Z161,Z161⟩,⟨(R Z1381 u25 25),(R (R (R Z6755 u35 35) u74 74) u99 99),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u112 Z2385 112),Z3452⟩,⟨⟨Z475,Z5312,Z475,Z475⟩,⟨(R u32 Z1579 32),(R (R Z7139 u35 35) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2616 113),Z3715⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5859,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1870,(R Z7409 u77 77),Z1870,Z1870⟩,Z2985,Z4093⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6230 u74 74),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z2183 u105 105),Z7609,(R Z2183 u105 105),(R Z2183 u105 105)⟩,(R u118 Z3189 118),Z4681⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5172,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1430 32),(R Z6886 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2432 112),Z3508⟩,⟨⟨Z611,Z5585,Z611,Z611⟩,⟨(R u32 Z1629 32),(R Z7205 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2675,Z3818⟩,⟨⟨Z927,Z5974,Z927,Z927⟩,⟨Z1951,(R (R (R (R Z7454 u35 35) u77 77) u99 99) u105 105),Z1951,Z1951⟩,Z3029,Z4171⟩,⟨⟨(R u85 Z1175 85),(R Z6310 u77 77),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2239 u75 75) u99 99) u105 105),(R (R Z7773 u35 35) u99 99),(R (R (R Z2239 u75 75) u99 99) u105 105),(R (R (R Z2239 u75 75) u99 99) u105 105)⟩,(R u112 (R u96 Z3300 96) 112),Z4831⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5217,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1488 u21 21) u25 25),Z6961,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,(R u112 Z2474 112),Z3572⟩,⟨⟨(R Z640 u9 9),Z5712,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1652 96),(R (R (R Z7264 u35 35) u74 74) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u118 (R Z2781 u117 117) 118),Z3856⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6050,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2018,Z7493,Z2018,Z2018⟩,Z3054,Z4249⟩,⟨⟨(R u32 Z1221 32),Z6380,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2287 112),Z3333,Z5007⟩⟩,⟨⟨⟨Z353,Z5266,Z353,Z353⟩,⟨(R u32 Z1535 32),(R Z7054 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2506 113),Z3654⟩,⟨⟨(R Z723 u74 74),Z5798,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1759 u97 97),(R (R (R Z7323 u35 35) u75 75) u99 99),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2921 113),Z3879⟩,⟨⟨Z1025,(R Z6142 u105 105),Z1025,Z1025⟩,⟨(R u112 Z2070 112),(R (R Z7538 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3126 u57 57),Z4525⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R (R Z6580 u35 35) u99 99),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R (R Z2347 u77 77) u105 105),Z3399,Z5067⟩⟩⟩,⟨⟨⟨⟨Z185,Z5139,Z185,Z185⟩,⟨(R u89 Z1397 89),Z6793,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2389 112),Z3460⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5417,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),Z7146,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2646,Z3760⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5871,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1881,(R Z7415 u77 77),Z1881,Z1881⟩,Z2994,Z4121⟩,⟨⟨(R Z1121 u54 54),(R Z6242 u75 75),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R Z7733 u35 35) u99 99),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,(R u55 Z3222 55),Z4701⟩⟩,⟨⟨⟨Z261,Z5177,Z261,Z261⟩,⟨(R u96 Z1444 96),(R (R Z6910 u74 74) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2436 112),Z3515⟩,⟨⟨(R Z617 u74 74),Z5603,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1638 32),(R Z7217 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u55 (R u49 Z2692 49) 55),Z3827⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6008,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1957,(R (R (R Z7460 u35 35) u77 77) u99 99),Z1957,Z1957⟩,Z3034,Z4187⟩,⟨⟨(R u85 Z1188 85),(R Z6320 u77 77),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2249 48),(R (R (R Z7779 u35 35) u99 99) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3317,Z4888⟩⟩,⟨⟨⟨Z300,Z5240,Z300,Z300⟩,⟨(R u85 Z1507 85),(R (R Z6992 u35 35) u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2478 112),Z3591⟩,⟨⟨Z676,Z5732,Z676,Z676⟩,⟨(R u96 Z1656 96),(R (R Z7293 u75 75) u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 (R Z2785 u117 117) 118),Z3862⟩,⟨⟨Z999,Z6098,Z999,Z999⟩,⟨(R (R Z2028 u99 99) u119 119),Z7499,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z3100,Z4349⟩,⟨⟨(R u96 Z1236 96),(R (R Z6416 u35 35) u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2305,Z3352,Z5055⟩⟩,⟨⟨⟨Z372,Z5286,Z372,Z372⟩,⟨(R u96 Z1549 96),(R (R (R Z7073 u35 35) u77 77) u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u118 (R u113 Z2549 113) 118),Z3663⟩,⟨⟨Z738,Z5816,Z738,Z738⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R (R (R Z7363 u35 35) u75 75) u99 99) u105 105),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u113 (R u89 Z2934 89) 113),Z3973⟩,⟨⟨Z1031,(R (R Z6174 u74 74) u77 77),Z1031,Z1031⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7551 u105 105),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3141,Z4549⟩,⟨⟨Z1327,(R (R Z6600 u35 35) u99 99),Z1327,Z1327⟩,(R u48 Z2351 48),Z3418,Z5071⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5144,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1413,Z6815,Z1413,Z1413⟩,(R u48 Z2404 48),Z3495⟩,⟨⟨Z522,Z5526,Z522,Z522⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7179 u35 35) u74 74) u75 75) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2659,Z3764⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5943,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1899,(R (R (R Z7444 u35 35) u77 77) u99 99),Z1899,Z1899⟩,Z2999,Z4135⟩,⟨⟨(R u85 Z1127 85),(R (R (R Z6260 u35 35) u75 75) u99 99),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2193,(R (R Z7739 u35 35) u99 99),Z2193,Z2193⟩,Z3260,Z4746⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5185,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1451 96),(R Z6932 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2461 48),Z3533⟩,⟨⟨Z626,Z5649,Z626,Z626⟩,⟨(R u96 Z1644 96),(R Z7224 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 Z2773 118),Z3831⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6030,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u118 Z1962 118),(R Z7476 u77 77),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3042,Z4211⟩,⟨⟨(R u32 Z1206 32),(R Z6346 u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2260 48),(R (R Z7796 u35 35) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3321,Z4905⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5258,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1521 32),(R (R Z7006 u35 35) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2482 112),Z3616⟩,⟨⟨Z680,Z5743,Z680,Z680⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7301 u75 75) u77 77),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u55 Z2796 55),Z3868⟩,⟨⟨Z1012,(R Z6110 u77 77),Z1012,Z1012⟩,⟨(R u48 Z2045 48),(R Z7524 u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3105,Z4417⟩,⟨⟨(R u96 Z1244 96),Z6548,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2314,Z3380,Z5059⟩⟩,⟨⟨⟨Z379,Z5294,Z379,Z379⟩,⟨(R u96 Z1559 96),(R (R Z7086 u35 35) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u118 (R u113 Z2553 113) 118),Z3675⟩,⟨⟨Z749,Z5828,Z749,Z749⟩,⟨Z1844,(R (R Z7370 u75 75) u105 105),Z1844,Z1844⟩,Z2959,Z3991⟩,⟨⟨Z1039,(R (R (R Z6198 u35 35) u74 74) u99 99),Z1039,Z1039⟩,⟨Z2144,(R Z7590 u105 105),Z2144,Z2144⟩,(R Z3156 u117 117),Z4619⟩,⟨⟨(R u89 Z1337 89),(R Z6632 u105 105),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u48 Z2361 48),Z3432,Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5116,Z158,Z158⟩,⟨(R Z1359 u74 74),(R (R Z6739 u35 35) u99 99),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2376 112),Z3439⟩,⟨⟨Z405,Z5305,Z405,Z405⟩,⟨(R u32 Z1576 32),(R (R Z7128 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2558 113),Z3704⟩,⟨⟨(R Z775 u75 75),Z5849,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1867 u99 99),(R Z7403 u77 77),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R (R Z2971 u50 50) u57 57),Z4049⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R Z6212 u74 74),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z2162,(R (R Z7603 u35 35) u99 99),Z2162,Z2162⟩,Z3181,Z4665⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5159,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1424 32),(R (R Z6853 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2429 112),Z3503⟩,⟨⟨Z588,Z5565,Z588,Z588⟩,⟨(R u96 Z1608 96),(R (R Z7200 u74 74) u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2672,Z3773⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z5964 u74 74),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1931,(R Z7451 u77 77),Z1931,Z1931⟩,(R (R Z3025 u51 51) u57 57),Z4165⟩,⟨⟨Z1148,(R Z6294 u77 77),Z1148,Z1148⟩,⟨(R (R Z2236 u99 99) u105 105),Z7768,(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩,(R u48 (R u32 Z3280 32) 48),Z4773⟩⟩,⟨⟨⟨Z293,Z5203,Z293,Z293⟩,⟨Z1466,Z6946,Z1466,Z1466⟩,(R u48 Z2471 48),Z3540⟩,⟨⟨Z634,Z5704,Z634,Z634⟩,⟨(R u96 Z1649 96),(R (R (R Z7259 u35 35) u74 74) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 Z2778 118),Z3849⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6044 u77 77),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u55 Z1993 55),(R Z7488 u77 77),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3047,Z4235⟩,⟨⟨(R u32 Z1216 32),(R (R Z6366 u35 35) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2279 112),Z3327,Z4926⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5263,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R Z7019 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u49 Z2500 49),Z3632⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5760,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z7317 u75 75),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u55 Z2847 55),Z3876⟩,⟨⟨Z1018,(R (R Z6134 u35 35) u99 99),Z1018,Z1018⟩,⟨(R u112 Z2061 112),(R (R Z7533 u35 35) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3115,Z4489⟩,⟨⟨(R u89 Z1284 89),(R (R (R Z6574 u35 35) u99 99) u105 105),(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R (R Z2344 u77 77) u105 105),Z3394,Z5064⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5133,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1382 u25 25),(R (R (R Z6784 u35 35) u77 77) u99 99),(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u112 Z2386 112),Z3454⟩,⟨⟨Z478,Z5362,Z478,Z478⟩,⟨(R u32 Z1580 32),(R (R Z7142 u35 35) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2626 u99 99) u119 119),Z3756⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5862,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R Z7410 u77 77),Z1871,Z1871⟩,Z2988,Z4097⟩,⟨⟨Z1095,(R (R Z6234 u75 75) u77 77),Z1095,Z1095⟩,⟨(R (R Z2184 u74 74) u105 105),Z7611,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R u118 Z3201 118),Z4689⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5173,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1431 32),Z6887,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2433 112),Z3510⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5586,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1632 32),(R (R (R Z7206 u35 35) u74 74) u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2676,Z3823⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z5994 u35 35) u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u118 Z1953 118),(R (R (R Z7455 u35 35) u77 77) u99 99),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3030,Z4177⟩,⟨⟨(R u85 Z1177 85),(R (R (R Z6314 u35 35) u77 77) u99 99),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z7774 u35 35) u99 99),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,(R u112 (R u96 Z3306 96) 112),Z4854⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5224,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z6963,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,(R u112 Z2475 112),Z3574⟩,⟨⟨(R Z643 u9 9),Z5720,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1653 96),(R Z7271 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u118 (R Z2782 u117 117) 118),Z3859⟩,⟨⟨Z989,Z6062,Z989,Z989⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7494 u105 105),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z3075,Z4293⟩,⟨⟨(R u96 Z1229 96),Z6390,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2292,Z3335,Z5024⟩⟩,⟨⟨⟨Z354,Z5267,Z354,Z354⟩,⟨(R u96 Z1546 96),(R (R (R Z7059 u35 35) u75 75) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2508 113),Z3656⟩,⟨⟨Z735,Z5801,Z735,Z735⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7324 u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u113 Z2924 113),Z3880⟩,⟨⟨Z1027,Z6158,Z1027,Z1027⟩,⟨(R u112 Z2073 112),(R Z7539 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3131 u57 57),Z4533⟩,⟨⟨(R u89 (R u73 Z1296 73) 89),(R (R Z6594 u35 35) u99 99),(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,Z2348,Z3412,Z5068⟩⟩⟩,⟨⟨⟨⟨Z186,Z5140,Z186,Z186⟩,⟨(R u89 Z1399 89),(R (R Z6797 u35 35) u99 99),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2390 112),Z3488⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5459,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2647,Z3761⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5872,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1891,(R (R Z7416 u77 77) u105 105),Z1891,Z1891⟩,Z2995,Z4123⟩,⟨⟨(R u85 Z1122 85),(R (R (R Z6257 u35 35) u75 75) u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2188 u74 74),(R (R (R Z7734 u35 35) u99 99) u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u55 Z3228 55),Z4705⟩⟩,⟨⟨⟨Z262,Z5178,Z262,Z262⟩,⟨(R u96 Z1445 96),(R Z6914 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2437 112),Z3527⟩,⟨⟨Z620,Z5624,Z620,Z620⟩,⟨(R u32 Z1640 32),(R (R (R Z7218 u35 35) u74 74) u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u55 (R u49 Z2693 49) 55),Z3828⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6018,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u118 Z1958 118),(R Z7467 u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3035,Z4189⟩,⟨⟨(R Z1199 u119 119),(R (R Z6322 u77 77) u105 105),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2254 48),(R (R (R Z7780 u35 35) u99 99) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3318,Z4900⟩⟩,⟨⟨⟨Z308,Z5242,Z308,Z308⟩,⟨(R u89 (R u85 Z1510 85) 89),(R (R Z7001 u35 35) u99 99),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,(R u112 Z2479 112),Z3613⟩,⟨⟨Z677,Z5733,Z677,Z677⟩,⟨(R u96 Z1657 96),(R (R Z7297 u75 75) u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u55 Z2789 55),Z3863⟩,⟨⟨Z1005,(R Z6102 u74 74),Z1005,Z1005⟩,⟨(R u48 Z2039 48),Z7500,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3101,Z4387⟩,⟨⟨(R u96 Z1238 96),(R Z6422 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2311,Z3359,Z5056⟩⟩,⟨⟨⟨Z374,Z5287,Z374,Z374⟩,⟨(R u96 Z1556 96),(R Z7079 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2550 113),Z3665⟩,⟨⟨Z739,Z5823,Z739,Z739⟩,⟨Z1818,(R (R (R Z7364 u35 35) u75 75) u99 99),Z1818,Z1818⟩,(R u113 (R u89 Z2937 89) 113),Z3977⟩,⟨⟨Z1036,(R Z6178 u74 74),Z1036,Z1036⟩,⟨(R (R Z2108 u9 9) u57 57),Z7565,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3147,Z4569⟩,⟨⟨(R Z1328 u25 25),(R Z6602 u105 105),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u48 Z2352 48),Z3420,Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5145,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),(R (R Z6839 u35 35) u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2405 48),Z3496⟩,⟨⟨Z531,Z5529,Z531,Z531⟩,⟨(R u96 Z1604 96),(R (R Z7188 u74 74) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2661,Z3765⟩,⟨⟨Z883,Z5951,Z883,Z883⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7445 u77 77),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z3005,Z4141⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R (R Z6266 u75 75) u105 105),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2201,(R (R Z7740 u35 35) u99 99),Z2201,Z2201⟩,(R Z3261 u119 119),Z4751⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5186,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1452 96),(R Z6933 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2462 48),Z3534⟩,⟨⟨Z627,Z5652,Z627,Z627⟩,⟨(R u96 Z1645 96),(R Z7225 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 Z2774 118),Z3832⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z6034 u74 74),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u118 Z1969 118),(R Z7477 u77 77),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3043,Z4217⟩,⟨⟨(R u32 Z1209 32),(R Z6348 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2261 48),(R Z7797 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3322,Z4910⟩⟩,⟨⟨⟨Z334,Z5259,Z334,Z334⟩,⟨(R u32 Z1522 32),(R (R Z7007 u35 35) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2483 112),Z3617⟩,⟨⟨Z694,Z5744,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7304 u75 75) u77 77),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u55 Z2797 55),Z3869⟩,⟨⟨Z1014,Z6113,Z1014,Z1014⟩,⟨(R u48 Z2047 48),Z7528,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3107,Z4449⟩,⟨⟨(R u96 Z1245 96),Z6560,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2315,Z3384,Z5060⟩⟩,⟨⟨⟨Z380,Z5297,Z380,Z380⟩,⟨(R u96 Z1561 96),(R Z7088 u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u118 (R u113 Z2554 113) 118),Z3677⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5831,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1857,(R (R Z7377 u75 75) u105 105),Z1857,Z1857⟩,Z2962,Z3995⟩,⟨⟨Z1040,(R (R (R Z6200 u35 35) u74 74) u99 99),Z1040,Z1040⟩,⟨Z2145,Z7594,Z2145,Z2145⟩,(R Z3157 u117 117),Z4625⟩,⟨⟨(R u89 Z1338 89),(R Z6644 u105 105),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2362 48),Z3433,Z5097⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5122,Z159,Z159⟩,⟨Z1360,(R (R Z6749 u74 74) u77 77),Z1360,Z1360⟩,(R u112 Z2377 112),Z3445⟩,⟨⟨Z471,Z5306,Z471,Z471⟩,⟨(R u32 Z1577 32),(R (R Z7137 u35 35) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2603 113),Z3706⟩,⟨⟨Z777,Z5852,Z777,Z777⟩,⟨(R Z1868 u99 99),(R (R Z7404 u77 77) u105 105),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2979,Z4053⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z6224 u74 74),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2176,(R (R Z7604 u35 35) u99 99),Z2176,Z2176⟩,(R Z3182 u54 54),Z4669⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5160,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1425 32),(R (R Z6854 u35 35) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2430 112),Z3505⟩,⟨⟨Z590,Z5574,Z590,Z590⟩,⟨(R u32 Z1627 32),(R (R Z7201 u74 74) u77 77),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2673,Z3774⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z5966 u75 75),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1948 u54 54),(R Z7452 u77 77),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3026,Z4167⟩,⟨⟨(R u55 Z1167 55),(R Z6295 u77 77),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R (R Z7769 u35 35) u99 99) u105 105),(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R (R Z2237 u75 75) u99 99) u105 105)⟩,(R u48 (R u32 Z3283 32) 48),Z4775⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5211,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1482,(R (R Z6950 u35 35) u99 99),Z1482,Z1482⟩,(R u112 Z2472 112),Z3542⟩,⟨⟨Z638,Z5706,Z638,Z638⟩,⟨(R u96 Z1650 96),(R (R (R Z7262 u35 35) u74 74) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 Z2779 118),Z3854⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6046,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u55 Z1997 55),Z7491,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z3049,Z4241⟩,⟨⟨(R u32 Z1218 32),(R (R Z6368 u35 35) u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2285 112),Z3328,Z4932⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5264,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1533 32),(R Z7039 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u49 Z2501 49),Z3639⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5785,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1749,(R Z7318 u75 75),Z1749,Z1749⟩,(R Z2866 u54 54),Z3877⟩,⟨⟨Z1019,(R (R Z6136 u35 35) u99 99),Z1019,Z1019⟩,⟨(R u112 Z2064 112),(R (R Z7536 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3120,Z4493⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R (R (R Z6576 u35 35) u99 99) u105 105),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,(R Z2345 u77 77),Z3395,Z5065⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5137,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 Z1388 89),(R Z6790 u77 77),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2387 112),Z3455⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5368,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z7143 u35 35) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2628,Z3758⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5865,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1879,(R Z7413 u77 77),Z1879,Z1879⟩,Z2991,Z4101⟩,⟨⟨(R Z1116 u21 21),(R Z6238 u75 75),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7615 u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3207,Z4693⟩⟩,⟨⟨⟨Z247,Z5174,Z247,Z247⟩,⟨(R u32 Z1432 32),(R (R (R Z6908 u35 35) u74 74) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2434 112),Z3512⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5591,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u32 Z1633 32),(R Z7212 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2679,Z3825⟩,⟨⟨(R Z931 u81 81),(R (R Z5996 u35 35) u99 99),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1955,(R (R (R Z7458 u35 35) u77 77) u99 99),Z1955,Z1955⟩,Z3031,Z4181⟩,⟨⟨(R u85 Z1185 85),(R (R (R Z6316 u35 35) u77 77) u99 99),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R Z2241 u75 75) u99 99) u105 105),(R (R Z7775 u35 35) u99 99),(R (R (R Z2241 u75 75) u99 99) u105 105),(R (R (R Z2241 u75 75) u99 99) u105 105)⟩,(R u112 (R u96 Z3309 96) 112),Z4863⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5230,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1501 85),(R Z6964 u105 105),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2476 112),Z3575⟩,⟨⟨(R Z644 u9 9),Z5726,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1654 96),(R (R Z7272 u74 74) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u118 (R Z2783 u117 117) 118),Z3860⟩,⟨⟨Z992,(R (R Z6066 u35 35) u99 99),Z992,Z992⟩,⟨(R Z2025 u99 99),Z7495,(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3078,Z4315⟩,⟨⟨(R u96 Z1232 96),Z6392,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2295,Z3337,Z5046⟩⟩,⟨⟨⟨Z356,Z5272,Z356,Z356⟩,⟨(R u96 Z1547 96),(R Z7068 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2512 113),Z3658⟩,⟨⟨Z736,Z5813,Z736,Z736⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z7353 u35 35) u75 75) u99 99),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u113 (R u89 Z2928 89) 113),Z3881⟩,⟨⟨Z1029,(R (R Z6170 u74 74) u75 75),Z1029,Z1029⟩,⟨(R u112 Z2074 112),Z7545,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3132,Z4535⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R (R Z6596 u35 35) u99 99),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u48 Z2349 48),Z3415,Z5069⟩⟩⟩,⟨⟨⟨⟨Z187,Z5141,Z187,Z187⟩,⟨(R u89 Z1401 89),Z6808,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2402 48),Z3489⟩,⟨⟨Z518,Z5505,Z518,Z518⟩,⟨(R u96 Z1601 96),(R (R Z7174 u74 74) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2648,Z3762⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5875,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1896,(R Z7420 u77 77),Z1896,Z1896⟩,Z2997,Z4127⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R (R (R Z6258 u35 35) u75 75) u99 99),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z2189,(R (R Z7735 u35 35) u99 99),Z2189,Z2189⟩,Z3234,Z4725⟩⟩,⟨⟨⟨Z263,Z5183,Z263,Z263⟩,⟨(R u96 Z1446 96),(R Z6918 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2456 48),Z3528⟩,⟨⟨Z621,Z5634,Z621,Z621⟩,⟨(R u32 Z1642 32),(R Z7219 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2698 49),Z3829⟩,⟨⟨Z936,Z6022,Z936,Z936⟩,⟨Z1959,(R (R Z7472 u77 77) u105 105),Z1959,Z1959⟩,Z3037,Z4205⟩,⟨⟨Z1201,(R (R Z6324 u77 77) u105 105),Z1201,Z1201⟩,⟨(R u48 Z2255 48),(R (R (R Z7781 u35 35) u99 99) u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3319,Z4903⟩⟩,⟨⟨⟨Z309,Z5247,Z309,Z309⟩,⟨Z1519,(R (R (R Z7002 u35 35) u99 99) u105 105),Z1519,Z1519⟩,(R u112 Z2480 112),Z3614⟩,⟨⟨Z678,Z5734,Z678,Z678⟩,⟨(R u96 Z1658 96),(R (R (R (R Z7298 u35 35) u75 75) u77 77) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u55 Z2791 55),Z3864⟩,⟨⟨Z1010,(R Z6104 u74 74),Z1010,Z1010⟩,⟨(R u48 Z2041 48),(R (R Z7522 u35 35) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3103,Z4397⟩,⟨⟨(R u96 Z1241 96),(R (R Z6534 u35 35) u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2312,Z3372,Z5057⟩⟩,⟨⟨⟨Z377,Z5292,Z377,Z377⟩,⟨(R u96 Z1557 96),(R Z7081 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2551 113),Z3670⟩,⟨⟨Z740,Z5826,Z740,Z740⟩,⟨Z1834,(R (R (R Z7367 u35 35) u75 75) u99 99),Z1834,Z1834⟩,Z2946,Z3979⟩,⟨⟨Z1037,(R Z6182 u74 74),Z1037,Z1037⟩,⟨(R (R Z2109 u9 9) u57 57),Z7566,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3153 u117 117),Z4601⟩,⟨⟨(R Z1329 u25 25),(R Z6604 u105 105),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u48 Z2359 48),Z3427,Z5077⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5146,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),Z6845,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2407 48),Z3498⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5537,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z7192 u74 74) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2664,Z3767⟩,⟨⟨Z894,Z5954,Z894,Z894⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z7446 u77 77) u105 105),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z3006,Z4147⟩,⟨⟨(R u85 Z1129 85),(R Z6272 u75 75),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2202,(R Z7741 u105 105),Z2202,Z2202⟩,(R Z3262 u119 119),Z4757⟩⟩,⟨⟨⟨Z287,Z5189,Z287,Z287⟩,⟨(R u96 Z1456 96),(R (R (R Z6937 u35 35) u77 77) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2465 48),Z3536⟩,⟨⟨Z628,Z5658,Z628,Z628⟩,⟨(R u96 Z1646 96),(R (R (R Z7248 u35 35) u74 74) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 Z2775 118),Z3842⟩,⟨⟨Z967,(R Z6036 u74 74),Z967,Z967⟩,⟨(R u118 Z1970 118),(R Z7478 u77 77),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3044,Z4225⟩,⟨⟨(R u32 Z1210 32),Z6349,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2269 112),(R Z7820 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3323,Z4912⟩⟩,⟨⟨⟨Z336,Z5260,Z336,Z336⟩,⟨(R u32 Z1523 32),(R (R Z7008 u35 35) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2484 112),Z3618⟩,⟨⟨Z695,Z5745,Z695,Z695⟩,⟨Z1712,(R Z7307 u75 75),Z1712,Z1712⟩,(R u55 Z2807 55),Z3873⟩,⟨⟨Z1015,Z6114,Z1015,Z1015⟩,⟨(R u48 Z2048 48),Z7529,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3108,Z4457⟩,⟨⟨(R u96 Z1247 96),Z6566,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2329,Z3385,Z5061⟩⟩,⟨⟨⟨Z400,Z5298,Z400,Z400⟩,⟨(R u32 Z1573 32),Z7092,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u118 (R u113 Z2555 113) 118),Z3697⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5837,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1860,(R Z7398 u77 77),Z1860,Z1860⟩,Z2965,Z4015⟩,⟨⟨Z1041,(R Z6202 u74 74),Z1041,Z1041⟩,⟨Z2146,(R (R Z7597 u35 35) u99 99),Z2146,Z2146⟩,Z3158,Z4629⟩,⟨⟨(R u89 Z1340 89),(R Z6650 u105 105),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2363 48),Z3434,Z5100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20191 ok20191)
