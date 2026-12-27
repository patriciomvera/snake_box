import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s24143 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 6420223621556246741008) (lf 286731) (lf 286731)) (node (lf 11879686309) (lf 88521021857818) (lf 11879686309) (lf 11879686309)) (node (lf 120410953392339) (lf 747687700647411734) (lf 120410953392339) (lf 120410953392339)) (lf 140204578660539)) (node (node (lf 918828892453707908) (lf 7600896313666168111132) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16443220149) (lf 141300532297750) (lf 16443220149) (lf 16443220149)) (node (lf 6241820749) (lf 9224416963235979001894) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 10330428900450345598984) (lf 9372080983420424912926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4228243487) (lf 1157562558757945448) (lf 4228243487) (lf 4228243487)) (lf 15638241445) (lf 3227975)) (node (node (lf 29140078370853) (lf 8855337975369133785142) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 8781388846397831544844) (lf 57729259986953) (lf 57729259986953)) (lf 132507191861423) (lf 3416479))) (node (node (node (lf 891803995215036551) (lf 7379400274593406222360) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11142328850567662002214) (lf 1044923633363648520) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 52232641470487) (lf 1126034055449444374) (lf 52232641470487) (lf 52232641470487)) (lf 14093889002893577273406)) (node (node (lf 113811198713999) (lf 9298140883638609985564) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 1157540563290570778) (lf 3825655833) (lf 3825655833)) (lf 6376087631) (lf 3195173)) (node (node (lf 10404224882845128286218) (lf 8043618178033072422952) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 499769) (lf 9224011622776840503304) (lf 499769) (lf 499769)) (lf 66528037642281) (lf 3359063)) (node (node (lf 1368103) (lf 9298122885732774887482) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8781695091172493295628) (lf 1679437) (lf 1679437)) (lf 9445818464106941382832) (lf 900799095143424016))) (node (node (node (lf 92919001391241) (lf 6346391615862070296604) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703087) (lf 945844441829752844) (lf 7583703087) (lf 7583703087)) (node (lf 5973385241) (lf 8781596019677272358938) (lf 5973385241) (lf 5973385241)) (lf 3187075)) (node (node (lf 44533509398537) (lf 8043564129339985739806) (lf 44533509398537) (lf 44533509398537)) (node (lf 67624059232283) (lf 1071946882073083940) (lf 67624059232283) (lf 67624059232283)) (lf 14966972575) (lf 3457325)) (node (node (lf 10537361549) (lf 9298239969427482083368) (lf 10537361549) (lf 10537361549)) (node (lf 1515681) (lf 8560181037701221892104) (lf 1515681) (lf 1515681)) (lf 9150666052579047833768) (lf 3309923)) (node (node (lf 1384489) (lf 9298122893429356281928) (lf 1384489) (lf 1384489)) (node (lf 14027448463) (lf 6125057700878335901710) (lf 14027448463) (lf 14027448463)) (lf 17114800359) (lf 927837185984806947))) (node (node (node (lf 42333143932939) (lf 8043537106642709839900) (lf 42333143932939) (lf 42333143932939)) (node (lf 12550856885) (lf 1157533965415399438) (lf 12550856885) (lf 12550856885)) (node (lf 12765696389844770185298) (lf 9224263839749136498724) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3326217)) (node (node (lf 12147990661) (lf 7600959365160463040542) (lf 12147990661) (lf 12147990661)) (node (lf 8389107757) (lf 945864784204152902) (lf 8389107757) (lf 8389107757)) (lf 1826977) (lf 3350935)) (node (node (lf 999887088878043278) (lf 8855364992568851546158) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 179226167328839) (lf 738667307118805004) (lf 179226167328839) (lf 179226167328839)) (lf 138554572898476) (lf 3277173)) (node (node (lf 128104984289445) (lf 9372081013107238862932) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965257) (lf 9002902898769591320590) (lf 7583965257) (lf 7583965257)) (lf 13872528070709319761976) (lf 1135026961187029027)))) (node (node (node (node (lf 9463472261) (lf 7379517363785671557136) (lf 9463472261) (lf 9463472261)) (node (lf 11611185293) (lf 725156514947497992) (lf 11611185293) (lf 11611185293)) (node (lf 14631469267) (lf 1071946878649925654) (lf 14631469267) (lf 14631469267)) (lf 138555311210682)) (node (node (lf 43431850270731) (lf 9297996768450533867548) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443154597) (lf 130852689133590) (lf 16443154597) (lf 16443154597)) (node (lf 6241755165) (lf 8781695123058330501190) (lf 6241755165) (lf 6241755165)) (lf 3195163)) (node (node (lf 14563877001) (lf 7895990182247599030312) (lf 14563877001) (lf 14563877001)) (node (lf 12819325103) (lf 630578716099051528) (lf 12819325103) (lf 12819325103)) (lf 16040927463) (lf 3490121)) (node (node (lf 1315079681179164706) (lf 9371909859828724056118) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 99135754527527676485877768) (lf 7748380185467472363532) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1144046262788341934) (lf 3539325))) (node (node (node (lf 40134926016521) (lf 8043492068447412797464) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468655) (lf 1157559253780561928) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 8560027925209495666714) (lf 119311441748167) (lf 119311441748167)) (lf 17114718431)) (node (node (lf 113811198828687) (lf 9372062967922403770396) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 1157555956453589018) (lf 3825541145) (lf 3825541145)) (lf 8523604055) (lf 3326245)) (node (node (lf 120409073885339) (lf 7896107275837910876200) (lf 120409073885339) (lf 120409073885339)) (node (lf 1056817) (lf 6125012661583527231496) (lf 1056817) (lf 1056817)) (lf 1621361843598065704) (lf 3318163)) (node (node (lf 1324087979945549858) (lf 9298140900131284402234) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1712333) (lf 738668406630432782) (lf 1712333) (lf 1712333)) (lf 66528305913909) (lf 981863889644052496))) (node (node (node (lf 6198790635083801870468) (lf 6862900449926877265948) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670225) (lf 1071945231396356108) (lf 3288670225) (lf 3288670225)) (node (lf 14564384981) (lf 9224416956638909235226) (lf 14564384981) (lf 14564384981)) (lf 3293443)) (node (node (lf 82209907429036952849055752) (lf 7379517371482252951582) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564859) (lf 1157562554194542628) (lf 1564859) (lf 1564859)) (lf 778321) (lf 3408175)) (node (node (lf 17044242358287) (lf 8043618180232095678508) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 8781695088973470040072) (lf 2105505) (lf 2105505)) (lf 16175112397) (lf 3309929)) (node (node (lf 26940786647049) (lf 9372026963314640552008) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8781388847497343172622) (lf 16040845519) (lf 16040845519)) (lf 16711868599) (lf 981883680853491747))) (node (node (node (lf 42334217707533) (lf 9297933718055750565916) (lf 42334217707533) (lf 42334217707533)) (node (lf 1523892) (lf 1157552657113350158) (lf 1523892) (lf 1523892)) (node (lf 16846135515) (lf 8781695104366632828964) (lf 16846135515) (lf 16846135515)) (lf 3211535)) (node (node (lf 98966516727940) (lf 8043708244528061857822) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107357) (lf 1157555959406379078) (lf 12685107357) (lf 12685107357)) (lf 1810593) (lf 3473729)) (node (node (lf 1318945) (lf 9150548926545760272430) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 6051225687487578062860) (lf 127008023060679) (lf 127008023060679)) (lf 62129856929871) (lf 3424633)) (node (node (lf 8560118009301034123400) (lf 9150666042126304673878) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448521) (lf 9002956941965119864846) (lf 14027448521) (lf 14027448521)) (lf 9445854496202495295672) (lf 5829855753602429288464)))) (node (node (node (node (lf 11074117765) (lf 7527172381168909221904) (lf 11074117765) (lf 11074117765)) (node (lf 1417357) (lf 88519813021704) (lf 1417357) (lf 1417357)) (node (lf 12544308438262711230546) (lf 1125991174495322134) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 14020102025499227619420)) (node (node (lf 43433863667727) (lf 8043681221830785957916) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639143) (lf 137449758998550) (lf 12416639143) (lf 12416639143)) (node (lf 16980353243) (lf 9224471024023693590598) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 32437673631771) (lf 9297942731852075089960) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 7748263089678137262088) (lf 12819292319) (lf 12819292319)) (lf 1958119) (lf 3359055)) (node (node (lf 99517145063557) (lf 9372080996614564446262) (lf 99517145063557) (lf 99517145063557)) (node (lf 972891882211819656) (lf 9224119711366920847372) (lf 972891882211819656) (lf 972891882211819656)) (lf 1974385) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 9371765728147973521432) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819226767) (lf 88520081457164) (lf 12819226767) (lf 12819226767)) (node (lf 14967038163) (lf 7748380193164053757978) (lf 14967038163) (lf 14967038163)) (lf 1056893)) (node (node (lf 927837191354318991) (lf 8043537107742221467678) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 747687708901818404) (lf 12416639145) (lf 12416639145)) (lf 14967070935) (lf 3309863)) (node (node (lf 981886983952629915) (lf 9371846801737359360040) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564849) (lf 9224065665972369047560) (lf 1564849) (lf 1564849)) (lf 128108474212521) (lf 3473761)) (node (node (lf 127005875314855) (lf 9372062984415078187066) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679501) (lf 1125977980355657742) (lf 1679501) (lf 1679501)) (lf 139104933028053) (lf 783713199668355102))) (node (node (node (lf 7379454317793767399558) (lf 7895918118056491204636) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702697) (lf 88520215674894) (lf 11879702697) (lf 11879702697)) (node (lf 14564368585) (lf 8560036937906308562980) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 7674638256168252850312) (lf 7600896314765679738910) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 1157540564095877158) (lf 4094124085) (lf 4094124085)) (lf 1056857) (lf 3391797)) (node (node (lf 52228882915343) (lf 9372026947921477763116) (lf 52228882915343) (lf 52228882915343)) (node (lf 178126521466952) (lf 6051171644292049518604) (lf 178126521466952) (lf 178126521466952)) (lf 16174915757) (lf 3375473)) (node (node (lf 89464347826477860678582280) (lf 9372026965513663807564) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1712209) (lf 7748380186566983991310) (lf 1712209) (lf 1712209)) (lf 15503909047) (lf 981894675969933347))) (node (node (node (lf 95118293082253) (lf 6862999529118679597084) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387141674337476644) (lf 1125977980355747854) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16846119123) (lf 9224443983734231646244) (lf 16846119123) (lf 16846119123)) (lf 3440913)) (node (node (lf 116560313417860) (lf 8043744273325080887326) (lf 116560313417860) (lf 116560313417860)) (node (lf 12684992669) (lf 1044950573076250706) (lf 12684992669) (lf 12684992669)) (lf 1712289) (lf 3178821)) (node (node (lf 270353) (lf 8043618184630142189620) (lf 270353) (lf 270353)) (node (lf 1035945575865450695) (lf 8559982881516640485388) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 62129856700463) (lf 3539321)) (node (node (lf 12483674284) (lf 9372026973210245202010) (lf 12483674284) (lf 12483674284)) (node (lf 14027432081) (lf 9224416950041839468558) (lf 14027432081) (lf 14027432081)) (lf 69827377979451) (lf 6862891436130552741904)))) (node (node (node (node (lf 13355786375) (lf 9372062961325334003728) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 891801246032773128) (lf 1433647) (lf 1433647)) (node (lf 1098999269854716114) (lf 1126015363751493654) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 14020102025498824769596)) (node (node (lf 9961593105864873598986) (lf 8043735265026314502172) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499303) (lf 1157516374034399258) (lf 1499303) (lf 1499303)) (lf 16980353229) (lf 3522845)) (node (node (lf 32437673615371) (lf 8855256902879259574312) (lf 32437673615371) (lf 32437673615371)) (node (lf 17114325151) (lf 6124958618387998687240) (lf 17114325151) (lf 17114325151)) (lf 1892519) (lf 3277139)) (node (node (lf 1026919682631073957) (lf 8043699252721969889338) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14631420108) (lf 9002902897670079692812) (lf 14631420108) (lf 14631420108)) (lf 16175194345) (lf 711647908310794256))) (node (node (node (lf 110511187370119) (lf 9372026936926361485336) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715618958) (lf 1157515273583230988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401673) (lf 8560181047596826542106) (lf 5973401673) (lf 5973401673)) (lf 2105597)) (node (node (lf 26939175854093) (lf 8043555122140730982430) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 1157533966891794468) (lf 12416622745) (lf 12416622745)) (lf 14967038159) (lf 3457321)) (node (node (lf 33537051025421) (lf 9298122875837170237480) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548465) (lf 8560027915313891016712) (lf 1548465) (lf 1548465)) (lf 136904835670185) (lf 3162467)) (node (node (lf 1035927981531660455) (lf 9371873840927309676616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12322848423588720590862) (lf 7748326143371455447054) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1135043461982748884) (lf 1080950779503992862))) (node (node (node (lf 1812062219) (lf 9297870667660967264284) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 747686058359308302) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 7748524313849688014884) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 14295474329) (lf 8855274911780210950174) (lf 14295474329) (lf 14295474329)) (node (lf 4094074925) (lf 1157555957258895398) (lf 4094074925) (lf 4094074925)) (lf 1827037) (lf 3408183)) (node (node (lf 86441664369572614550798358) (lf 7600959373956556062766) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 8559928838321111941132) (lf 1630279) (lf 1630279)) (lf 16980222125) (lf 3482023)) (node (node (lf 128104984289447) (lf 9372026966613175435342) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465169) (lf 9224119712466432475150) (lf 5436465169) (lf 5436465169)) (lf 136354878636214) (lf 1080977167783411747))) (node (node (node (lf 774704907479523460) (lf 8043600157037493141532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1515701) (lf 90170758299670) (lf 1515701) (lf 1515701)) (node (lf 6241869909) (lf 9224263840848648126502) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 1252030385236410391) (lf 9371927861033094037534) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341883) (lf 1126015366369067090) (lf 8523341883) (lf 8523341883)) (lf 1892581) (lf 3293509)) (node (node (lf 1319057) (lf 9371927873127721943092) (lf 1319057) (lf 1319057)) (node (lf 1035945575865442438) (lf 6125057699778824273932) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507192058063) (lf 3277179)) (node (node (lf 1417261) (lf 9372081028500401651824) (lf 1417261) (lf 1417261)) (node (lf 1522266157846528083) (lf 1044919782924828694) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 69827243499579) (lf 6198817656675055681552))))) (node (node (node (node (node (lf 17314365450) (lf 7379454313390888255504) (lf 17314365450) (lf 17314365450)) (node (lf 11879686285) (lf 141302814277665) (lf 11879686285) (lf 11879686285)) (node (lf 119861130461395) (lf 891802890870751254) (lf 119861130461395) (lf 119861130461395)) (lf 139654890217690)) (node (node (lf 1171471) (lf 8043618171436002656284) (lf 1171471) (lf 1171471)) (node (lf 1482917) (lf 115459526115350) (lf 1482917) (lf 1482917)) (node (lf 8389369941) (lf 9003083055948826001446) (lf 8389369941) (lf 8389369941)) (lf 3473689)) (node (node (lf 10330573028833030774806) (lf 7379472340983537303592) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 1157559260625666158) (lf 8523341871) (lf 8523341871)) (lf 2007269) (lf 3260743)) (node (node (lf 10773132750418941878306) (lf 9150485880549023481910) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5436416009) (lf 9002749775282748817420) (lf 5436416009) (lf 5436416009)) (lf 140203773452463) (lf 3441021))) (node (node (node (lf 1122313) (lf 8043483061248158040088) (lf 1122313) (lf 1122313)) (node (lf 11142328850567662002190) (lf 1157552656710696968) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 47834326425623) (lf 6125057707475405668378) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186097745982)) (node (node (lf 96217938911367) (lf 9371927859933582409756) (lf 96217938911367) (lf 96217938911367)) (node (lf 3825639465) (lf 1044923634571608090) (lf 3825639465) (lf 3825639465)) (lf 8523604059) (lf 3227941)) (node (node (lf 10404368998033204142090) (lf 8855274917277769089064) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 499761) (lf 693629111150755848) (lf 499761) (lf 499761)) (lf 62129453998121) (lf 3391835)) (node (node (lf 30239724216359) (lf 9371909862027747311674) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448781) (lf 9003056020057410568204) (lf 5436448781) (lf 5436448781)) (lf 2007157) (lf 918813493921341456))) (node (node (node (lf 110511187435657) (lf 6420178592157042720796) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288703017) (lf 945832896219463692) (lf 3288703017) (lf 3288703017)) (node (lf 8120901705) (lf 9224317877447106904090) (lf 8120901705) (lf 8120901705)) (lf 3195139)) (node (node (lf 82209907356971112272592904) (lf 6862999530218191224862) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67624193450011) (lf 1157555957124677668) (lf 67624193450011) (lf 67624193450011)) (lf 17114587295) (lf 3506477)) (node (node (lf 14832345229) (lf 9372026945722454507560) (lf 14832345229) (lf 14832345229)) (node (lf 2105529) (lf 8781541966586139164680) (lf 2105529) (lf 2105529)) (lf 9150666052578913616040) (lf 3342691)) (node (node (lf 22542605918217) (lf 9371909869724328706120) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 7305649321597894688782) (lf 14966972615) (lf 14966972615)) (lf 17114800343) (lf 981880382318559267))) (node (node (node (lf 42334217674763) (lf 6862963500321660567580) (lf 42334217674763) (lf 42334217674763)) (node (lf 12483739828) (lf 945844441963970574) (lf 12483739828) (lf 12483739828)) (node (lf 12765570287955625000986) (lf 8560235096289913225252) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195149)) (node (node (lf 14295474309) (lf 8043681222930297585694) (lf 14295474309) (lf 14295474309)) (node (lf 8389107741) (lf 1044943976006484038) (lf 8389107741) (lf 8389107741)) (lf 1810649) (lf 3375425)) (node (node (lf 999903581619609754) (lf 9150512897748741242926) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 118211393167559) (lf 747674506507763724) (lf 118211393167559) (lf 118211393167559)) (lf 138553767592108) (lf 3309941)) (node (node (lf 101716168319113) (lf 8855419057754612645974) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416017) (lf 9224263827654508593166) (lf 5436416017) (lf 5436416017)) (lf 113643749955257345633878072) (lf 1144034160575987747)))) (node (node (node (node (lf 1122437) (lf 9371765723749927010320) (lf 1122437) (lf 1122437)) (node (lf 1417381) (lf 1157502079175065608) (lf 1417381) (lf 1417381)) (node (lf 14631485651) (lf 1098968476816801814) (lf 14631485651) (lf 14631485651)) (lf 139654822838458)) (node (node (lf 25840603766799) (lf 9371783744745506291740) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 141303216979990) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 9003056051943247773766) (lf 8389369885) (lf 8389369885)) (lf 3244315)) (node (node (lf 972878685320454280) (lf 8043564134837543878696) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 6051162634893771505672) (lf 12819325087) (lf 12819325087)) (lf 1908967) (lf 3391821)) (node (node (lf 1315079681447600162) (lf 9150666024534118629430) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 114912455614601) (lf 8560036924712169029644) (lf 114912455614601) (lf 114912455614601)) (lf 1080995317645164718) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 7379454317788934766616) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226791) (lf 1157562552315494408) (lf 12819226791) (lf 12819226791)) (node (lf 14564384979) (lf 8781388854094412939290) (lf 14564384979) (lf 14564384979)) (lf 9445881521099197104318)) (node (node (lf 783713206245908614) (lf 9372080982320913285148) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8120639529) (lf 1157559254988521498) (lf 8120639529) (lf 8120639529)) (lf 8523604047) (lf 3162407)) (node (node (lf 120409073901723) (lf 8043681228427855724584) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 7748326140072920563720) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132506789404841) (lf 3375457)) (node (node (lf 1324087980348203042) (lf 9371927876426256826426) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027432077) (lf 747675606019391502) (lf 14027432077) (lf 14027432077)) (lf 68727329169461) (lf 1143993478645309456))) (node (node (node (lf 7379382255801213173892) (lf 7379409283991684235292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703081) (lf 1098955282677243916) (lf 7583703081) (lf 7583703081)) (node (lf 14564384969) (lf 9224443978236673507354) (lf 14564384969) (lf 14564384969)) (lf 3318163)) (node (node (lf 79724190736521) (lf 8043600158137004769310) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845889723) (lf 891803996489564198) (lf 16845889723) (lf 16845889723)) (lf 761945) (lf 3440943)) (node (node (lf 34636696870935) (lf 7527172396562072010796) (lf 34636696870935) (lf 34636696870935)) (node (lf 9445588753034933305504) (lf 9003056017858387312648) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16175112365) (lf 3342697)) (node (node (lf 57727112224777) (lf 9372062992111659581512) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972559) (lf 9002749776382260445198) (lf 14966972559) (lf 14966972559)) (lf 17114652887) (lf 981884780365135907))) (node (node (node (lf 42334217805837) (lf 6862972507520915324956) (lf 42334217805837) (lf 42334217805837)) (node (lf 1523894) (lf 1157555955648282638) (lf 1523894) (lf 1523894)) (node (lf 14967070931) (lf 9003056033251550101540) (lf 14967070931) (lf 14967070931)) (lf 3244303)) (node (node (lf 116558702772356) (lf 8855364983772758523934) (lf 116558702772356) (lf 116558702772356)) (node (lf 16980091067) (lf 1157559257941311558) (lf 16980091067) (lf 16980091067)) (lf 2105561) (lf 3506497)) (node (node (lf 270367) (lf 9150666020136072118318) (lf 270367) (lf 270367)) (node (lf 118210990497927) (lf 6125012663782550487052) (lf 118210990497927) (lf 118210990497927)) (lf 62129856929839) (lf 3449251)) (node (node (lf 8560118009301034107016) (lf 9372026971011221946454) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16174948559) (lf 9224317870850037137422) (lf 16174948559) (lf 16174948559)) (lf 2056315) (lf 7379382255796850196496)))) (node (node (node (node (lf 1351813) (lf 7896107262643771342864) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 725164211529007112) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 1044943972181000214) (lf 14564368595) (lf 14564368595)) (lf 14020102025499227619388)) (node (node (lf 9961448981879765196810) (lf 9371846795140289593372) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1515703) (lf 141304022384662) (lf 1515703) (lf 1515703)) (node (lf 14832853149) (lf 8781695129655400267858) (lf 14832853149) (lf 14832853149)) (lf 3440925)) (node (node (lf 50029859676187) (lf 9371729708147047514152) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 8559919828922833928200) (lf 17114325175) (lf 17114325175)) (lf 16040911047) (lf 3457359)) (node (node (lf 125906229502117) (lf 8043681238323460374586) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443769480) (lf 7748524300655548481548) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13577380161132323012656) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 8043618169236979400728) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040583343) (lf 725164211797442572) (lf 16040583343) (lf 16040583343)) (node (lf 14430134471) (lf 8560036932408750424090) (lf 14430134471) (lf 14430134471)) (lf 1056889)) (node (node (lf 927837191354310790) (lf 8855193846986918133790) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416639129) (lf 747687706754334756) (lf 12416639129) (lf 12416639129)) (lf 14967070927) (lf 3326247)) (node (node (lf 119859250954395) (lf 9298086847040151207976) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564833) (lf 6125057697579801018376) (lf 1564833) (lf 1564833)) (lf 136905372803273) (lf 3490145)) (node (node (lf 127004935774343) (lf 9371864833728054919240) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695823) (lf 6051225688587089690638) (lf 1695823) (lf 1695823)) (lf 139104933028021) (lf 918821190502735902))) (node (node (node (lf 7379454317793767399556) (lf 8043492070646436053020) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702673) (lf 141296773808142) (lf 11879702673) (lf 11879702673)) (node (lf 16711885013) (lf 8781397866791225835556) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 7674638256168252833928) (lf 7822257243650597011486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 1044926383820439590) (lf 4094124077) (lf 4094124077)) (lf 1056849) (lf 3424565)) (node (node (lf 52231030431771) (lf 9372080991117006307372) (lf 52231030431771) (lf 52231030431771)) (node (lf 21743894600) (lf 6124958620587021942796) (lf 21743894600) (lf 21743894600)) (lf 16980418765) (lf 3408241)) (node (node (lf 89464347826477860678565896) (lf 9372062994310682837068) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465229) (lf 8560036925811680657422) (lf 5436465229) (lf 5436465229)) (lf 139654621610198) (lf 981896874993221667))) (node (node (node (lf 112710479126669) (lf 8043591149838238384156) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387172460931514421) (lf 1125977980826238990) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14698569883) (lf 9224471005331995918372) (lf 14698569883) (lf 14698569883)) (lf 3457297)) (node (node (lf 30238650343447) (lf 8855419026968287068190) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 1157552661676752978) (lf 4228341815) (lf 4228341815)) (lf 9445732885817342951584) (lf 3195205)) (node (node (lf 1319071) (lf 9371846808334429126708) (lf 1319071) (lf 1319071)) (node (lf 963883583378350214) (lf 8781343810401557757964) (lf 963883583378350214) (lf 963883583378350214)) (lf 69826438324303) (lf 3187075)) (node (node (lf 1425580) (lf 9372063002007264231514) (lf 1425580) (lf 1425580)) (node (lf 16174948553) (lf 9003083042754686468110) (lf 16174948553) (lf 16174948553)) (lf 68727732002875) (lf 7379400270195359711248)))) (node (node (node (node (lf 11208351879) (lf 9372080975723843518480) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 1157533965012746248) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761367) (lf 1071984262045827094) (lf 1761367) (lf 1761367)) (lf 16980599029)) (node (node (lf 87420906365063) (lf 8043744272225569259548) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 891801247240732698) (lf 1515577) (lf 1515577)) (lf 14832738461) (lf 3359007)) (node (node (lf 50029859659787) (lf 9150404808059149271080) (lf 50029859659787) (lf 50029859659787)) (node (lf 516157) (lf 7748272096877392019464) (lf 516157) (lf 516157)) (lf 15503777959) (lf 3293523)) (node (node (lf 1026915284316102788) (lf 8043708259921224646714) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1687756) (lf 9224263826554996965388) (lf 1687756) (lf 1687756)) (lf 16175194321) (lf 783705503086960656))) (node (node (node (lf 110512261111943) (lf 9372062965723380514840) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 747686058225090572) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 8781541976481743814682) (lf 8120901719) (lf 8120901719)) (lf 2105593)) (node (node (lf 26939175854089) (lf 6862972508620426952734) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622837) (lf 1157540563961659428) (lf 16711622837) (lf 16711622837)) (lf 17114587351) (lf 3506473)) (node (node (lf 51129237069837) (lf 8855419032465845207080) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548449) (lf 8781388844198808289288) (lf 1548449) (lf 1548449)) (lf 9150666052579048063176) (lf 3195235)) (node (node (lf 1035923583082487942) (lf 9371900862525073948744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929432590) (lf 8559982882616152113166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135043461982748852) (lf 1144001175226703902))) (node (node (node (lf 1155085) (lf 9371657643955939688476) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 747675612126429198) (lf 16174686381) (lf 16174686381)) (node (lf 51133398278171) (lf 8560181053094384680996) (lf 51133398278171) (lf 51133398278171)) (lf 3383707)) (node (node (lf 12147957893) (lf 9150422816960100646942) (lf 12147957893) (lf 12147957893)) (node (lf 4094074909) (lf 1157559255793827878) (lf 4094074909) (lf 4094074909)) (lf 1827033) (lf 3424567)) (node (node (lf 86441664369572614550798350) (lf 8855337970971087274030) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 8781289767206029213708) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 138554573095116) (lf 3506545)) (node (node (lf 101716168335497) (lf 9372062995410194464846) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436448841) (lf 7748524301755060109326) (lf 5436448841) (lf 5436448841)) (lf 139653413519542) (lf 1144027563506122787))) (node (node (node (lf 918820095555379332) (lf 9371765730346996776988) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443187381) (lf 91270269943830) (lf 16443187381) (lf 16443187381)) (node (lf 6241869901) (lf 8781596026274342125606) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 1252047979033067543) (lf 9298239963929923944478) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309039) (lf 1157562557281550418) (lf 4228309039) (lf 4228309039)) (lf 1884388) (lf 3342661)) (node (node (lf 303139) (lf 9372026952319524274228) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 7305649320498383061004) (lf 1646665) (lf 1646665)) (lf 132507192058031) (lf 3309947)) (node (node (lf 11068316686594672459788) (lf 9372081032898448162936) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 185823237144659) (lf 1071941381091704854) (lf 185823237144659) (lf 185823237144659)) (lf 13946297033705294348346) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 1106053) (lf 7379472327789397770256) (lf 1106053) (lf 1106053)) (node (lf 1450157) (lf 141303619682337) (lf 1450157) (lf 1450157)) (node (lf 119861130461395) (lf 945846087204503574) (lf 119861130461395) (lf 119861130461395)) (lf 139654890217658)) (node (node (lf 17043571204107) (lf 8855274910680699322396) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443154597) (lf 127554154201110) (lf 16443154597) (lf 16443154597)) (node (lf 6241820701) (lf 9224443984833743274022) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 84628054252200188107210760) (lf 6641611585233067819048) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 1157562559160598638) (lf 8523341855) (lf 8523341855)) (lf 1876133) (lf 3293511)) (node (node (lf 10773132750418941878306) (lf 9371846809433940754486) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5973286921) (lf 9224110704167666089996) (lf 5973286921) (lf 5973286921)) (lf 140203773255855) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 6862900447727854010392) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702695) (lf 1071945231127920648) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 7305649328194964455450) (lf 52232641372183) (lf 52232641372183)) (lf 14093889002892771967038)) (node (node (lf 113810124955783) (lf 9298239962830412316700) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825639449) (lf 1157552657918656538) (lf 3825639449) (lf 3825639449)) (lf 6376087583) (lf 3260709)) (node (node (lf 10404369013426501148682) (lf 9150422822457658785832) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 466993) (lf 738665108095549448) (lf 466993) (lf 466993)) (lf 66527500509225) (lf 3490139)) (node (node (lf 10846928735012546469922) (lf 8855419042361449857082) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 6241755149) (lf 9224416948942327840780) (lf 6241755149) (lf 6241755149)) (lf 68727597867093) (lf 927820693310300176))) (node (node (node (lf 110512261177481) (lf 6641539521041959993372) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 1157540562351046668) (lf 3288702993) (lf 3288702993)) (node (lf 5973286937) (lf 8781695098869074690074) (lf 5973286937) (lf 5973286937)) (lf 3227907)) (node (node (lf 82209907429036952849072140) (lf 8043591150937750011934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1414164371881811994) (lf 1157559255659610148) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 778333) (lf 3522861)) (node (node (lf 8117414157133615939724) (lf 9372062974519473537064) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 8560235080896750436360) (lf 1450145) (lf 1450145)) (lf 8255299691) (lf 3178857)) (node (node (lf 57727112241189) (lf 8855419050058031251528) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714439) (lf 7748371179367729233934) (lf 16040714439) (lf 16040714439)) (lf 17114800311) (lf 1080959575597105187))) (node (node (node (lf 24740957921293) (lf 7379472334386467536924) (lf 24740957921293) (lf 24740957921293)) (node (lf 12483739828) (lf 1157540562485264398) (lf 12483739828) (lf 12483739828)) (node (lf 12765696389844770185242) (lf 8781596025174830497828) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3244301)) (node (node (lf 14295670941) (lf 9371846796239801221150) (lf 14295670941) (lf 14295670941)) (node (lf 12685107381) (lf 1157552660871446598) (lf 12685107381) (lf 12685107381)) (lf 1810641) (lf 3408193)) (node (node (lf 8191210140627843104910) (lf 8043744282121173909550) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486189767) (lf 1044912086343401484) (lf 127007486189767) (lf 127007486189767)) (lf 1957999) (lf 3252619)) (node (node (lf 6789194545579406164104) (lf 9298140915524447191126) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965201) (lf 8560235084195285319694) (lf 7583965201) (lf 7583965201)) (lf 16712114409) (lf 1144046255204073507)))) (node (node (node (node (lf 11074084997) (lf 7379535378184181071888) (lf 11074084997) (lf 11074084997)) (node (lf 12684992653) (lf 725157614459142152) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 1125990074983677974) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 43432789811215) (lf 7527172387765978988572) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437260579666835849238) (lf 134151224066070) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14832853205) (lf 9224416980828165046342) (lf 14832853205) (lf 14832853205)) (lf 3277083)) (node (node (lf 1269787) (lf 8855220874082240544808) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 6124949611188743929864) (lf 17114325179) (lf 17114325179)) (lf 15638257863) (lf 3457357)) (node (node (lf 99517413531813) (lf 9372026953419035902006) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147913) (lf 8781397853597086302220) (lf 128106595147913) (lf 128106595147913)) (lf 1144046262788145326) (lf 3383707))) (node (node (node (lf 1188989886728896521) (lf 7379481339386699038744) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11745419407) (lf 725157614727577612) (lf 11745419407) (lf 11745419407)) (node (lf 14564384967) (lf 9224110711864247484442) (lf 14564384967) (lf 14564384967)) (lf 2105473)) (node (node (lf 927828394321764486) (lf 6862945487022662680606) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8120639513) (lf 1125988427864424474) (lf 8120639513) (lf 8120639513)) (lf 6375989279) (lf 3211559)) (node (node (lf 102265185861787) (lf 8855337967672552390696) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564861) (lf 8559982879317617229832) (lf 1564861) (lf 1564861)) (lf 128108608430249) (lf 3408225)) (node (node (lf 100617059377319) (lf 9150666026733141884986) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810637) (lf 1044913185855029262) (lf 1810637) (lf 1810637)) (lf 1675405039931916340) (lf 981868287690563608))) (node (node (node (lf 7379454313395251101828) (lf 7526983236581629083676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7583703057) (lf 1098966829160628236) (lf 7583703057) (lf 7583703057)) (node (lf 16711885015) (lf 7305658340891777351716) (lf 16711885015) (lf 16711885015)) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 7379535385880762466334) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1532059) (lf 1157533967026012198) (lf 1532059) (lf 1532059)) (lf 761937) (lf 3457327)) (node (node (lf 52228882915351) (lf 7896107278036934131756) (lf 52228882915351) (lf 52228882915351)) (node (lf 5704884297) (lf 9003083039456151584776) (lf 5704884297) (lf 5704884297)) (lf 16980517069) (lf 3285391)) (node (node (lf 89462576903014139050622984) (lf 9372081006510169096264) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 16040714383) (lf 9224110705267177717774) (lf 16040714383) (lf 16040714383)) (lf 17114652855) (lf 1144014369366392867))) (node (node (node (lf 9887797112474236461066) (lf 7379481341585722294300) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1482805) (lf 1098966829294845966) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 9224416962136467374116) (lf 16846151899) (lf 16846151899)) (lf 3375377)) (node (node (lf 116560313417880) (lf 9371873817837565493278) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058221) (lf 1126008769299300422) (lf 12685058221) (lf 12685058221)) (lf 1777825) (lf 3522881)) (node (node (lf 270365) (lf 9372080992216517935150) (lf 270365) (lf 270365)) (node (lf 118211393151111) (lf 7305604284502109274124) (lf 118211393151111) (lf 118211393151111)) (lf 69826572574799) (lf 3473785)) (node (node (lf 12550791341) (lf 9150666044325327929434) (lf 12550791341) (lf 12550791341)) (node (lf 14027448465) (lf 8781695092272004923406) (lf 14027448465) (lf 14027448465)) (lf 69827377979499) (lf 5829873768000938803216)))) (node (node (node (node (lf 9597689991) (lf 9371846788543219826704) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 738678858701897736) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804051) (lf 1071965570347876374) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672658288700)) (node (node (lf 9961593097067841052682) (lf 8043699236229295472668) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12819292327) (lf 738678859909857306) (lf 12819292327) (lf 12819292327)) (node (lf 14832804045) (lf 9003056058540317540434) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 50029725442059) (lf 8855247895680004816936) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819226783) (lf 9002641686692668473352) (lf 12819226783) (lf 12819226783)) (lf 16040911015) (lf 3162451)) (node (node (lf 125905692565637) (lf 8855337977568157040698) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874766045320) (lf 8560181039900245147660) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 111225898279995991730552880) (lf 684626310546522128))) (node (node (node (lf 110510650499207) (lf 7896107267041817853976) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452239) (lf 1157509776025010188) (lf 16040452239) (lf 16040452239)) (node (lf 999917878962176198) (lf 8781397861293667696666) (lf 999917878962176198) (lf 999917878962176198)) (lf 1056881)) (node (node (lf 1187857) (lf 9150341752166807830558) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 1157516374705487908) (lf 16711622839) (lf 16711622839)) (lf 17114587355) (lf 3375401)) (node (node (lf 119859250970779) (lf 8043744278822639026216) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105535) (lf 7305649318299359805448) (lf 2105535) (lf 2105535)) (lf 136905372803241) (lf 3514795)) (node (node (lf 100617059360903) (lf 8855365006862502707272) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 6125012664882062114830) (lf 61028197523471) (lf 61028197523471)) (lf 136905641205941) (lf 927828389891694622))) (node (node (node (lf 1006739467) (lf 8855148809891132719132) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 725164211931660302) (lf 16174686383) (lf 16174686383)) (node (lf 14564368537) (lf 9002758795676143108132) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 10537345157) (lf 7896044219945569435678) (lf 10537345157) (lf 10537345157)) (node (lf 4094124061) (lf 1157552658723962918) (lf 4094124061) (lf 4094124061)) (lf 663585) (lf 3506485)) (node (node (lf 34636696838159) (lf 9371765740242601426990) (lf 34636696838159) (lf 34636696838159)) (node (lf 21743960136) (lf 7305550241306580729868) (lf 21743960136) (lf 21743960136)) (lf 16980418733) (lf 3441009)) (node (node (lf 92919941079177) (lf 9372081008709192351820) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465225) (lf 8781397854696597929998) (lf 5436465225) (lf 5436465225)) (lf 139654621610166) (lf 1144026463994478627))) (node (node (node (lf 112711552868493) (lf 6863008536317934354460) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460663054372) (lf 1157562552718147598) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 16846119067) (lf 8781541983078813581350) (lf 16846119067) (lf 16846119067)) (lf 3490065)) (node (node (lf 47830836387863) (lf 9150566932148176764958) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 1157555960211685458) (lf 4228341807) (lf 4228341807)) (lf 876579) (lf 3227973)) (node (node (lf 1319069) (lf 9371864822732938641460) (lf 1319069) (lf 1319069)) (node (lf 1035941177416278150) (lf 9002704739286475030540) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 69826438094895) (lf 3219847)) (node (node (lf 1523884) (lf 9298276037806919712880) (lf 1523884) (lf 1523884)) (node (lf 16174948497) (lf 9224470993237368012814) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 7895909104260166680592)))) (node (node (node (node (lf 13355835527) (lf 5829873772398985314328) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 945844441561317384) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106587159) (lf 1099005860212703254) (lf 48934106587159) (lf 48934106587159)) (lf 9445872513900345000124)) (node (node (lf 96216999387271) (lf 8855419025868775440412) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 1157533966220705818) (lf 3825655861) (lf 3825655861)) (lf 16980353181) (lf 3490079)) (node (node (lf 50031738740763) (lf 9371765736944066543656) (lf 50031738740763) (lf 50031738740763)) (node (lf 516153) (lf 8559928836122088685576) (lf 516153) (lf 516153)) (lf 1908841) (lf 3342675)) (node (node (lf 1026919682362613892) (lf 8043735281518988918842) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1786060) (lf 8560235083095773691916) (lf 1786060) (lf 1786060)) (lf 16175194289) (lf 810727101253836816))) (node (node (node (lf 92918464454789) (lf 9372080980121890029592) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719401) (lf 891801246301208588) (lf 3288719401) (lf 3288719401)) (node (lf 5973401625) (lf 9224263834251578359834) (lf 5973401625) (lf 5973401625)) (lf 2105585)) (node (node (lf 26939175837705) (lf 7379481342685233922078) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622825) (lf 1044925284308811812) (lf 16711622825) (lf 16711622825)) (lf 14967038111) (lf 3375405)) (node (node (lf 10478164998020239958042) (lf 9150566937645734903848) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105533) (lf 9224110701968642834440) (lf 2105533) (lf 2105533)) (lf 9150666052579048063144) (lf 3228003)) (node (node (lf 1035927981128999046) (lf 8043744296414825070664) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027448519) (lf 8781343811501069385742) (lf 14027448519) (lf 14027448519)) (lf 1135043461982617780) (lf 981877083783626787))) (node (node (node (lf 15944059559947) (lf 6862945485923151052828) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686377) (lf 1157516373229092878) (lf 16174686377) (lf 16174686377)) (node (lf 67626206978075) (lf 8781541981979301953572) (lf 67626206978075) (lf 67626206978075)) (lf 3178761)) (node (node (lf 14295441541) (lf 9297996769550045495326) (lf 14295441541) (lf 14295441541)) (node (lf 8389107765) (lf 1125991177113255974) (lf 8389107765) (lf 8389107765)) (lf 1827025) (lf 3473719)) (node (node (lf 86441664369572614550765582) (lf 9150485876150976970798) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179225630408775) (lf 9002650696090946486284) (lf 179225630408775) (lf 179225630408775)) (lf 138554573095084) (lf 3539313)) (node (node (lf 128104447402121) (lf 9372081009808703979598) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965261) (lf 8560181040999756775438) (lf 7583965261) (lf 7583965261)) (lf 2039929) (lf 1080983764853276707))) (node (node (node (lf 918828891648401540) (lf 7379535384781250838556) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685058213) (lf 141298384551958) (lf 12685058213) (lf 12685058213)) (node (lf 8389369947) (lf 9224317884044176670758) (lf 8389369947) (lf 8389369947)) (lf 3375385)) (node (node (lf 1252047979033116695) (lf 9372026940224896368670) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309023) (lf 1157555961688080488) (lf 4228309023) (lf 4228309023)) (lf 1908965) (lf 3162439)) (node (node (lf 319523) (lf 9372062981116543303732) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 7748371178268217606156) (lf 7047028807) (lf 7047028807)) (lf 140203907735759) (lf 3375485)) (node (node (lf 1351112876781576228) (lf 88520082333708) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 185823505580115) (lf 1098962979258581014) (lf 185823505580115) (lf 185823505580115)) (lf 13946306040904549089338) (lf 7379409277394614468624))))) (node (node (node (node (node (lf 1097860) (lf 7379508356586416799760) (lf 1097860) (lf 1097860)) (node (lf 12684992677) (lf 134151224172660) (lf 12684992677) (lf 12684992677)) (node (lf 14363033811) (lf 1044925280483049494) (lf 14363033811) (lf 14363033811)) (lf 1144052860663316666)) (node (node (lf 25839664226315) (lf 9150422815860589019164) (lf 25839664226315) (lf 25839664226315)) (node (lf 2007221) (lf 141302814277654) (lf 2007221) (lf 2007221)) (node (lf 8389369933) (lf 9224471006431507546150) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 10330573028833030774792) (lf 7379481348182792060968) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 1157562559563251828) (lf 12819325111) (lf 12819325111)) (lf 16443547813) (lf 3342663)) (node (node (lf 1315075283132653602) (lf 9371900852629469298742) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 7047028745) (lf 7305658327697637818380) (lf 7047028745) (lf 7047028745)) (lf 1144046262788341966) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 7379409281792660979736) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702671) (lf 1098966828892192776) (lf 11879702671) (lf 11879702671)) (node (lf 103366625961301253300994070) (lf 7748371185964799000602) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17114816751)) (node (node (lf 113811198697607) (lf 9372026939125384740892) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639541) (lf 1071945232335880218) (lf 8120639541) (lf 8120639541)) (lf 6376054863) (lf 3309861)) (node (node (lf 120407194837147) (lf 7600959370658021179432) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056825) (lf 6051225685288554807304) (lf 1056825) (lf 1056825)) (lf 1621357445551554600) (lf 3539291)) (node (node (lf 1324083581899038754) (lf 9150566947541339553850) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1495245659191222284) (lf 9224470992137856385036) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 68727597867061) (lf 963849490866135056))) (node (node (node (lf 110512261243017) (lf 6715326497336932417564) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703085) (lf 1044923633632083980) (lf 7583703085) (lf 7583703085)) (node (lf 8120901657) (lf 9003056027753991962650) (lf 8120901657) (lf 8120901657)) (lf 3260675)) (node (node (lf 82209907429036952849072136) (lf 6863008537417445982238) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548475) (lf 1125990077601628196) (lf 1548475) (lf 1548475)) (lf 778329) (lf 3359023)) (node (node (lf 1302559) (lf 9372080988917983051816) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 8781596009781667708936) (lf 2105521) (lf 2105521)) (lf 16980517093) (lf 3211625)) (node (node (lf 57727112241161) (lf 9298239987019668127816) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165199) (lf 8560027918612425900046) (lf 13893165199) (lf 13893165199)) (lf 16711999671) (lf 1144009971319816227))) (node (node (node (lf 42333143965709) (lf 8043555121041219354652) (lf 42333143965709) (lf 42333143965709)) (node (lf 1491124) (lf 1044923633766301710) (lf 1491124) (lf 1491124)) (node (lf 14832853203) (lf 9224317882944665042980) (lf 14832853203) (lf 14832853203)) (lf 3162383)) (node (node (lf 14295670917) (lf 8043699237328807100446) (lf 14295670917) (lf 14295670917)) (node (lf 12685107373) (lf 1071965573770756166) (lf 12685107373) (lf 12685107373)) (lf 2105565) (lf 3440961)) (node (node (lf 999903581619609742) (lf 8855401021365870575662) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 113812943986823) (lf 1098955282677153804) (lf 113812943986823) (lf 113812943986823)) (lf 69826572574827) (lf 3408249)) (node (node (lf 8560118009301034123428) (lf 9371927891819419615318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448525) (lf 8781596013080202592270) (lf 14027448525) (lf 14027448525)) (lf 16712016057) (lf 5756068777307456864272)))) (node (node (node (node (lf 1155205) (lf 8043618164838932889616) (lf 1155205) (lf 1155205)) (node (lf 1548461) (lf 1157503178686709768) (lf 1548461) (lf 1548461)) (node (lf 7852433491) (lf 1071947978161569814) (lf 7852433491) (lf 7852433491)) (lf 68727732084829)) (node (node (lf 43433863553039) (lf 7896107269240841109532) (lf 43433863553039) (lf 43433863553039)) (node (lf 1396149973103861798) (lf 141303619682326) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14832853197) (lf 9224444002425929318470) (lf 14832853197) (lf 14832853197)) (lf 3293467)) (node (node (lf 17044376608779) (lf 9150368779262130241576) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819292335) (lf 7305541231908302716936) (lf 12819292335) (lf 12819292335)) (lf 15638257831) (lf 3539277)) (node (node (lf 95119098552453) (lf 9372062982216054931510) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874766045382) (lf 9002758782482003574796) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1144045712428351662) (lf 3473791))) (node (node (node (lf 1188989886728962057) (lf 7379517368183718068248) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16040452263) (lf 1157503178955145228) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 7305658335394219212826) (lf 122609976631495) (lf 122609976631495)) (lf 1056895)) (node (node (lf 927837190414786694) (lf 7379454321087469649950) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639157) (lf 747687700647411745) (lf 12416639157) (lf 12416639157)) (lf 8523603999) (lf 3227943)) (node (node (lf 119857371906203) (lf 9298059825442386935848) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564857) (lf 8781343808202534502408) (lf 1564857) (lf 1564857)) (lf 136904835899561) (lf 3440993)) (node (node (lf 96218610196615) (lf 9372026955618059157562) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832738445) (lf 1098956382188781582) (lf 14832738445) (lf 14832738445)) (lf 1675407238955171892) (lf 981870486713819164))) (node (node (node (lf 7379454317793297612932) (lf 7600770212876601507868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702701) (lf 1157559254048997388) (lf 11879702701) (lf 11879702701)) (node (lf 14564384921) (lf 7748380198661611896868) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 7674638256168252850316) (lf 7527109338470707314718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2056379) (lf 945847192018108454) (lf 2056379) (lf 2056379)) (lf 729169) (lf 3506479)) (node (node (lf 34636696870927) (lf 9150485875051465343020) (lf 34636696870927) (lf 34636696870927)) (node (lf 178126521466952) (lf 9224443968341068857352) (lf 178126521466952) (lf 178126521466952)) (lf 16980517037) (lf 3342703)) (node (node (lf 89464347826477860678582308) (lf 9371900864724097204300) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8781650092566125265038) (lf 7305658328797149446158) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114521783) (lf 981886979388424227))) (node (node (node (lf 9887797121270329483274) (lf 8043564128240474112028) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 64325255864357) (lf 1157559254183215118) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967070875) (lf 9003083054849314373668) (lf 14967070875) (lf 14967070875)) (lf 3408145)) (node (node (lf 116560313385092) (lf 8043735266125826129950) (lf 116560313385092) (lf 116560313385092)) (node (lf 12685058205) (lf 1157562556476244038) (lf 12685058205) (lf 12685058205)) (lf 2105553) (lf 3547567)) (node (node (lf 270361) (lf 9371765743541136310324) (lf 270361) (lf 270361)) (node (lf 127007486173319) (lf 7748326142271943819276) (lf 127007486173319) (lf 127007486173319)) (lf 69826572574767) (lf 3506553)) (node (node (lf 12483674284) (lf 9298239996915272777818) (lf 12483674284) (lf 12483674284)) (node (lf 14027432137) (lf 9003056021156922195982) (lf 14027432137) (lf 14027432137)) (lf 69827377979483) (lf 6641530507245635469328)))) (node (node (node (node (lf 11208302727) (lf 9372026932528314974224) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 747686057956655112) (lf 11611185293) (lf 11611185293)) (node (lf 16443416787) (lf 1126008766681628694) (lf 16443416787) (lf 16443416787)) (lf 14020102025499227422780)) (node (node (lf 9961593105863934074890) (lf 8043708243428550230044) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1564855) (lf 747686059164614682) (lf 1564855) (lf 1564855)) (node (lf 14832803997) (lf 9224444021117626990696) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 50031738724379) (lf 7379517376979811090472) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 6051171642093026263048) (lf 17114325167) (lf 17114325167)) (lf 1892551) (lf 3195219)) (node (node (lf 810742502202318980) (lf 9150485882748046737466) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14698537165) (lf 8781541968785162420236) (lf 14698537165) (lf 14698537165)) (lf 13577380161131920359472) (lf 702640709056036880))) (node (node (node (lf 92919001325703) (lf 9371846792941266337816) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403384938639) (lf 738678858970333196) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401685) (lf 9224119719063502241818) (lf 5973401685) (lf 5973401685)) (lf 2105599)) (node (node (lf 9346855575561) (lf 6862963501421172195358) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 891802896977936420) (lf 12416622761) (lf 12416622761)) (lf 14967070879) (lf 3424553)) (node (node (lf 1286173) (lf 8855401018067335692328) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 7748371176069194350600) (lf 1548473) (lf 1548473)) (lf 132506789159081) (lf 3539297)) (node (node (lf 127005875364007) (lf 9298086864632337252424) (lf 127005875364007) (lf 127005875364007)) (node (lf 61029271330831) (lf 7305604285601620901902) (lf 61029271330831) (lf 61029271330831)) (lf 136905641074869) (lf 981871586225446942))) (node (node (node (lf 1812045835) (lf 9150296715071022415900) (lf 1812045835) (lf 1812045835)) (node (lf 11879686313) (lf 738678859104550926) (lf 11879686313) (lf 11879686313)) (node (lf 14564270233) (lf 9224119724561060380708) (lf 14564270233) (lf 14564270233)) (lf 3514795)) (node (node (lf 12147990681) (lf 8043618172535514284062) (lf 12147990681) (lf 12147990681)) (node (lf 8389107771) (lf 1071947981584711718) (lf 8389107771) (lf 8389107771)) (lf 106390194915959185433296928) (lf 3359031)) (node (node (lf 52228882882575) (lf 8043618181331607306286) (lf 52228882882575) (lf 52228882882575)) (node (lf 21743960140) (lf 7748272099076415275020) (lf 21743960140) (lf 21743960140)) (lf 15369609389) (lf 3457393)) (node (node (lf 128104447402149) (lf 9150666037728258162766) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 9002758783581515202574) (lf 7583965263) (lf 7583965263)) (lf 139654621479094) (lf 981897974504865827))) (node (node (node (lf 112711552966797) (lf 7379517370382741323804) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622757) (lf 88521021014038) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675162) (lf 9002902911963730853926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522833)) (node (node (lf 47832447049751) (lf 9298140884738121613342) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 1157559258746617938) (lf 4228341791) (lf 4228341791)) (lf 23757406242) (lf 3260741)) (node (node (lf 1319065) (lf 8855419039062914973748) (lf 1319065) (lf 1319065)) (node (lf 1035945575462789254) (lf 9224065668171392303116) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13503521126143666798638) (lf 3244411)) (node (node (lf 1523886) (lf 9372063014101892137072) (lf 1523886) (lf 1523886)) (node (lf 1728595) (lf 747682203089190934) (lf 1728595) (lf 1728595)) (lf 69827243630651) (lf 8043483056850111528976)))) (node (node (node (node (lf 13356032135) (lf 6862891440528599253016) (lf 13356032135) (lf 13356032135)) (node (lf 11142112670088899641358) (lf 1157540562082611208) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 48934106488855) (lf 1126027458379579414) (lf 48934106488855) (lf 48934106488855)) (lf 2089087)) (node (node (lf 113809185431687) (lf 9150566931048665137180) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655849) (lf 945844442769276954) (lf 3825655849) (lf 3825655849)) (lf 6376087639) (lf 3178789)) (node (node (lf 50031738707979) (lf 7379535391378320605224) (lf 50031738707979) (lf 50031738707979)) (node (lf 516145) (lf 9002650693891923230728) (lf 516145) (lf 516145)) (lf 66528037642313) (lf 3391829)) (node (node (lf 1026919682631049348) (lf 8043744288718243676218) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1786062) (lf 9002956940865608237068) (lf 1786062) (lf 1786062)) (lf 16175145169) (lf 837748699420712976))) (node (node (node (lf 110512261111941) (lf 6198817663272125448220) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719377) (lf 945832893064945676) (lf 3288719377) (lf 3288719377)) (node (lf 8120901717) (lf 8560235090792355086362) (lf 8120901717) (lf 8120901717)) (lf 3162371)) (node (node (lf 44531361882121) (lf 7600842271570151194654) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 1157552658589745188) (lf 1531963) (lf 1531963)) (lf 17114587343) (lf 3391789)) (node (node (lf 10478164998020239958028) (lf 9150666016837537234984) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 9224119709167897591816) (lf 1515697) (lf 1515697)) (lf 8855486620552901755048) (lf 3260771)) (node (node (lf 1035927981531652230) (lf 8855401035659521736776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040730831) (lf 9224065669270903930894) (lf 16040730831) (lf 16040730831)) (lf 1135041811574325428) (lf 981879282806915107))) (node (node (node (lf 42332338626571) (lf 7379454319987958022172) (lf 42332338626571) (lf 42332338626571)) (node (lf 16174686353) (lf 891801246435426318) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694811) (lf 9002902910864219226148) (lf 67626072694811) (lf 67626072694811)) (lf 3211529)) (node (node (lf 14295670937) (lf 9371783745845017919518) (lf 14295670937) (lf 14295670937)) (node (lf 4094009373) (lf 1157562554328760358) (lf 4094009373) (lf 4094009373)) (lf 2105567) (lf 3391803)) (node (node (lf 855771900802187406) (lf 9371846805035894243374) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 179226167279687) (lf 9224011624975863758860) (lf 179226167279687) (lf 179226167279687)) (lf 131956697825452) (lf 3178869)) (node (node (lf 97318121808009) (lf 9372026969911710318676) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448785) (lf 8781541969884674048014) (lf 5436448785) (lf 5436448785)) (lf 13872528070710125068344) (lf 1117012562409111587))) (node (node (node (lf 918828892453732493) (lf 7527109337371195686940) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548469) (lf 108862456250390) (lf 1548469) (lf 1548469)) (node (lf 6241869853) (lf 9003056034351061729318) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 1253401) (lf 9372062969021915398174) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 1157559260223012968) (lf 8523341879) (lf 8523341879)) (lf 16443580645) (lf 3211591)) (node (node (lf 1351717) (lf 8043618185729653817398) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 8560027917512914272268) (lf 4899528713) (lf 4899528713)) (lf 140203907735727) (lf 3391869)) (node (node (lf 1351112876781576204) (lf 10805583894) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 185823505596499) (lf 1125984577425457174) (lf 185823505596499) (lf 185823505596499)) (lf 139105067032763) (lf 8043492064049366286352))))))
set_option maxRecDepth 524288 in
private def p24143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74e3c0877e807f18dc31d898f007e247415583f70c7a18e42ad855d1b1626443168955130e1be468083690bc6169c4b781d309aa2624405802501be20c24c4c4ef06920d1c66144d58c7a18ec5118ccf0a79074e31b863d131a092c31d898f0556362c316802303a61adc35c86530caa1d54341859709aa0f841f28107130a202c021883086d318b431c8637132218ec4c78d8b07ee00fc48e82ab12aa1be431e898d049613bc27584cf0876110c2cb8989130a1d5432984fb0d6e0da40e980230721340631b863d131a092c31d898f055618e42ad855d1b1618b42778349068e1da43b686530caa1d5435c859703a60f94011880b198701d406949558b4a10fc24185e30f9b10446a887668df300fc31e86390ab60e842ae81f91b1618dc3e6863b131e26444c386f9082e2bfc2d386a98d520d5a37cc6370c76263c1d087cd0c72264431e853d0a12150c1bd86f904da169c2dd8b031a162c1c2a28d828df318dc3e6834f0d531bec673818a807f330c01f421b8d4e02be39486f8807f18dc31d898f007e2614221863d131a0f840e086390ab60e842ae81f91b161f344c880af12de063427d826b043616944c380df1062255455f81850d5234041ab49558c7218dc31d898f055a05bc31e855d1b16263431683430a1e35b401181070d02194c3aa8597048235e210dc50b15fd02be31b863b131e2614221863d131a0f8431c855b0aba362c4c8862d068e0cd42d382dd054e2bfc2f1853b0a1e14243b3876915b62c0c32886530efe1d5430c85970916086c126887b12aa202c03b8239013a02ba01fc03f1b1314b427d403f8c6e18f431c855d1b12362c31d898f13222bfc2d3803f12dd362627784eb09f614b46c4838e9b1b33640f5403f8c7a18e41a383430aba063401f81ea9b1718dc31e898d0c76263c28f89850a42247428e84ef09d60e5401fc03b007d1a1e32c86869b1318ec31c8347068613ec2dd851b031a079a6c3c1070d0a195c3b785de807f00fc0034d85851216ea6c1c3531b0313dc3788d7b8ee61ce2057c0af15d618dc27784eb000e002c514839106fe2612057c0af000d35e60f68954815f293c1a484ef068e002c0698d7b078e02bc1168d789aff04f46bec6970cae1e1c30c4d7b94de18dc2778349068e28a406880b7101535e60098adb0c6e0d1c1a18ac5001628a40f281c3123935de28885869aeb144c1bc465d8ee619726b9ccd5035535c63598cfb99f60d7a6b7c5350bd135b612b818d03c921a66b682d705a621a26b6c86305c222226b5c3ef072125364a6813e9aaf137c31b8d569ad30cd426f81649acf0ba46b2c2f103e9346e26b8d1b1a9e1caa6b1c1ed00f135860d781e49abf1b941954d5d872e01ea470c8e1011e023445e48e191c2022c4ac4d5b831a07aa694cd290ba935661b380069aaf16241e74d558cb21cda4a7c6530ed1253626b86910f021cb235fc7810d7d10764a6894f0c6610726a6c2f31a99354e0ba849b00ee05126a8c7810e3d1cce32b873309ad353e3c6878a9a9b0b4414e8d45865635141384d4b8f021b426a4c1e9003e0e4a6a3c32b1a8b1b443c086e49a870c1c1848d35803e34d26a0c7650d152b2611581f6947314e42f44a37947228dc1a54ac7958e2b241a54d3f82ee34b4275834a8da71dac3694d3d89fa13ea69dc2ed04ae0d2a0afc17302bd34e622883ef072934de00f80069a6b146c0df4d3388aa34b2698c28301d134be0bb8457021534b60bb810a9a5705cc185815e9a53146428b8021000d349e10581f49a4b026421087009a47144c27d4d1985c63462690c51109f51abe04c86af08431d94335441d8842107426b4d1f8866102a68ec2cf03ed346e31786249a3318c4245832b027e1b9468bc7810d21345619587570eb21ba2689c7650eed344610880789a1f082403c4d0d8f1a1c42497ccd5034d249639d84f692471d3433d417f834218e431b8347068605fc0e281e7126217b4497491f8c7a18ec492891f0a3e248a685c6390c6e338a67bccf706b9342639487048c8b1914001464f8d660ffc327871c9a0f00540564d0599921aaa681ccc10d1527a631e863b13d1340632786fa8c97000c324c64b0c9133fe32786b299fb1acc1b08cfb8c9e1c1a67cc149024a026434486698eea19a267bc7050e521ac267ac5090a75262e31e863b0a4614944c549e98a4614944f4460388e2180a679c36119e30ffc677c6ff0eea1c5a676c35719d71bc4320863f8c7e000a674c209033d339e32786a899cb0e841ab4ce3859e1812670ccb90e29336631e863919b132c60018cb10315334e0be8cd299bf1ca438d473f89ee0ff439f87198e9a1c6266ec1ed0ab9336e009819e99b3082c2ae4cd7872e156a66ac4f70d5a1dd439d4cd3843a06aa668c1c50351333e27c863d0c7613bc275850d0722150a666c013000d332e39f84f699931dcc34f4cc789f2331631e86390ab5330e31d8639082e16e2660c7650c8932fe01a80d0997b00740034cbb8c7a18ec31b8945127e15bc4874cb98ee61bc265bc63b0c6e10cc2e94cb5850e16ea659c00319631a7c3b9863e995f00540034cad82fa13da655c73b19531dd437f4ca78e7a13da652c4350ba5328e3ba86ac994318f431b822f0b11327e0be81aa993b18ec31c86370bae174c13084f90b75326e28c85d499330d1c1a181ad03cd) (ReplayFast.packedGroup 6 0x5bc34281068187036c2d2840d0c7a18ec061846309fa142c29d803b0a79118e27784eb071e118c32a8cb515fd118e00b8005068e0d0c01b81e7069b0a0c07740c38186036c2d2863d0c6e13bc27584df06920d1c1a18335072203441a6815b08c628a457f8a6f070e195440a81e9036606bc6ab816711c1118e31e86390a0615721a6c4ef068e0d2406180d109d6036c1a6840d0686155c69684628cab18f431b86550a3e35e232ac63d0c6e35444e4446389d613bc1c880050c7a18ec07784630a8221ec4d9446389d613bc1c88637106e10744e88cab102a1044498441d868e0d0c6ad44118a42263a061c00501b616941a6840d0c7a18ec31b84ef09d60d241a38343067a0cd4041801500360e4469f80eb01de030c06984111ada27442a08cab102a24c42908a23004a20da208c4eb09de0e4431e86390c6e0d1c1a1815b0aba07a4281850513a228a456d8ac51956070c49840c3868e0cd419e83431a7e13ac27783910c6e016c03b807302b620dc0f489d1195620541f280c282b718f431c896e818705c421f85a50c7a18dc156815b01860314013824d1391056e0b884830c7618b427584df0cde19c433986510ca6195438f877f0d021cc42088619020e040c1fb82e1004e10d420e40db869a120c206863b0c6e281406d883b0882118c00280eb01de0ec4454863b0c6e18b427784e706920d1c19e8145021a25f44e980cf073e276c40c8127025223fc4d884ad011a0bdc26b815b0d361caa4e9c6370c7618f44fb862d09de137c1a48335072e27cc4188819049a0f3c2b285930eae195439884d7094a059c47f497d8c7a18e41a180150036274c48e8d6d12df13f42ae483189de0d241a38830915318dc31d863d13ee13bc1a4834707ae0f944ed8819076220c604f80ce88c73644231472789ae16ae340876b0e5d118e31b863b107618f4206863909de13ac1a483470722274c4e5846301a62064013896f09fa20c42ae89b3145221ec6ca446387620d3206dca050c7618dc1a684831b3622a41718d990b5625f406d8463000d1a6632a867288c70d1c1a1833d066a34fc31b863b0cb223fc4548d9f13b60e5c09784628cb313ac26f834906860cd4696801502cd118e31d86371b3a23fc6d089db072e27cc08984a5027a103c34c84630cb21c9a6d0c34706860cf419a8d3f1b3f18dc31d863d13ee00c400a8039006e20644e589450a8202342918a689b3b137c1a4833502c536666cd840d1b3a036c0038d99196b140c65a4d9d8c7618e431b84ef09d616f457580f100160e44514837f1395366e31d863701aa036406b897d0b56001c6cccaeb09de13ac6cc80390721366631e863b0c6e272c1bf837d14522bfc01b8540940b18ec31b816d02de22a441d80d901ae28146cac5ab12f9364e01c80068d371e3434d434d9b2a261c0c9863709de13ac1a38343198a141427e838f1b26169457f834d0a4224c40f381eb1b2f005c6c84d95832618f431b84ef09d60d344e4838f09fa33126c9c63b0c6e13bc275834d071e272a4c2c107130a04fa323c647000536460058006957f25bc1c38abe9b0b13ac27783910c7a18ec31c84ff0a8236144d94d8f81ce001a65ac63b0c7232d20c1c18304360d526c5c0d3102d35e629289429aa3148449840d98c7618e406c80d70b7920de27784eb072a18f431d8637107220ec65588369a9300a45114d018c7218dc31d89fb0c7a27e427784eb072a273428f80271445333e31d86390b7603942dc4289800a0a2428380e9006e0672655c51f12de2afe1bf8ae493a718f431d84eb09de0e442a08637139620ec4a2802b12dd274631e863b0a8218dc4fb883912862724292802b1445273e27f863b0c7220c407285ba936718f431d84ef09d60d1c1a181e50722143c29d46d18b4e0b7413985e30da21e043b34991845a06ea33bc6590ced263e0128a22931b32ac27b497589de13ac1a38343007635220ebc5010c7a18ec28781d70a791f5639c84f68327261c4ba826d0c7218f42b081f90c6e1f5431d89d313aa274427784eb09ce064c2d289cf131a331427c84fd08321aa428f89b3196e0e3a354c6a9157d263631c863d041615820c9c9750c7218f42b086370faa18ec4e989d1131a064c2ad49758c7218f42b086370faa18ec4e989d513a225d44c385a70416263631c863d0ac207e45628cc509fa2bfc28f852106a6086c0c349878c7a18e4281855a930b1a443c0867e8a8719543ab45418a8613e42a0496f94360df4511491d868e0d0c0f381e9001a32ba43dc63d0c76064c0c68542906318ec31c84ff0b71202e06484d58ce2194c3408106808f32e437e403f8c6e00fc31d84f90ba900fe31b863b131e18e427584e7007e011c21f8447130e20c420c80df0b75011e01f86390c6e18ec4c7899109d6139c02385a30b4a10644c340479b1618dc31d898f0c7a263431c89910c5a13bc1a4834709aa21ec0b6848b05c60da430c832505560ab43bf8787123a20c432886570ea61a5c2cb813f07c20f9402d89851016011c06944d58c7a18e42ad855d1b1618dc31d898f131a18b426a85e30ece1da43b786510ca6195c3bf87550d0a25bc418816f020e008c4c4880b198709341f2859692df18e431b89910c5a036406b898712de120c37cc2dd0c31135615682a71062035c4b7436985c6122c2f186190ece)) (q (ReplayFast.packedGroup 6 0x1e0c32d86510ca61c4439683d5002a006c0698d3f03ca205c41c894301ca27421eac6390c6e18f44fc848b02da01c43f2863b13ee18b42778349068e033c40b83d90006135c1dc864d0876110c67d403f8c6e18f419a84df0692058c47e80df0c7218dc31e89f905c6122c31d89f70c5a19bc30c897b04c220dc01f80f31071037e31c86370c7a27e4171848b02da18ec4fb862d09d6139c06f86510efe257c337861912f6168c2d289df106e039c41c8447055a040c33e86810cb6194c390872f000e10641fb896f072e10044ec89eb094e135c21383d907aa0d6440b89c9006a026a4b7c6390c6e18f44fc82e301be19443bf848b0c5a18ec4fb866f12f618642d289df02da1a4409e80e7021a001c1a489f1073e044c47e80a51ad1257e0c980df0ca21dfc34886390c6e18f44fc82e3091605b4038863b13ee18b42778349068e19bc30c897b0b4a277c073867300ce205c0678caf01a525562828cd891ff00944a145df8c6e18f43bf863913f20b8c245863b13ee18b42d28618854f05b409f40df8c6e18f40b6863b13ee19fc06f8839088e0ab408140df8c6e18f4153897b0ece18ec4fb834706860cf419a8d3f0016037c4ef843f0bbe0aac4a18037000d177e41b86370c7618f44fb862d0bbd0a9e33f86370c7a18ec4fb88ff10720a9c21f844313be27241a38343067a0cd469f80dd1b250a9e31b863b0c7a27dc153863913f2169c31689518ece177a47fc2a702da111c08148e58c7618dc28c82990ba901c60078071000d1ae63ac86b891c305bc4c248a98656041437388938ed61a0243dc00f000d1966373832a86db18f431d8637068e0d0c284853b0a0235842c4436b8c7a18dc1a38335035e161c11c4155800a18f431b863b09be0d241a38343066a007400f816703d2079447e850d0a020dac29d89eb1ab203d44ec808d14a5039601286370c7618f44fb82ad088e18b427784eb0ed201dc1c9851d0bc101de002863d0c6e137c1a483351ab200744ec8a0f02ce023447e40718c6e18ec31e89f70cb220e4156844700b618e44fc8343067a01dc19182e305ba0b84453897b12a205046a980710326205c1ef880b0046009c01289c9128625d46b6818d0a62007c4d940778c6e18ec31e89f70cb220e4156844700b618e44fc862d06920db4266848b0906121c45389df03260504072807700e625ec4a888170b4e09143688d6911fa05542f1851d1016009c01289c912ea250a405c16f1015195e340876b0ce105560b787690ede194c32b86710dce1a14062832b02aa040a368c6390c6e18f44fc863b13ee03944bd85a7107213ac00e8015003635ac3e689c9139e009c514436d8c6e18ec31e89f70cb220e415684470c5a0db400e801500361f3428e85e10c6e18ec31e89f70cb220e4156844702de016c31c89f90c5a13ac26f8349066a1d9c3b786510cae1a4434286730206229c0a0816311fa03d44f5843507ee2554368881593be03944bd47cd89de13ac1a3834303d20e4c4e8436d8c6e18f426f83350692059c47e863b13ee196441c82ad088e05bc31c89f906da27ac07a8103115219fc2d1865110290db631b863d09be0cd41a4816711fa18ec4fb865910720ab4223862d09d60dac21a83f706da168c20b85df0f9a277a1b6c4df09d618dc31e865910720cd41a4816711fa0dac21a863b13ee0ab4223816f00b618e44fc862d09de22a4079803f10f61744204839f1aae06d40108023020e056c33f85a711250dae31e863709de0d241a3836d00320dac4ec80d11392205c013808d141d22a631b863b0c7a27dc32c8839055a111c0b7805b0c7227e454781030b4a169c33f89df112725ec32880e50d2219cc453487b8c6e18f426f83350692059c47e863913f218ec4fb84eb086a100423989df0b4a2aac5378149151d20de31c86370c7a27e431d89f70b4a169c4ef80df12f51b5e3c686d68cb30d1c1a1833d066a34fc004805b0c7a18dc31c89f90c7627dc00380370072196401880151286150432a88fd102e0aac5018a8714d209240aa81491a322a940a088a6902b18b43bf86188b732bac547863d0c6e13ac26f8af7086a107621189ea82b70ab46c340db820e1dbc061c7350d09026e31e863b09de13ac1c8809b09fa15040ad820b1365026e27584ef0722036c061863d0c7618dc1a48347157e27244e589bb0b72280c57f85a712e6039406f80e7112620dc156841d1262092c208881501a6034402d8d19000e026c04e88e50602257a20ecabf09d613bc1c886370c76272c06d85b915fe169c4b9863d0c720d1c1a181eb083a20ee282855c8b73036c275863709de0e4455f863b139618f431c8347068619540f581e9002614142dc855b0aba262420e8217102a25cc2d38a4f016e1be453745b98a0a18ec31b89cb0caa18f431c85b9145120662918d488b73169c2dc89728df3006c003467385c604fa337c5a70df1036e31d863709de13ac1c88d85157e272c6c2850301860d1c1a18d8d0c6e13ac27783911376105c6c289870742168c316865512622bcc15583510de2190438a83fb08760da46678892818718ec31c840d01b61694061866f0a7a13ac27783910c7a18dc1a3834314522bac1bf89c9199a19cc49881eb0e3f13f44d946738c7a18ec0e085210a822bfa337c0c31b2116e60c6855c8a7b140c2dc44638cae) (q (ReplayFast.packedGroup 6 0x27ec1568443007e147c316852c807700fc31c86370c7627ec01c89cd0a3e0d2427784eb09be0d1c1a1833501a2206c0d7801f0216059c41e8901004e283c511808b007608e44b641af836a18dc31c84ef068e0d24068881b007218f431d84df066a150401d83cf06a206bc11c43518c7218dc4ee803f12da15c41b541b58c6e18e401c8abf139900ee31e863b06da150201cc1b506ce0f5c0da83510aca00fc31b86390822206c1f2824d0c7627ec316803b0072251c41e85210556111c29ec5950a5b1d5c3ac876d0bc10f5e27784eb07210dae31c863713ba18f44b6858d011e29aa0dac6390c6e27741eb81b50822206c31e834909d6137c1a183350216059c41e8901011a283c53580250b1a251c4ba852d06d50f5e0da803f07ae18dc31c8411103609340b8863b13f618b41a484df066a008c01d8167128e2404290808d0b2a031c21fc75b083b1cd433a4411869213bc1a38cbe836b001431c8637007e18ec1a383350aca15c44b68239036a005c694435189de137c1b383ce806b18f431d834909de0d1c0688035006615021a6c24d07ca03120c9c34909de0d1c0698015019d056e31d86370a16174a0aaca8708462bca093c81b0822251a071c4ff01c9038601f86390c6e13bc2758347068607ac1c989471032273206fc48b1afa19ca06ec7350d2d03661bc83730a1a0e5206ac63d0c7213e42ae40bf8a0613ea038c0711146222c08e885a80e301c446f81131355026e1e3839e80ef34542cb4071822e044447c403f8c6e18ec31e89f7007e229c06e807101b220e40b78077004618b4223815a80e301dc06e84e700e20cf41a486370c7a00fc453814509be0cd404d8015003216e40b382cd08e604d204dcd9100ef03740388077017e293a03bc6370c7a00fc45380d501b2026c00386370c7a20e42778347069201c4069881702aa250c4e8802500ed026e31e86370c72026c4fc40d58c7618e407080e30b7902fe31b863d09de0d1c1a4807101a6205c06e84e7067a00fc453814509d628a405b8a6f01aa20e401389c9017e00141c883c7073e049c05640bf8c6e18f42778347069201c4069881701ba28a401f88a701aa20e40128943017e0d0c003801b0da20d340f240d589d60d0c69640bf8c6e18f42778347069201c4069881701ba13ac1a18987145202fc4a180251a5a20e205fc0710c6e18f44c380dd149e18e44fc80bf1392035404d40dd8c6e18f401f88a70c7227e431d89f70b4a169c40a40d58c6e18f42778347069201c40698817007e229c5148027016e20e453780d5197902fe27784eb072a14c4662403f8c6e18ec31e89f7017e277c21f863913f2169406e803f021a0b8c245816d026e18b4005813d000e03ac3488037007219444a186550ece0aac2f140bf807e18f431b80bf13e211cc086863913f20b8c245816d0c5a13ac27384190b4635fa06ec63d0c6e037c06e89de81cf1904378835081bf18dc31d863d13ee0d1c19a833d068634fc41c82ad088e13bc1a4807101a6205c31c89f902da18b427585a50bbe194433f8767020e178c013851d072a272206ec6370c7a0d1c19a833d0686037c69f883909de0d2403880d3102e00fc05f89f108e613ac26f80e7000e10740c98025128625d40aa852d086a03744f580f511f9064e31b863d09de0d1c1a4807101a6205c2758a0b00ee019c6b58192883b18dc31e8347066a0cf41a18d3f107213bc1a4807101a6205c27584df139227440138155143e10d420e8a1a81cf103431b863d068e0cd419e83431a7e20e4277834900e2034c40b803f017e27c423980e71392009c5058a1f00ce10ee1fe84278e2a0a2632086f106ad039e31d863909de13ac27383950832039c27f85ba817f116405f40dd89be0cd41a481670c7618dc275801d194902fe01f81370c7a18dc31c89f909be0d2419a839f025e059c05283c7000e002c04d403f80e218f431b84df06920cd40b188fd007e27c408984a5146a037441c86370c7618f44fb82ad088e18e44fc82e3091605b4038862d09de0d241a3813d0d22194433f872d020e135c01180bf1b15037631b863d066a137c1a4816311fa044c31c89f905c6122c0b6862d051100fe31c86370c7a27e4171848b02da18b401f80dd10720a2641b8d7e81bb18dc31e863b13ee00fc31c89f90512277c2d2853d155500fe06e803f000d0a2631b863d066a137c06f834902c623f431c89f90c7627dc31684eb09ce111c15680f513d6100423b85eb0512168c20c428985c6122c30a877f0ca2254206ec6370c7a0cd426f80df0692058c47e814d029603744ef86370c7618f44fb843f0c7227e4171848b02da01c431684ef06920d1c1a1833d066a002c0698d3f0bbe205c41c8651055a19fc372872d020e0cac06084d681bb18dc31e833509be0d240b188fd0c7618e427584e701ba039c41c80f513d6100420c85030b7500fe31b863d066a137c06f834902c623f40a48071068e0d0c19e8289007e064c1cd8831102e019c5178015003634fc50581e511fe20e201fc63d0c6e0e5c01f89d88513037c0a4813709d60d0c213843b1a5a20dc1448a6e8877001409b8d30884f0d1c1a1833d066a005400e801b1a7e1f341eac50101cb142c27d403f8c6e18f419a84df01be0d240b188fd022226bc087814d029201c4277834706860cf401f877d0efe) (ReplayFast.packedGroup 6 0x7e44aa86a88c2b14ec32d854085130d8414486fc8063142c28884f90c7a18e40188ae915de2b34572854502fa13dc2ae89550e7207e455c87730d0900c626f84e708ee142c48e803115be2bec30a8423152518562888b050a162c041f084eb09be10d42d2c53b0c7618dc2eb8655051615bc2b68766806313ac26f843500610f5e30a86410be500c628583e1123a18ec31b85d705160e7c1ce83b3006207dc25e82190ca6055438886810cd60f5c28f86e4806318dc31d85d70516142c2888261193a169432986f102fa15140aa86730a8a05f419a84df0692058c19e81f30ca2354c31d86370e3e1da42b780310a7627cc39e89788ed318f431d863913de1a444bb89ed0e7b169c57f471f8e3e14ec552845f15e51c7e31e86390ade17bc20888fb114a044c55245a58a16144427c863d0c721c7c39e8cdd0b491d9e67e8c9e8b4b18f431b85a5154a2bcc22f896513ce15bc4f1473d95ea2aa457e845f13d224d204cc63d0c6e0262390c0b3002a2afa38fc6390c6e270c4de85ef13811c4667b8c9e897b18e431b84bd07ae268c2f789a08de32bd42118a8a8dcb148c49e40d583da0352368cca30de5149627784df068e0cd453a8a5d14c21444285823914d60f3c53481f7073e116436882bf0a2229ac2a2850b14d205f431e863b0c6e175c14584f70e761cf43ba87650dfe1ab43bb81ab035217f41c6856f06ba14944eb46d1883607dc15f854502fa18f431d845909ee1cec39e87750eca1bfc356877706c20d7c2fe838d0ada25ac29281a6897b18e431b84bd133d1a5e1a1895503cd1a4631e863b138a27b4292893a8be718f431d85f28c93000c32486b08d0b1a7c0e281868d0318ec48e83e1123e19ac2918521132d19d627b80030c921d02339c2191ae5169629d85a50ade195631e86548cd714ec31e863b082217c448f89ad0a4a2652208c63d0c7618e4208465b8c7a18e40d1856f128217bc49d4655926e27a44df453b8c7618dc01f86550a76148c4e5465394fa108c568465183561ac435987290dc21c143a7835d0aee147c2918cba8b4b18f431d85a48c831484291895c8c2b18e431b8913122217bc48545f392d62434292895a8bbf11cc20545b989f218f431c856d06c21bf42ad877307421bc42d5c37d06a516964b489090a42259a2cac36100061bfc3ba86428b1b17cc2fb80308a8318f431d85411316260429089828a8318f431d89191236147c48b453d99aa06a229dc63b0c6e19544a2452d838a0a0c56144d58c7a18ec4b189610a3e2562267c639127227a44e044bd93ca17c44f344438e8613da208c9f5128214944e343e189de13ac1c743d78bf217d4018438d8aea15c401f436d82fa24ba1b5c08d011e23021b3c63d0c6e23b4475856f117d02664ac89b90ade26d2029c1490132000c660866a80a3014c002805086a305b415481068557009c12280651015075e12c80ce836b04d420584bd02cd06be1fa825f01a1056e1f7848f09e504fe1718616824f10f407a8102821705c40338489027d03860b682df00ca04fa06dc0031a060482039c4170811010e156844709ae16ac08140318062010c022c0151b21010e31b863909de0d1c1a4804301a6206c1a184eb021620f4680863b13f618b422382ad0a3a01143b587690bc1011631b863909de0d1c1a4804301a6206c680851d007e18b43aa8cc28087003c00380310c7218dc31e863b09de13ac1a38343003a006c1c889cd157e15040f285010a1614ea01dc171055a111c26a80c6806f08b40fb4031806e00c401ac517196d00c60188cb514de18e431b84eb09ce01cc53240318c6e18e42778347069200dc0188035071a034440d84df066a059c480808d13ba0d8c0ad4039801e03ba01ac03112aa00dc31c86370c7627ec01f834909be0d1c1a18335006a14844a381eb008a206c0b38901011602344b689dd19320d8c2eb4035806218e431b834909d60d0c01a883d0072042a01ac6390c6e18ec4fd8447006900e601880370c7218dc1a484df066a002c021881b02ce24040468d5913b900d601c8023007600d201cc9550c7218dc31d89fb007e0d242778347068603440f58126806b18e431b863b13f60ab4501803f0c5a288c08380390d0a1cd43ad85968063038401f86390c6e18ec4fd89cd0a3e00c401a8a22806300dc286803106ee10cc0188d9101b5038631c8637139a0d2427784eb068e0d0c01180d11036009c085883c81b732d451486390c6e13ac2738a1f00e7106420789e0806f18dc31c84ef068e0d2401a80d1103618f431d84eb072201cc4e68abf03ae140467a803680e713ac27783910c7a18ec070871f0a8100ee01186390c6e18ec4fd803f069213bc1a384cf099a0f941ee881b13aa033c022804300ea01cc02d8947107a254c45582ab05be238201cc03f0c7218dc125824d128e011440d403789de137c1a38335036900d60058007006318e431b863b13f600fc316834909de137c19a8039139a0f8428f84430076008c00c8167120200d453480db107a00c401b881b128e093404682ab13ba0f3c2b2853c81b705ac31c86370c7627ec221803f0a3e18b415680db0bc100d631c863709be0cd401d8017003200fc31d89fb0072273428f83e10c7a18b42778347006a150440d8037049a20f40d785950aca06d61e7823906a106be31c86370c76)))) (q (q (ReplayFast.packedGroup 6 0x34f401f41b18f1a1b1a0c9cca90d4106461f284d70e621d643ab8cc2809f013c0fb403f832200fc4728acc8323064431b86390c0600fc4728adf0362064a111c2cd03ed064e31d86370062174c01f819315b2151456a841b036b13dc0d5873a836305ec4aa8ab483571dd437f819586fa0d7a0bfc04706bd039e116801b037d013e1668476807f00fc0278d0b15dd013e01f8d0b0c7618dc01885d302fa1754145841b03262c1407387750e760684580804f03620ed453a83e1123a14ec2b984f6809f00fc1a48d0b0c7618dc01885d302fa1754145841b03262c1454981a1160213bc275834706860cf419a8219071a08740f9836114ea1c0c382891d0e9a1ca433d86b101f606a407f81c5038e2b1c5158195002a0e3c027403f8c760d240188637007e17541458ae5032605fc35986e10e862ba42a28cac82ff064c574817d035606a46698219038a071c53081f31572286c0ca8cae81cf05f40bf403f869200fc0fa81f7043206c41d98557073500fe31d86370062174c2ea841b051605f40c9803f01ce2bf20bfc6ff0d5a0d841c681aa807f18ec01886370baa174c20d828b02fa00fc073c54501ce0d9c1b040e78a8a05f44c6403f8c7600c431b85d504c20b3427585d309be10d420d828b02fa064c31c8a8b15520f840bf80e7080216f458184f70e761dd437f86790d5a06d41b080fd035606a401f84ab0292070411140e7873e0e7420483b307421034073836082ff2554561837d02fd0d9e1c68d72869300c427d41b582fa1bfc356835f0a4606a20c9c0310c7a18dc2c48235032606441a4833508e60b340da428986fa0d3a0d9c37d06b906c6018863b0c6e17542e9828b08361d9a0c9c637006218f42c38589046a08641d98ca10c7617542e9828b0836064c52e8acd14fa2a641b08059029234920c9c17d0ece298454e8a8100b2052435781aa81cf0df407386fc832300c431d863709d6137c65240d588be0ffa018c031068e0d0c0c9850f036606c40038267032203520c9c50b068e1a5c018418580160792018c5190062020c19a8347030a144411c41858a2e06140fb82cd0a22142c26f84ef0062020c1e783491ad20f841448afd08c22a941b38149150d0616018808309de137c0c28511079e2b641eb81f70062020c1a482cd099d0616285819303ee0b34018821d057e020c27784df030a14441e78aa90ba20164545840b080e052422c840d024a0e6c34583a10eca1bd41ab4185869200c404181f7059a35a410e81f303f218f431d863704ce09b42888aa915fa175c20d8a8b029206142a081a3116a22cc28f88ae830b00c410e8ae902fa0dec1af87030e9a19ec0c281a301f91356239839e899f35a454c8367029229f20c5c17b031512f63a687788327145c28c819288c32b941da8afc851318ec1444411842207d21ebcacd076a2b620c9c0310a22137c2778083079e139c6858335068e064a144c5f30c82243c28f8906832708e40fb82cd08ee0e7a0aac2cd04d5035600581ea806314640184099831613dc6bd869e8063145c31c863719c618e429285110a1600c416681f7123a0f8404c8ae915de2b9429d86810cd617c42b680d50152064c09a40998a4a00c4166826b0ba2142c1f0891d0a22026456f8b01160a2a4c2d284230bbe2bea04cc52500620b3413585d1051607dc10c850b099e026456a817d03561ac4394871b0bbe2bcc0aa84bd030711641ff4099859a142c1f0891d03ee18e429d86810cd617c42b680d50152026409a40d59266148c4db40318a4a142c2888031123a03545748aef159a060c0c9834909be0cd426a419387c22474572853b159a13e431e86390d0219ac2f8856d0ab625541cb8ab9038a24ca0c1c50b15ca144457483e1081610241cf85d104ce18540c180a71b1d060e31d83d681ab1494285803107c224741fb85110c5a0d2426f833501aa2b7c5808b050a76060c20d85d104d615040b182ff0b72104414481930d210a2623e84a308c2188439287350f21060e1a484df066a102c203840d02c605f42858b0109f218f431c834706860cf419a855d12aa064c0fc8ac704d207141be826d0305035629280310692137c19a82890a5a03542e8826b09ab058c0c9c4f90c7a18e42ad855d04220e5c0f6819281ab142c1a484df066a101c206816301322b540be84d501aa07d4134826d09f218f431c855b0742194226ac4f90c7a18e40f9855b04220e5c0c9c0b3032602c204cc50b07c2247429d809901aa19ac2b683e1123a14ec27c863d0c721a042f8855b072e0df44db40998a160f8448e853b09f218f431c80990be615b466b84d481330f841c68cc7072e1c8404c452d8a4a142c28884f90c7a18e41a484df066a2b6457e817d099e106c2e8826b04ce058c136852d19ba07cc0fc818506c20d7c1d98720830b1bf43b9869f030a255456144cf8a4a142c1f0891d0a222bf429d8ad902fa13e431e863b0c7218dc2eb828b099e12a42f6821903561acc370874319ba1a042c684f68bdb18dc31d85d70a22142c57e863903ee098464e8b03044617cc3208911120a169c48742238a7618f431d862d060618943c5878f0f1a1d643be86cd0446090411e8411122a24fc307866e899f14ec0be84cf0bda13dc39d87750dfe1ab41af89e903510a26018840b0812106c206839d07420e7c1d982888ca3) (q (ReplayFast.packedGroup 6 0x28dc0078d1080df237c105806e8dab004c0ba81771a6101be3d088df03f2103403788ed09c205e40b9817509d205dc0bd87a30f321e5c3ca83a5073a363c3ce82db054a09c436a80c301ba049c09e87a7021a0444200879f059e11da3d0c17b02fa2ac4276817909e2006c00f801714ae2adc1c88a1506fe02dc3d0406f82f605f4558800107420d5c37a861d00de23b400d801714ae02dc50a48ed82f605f4558817902e6001c0058a15016e295c472c22d0155237e0bc817302f605f446f8ab103ea07cc166822f045a2a5452b88e5000e002c50a80b70f3223ae0a48a7891cb05ec52b8ac102fa2ac4270817309e2007c53c8ab7079e05241da87b491bf004c2828283033d22fe67083fc91730dec02848b7884633ca366c1c3034e1b3435548b5803a0f1c05648b382ea05dc07548ab87d6160412a84ee914f0df4293835d1a121d22452c51b06e9228e224888b897213ca0b1c30b096e04ac0b146c1856a13ac2e38d3c8ce7142436042bd857a19ca432c6bf03fd01ae432806700d62012432c86500d21fca444c25f01a514c62988d8890b711c41ce4841845e1d3241ec1f3061207d241cc48f092a102241bc08100f6096406847058b32157a018c0310e09056e018815a8cf300c433c44f3806213ca1a5c031069520c62778255103708140f948198742205e1d9839a902b0afc0fb47798ef223da3e6c11311111e4602a864a8d2f1a5c1fe421b86aa086c0c44427881e109a3c5c78b06ad1e3e44a88e7022226623c6c8411172045c45b478b82f6360229ec17d0a791e060e381a6833b004c0ce477f86f60d723bcc9a90222228203ec00f00f91dde20783548eeb08640f9477382fa33546694135859a04d23b6c017000d1dae02c8cf88ed311cc1ce47658bde237a37bc417080d163649689310ade241a2c3c41b06b50136005804c89cf106c1ff44df801e34da1a4c1c5034d0d1e38c83fc866b34140d34183851609b4133404f80321b9a01fccb906a900c6018803e806b060c1cf4031809e161c27384df00620d242828035066a0dd41bc839b073e0dec20d83a108b20d4c37b80af0e320fe455d817b09ee342c3b24335868e0cd42c3858d009d1d9657a854515f518f610d818a8c6f0f1c39a4587806218f431b83c50b0d137e0278347066a137c01f83c50b1b0f1c472823889bf013c2c684df09ce00fa26fc4df196a1634581854500620e6c1d0803f06ea0dec4aa8ac502f6360a273c347066a007400f823889bf32d46858b06809f00fc01884e709be13ec0f98557073a00d468e804e8ec3151433a475f843a069a3acc0590c950fe620783f88eaf00646c8474d842207ca3a3c50509f51d160e985bc8c9f193c64f474382fa329a34fc0550d3d1a3e02a868e8e83159c27b473d8d42328c0d4473b8742158239cc6710e6f224c083446388c60caa39ac3b107351cc600b81ba8e5f0df41a9872d808e0d72395c3a107351ca60a282ef01dd1c9617481448e47114422483708e4302cc056825301a51c7e5438a8506951c6e0e98d5e8e27106c386c40d080d1c2e28484fa8e130a2c64f470585da093c1a546ff8a260dd2378ca4514820d2a377caa1153e0d2a2d7c40f0b5d1bb614581a88dd711641fe46e9803e00745e846e78012001a372c47906ad1b8e1a9821b030d1b861bf8b368dbf086464f46db838e06a220ac41508111b3666486b28d8f33ac1a946c59a120d7a360c4ff09f51ade15683d68d67070c0c346af8cc20caa356c28b04d51a1634284f68d530d7c67783fa81f703ec49186468d3f02dc037469d8382061a34bccdf0d4d1a461d983748b2308642c8858a8d1f02dc322861d00dd1a3620783fa8d170504040468599be0fea213c42707f51a0600c804a8cf7164c2a185e8813305ec04c416d82da2532155c3e30555010e0b7804281bf05b406f43698c620da21a8c44106a1049e0b78126827f18c409f466f8c6619ba31dc63b1add19e615b8d3a8ce718ec51c45e38c66178a2f0c6330bc104f60b6813c8c4318bc31046238c5e188a309c6310c25061e0bd8186831305ec0c440c982e20322062c1710189165e31a8596820f05bc083410382de040a080c16f020104160b781048c3318c430c46118c62184230bc6310c2d164e31a85928cd71bbc36246658e6a1c22330c7350d39000e37080028cbf1b84330465b8e521a3a32ac7590e25194e3ac870c8ca31d64366464d8eb21b02321c76b0db519063c087228c731e04385462d8f021b7a315c74d0ec118963a6868c8c3b1d9433246158eea1d1a301c7750cbd17ce3b9875e8bdb1dcc3a244f78e8213da26bc73709ad17a639884d68bbf1cbc26b45bd8e5a135a2dcc72b09ad0cae375832a8b4b1ba419540038c9a000a2d0c6430005163631e80310c6e161a0acc16b02b1031e0b880c6835305f40d441a582fa06920d3c17d034d05760b5815c83af05e40eb434d82e20d322a0c635198514ee2288d6a8a5b0adc6b645258022343a069c17901a503360bc80cc81a305e406840cf82f2033a0a2c1750289059e0b9816682c705cc0b144ef8c7a1682275c63b0bd105860b9816082cb05cc0b244cf8c6e18aa255c6390c3906be0bc81ae88c30cac37383e18ed61ada1ebc32b09ae3554376438d828204ca1b3c6e306550d0e19586ef0dd90cf60be8cd080a70164029403f8062) (ReplayFast.packedGroup 6 0x1760bc817502ee204c41a888f1252017407d4809919205e40b980ad0efe006c5698805144220bc571839b074205d43ce8aa3021e14943f58abd03f2202246fc55103e5205610c881491931cd445ec8bd00aa01643ce8a32917b28b402b879d14a922d6005804a807f13c4276805b00120e545068387007d017e02f803e87f3103c49e83f890ef1b8c53c480582f205cc68340a7814e1dfe2858d3c814f0214276834102f205cc278834502ee029c4028055105a20bc3cf877f002a209e2c681e7001a0e3c025477f814e02144028055105a20bc413886d02f205cc3cf84ed09c20d04278834502ee07a41c9877f00be0e5c43b8acf143a2bc421a8a83038e24a4415c82b01ea22ba43bc345068207a427884ef09c20ccc2388473099e2a8c54b8aa71426071c43b477f8efe11cc55183811425209e4138ae080bf05e40ba805f10220174446477f943a0e0457840a7810a13841a0817902e60cec2788345066605dc02c8057145a1bc4417879f08e228f451d886d1492133c27788b50766029c0558219021e16340e081e7034e0034358804b1a121dfa2c6c4ed02f213c40bb838f00a1043e02b8a3b147a291c276834102e605d42788345141207a41c981c70702217c08788ae814f28ec51e8a4709da0d042788345002a029c50481e90726071c1c0858c916b28ec51e8a4709da0d040bc817309e20d140568015141207a41c981c7070221de49889270ada24b2436c17902e608d41e680b0905f05e40b988b4905b298c2398a5483030064276817909e205dc1c7818100a1209e2398a9a901b34140c3480986fe201e0e186e2900b0d0419d834506661bc42398a328fe72a6c1bf8a128fd705e40b9817500f201fc002839701591e5e007807a8cbf05e403e465986fe00fa0dbca11038629e20c2c17902e605d405580b1000a35720c0c341068a07ac00b81e6807f003c01f40898206224c32c408582f20ec403e406183f2062a01fc17902e601843fe81850112232401f80fb115e06b445e8005015628b4043834106760d141998013146e01bc0ba8177036d018601f800b141201840c28797030203ec199834506820cec0098a3700de05d40bb8085036f192c00186a70df621da0c0c08902f22024406818104c2201a0c0c00b14120614009800502ea05dc13680ed081a060432f835483030ccc1a28341067628dc0bc81c10396291c28781bb030207b440240fb82f205dc0e0802500a2282201fc00502f205cc0bb87eb104e061404487f3105e20b40db8a3101f6106c1bb8a3d08462904203840d10da00fc37e486d86ba00140bc8173076602340568a2c81f701bc04280fa8f2f05cc0ba82bf022204b45194089830a00141458797043202240e0851903791e5e00288de8113004c044800b14110216042895114590226199834506820cec51b817314620614037817510da180c016879703121a9c044864a8f2f05dc0b98a3100de05d413680ed081a0d5437d800301132544516808900a61e5c5194951800a1e52436c17502ee1a843798876834b10340764185868205e40b9833b068a0ccc0bb8a3b030a01445048013146e070c40188af10561fcc4a8886d034925460ba81770d621aac0578cc910ef0d540c4840d104309b407647f3800a05e40b98219011602ac516418586820d14009818480c3008c1a0817902ea0d140bb87f31042009442f806110ee06b400981e490ef05dc0ba882102e6212c43b886d81e628c2030c17502e6212c0bc87f3000a02ac436808b1459017e0bc817500be01843f9494d870e0df450c4947876215842ff839c928b0adc15781bc80230044674470b89fa1c2a4a1c3b50365195e1568447020a195c0634941856209440d681e8927f117c1fe445188a211241bb42158bb6175421684ea8427084c10a834a927b33841aa42759a8e09d249dc3c70735112e28d801f114a0de422583949273143c29f4937879a0e6a49ac42307f5246e25983ce8f8b050409647c1855e00c2261c20903e90c6618c84c302c91e9620680ee8f371f1404587b88f331e6c3da891b0f311e6e3e0879b01221e923e0c08b12361f02499c14501d91f9628384fa8fb31f9449987c50aea1f62499c56f0ada1f02497c317061a07da3f2c7db0fca15c43e347ab8fb61eec04687aa923b0e6c1cf837506f223fe25888fe9237023c04687b0833700140fa81f30336067c48d82e51239247e0fa81f3123b0c24128834a9237067c15b819a92330e1c1a948a5803e229248bc0b70059197e32f802c922b004c0cb4913840e07d2488c4bf099d197e32f86fa921f10cc2ed4901889e34b247dc01f0a360de447d8900921b11c420542e783ee0b9c0f9490b844a096c0f94909841e07d2483c17b02fa0094154846188c20732482c74d019d24061cf801f0736229447fc44b02b523ee25884b9073d23b615a80bf09d501f6108807c91d7146c00f88ea860f07cc18382b10f4523ae0dd82b103ee0c1c3d3c7a703ed2396260816691bf14640df47a783e61e8e12b82e706951e8610081f28f3f006c47241d594f228440bc8177002e00340ea406f868205e40b9833b068a0ccc0bd817d00de1b5455888b3000a003c3ca8a3714ae23b43cc879d11d62a523cec17302ea1e5e166812c83ab0754024479582f205cc472406f868205e40ba833b068a0ccc0bd806f0daa))) (q (ReplayFast.packedGroup 6 0x2522153c0df02da0b6c0bc880f02ee20cc09884ed068205a44b182a7140e13ac28e8077134a18ec299892100a2009451342a78262258c06f816d05b605e44078177106605cc46b816902ea140c30d897900e218bc15389a5049a02241a184cb08821e244ce86190b6226a2153c5030bc9037e0b682db02f2203c0bb883302e6235c098816902ea0c9c15082ad054a21d446389710b8a01c425782a70b6616dc3bc899d0916110430c80df0f0e0194033873312921e3c1f2855113490a9e0bb8833055a231c150887509da1b020b6c177106613b42d1816d05420ab443a86c1118d05b60bc880f02da252412282db02ee20cc0988169054e1344265844701c2231c06e896306550a9e0bc880f02da2524032824502ee20cc27684f10556264c15384cd1016008c01289210a620e52153c179101e05dc419816d12920aac4c98065048a168c16d817311ae04c4276816901c2238434980dd004a224c4908103057a052c4638633065505b62d182db02f2203c0bb883302e6235c09884ed068226043bc86310916010c1928249049a24844d2863b0aa2231c4cc844707be019c153816d0d2605344498102808726043bc848b02f2203c02189a50aa226641ef806712fe05e440789810ef2010c4d2855113320b6c34a810a8087122c31882db02f2203c0bb883302e6235c09884ed068205a40ba804307ca231c27589630a3a15043ad875d0a8610741a189750542248443a82bd0b8a264c0388445095e17a24c0c2db02f2203c2a78559134a2664033848913021a54153498182f2203c1f2897f8ca60e9a16dc13106420c8c16f813905b60b8c4a489711352153c4d2897f02f2203c1f28177106613b4064880b083a1104223875b133a231c2cb851d114525fe4a4897102f2203c0bb883306820d140118025004e24844c9818d0a6207aa4bec61907be1d1203bc24d07ca01da4bdc17502f21fdc4418131048a0934433854f113925e627083331a42133a4acc54d0f9918e61ef80670b7a18e41d346118262184c2d1817302ea05dc4ac807112a205cc0ba8849060a12942c187cd08fa25e430846138b4604c40b98175022e04744ac80710bf2128c17c88f310b20b5c30989798efa25de6a7862091e705dc0ba8950913b05cc0ba889d022223ca4bac0250552032409c83428bcb13c41a285e51a4213ba4acc5c1017d231e09888c7134d1de6098817302ea1de247ac2f90c4107c610581f0918f05cc0ba88f490eb04c40b9817512fe231c08988748aa7154c27d413182620e7c0fb81f5073a156430388b98b0a2562098c1310a2207d41ce855709f504c60b98175026207dc10c897514aa05cc0ba813103ea082c54a8aa7006e2a5c5568545073e0f1c1d98a9b00de05e40bb892506da32a40e081c306ba22e45094975866607dc1a2808312da08e24b9c511017d25be1e6839e92db0a64135496b849a164a33dc24d07ca19ea35bc4470d6d25a61d8839c92cf0a1c13448f987ca031a3b2c7f3100d17d63b285f50be223e23b2c76511ad1cde39b85de92cb05d40b98177103a10f422388510b86215a0a9c687020d022604483e5049a0f5c195813b083a030c1a681490205022612680888087093422382ad05c6010c044c153029a0222021c2e309160f941268447055a0f5c0a5804292c705cc46b8175060a0bf403885c512fd2586061844512a5257e276817305520a9445888c50b6e0af23c9c7930c4125760b9817505e60be4465895b8b8a01c2231c2a908c52566270833312ab18242674953804e041a0d2c17502ee06924a8c5b30b6203b2231c0250492118a49ec023072524c60b98175023a045c2fa8858925b05e40b987fb049a2362450c17302ea236c08988868b0705cc0ba8582913f05e40b987fb07ca0f6446c857d11a1207e0b9817502ee207c0898824858305e40b4817502ee220c450889f0fee208c44e82c1058618c4156824d07ca0d0c3ae859291eb227c08888f491ff044424588f6905305cc0ba81771052044441146af81e60a84357815c91bb05cc0ba85f90be21de23e6c17302ea17bc2c1c7cd11b90fce404870706b90c5e18b85830a3208e21f7c39507e60fbc2b048c9858e07d2091cd41024522f6249814491470aec2db84ea81a70964069488f80b2000a43bc23503ed1bfe6ba88ff0dfd20260be800287d30ddc1f4837887cf0e741f3839e8c37186c30445798af20fac27747eb859a349a381c2cd03e90d1e11882270695036626d84dd01b1066e282819a821f0f9c41c840b11461022053c009195d017e1a3870280bb043c02e8397014e11643f583b302f205d4679842300be01ec518405f86b213b42788a3100120e44508837f00bd1fae087805d00ae0ecc05384590f3a22dc53b465f82f205cc3cf410f821e01741cb893b0cbe22f2087c05d072e197c51e8057111d03ee07d805500b228ca07dca2d00ae295202ec8c902f205cc056801b100a20bc1cd83a1014e05d440480fb00ba14943f581f9129a0d4c3798ca906be108c53d81b710ed017607d880909da029c1fb88c9105e13840bc8173015a10d41a288050efe0d0400d81e909e20e4c087879d142629dc1c0842300b9249e2a2836c81f72024464817902e602b400d8805105e0e6c1d0877f159603ec087888f8f3a2a6a07dc82f143205e40ba85250fd62adc0fc894d100d) (q (ReplayFast.packedGroup 6 0x22440a688c70c660ab41b38d4f0c4201c418b85310e8e07aa08cc175008605cc4298131011a220c08c806f067613a40b640dd811a05d40218883026205cc429811900de0cec27480dd02db17ac255850312f201c42fb867481bb05dc0ba8043104605e43fb80dd004a21840138891004613b41a084f1068a14c41c981e903d6146c3a3414d82ee05d42768951057903760ba817900861fdc06e80c70cda353c20e888302e6214c17b8177104604c40b688c70cae03cc07a814d10f2226c31085cf00e105b604681750086220c0b9885305ee05a409d82ab06560b4c168886710e615540b680e0855705d40218883026205cc31a862f113a01c42a3816d8b8213ea09dc17702ea010c41182a1054a21e443985c501c1023606e81750086220c098817310a6046417b81790fee1de409d84c5090e05b4046807105560b0c06389770cd90b0e0bb8175104605e43fb82c180de009c36342ab811a181c0b98175026204ec0b6804310a60524548408d82ea05cc021885302f21fdc04688970556022c45c886e8557010c0ba808d112e1de409d8483113205cc09884870f1e131444182d70c62037442982f702ee208c0bc87f702d21abc43c85c5118e0ab42d2832b0d321984063815d0046009c07a889111360d8c29d408d82ea010c3bc813b090622640b98131090e1e3c262888305ae18c406e885305ee05dc41181790fee05a404686af10f2171446382ad0b4a1a6432a80c70046009c448853b06b20ee20b6c77902e605d4021885302f21fdc441813109c20ccc2f585f10c1e02240388897099e023428880bf14da08d4058413b82ea010c441877905ae18c406e817310a60bdc0bb882302f21fdc0988169027617c40388089112e023425686af0d6e21e42e288c6811317ac270833302e605d409887790086220c2f88071099e14442b284ed0682022405f82c10e1613aa09dc1750086220c16b863102e6214c17b8177104604c40b486170efa1e246a7834305420ab443c88c70b8a01c4257862081bb05d4021888302e6214c17b8177104605e43fb813109da05a41a284d3099a0f7c1f283d90f1e227444b85510a9a1de443480890c2e1e241a182a905420ab44308879118e14d42bc88ec811304c4270817302ea0ccc2f585f100cf01c42be84ce808704c40b980431052044406e806701120c74161895d118e111c09d877911fe04fc3c18893020e04c4021811102e605e43ff882901ba019c044831d058604ec47f8779027e1e1c4b088e30f0a150c17a88c105e6232c01180251162250428e85370a82227209dc131008620a408880dd00ce02240b9817505f201c417a88c105e6232c0bc87ff05aa04ec44e816d054f1e342aa85cd09f505b61f2806503fe1b0c35f841d0ea603242cb8023004a14744a088b0827713c41a285470afe0394277406782f205cc098804302221ffc0ba86350c62227447b854d0a9e239c03f806713f903760bc81730262010c08887ff09c205d41998245047e09343c688c1113a153c06e810b8afe255206ec17902e604c402181110ffe093444e8175048a1e342a888e70a9e23fc3bc82d50bea04fc3c380dd021502260b981310086044416a882902d205d419d84e90112131c21e8441088e111447888ef118e238c2e1895f00e20d0c3c985eb11ba16c4255408982e604c40218111105205d404482a1055a0a9446588c7118a171403880e10ef223fc46e813f0efa353c31084a90b9223c2070c33b09d216cc06fc60b095502260bc81730262010c08887ff05aa20a4276816902ea13c42d283431abe0cac32985430f12345c061896111c6022423180df01c20f5c47f84890f1e041c2a68023113a0e5428e807681c304c4021811102e622c447181790ffe0b542788345098a04ec2c9889d0a6e13bc07087790c2e17d42be857f06d623a2070c17902e604c402181110ffe05d42a780e10f1904ee262808302e604c4021811102f21ffc270817509e20ccc2b283b711d20f3c1b1836511e212a403884cf0c12154c4738067074d037e0b4804305aa357c04483430f1216942a1869902f205cc09881110ffe13840ba833302760314262806500ce1e343c785590aa21de444e861712d617ac2fa8565099d02260bc81730262010c08887ff05aa05d41ef83e50f1e22742a8878d00ca2192021c13102f205cc0b48175068a05dc46b8833101e0b6c0b680df054e231c31984470086140c30d897900e20c1404489a505561474193899b0af202fa193c169026205cc46b8179101e05dc41982a7118e18cc22380df05b605d402185030c3625e4038830501122694257816d07b2023409d82451292153c3bc848b0e661e1c30c413b8b4a0f5c34c813b0189010e0bb8833054e231c223863301be0b6c0bc880f02e6235c09881690086269412683e50112053c0a5830105fa195c4ab8875004600940138921132614c44a0404382e6235c098817509e20d140218305060201c44ab857f0efe13ba021c17710660a9c46384470c66037c0b682db02f2203c0b4817509e20d14155851d09de0c9c1a180430f1225240328a4d00fe15343bc848b0c310c9e0bb8833054e231c223863302da0b6c0bc880f02e6235c098816902ea091411f894912ae26042a8857f0ef22664038848b0c320f7c2578744855718cc1b485e313521dc42a78343048a) (ReplayFast.packedGroup 6 0x44c0ba81790fe205a440f84a5020203d41ef887f0a9a160c2a88869004a092406e861702961e0c4498104820305d423e847b0b06153443f40f5804a092406fc0bd09ae19dc06340dd82f205d43f88169099a0f7c43f85510a9a21a42c183430f12185a046c0890262010c40f82ad088e05e40b981750ff6212423f808d115a009406e80df07be0f9446788d90aa21e3416f806511c103760b9808d115a05e43fd8089008604c4270833301ba0f7c1f2889f119e2364267854d0c11037640f817302f21fec0128175109211fc15684470c6605a40a9875d09ae128446880bb11b21dfc06140bb8a421502046c17302f21fec098817509e20d14046892d048a08fc3c688bb0aa2233c1ef80df017615fc277408d808605cc0ba884908fe05e43fd80890262207c15684470c6605a404680710946023c46680dd01c2037c1ef83e507b2233c46c88d10aa21534455878d0b0622ec16f861706061c6a06fc131008605cc0ba807101c2128c424847f0112207c223863302d20cec27487330f0e04fc06f858281c30cec27485eb09561f3206ec17302f21fec0b4851d0a6e0372047c02707c61cda046c04302e605d4424847f02f21fec0448131103e0ab4223863302d20234047851d017603760c888d8811f05cc0bc87fb09da05a4278834501ba236427780c30aca227c2bf88d10b72135c45d8d0d0d0e054c04783bb12a6008c1ac8393119903761a08169068a0f9426b8153004607a40f585190e8d02360b981310086207c04484e106661324250849f11a2235404680c311b2037426785cb02da182206ec17302f21fec156844709da13c42b283c512d61d6c3ae896102a624f446640c389e20d142be84ee811b05cc264851d011a165c46c80bb8a5634f2046c51d103e0ab42238755129e1782044c043026213b41a0817902e605a40ba81770112044c23f81170ff6209446d80bb01860af4275863b119a147404688d9088a18d42a0875b12c21ccc15084a312b621d2061c0bb008604c4044811302e6045c46d847f02ea13c41a285a30a06186c4bc88f300e2160c25187cd05c618643be8d4f01860c7c49686230a6a159427740c38b4602240988043022e044c0b988db11e6160c171847f0c321df46a781750a06186c4bc80710f9a128c061831d0c41030e2d180890262010c08b811302e6236c479858305c611fc30c87890f0e05d4281861b12f201c431780bb02d20d0c06182ff10e9030e0b98177104a05e43fd84ed12c2233429c85c711d902ee02181310112044c0b9811711b605dc41281790ff611fc45682a9004a02ec2d188f30b060b8c30c878311261b4c1a888d30b6e09cc46140bb8262010c044811702e6044c46d84ed06821dfc275408d87ca0f8c46c853311990226021813109da0d040bc8175011a184427580890176207c3f880c301ba0f941f188850a6621f206ec17902ea1fc442e80250492037406340c382f205d43f8885d004a0aa40b98849068213b4275851d0292038444285410eb6030c08040e182f205dc2998051142103760bc81750fe22174012824905520d0427684eb0a3a19c420e88930eb6165c442853310fa111408340bb868213b4021861109d61474098817902e605d40bb811d0fda207405d883f0552092401280dd10aa14cc2cc80511096289422283e301c21aec0e880f50e72031a07ac1a102e605d41a283330106087411c884281c305d40bc81730fda0f8c0bb881d088a1384278841d0cca031c1c4808306b20ed41e7884e81bb05cc0bb81750262010c08e881d02f21fb401285410ea21d6c6a780dd12ca01c42fc88f481bb030c1548106811304c4021808d068213b430884eb0a3a022415e80dd00de05e40b9816902ea207c3f88849110a21f408d84a50c6a0f942a084450eb61ccc23d847919d903761a084ed00861844275851d026201bc0bc817302d205d40bb811f023a1fb440e8855109618d41f28541088a150c00186fb017617a423d86e48177010c098817302ea128c24f80710b862142046c17302ea228408e88568113010c276834102ea022444386110c750226021813109da0d040b98175023a215c309863a808704c4276834102f205d402188830fee02341228249049a219c430889d0a96022446385e50c750226021808d026205d444181790fee093444e80bb048a219c2a5832502e6214c0bb8823088e022408280f301ea21e444d85d109f50226021808d12f61de40ba81790fee091443381311106093444e8551112a121c1ef8323065205cc42981690cfe224c0e985df0c2e12b40448896817b05240a88727020902ee0ba81790fee0924430823f10de0914433817710460d0427883450046009c05e80bb112214dc0f581e909de085c11b8a2c811b05cc0ba804310a605dc41181790fee220c098808d01ba020c0a4808b10de0aac09d832105a221cc07088c7088e040c0ba8043011a0374041817310a605e43fb808b10de0aac441813100e204640a882f712ee19f209dc17302ea04c4021808d01ba020c42981790fee022c43782ab00e218bc08c81510292220c17b8177104605a40a682c3118e04ec16dc97706cd0b0e22382ad11510aae1a2831702db154c1ce414d823205d4021817310a605e43fb80dd011621bc09881510106023444182f702ee208c1a08169068a008c012802710c2))))) (q (q (q (ReplayFast.packedGroup 6 0xe7208cc11702320b24163834b0526099a085c40f0215046608b81f703ea0994119820d05260d2a08bc203045207ca08ac42302170fec38b8715195232e41ab881906c1041e28b8214820b05c448340c38a0a030a021c2f30085040e0bd864a80ef093403b410191d634d207ac2250f41038600d899081bf082c0cd40dd801e1a2a01dc30d0075032622988a2818b0fd444440c3841606640cf800d03e6250413340c1870e0d5205ec2c704fa099205dc51b09f5023e1da821d0ecd02361638346811312041d3407787ca031421f896a80e31244255406782de0a946af404385a20a742d2403b8c0212d4267402789c205cc0ba83330262010c0138117023a019c03880770076131426484a1109e022442c82d70c2e1e142a1895502ea05e40b987ed0aca15f44b58854811305cc0ba813100ce01c40218027023a045c03b803b093e21442e584fb0aaa07d203bc33b09d217ac49884ab0a0625e201dc17302ea04c403380710112010c013811702ee047440e844702f21fb431984e102d20ccc03b831b05e60bd44238843011a00ec42c86170f0e1ccc1f2810b10a900ee04486330262010c0138117023a05cc0bb8175103a111c03b831b00ce01c41798847011a00ec335831f02f21fb4047884d054e01a40ff408f8ab207d2046c17302ea11f423d8859109a17342a9407782e605d409880890086009c08b8177023a2074156844702f21fb431984ed02d213c4046808f0f1a0b4c01d847d08f62164426854d10aa01dc28e851f1096154c28b838e80771e240b9816902ea135c30b803b10b1023e0ba817902e61fb40b4808f09ae0f7c1f2884d0aa22152047c17302ea02ea046c0890262010c013811702e605dc0ba811d103a0ab40bc87ed0c6605a4047878d011a02ee23e847b10b21564426408d826205d40b98043004e04740b480890c66045c0bc87ed02ee2074156808f0f1a111c1a08345011a216401d85e90a86153c2aa8855049a064405d83d70a3a20fc1688845031a13ec28c81e6811f0b4c1228342811b02240988043004e045c0b9817702ea047440e82ad088e05e43f6863302d20b5c30b83430f0e0934122873310aa1e341ef85511099019e04481310086009c08b817302ee05d408e881d055a111c0bc87ed0c6605a42fc84a305f2019c42c847d05ae185c3c387890e660d0c1ef83e5048a213442a85510f19019e01382f90086128c2fc80890262045c0b9817702ea047440e82ad02f21fb4319816900ce11ec426854d0ab221543c6824d05a60b6a033c1310086009c08b811d00760be425185f9011205cc0bb8175103a111c319816912ee16e201dc17502f205cc3f683df07ca21342a68854804f02243198043026205e40b9816902ea207c22382ad0076140c30d8027022611fc3fd897900e2128c047804302e605d4098803b0a06186c013811312f201c425181790ff611fc044881f088e18cc0b48639008604c4013811500de1b1a013c1310086207c037817902e605d43f888490236019c013808d08f61b1a046c043026205cc0ba884900de05e43f8881f00ce046c3258027004a00ec281861b12f201c418284a50b46022415684470c6605a404680bd0ede1dc4399834307be0f9443f88850aa2153443440bd8e920ab4223863300de05a42f185270e8219ea046c17502f21fc40988043103e019c013887d004a21740b988490076140c30d897900e20c142528089088e18cc0b4824d047e0304442886b0b7214dc36b80c880cf05cc0ba81310076140c30d897900e2010c42484a502f21fc42d18089103e0ab4223863302d2019c0468885017a0c8c12288630aa2153c43f897d0b0502f60ba8169103e05e43f88173109212940468885060a037c1ef80dd12b221fa046c24d07ca037a033c1310076186c021845d08b601cc57c403b808604c404681130236207c05e847b018604c402180bd08fa160c046811302ea05e43f88067110a0f94126811b0112207c156844700de05cc01d80830292022c082886b0d060aac2a180710b26159c33a40c382ea05e416087f0807705e40ba87f107ca093401d40bd82f205d40218131011a044c3f88067110a0f9412684a50236022440f82ad088e18cc037816901ea19ec0c885b909ae217428e86d70cee030c05e80c910d615ac33a40bd817a031a064c0430262022440f82ad06820d1401181e91282068443a80f30519030e04481310086207c223817902ea023408987f100ce22141f28633094a05a426b86770322147415680f510ba09340a7830105fa031c435887500462502033c17902ea010c098808d02261fc42528089103e0ab4223863309c205cc0b483330202019c42e80c309ae1ccc33b86870f0e040c4318245019221fc2a680e10b0621a42f585ef07ae01c418084cf0afe21aa081c10102f205d43f8881f055a111c1a083450a9e160c3378871031a041c011802703d614dc43e40c982f205d43f884ed09e2091403480c90046009c43e85370729038608081750aa2153443486170b05030e0218131011a044c0ba806710ba05e43f88089103e0ab4319817307be0f641f1887f110221f42a8853710c6030c1228071060a038406e40678262010c089810102f205d43f884a50112207c15684470c6613840b98169066603d41ef83d910fe22042a68583020617ac2f780668207) (q (ReplayFast.packedGroup 6 0x13041cf45e3859a07ba2f0c3f51209177e16482c700de07cc12d834b0b970a4c2e3c27904cd027e03d83ed013e20da087c10f0739112622483288b770abc15a85ba8b8b117c24a453982fa015429c45c3881e04722e0c51709150ede0be83b6820b0924082403f8a3a00fa22bc219012d052e22b814a8b73145c05f45b784520d2a2d9c05716a916c62ac839c8b330e1c0e589168afb004c2be45978a320c7a01bc01b006d161640c83528b0732cc359457f9a5a138c0a2457d80162cd2245c01d091515e6684838e8acf0df4354438986fa0e2418343b9829208741dc44c9844a206a214c4c9074205f400184288aa711242ec4489881e12222a7cce50739153667f829c8a8f11dc1ce454398ea151463c454182fa05ec611453b84220ec42af45398c92334a29bc1c1035114d659e8545167514ce0a481248a5701645ae451f96e615145bb44ef977e15145de44df96621514597411d8e3a1bec08e44d7881e1cfa269c0af0181134639e818688830cac68e81f90432110214ec1c50539133625d84ce81fb01640a480fd0c8d125602c8149092a191a189c3130ba503f649180fc8997015c02c8b5a872705f41c944038582100a251c17b038a128a264c17d19d9131e15685d8898b0e1c36344ad89fa2e52254c50309fa2fba049c1f900ca07cc10c8092894b140c27e8c8a894719243af447582f619d2236c475073908de11b818684cb192c65886b104da0992165c17d02f6313215ec2bd08da11a416544a180b21b1a24ac62502490af61cf82bd0739122e1e3882f123912260578cdf023b04741ab43138bb20c4c4884483856a13aa213c423084d11fe32985e888fb141428184fd18d511e6207868488c7140c27e8c7e85b70df416d445d8a0613f464a43e389fa0f8a22dc05916dd111e28184fd1745111627e8503188d11060e2880d069110fe02b80028877103c08ac11516c910a638e86eb07390f8e2818c1c87b313f45c543bb80ae192a1dccd2506b90e2668480af07110ede1da821d00a50ebe23a839e875736042d5439380b219d21c7c3a1102e0d721c4c35d103216aa183c1c50d4e1ac414ec187046e0d22116c7070e3a0a72073c775012d03862118cf105b500de3ca84f9045a039c0708307006d0dae1be8b388367072c0d9435b881e0bba1a8c37f06b90cae16781f486430dfc139431f8532039a18ec42306c10bfe05782fe85e70e7c1cd8459074210ea177c355008e0b6e211835e827f0834464411989b2138c21a405f8232017c09f801f09fa13e44a282db0656001a16dc321082104fe02f813f05b50b2e0a984f3077a0e6a161c2c904d60c3c0fb42bd8786054a02fc2c300bd0ab615d84ea84fb0f3c1cd419b870e072c10d407982ea05e403c419385ca09aa0c8c39b096611da0c6c2990371020617682e503e9017e08c805f031a1034203841b04da06440408bcf09fa2f740e2818903361a82040c40d080e106c2048471032205ec13684fd07621cd41d9819306c21bf46548cc9124a062c0c481f9038a299c5f88545001e02045f641938e6a0ecc1d884fd02f609b452c8bd306fa003c1ad86fd19523324492818b057a07e4040c081107a045c17782f283232f0452b8bc302fa13f45e381b5063a0ab20c6c11900be06345e18be102f6297c5e7826d042e2f8c27e8bdd038a06243528cc90c561f542d685450bba2f7c1088192831b0464136818d09fa1cd41d9827d0322299c165831d8422104408b883d05ca0bce13c834a84fb09f45e9419389f207cc0fa82610bb2175425d842b0b0a054c1cd418d89fa1cd418f8bc680bf0464136805f05e60d4427e818d07661cd20c6c193081e2f440c68be483272f5c5f7818d838a0df40c4819306b9017e08c84fd04da25a422c805f031a2f445f2819117b50636136818d179e2f740e286970311063608a831d06fa2eb202fc96908b22f145e1805f03190da631e83568233046426f82c28287050c04042c387621cd4161896886c71c1c1af435197c2103c5ed41538756054a1a1c4f906850bae2ff82ea868710a42288406865700fc53342eb85d612aa190c2c906410ca61cf83e71115058625b8160864f13f427c84db0c52176c47685d2864b0c540b3432382ee05d407440d184a60342190c2c7064208941a542c3896621041614321858e07cc101834a863f0ecc13e431d917e0d5208ec11d07f90c6e14c8266862f0f141cf86ff07350bfe08e835685f3094c11c42f39796103c5e242e382f6110c67381c30d6608dc1b6411982320b6e16584fd0e6a0ef44b483b1082208443a68831107a08e42b08947067201c2132c70904c9066e3a68ca303350b2e1d8873512d212cc161c3cf07da01f2156cbc90a8a0ab45e642c1891a12541ce42bd97aa15145ec82ad882208443a682cb128e0aae12a8238854f104c20342a5877e0eac1cd429d86c200d61d9803484fb0df4139c72d06a905fe0bf8354849b070c35981a7046f07e43ba411f82f6047a10bc47110b6043e087839e842b123427941d3859a09a20e8c2190e9906ce0c485a90a51067e4048442833708641a44191838a0df410d418d89fa1cd45e383b3036505be14585d882db17742ec4153875e13ca0a6cd2d1a5e052e2278370827f0f1439a413b81d234cc07841318e3a24fa08fc73f0f16047622c811a8233021408c411b8742) (ReplayFast.packedGroup 6 0x8e412781f4805300a46938029008200cc16482c700de0a4c1a387a1069500a6020803300de01a40148293011900a6020806904c21f2416482c70066020c0378293069607cc11d806f02f605f43d1825904b61ef43d487dd054600a41f281cd018e107435d406980820a5c1348069008201bc157803103e901a63e7803302f605f40348ab3155e0104041806f0f8607bc17a829301021ef411e821f0d9e06c420e808b0f920bb41a5825904b61ea43ee802911f1022e168815c810307bc037867904d101a62cb80328083099c13c8041006601bc033c081068d010e16481f6808300cc02082b700de07dc16487a680831f2c3e182fb010605f43de823d053e087c05c86ca807b0a0c1334033807a00cc05e803d050600cc131806900de0b241a5803d008607b413b850519b500ce01e804300d201bc18780cf069609dc158803301ae1f3a019c06900860c3c037803d019e0d2c15a87df0c6601043db827705661eb43e4803305a20bdc033808b0c5a0b12067c2c71225022e3db816b00860c3c01e803300d201bc1a5829b04ee0ad415887c90fbe022c3f080cf01af07b448a40cf8f6e04d43e784c302221ebc066c49d0289010618787eb02bd00f60bd817d007a01045e040b98c860a3a045c17b05ba169c13a403d807a010614c80410066010c034806f02f61f2c04587b705fa09ac16381ed06961efc14d80d70dba1b6435c8d4b01721f2416c827081730a6c17e817b02fa0ae415d82b70f5a1f7c3de80f30c6607340e7828d004614843d481af0fb9022e020806900de07f4131827904fe0d2a01ec04100d201bc01e87b7011602e41a5826b059a088205cc2c7011607d416387cf066e1f2c0bd817d15662abc0208033008601bc0188d4d0f91022e020806900de0a4c1a582c71aca04cc0af403d82f605f40a3813500790106021817b02fa0c5411581350bde1eda01ec5eb0a8100ce021817b02fa00cc3d482450f7e00f4020822b178202e41088b78808300cc3d482490f7a010c12287bf03da00f4020806900de05ec0be86790696083413181ad178202e45bc4041856e022a01ec0330f52091410587be806701a402087dd048e092c3df87bd007a063c10480cd0066001a01ec04303da01bc01e81ad045619e4131403d808607b4034803d03ca14b4045c2b104c500f6019803d000d010603483f5019e10440d78069008601bc0bd817d059a0b1c16481ed1a560d2c3df87b704861ef402082b103b6078c3d687cb01e63002021c7c30086090411f87dd03f61ea2021c7c302b201a4037817b02fa03d43d482290f6e022c10f86cb07c2190c02182c705920d2c14d80d70f960ac415987bd0f5a00940e640d7853605f414740438f8605f40ac80f50f5208a43db808b043e1b2431681b1026a05c4034806f0f9e04143d780d704ae1f8431882d706ce0a6c021834a81af0bc40f740438f86056411487b702fa03d43d4808b043e1b2431687cf020a1ebc32881b1026a05c419681f10f961f3c12b87e10c620b5c02183670f920a8406b87ac84af1274208814483e31f0c0ac80f50f5208a43db808b02f605f414a81f1178108a60fe81f684430cbc0af41fd859a34aa0acc30305ea0c043f187cf0f6e0b3418c40f582b21f0c0be80f5044107ee03485e082b301a468e81590f8503d63e180691a3a03d40acc1590bc21f720acc5650ade15c43f187d7125e244207ac1b10ea201a407a8904820b044416a82c481eb0f441fa85930fb901a6198823b0672041403487a904b2178c0ac80f502be1eda07ac5e30f8605f418082210e9a03d20acc0690f52097c3ee81050f860cc42b2856f0ae21f8c3eb8d1d122103d63df817b0d921afc07a87af05be07f207ac7bf02f6051424e87e105c207f2034c1050f860ce411d817d01ea1ef412b825d0f7e178c3ee85e90f6e022c180821f0d9e10741a6805b00ca01a43d787d30936051207ac33101ea17940b340f5867e00a40e081050f8605ec0be87b7011603d45e08b170a321cc2014c02500521eb207ac1050f8605f411d87b701160c0410f81b102e208043df80f514b62eac0ac87cb01e60a7c3d685f106cd05663df81050f8605f411d87b701160c0410f81b1038205c405a8a5b02b209843e482d902bb0a8c1b341598f7e04143e187b7060204d43e782d302b104161988229049e136408287e30656133a0acc7a90f7a05c40bd817d02ba1f2414185ee820b0cc426c824f04a61ea412887bd04aa1f7431a870302ca1edc18287bf02b207ec3d680f3020a1f2c16c82d30bea1f220fdc24f04a61ea412887bd04aa1f7431a81710f7e0cfc11d85f102ba1f2401481fb053e1f2c13081f483f705ec0be84608053008c0148d2f0fa1057611d817b054635120acc4af060a1ea40b887bf047605ec0be828d0f5a17c40ac87c905460d9c2d2869b0d7219340ae81cd016e07ea0acc7bf04761ea4182828d0f5a17c415484af060a05c40bd806503f61af435f869b1abe056414f81110f9617d613087ce8be30b6416f87c90553035c3d7428d82f605f401282a9020a073416c82d30d6a1f243e786d704c20a343e544d989b2179409a44d984a61ea4128824f044a13642f487b7001e17c414181968be305ec0be85ef8a822f042f5c1491801136626c87bf067205ec0be81450f5e01945bc8283122917a6198815e8bcb))) (q (ReplayFast.packedGroup 6 0x5c6523869f14cd05ae089805d072e0844105855709f628240b58001142a07e40bc8173142e05c450680b1043207b4132417180021e44183850b144105ae00083a109e205ac510844b129a1b1a0b5c50f1a7904b600081f9068205e40b9817506760d14199817102d628dc54a812d03da02c40bec68f14ad05ae00081f902e205f4519816b0d1e29520b5c17902e620bc3cf816a82ff0b3c27d86050b9a09aa0bec05d03f205e40b9817509aa04b40f680b102fa0d0419d834506661bc4416869f0cc6187430186a30dea1664359818706a62bc456781c106f624e20bec17502ee0bcc206817b0d4e20840c5417b8002192a0b8c79d142505ae54b8a130eca2a520b2c0010929050e1bf8134822708441cf83b302e605d4013812f03da13c410581f9074213b41a08179068a155c2a88143105e1e7c1c881e5022605ac0b24113868a0d040f284f109da0e44089816b8a1614fa089c3450682079427884ed072205cc0ba811102d6059c37188af10be24ac0898a9482d72af44038ad282cf072c0e38ab08287050c1cf83b3074213ec1b7815902ba05940af8a670e5e297a0b2ca210e5e28620afc0010d1d0576523872f1479050e1cf817309c205e427880ab09f634840a1415989c213c42868509079d054e00085c4828f0b3c01341438a2e0f3a09ac0010d8d04ce0008cec82232534510837f15c5041622c82bf004d03d628c85d881d30df40bf40d78532064c18d40cf8a320632063c453080d03160de8251037d030e2278455080d02e664d808b0167113415640a98b7a1904232409185662402031c1c506fa1cbc453835d04e61bf42408cc903120b641f9806307ba091c1d3870f0cd607fa040c07909e6054c0a1406f81d203bc24b814480cf143427d4043891a12d4279404183860cd40c4403d80b214ca019c2330b6d0006019832b0002116416785b10c1100ce019851900660c7c02080330086000422c839f00de0a6401e8266808300cc0008459073a010411788df0b110106019804300de000422c839f07ce0104033809106960a4406283ce80cf0894485858900cd01060008459008200cc1cf84bf01150106019804100870b24564404180de000422c839f00660c6c02082bb055e010a020c03306360244037800108b20e74020839f09720d2c112810103ee0984040843481230b1c4844081889a01bc0008459073e00cc133826b0592010e64d803d9222146411781b90cf207ca019c03d0066000422c806f02f605f42a08c5708be043c6274041881220e4224403d800211640378135007a010c0208311044600c4381404384f200f6166800108b204d4131831104460e7c26080a902cd00ce0198277041600f41588914807b00cc13b8266806701bc0198d27058e0b241a58201008612ac142803d03c2030a021c00108b212641ce40418002116409a82cd00de098c11181f5062a00c2019c06f00660804103834b0592010c187828304c500ce067806f107607cc12a883d069500a616084488003000401982c9058e01bc020834b04ee099c15880d700660b24163806f00820d2c01482cd000209dc13382b303e6082445e80e900260002020c081006600041008029059e0b1c02040818f420002020c25104aa00f4038883a807b0a142838198800300f401982c9059a00a40bd817d016615040208bc102ca031c000803b18a6024460081490f6a02042ba82ab0f6102463dd87db0f56024417c87c6800300cc16682cf018e0b2402080b302f605f45e08c570a820b1c15f806f02f600040be84f50a2230040a481250cb61dec2fe861f1aee163c12a834b052602e413340c7816605ec0be8c0100660afc16682cf007a02cc02083b3059205940bd817d1782315c2a0800109ea05243b581250cb61dec2fe80c707d60efc3dc856f18a5031e0148033057e0b34167803d016601041cb82c902ca05ec0be8bc10a8205243d98c5709ea0004092865b0ef617ec24383b30ed617f418186890cd202541ef8ca915662abc06382cb079e0d842b28425083e346a063c21903e605ec0be83c518a615bc28b879b0a9613ea020c03300820b1c03785cb068d01060198041079a177c288858a808305ec0be80b318a600a4019803b1802031c01e806f00820f1c1d983c1059622dc627846709e603ce21582a6818f00cc0b1802881730aec2ea40b3816600cc164802900de00ec1178515053206e405c87a6818b007c05ec94504cd02ce01982c9058e01bc059822506960a442e340b9856e099a059c03305920b1c0378299063614642ea81b9057619e448f406782020f3a01ec03300ce00f416482c700de098405982b10f46247a059c5050339019e01484b1096a019c045c2990a32176a033c033005212dc25a84b300de05ec0be806718a6022c020808d096212d414985d70576099a020c39b016602c402087d8811700cc1668541005212cc1cd84b7096a137416482bf02f605f45e0808b0f3207cc03a81d6811705ec0be8bc118a6086411c825501163002040c7bb01021ed2045c1490ed61eec040c56d0f71019e01484b1064e3482020c1f3002a01d4062403383ee00cc11981f500de02041344033808207dc0338033061e09aa020c1f704560894037890906960a44020406783ee01bc134826b055e019a040c7c104d501a623b848f0735010613c82628067) (q (ReplayFast.packedGroup 6 0x7cc0fc80851462057c50881fb03a9012e0428a310082294403d8a7f033a10840258a11016e025c1d980ad0036038c54640ad89da13c4225839500f300340b3404b82f205dc00c80790092012a03dc34102f20cec1a2833302ee0ed40bd8003033a1ac4383842106ba025c1bd80b7142201440e081a714f607744a1871e808305e40b9879f105e29fc03c8a7b02f205dc0208015100a0804025404194f6006c546817902e6284403d83b30162086411f81c7008101ee1bf83f280f3006c546817902e6001403c8a51004a1e7c055882f015a21b45488a7b043229fc1d98a89101208fc1f985450e9e15dc291804080f301e40058a1080f3021451880b70046020c1a0817906760d14199807900f629fc28d850d0a2629ec38f81e9151208e410e81c7100101ee0428a31016e0d0419d83450666057c0d781f90cd207cc10c8097076a2a2428a850914f61c7c0e3823e80f3021451880b70046006c546807914fe057c0d781f90cd207cc10c8097076a2a241178a7b047e1f940db4079810a28c405b8005026a057c0d7837b03f219a41ba81f30766115a032c17902ea01ea004c00900f208f2024c37b026901060718a848037006c0428a3080370124528806504da1e7453b80570daa29e400d83cd151205e40b980250f3e2a4453d8545033d006e0bc8173100a02c40568a110432006c0208a7a8093049c02483b300aa1cac0994127881a0194136817502ee03ac009800b142229e402a8103035a1a9c32e81890b3206dc5428d3d0a1e29ea073c43301150126024805500ca09b436a8127033a1084073412794f201540fc81cc809305d40bb80b71422002c075813900ca103405b8a11001609b40bc81770032012402581c106f6086c0934139816e2844005808302721b540fc83450666001c0f9876d04721c2c0c0413994fe019420680b7010609b427084f102720e8436a8a7903161a9c057835506fa2a14385827c8273284400581fd024f1b5453c406580ca004c191406584aa093c51883a104a229442d184ed068205e40ba833b09d20d14199817714f203b420c81270646002c42d8a11095602dc2b184fd0e3e07ac1f780650451049e12a83a1049e28c427684e90b4605dc0ba8a7901da10643b48a7707460e941288a51034a27fc0bc816903f20e741cd83b308020c8c0058a11016e053c0a881390fde1f9c3fa826f087a1c9c093413980aa05a40e6826f0271053e05b805502f205cc0bb80950fd2199c6648cb9030e00ac1aa4139827201540a7815103ca06b437d8cc906aa061c1c281c907ad09561288a51034a093c5188055026509460d2817902e60c8c002800b015a28441d9882f064229fa03dc07b00f3044c03c420187660802127c00f064509161e2823883cf079c105c2cf12d9079e012834506660b3c1958d1d0472348c313825082cf05e40bb805106820cec1a28333142229ec38f8a3114a201940e380b7100501961a0833b068a0ccc50883870e3d00361a08179068a05dc0f481e7003200340254025905e05e40b98025002a13c41a280650f3e13b41a08177104d051e0bd830680cb009400a800b02f205dc025853100910096417814702f205cc3cf834102ea0cec1a28333048a093c0128a7b0efe07a438f8381038e200c42f816714f214941058a3100ca240a0b3c34506660d0419d80250efe1c7c0bc81730f3e110453d40258efe0444127814702f205cc3cf8341068a1dfc0f482550656009412b820b02cd095e0b98177105500960bc8177102620d4012892884ab092c2e885cf059e0cac27d82518aaa1812127c4ed09e20e42125c2cf04d509160a3817902e61e7c56582cf1a3a009c10c805d048a1ac40d38247838e070c57183d5156d09160818244828f051c1678471004d051e12381468493108c1164247943a0b3c508882f1432108c0bc81730f3e285c22c81f704321ab432742458daa2ada121c3b30b0d09066b88c9e847f08ec0d3423d82f205d4004807a8477328c0d741678476059c569423b8386071c55e4233995205c2115c4ed09e20d64115422184420ffa115c3910cb108a60e5880280d705e40ba806b111a2044032894a83ff07fc0c4422180061c7210fc00306c50836504837f1479081e1ae80030e0d08061bd83f283ff05ec35341fd82ea05dc19180eb04da10341b441fb82f205dc09a81ad06f6332434e805083e315140d8400180021e420f7c00108f10796000843e83c700041dd419f8002067a0f0c0010989076e00084d681fb000407e41d7800212820e7c001075507360008cb0837b00043ac41b98002223a0dac001036906c60008674835f00042d041ad800218fa0cec0010c890666000864683270004221418f8002332a0c6c0010fa905fe0008ca682fb000427b417180022492001c0010005014e000805282d700042ca40db8002036a096c3b506c1044e2ab84fb025a044c1058341068a142c28b81e70b1904b66cb8113841607e41d0817902e6044c1cb82110aae15642a8816b025a1e7c0be817902e61e7c27d80bb0a1e0444371835303961bd430e817082fb00041a0833b068a0ccc0be8a36825b000402e812d09f6142c2628abc825b04b40fc8193031a043427084e902fe11da0c6c05d08e206640c6818f15b906660c68ad283270e1c0b386e2831f0004385876115ad063600081f90b05) (ReplayFast.packedGroup 6 0xbaa0e6c5d9097617520e4c423036906fe129883d047106ee362817c82ef0c6c14c851902f103b613d828100d500e614382690dee105c03980ed007205dc2498724836f145c219890d062606dc2338402836f0f0c1de807508a603420d3c01d015906961be81cf0af205f2055c06b0156077c0cb4113859a098a017c65d199232e401780ff02250676628837d1899011e2d58047032905e60bc826a830b11ac07340c789fa13e42e480c711d906062ec85d5061a13320bcc0c5037e251408d4177880204a4076417586fa055c0ca417387820e6a04fc09f073502861f680a082d30a1c133410f86fa043a049c093000d03d614c80f482cf001428b84330816101c1bc83e909661234228807482bf15140be40cd85d204a4066415d88a6154a0adc2cf020309a4080826a82b31d3429d88ab0e690346204840708ce10ac03a40a181420342080c2af020207da07bc41501ed055e20d870d06a9054668480af029f16141ae409f800a027a014c4730052102a09ec5ad0be60632032c065081504e639480ea805311cc014409f8282027a093c039126504962388408805300a4204404b87e2012a091c5030b7d0486218840a82370b94184806a822700140c4835504da1e92088c36b1669043e119835c820b05540e982cd044609e4080c1f5061e00c206cc4b301b103ee2a28772806709ac1338d4305ca01aa004c009006500a6004802881ef002419440e78012043a021c0090085037e00488fa81a7002415e40bb8012085a056c009062d0236004808c8157002410940938012037a042c009068d020600487a680ff002448e407b80120402018c009006101e6004815a80eb0024279406b80120d2a032c00909f20de425983e9080e0d0c10a40618a8a05c2025c07501a501261ab802b99720632012c51909f5006e001822c801b08cc18e40098f3a1dfc0248061105e0094533800d0012002c1bd806a801300241d081d6801b012c00d804900c220bc0128a6700120ec4523819d08420524276817902e613c40bb8395144202dc3fe87e9012a00ac1d987f9114a0032012c02500c901ae0bc81770d01019600483a1009604cc20688b2804b006c02480090742012c0f083b100c220bc0ba817700162824506819d026605240128421081a004c0768a1504da024c0e6404980c205e40bb80651426006402488b480cb012c00d8061105e295400483b114660674210861d14020e840b4817502ee07840af80b7154601b428682df026a04cc1bd8383070a1034242813d1a2e16f40758157000a1a4404a4049809600241d0804880c3012c3bf8009074204d400483a102ea05dc0888133081a01e202ec37d0269012e00483a100ba012c04280fb105e0e7c54d83b30e5e1dfc551404b80ae01740048113074213b427084f1009603ec417839f07661dfc0ae404b801e0202013c417050e16fa012c01b033218940134009801211b400d84e109e20e741cd802508b2017423883b30096298c16781e71a3a09ac1e78a5f043208bc14584230ece2962025c01b06820cec1a28333007e1bbc0f3805b15350106211816a807f059440a8052804f0524090810500810026004804b00c2006c1cd83b3073a017422c802702f205cc0bb8165145a20bc49b879f147a28ec0b583f306fa106c1bd820d148e014428580e50a5e0c4a004c04b00c2006c1ce84590736009c0bc817500fe1494032800902ca01ec00281f900ba07340d6826d199209a40c381ed03820614506803f0d66299c52c815903750186025817902ea1e743cb8a3280971e74025405b88460882025c04b126e197c025839b07660ccc27084cf00b620bc0f2870700c22b2c1ae837f008a285a030c39b076601840f186b10352078c35881e50e0e012c03086df02f205cc0558015105e01ac1ae877f022101ae1238a1880c3015c00d819d1a82012c4178027073a116409280f702d62bb40f88ae680b720bc54d8a97073a0e6c02e83b302f61ac402d828b07e605ac1be841b1546142c2ed405b905e2a6c0bc8173193e086405580150fe60fca025c4e109d20ccc0258a55073a0e6c23b805b078a133c55380e7152e14e41458517121d016e270839b09e20f3c02d822f06820d1436a8d970e1607ac067405b80960e6c54b86d500b603ec27884e1079e2a540bd83070e162a8a025c01b00b603ec01384e109d20e741cd845908ee0ecc0b2804b14be07940d7819d02f61c1c6518d410d4e1b540928a57015a29646cb831b00d609b403040ad803605e40bb83f3049a0dec1b08a0d00a203dc29b404b803605942708333078a133c0738a59009607cc0bd81f90d4e1b543ab8a570d662832035ca5f09da13c41c88a0d06fe01aa03dca57142a20bc1158ab680f3002c0754027857e1b54013826904d60a2c136805d03ea07dc0fc821912da05ec35386b10316327c558404b868a0ccc417824480830524091819c8037006c546850300f2294427d882f14fe01041d0839b0766012c0bc817302ee000c383835d06f60df41bf8a851422143c00a805114f602ac0e08219047d01e602083a10736006c54684e109e2020c03c8973079d01e60418041074202141cd801b151a140c05d84fb02b20d9403c404b80ba046c020c17302ea0214518804100ba015c0978a7680830104544801b12e62a32020c04114a2012c10c821d14f6)))) (q (q (ReplayFast.packedGroup 6 0x13e403284330032101c58581c701fe1ac42e58413035213ac0b7401f8012140c27c874717050026004801f005a140c0198b8f038a172c03b828b052e06a426886b103f205ec08288c903e62dd403582270a5501de281851d00662e3c0e2826b04ce041c172826d061a01ac0c486a11946025c1a4402d8012007c04a80b9005a1d5c05a402d80fe1d2c07e81c5070e030429381b303261a846648603194600b41a4856b035a021c03b40b5812a02e407e81c50a06147427c8b110866101c05a86a119460cf4145826702ba131a05ac187031207e4136826704d2031c05a40b980662e2468f806502ce10cc00c801d080e2c345a9840d0182066c37d826d0b9606e4134813b02522daa04ac757081e00cc04a83fd08b202e42a780fd8de61bec6518ce7053902e62078033012a0ff422c868d083613e458683870396030437986150a5217741cf83c502b60c4a04ac7170e2a328c6648cb9053a0304586408983060622026c4f900320e2c1ba83ed009901460c68193199233fc1064047877a046200fc4fd003e0026023800900a212b401b840f09fa0452004c095008e0024281837d01122e7c14c8b6702f20b6c00b86fd162a072c0174089812a011c00480b9148628fc14c817904ce005c1368b1103aa339c04440b986fa1474207835b053205e4133801704da02e204ac04700122e4c2818299173205e4133840f002e09b40cd8b0e80c716742c4404780120a6418d80d704d6011c03181210496025205ccb6503362c2204ac0090a0601ee14c826b09f20b0c06f84cf030202e415d852f00d6089406740638802022c06f803a808f101c281800909fa049414c831b04d602e418680df09990026004806300f6140c5c7809517122e1c5b185030b961474023840d082613ac0994047880e106c0da8047074204145b5812501fa2e445a98545126e2e32099c37d09f20d5413986f31952065420d84070816174c2098043076604661d4839a812b2e1c1be840f05de2d8a004c07b00c60254004833c80c30b1c40d806a801307143558ca31992061c0c481f904da09a42e58061172e07cc464800880c30b3c0308b9a816b140c27c84070816174c2068413039e010c01d83570b361cea04ac06300f60cf435585ed19921ac40578cff038a140c1be818906aa149c29486350b52292c044407b80c60f6427e8b95012a046405d8ba5016a067c2a2807b174102d65ac80b516c9046601b8051081e10a204ac4fd006e025421d8050812b13f404a8b5901762e94080807b058e2e842a2819319fe327c06280978432206a031c0630516099c01b84f909fa046404b84070192176204bc4fd172a13f414582670b4602cc20d826b05ca13e45b2824b030204145b88133081a025c5ac80c5046a206a099c4fd0266025403d8b58826704cc40c816a823313f45ca828b04ce09ac01b85a309f201440b680b3039a2d9408c842702aa0e84167854682db0a2c01b8267081e13e42ec826d0bba16b43b18cdf126a2d92031c28b00c62e1c133826b05ca0b3c5c8837d04da0544353817d031615140fc8b8d03e609e40044063851607140b6815f0d421bcc0c385ab1032018a0b6c26b04ce0414167826d16da2e6c0c48cc9031a15145cb807b16aa01640ff415f8c2a32a427c837d032a14a420d816c80f70f3403d414f8012206a044c6fb0e0e0df41ae835f0b560d5425383d30112120421b847e81ff0e1c68480af01821ddc2068b7d02ea101c2198b7a81f305f466f80d481bf08bc14c80cf04ce09ac15b82c90101025602c8094816b00a45b8803f80b2025c206813307420e6c1ce83b308b200fa04bc409080e116420d816501fa0afc356401f803e02560828b70803f13e42458b5900b206e40bd86b10d4e00dc02d85c300a2025400c801f162609345c5409581762e94056815f174101ee27c823503e6152c2c5405b89f213f43a38b7e80a313f45ce4037820a00dc02887570949014601b81fd088a00dc0fd81eb0df61c1c23e805b029e0dec1f1805107660e7c22c8165057e0402028c1ad1992014411b805280a306bc3348199124607040a48053012a068c05a80f901fe014202dc0371b2e118a01bc1fb0402086c23181af0cd2088422e8037094a050c1d0839d08b2016c1f14037806e12a40fd801f01be01ec1d9821910f6025c05b8446844307ec0f586fb0e0e0884252801f00cb0d0c032422186fe050c1aa83a1081a0e6c12184068437080423e81fb042f06b40d78cc91946093210ac6a70d6209320fdc1eb0df61c1c27c8105088a016402b84a9088e122c05384a504020dfc1a9881906a107ae23e8ce719fe07ac23181fb049a08020fdc1fb03fb011425441eb83f612a437c8d97040207ac007844683f707ec0fe421399fe339c106c189030606a20fdc1fb0e05080628184fd169503761d880dc83fb06e422241fb80060154108844683d7000c67f8ce708fa01542548037049a118a0f4cd09015e0e3c1a7417989f205e413341e780b2040a0f0c4fd0e0902c64b78937079a21dc11a8163009707cc02580b0818b0b242e5806a817b0afc22c803c806713e414c801f018a02f401940f7879601d203fcce70a990196032842f09f201fc07b83bd03bf119c03a41dd8a2602fa0ebc37d05121c4c1af41d5839606220e9c5b5016502e614c80b8836f0f140db41cf8922) (q (ReplayFast.packedGroup 6 0x8643a68b7a81a3056c616807b014e02f60288b8480f70df46168bcd00b2055a00ac015005231640d28c62802b04cc00a8c5d18b2309403d8bc302b63184601874301f63504145826b017a039a03dc07b02020b1c2e58085818a021409e407b96f604646124015826600546318c65184e0df403d8bc500b20534602407b98c60df46138045166e01445be81510d6207443c04015802a04ca028c05700b9005600a80fd00a22f24615805918d20df4092405180a2052c61440519b22056c0288bcd00f62cf2028c0d100a22ea403d8b2481a32c9c5d981c7020d01461db8b1700a221ec06840fd802a044461480fd06fe2ce4373811916fd03f60dd871301f9006600c8087073504460228135022204a200ac015034a30a4634814b978e0ed410e814b180d055e5e68c2d181a05361da83b88297040407382bf08b21daa03dc3b5043a01ea00ac015021e2ce40a2c37f0251043e0b8817d021e32a405783b30e56075a09ec20303e501460e3838110120fcc11f874b0ae2014209ac381025104ce626819d025305440be4125835a087c65c8156823709ec133411980ae06c208bc0550361045602b8b5e820f087449340798a2e10cc68f81b7080e11ac1cd83710e4601e2017c1cb070e00ba06dc14901b503fe0dc819281fb00ac1aa40f789a605f207ac6db178d02de28780b6818b0b1c06240d989620362013c503004d02a60578cdf06ae0d541fd83fd093e11ec21c83db015103be02a800281d7206410340e9978600145e440d180ae01645a8405d86fa034402e40d786fe0542069c50d0915034640c83f2819f167c1e740c986fe054410a40c780ae01645ac40c18006170a05cc0451681020602c84a2806301840188268802f02d415d82c9002e020406740b78532035c06f826b016a0b242f3806b002e0764067406d896a01b205ac18104d502ce08b813f058601aa046c1c50a7900c601881f680c302341648060815b15ac29340938026024a04bc23b19a5023e06086d10f01019e27f806680f70e0467b878080eb103c09e406d8ba6120c2ed40438ac6010c2b0404d81a211ac204404389fa22aa00cc3c101ed00261cd839d077e0252003c01d06e5001600483f7009a00141e28513000e0e6c1cf8019091e010c1d4809700ea11dc391806d025207d42ab8d2080db03c403d80ea80130f141cf80430012144c1e28723073602b400c8d3906e212c404340098a260f141cd80ad0032010c1d48097010e10b41b8837b02961cd41d0808f000a069c059800916362c4402a813480130f141cd83a1015a023c002851312321bcc6518615001201b437487810b220142004c0091a4101b648c86f50c3a015405b806d026e03aa059cb45173a2f9402a80b706a61bd4075861d026e01b204bc4db09620e541b8409588d6077a043c3ad010d023e04783c509aa1cd40028513073e0e6c2358467075201d40a58138811f0f142898723073e0e6c160846b010f0ea403a405b80560d4a026c3c50e6a0132028c1c70a4d013628983c5009a016c03d83af000a01441cf8469027101ee15c814c80c7103c5c1405b803202b2026c005009a01446b380f080a3144c1e28050809b00141e28513009a014639180bb0582077420c4005800a02b2026c3c5075e03bc078814b01a6051445e849b0731010e27e8d22806730842078c188063089c1188031023607d2016c05916a5007e0e28050802f0894163806a8013002427c8747002e2df4021801f16f6108c5b0401f801213e43a3805b0066007c1bd838706ee0064585401f809a007c0be8cdf00c5007e004801f09f21d1c00b8b7d081e016c0318715005a32e400c80c11615018e004801f09f21d1c00b8b7d081e04145b4893f02b62e12016c7150be600b2026c00909f21d1c00b8b7d003e103c22c83fd0e2a32e43bb40438066002400f84f90e8e005c5be840f00b6010c5bd80630d1a116438a8cb901822c2c00c837706f60fe2021c009003e13e43a3801716fa103c2b3805a8067002400f84f90e8e005c5be840f00b6106c019856716f500ce20d8009003e13e43a3801716fa103c02d80630d1a1c5c38a8ca319720304585801903de010c004803316f210b4258850309fa01ec14585cf0352070402680750922338a03dc4f904d6099c30080b30ba9018e004801f09f21d1c00b8b7d081e016c3468715197217cc0608b0b003207bc016c009003e13e43a3801716fa00b4021cb850a8a02b45c0402d859e09a4304826d0c1a16ba00bc00909f21d1c0168b790012140c02d84fd006605dc18d80d716f6005c5858043080e0494218807a8087103406480c101ea1bcc20d81aa805b002427c874716c2002427c874700b600b45bd837d0086101c204841b08b206543808d4100c62d44203843101a20ea40b9406389f21d1c03182bf007a01da031c5cb083613e43a3826904d609fc14582970b9e0904047806b0432018c5c0404389f21d1c004802d16f6016c27e840d0086099c06485d9083603a2032c3b30731010e27c8747001200b45bd840d00ca016c1be828b010e104c02187110432206c17380c503ed010e27c8747002a2d441d98817076a15245c08d7701ce0ea40214087801213e43a3802d16f610346c8806480ef04145b44065803e002402d8b0b038e030407f86f30d621bb40af402d8012016c00f850309fa) (ReplayFast.packedGroup 6 0x14c20780ee80a701640cc871900a61d5c3bf8c8880a703543bf8c1a8067006c0ad8b4f00661d5c6474033803600c4056804102b60e243bf8c968037056c2a28107003630640188041015a151404b80530102041c00d805902b600ca029c01b0a8a00c40ad8bb08037041c0568545012e00c40ad801b00a61d5c5904053821a056c10e814900a60ecc2b9856907360e7c22c816100d2059425a82bf11fa15440fa401b812e02b42a280310082006c1db80810efe03fa00dc1070a8a025c018801702b62fac5f1807d022a006a083c0ad0a8a00c4020815b00f2041c5f183890efe2fc2083c097007e02b40188545008201e40ad8c1707121dfc60f40ad812e00c400b815b00fa0334083854517b22cfc0568c7d007e3042056c54517b230442a280ad0eae31e2083c15b002e00c404b8bd5181e00fc63d81b9190a054c2e182bf12ce320a077c0ef1699025e0ad8107021600c40ad8111012e15140188041022e01e40148c3b01d61dfc6224117802e01f404b854502b60414620851f17f6015400182490eae30ea085c0970a8a005c0828c34812f005c0ad8097020a03b204bc15b0062025c085805502230414277410b82b6042c0828b768217005c03e409782b6025c0828c4a812f00c404b810b008201e40ad8029187a03ac3bf8c488217056c0828c42812f0fdc018809702b62c843ab8be300362ec204bc0310082056c04b8107820a137a04bc15b0eae025c60b83890067307c001811d01c600ca04bc15b0006025c12485c30516041a084c00d18c100ee082803a8063172c01840ff82b63232068c39d12360e6a065c1910739028664380e31901001e273800680fb1d341d8873500fa034406580a081f731ec2a28c7c81eb18dc06840ed986e151461a40cd972215145c6402d805a2ed402a8b6a805b015c01640af96da00045db4091832601fc61f839317c901ce6648088807305a403980390dee002c0484065815e3424239840b0812106c206806480e7259c1438027082e01cc06680f081d7071410980fa81130714044808c81d3031c5b840df89962dca036c06d024102ae2bd883080df042427180de8023004c14180110fd609a413382c700de0acc07440118022082409f8501032e20f40f98267056202ac4a040e981d201ba036c4db096201b2074c57f0275022e04580ea811f088c166821903ea07e4366403b80f200ea03bc00d18b9018e00b8c4e808301040318bc500f22f0c0068973008201ec5a8804100c62f1403c8bc300521dfc5d98bc703ca03ea031c15b00c601dc4b9800c80ef01045e18757162e2f34074854500c6064c67f801700822f040b4828b00ce03d2031c0411796018c08584231751018e0208bcb179a03a42a280e08083056c08880410226319c0828c2700b2316400281f118c901060ad8113002e01046268c57000a314c2a2810501fe308a020c07700c6044c00b815b18c2046c62e804102d101de2dc806382b601ec0898125000a018c03b821d0a8a1d5c29a8c73081e023c3bf8c6c80ef0014076406380c6045c5c24063831e1c6408b8063127e01da092c12518bd03b663780ed170104960768b7a823719cc0284113802e0d6407e411180f2005c07e40b38b9602ca06fc4130271005e06f829904d6099c28c820b002d041e0b48c9081f71bec383817481ab108c06a401b8846006a077c0e3169103b607785c2807b00f407340cf89fa157c0f080ce81d72ee402b8b5681b3015423a40b782b2140c03d40b580aa01645b6408b80aa116a015c02b123101d602b837f01d6050a02ec1b90261010614580fa807700741e3809b01b201a2012c0e70202119c2358105058e006402e8030801b056c1ac800d01f9005627e859f0ab5003600680e7020200ec28c80b705320c6c045802503a602d2006c00d18ca0d640ad8c71020a040461582bf08be03f42cb8bc902ca3022006c00d02b6319c2a28359002a041461385971b2e03b45e240158efe0052006c107076a056c082800d0a8a30346168059008100360ad810106b203f401282990a32099c0c0826d0bba16d403a800d1815041e088815b179a15141ac810502022ecc16482c708be076c5e5810701c601ac264805082230d642cb80fd8efe0142076c6e101f903860be840f05fe076a068c21107621d340df807c81870cb419c823905cd01961ab83610742019205ec0ed04cd02b61da80550081014608d805102b631842a2811918b90146028811a80f70444208405182320142030c28b02250176061841304f2049a028c05118a615140ad8c5680a3056c030805d0a0604140ac80510a8a02f46164051985601445c0405d82b60184092805d020a01ec6338c7101a20df42078b3d03d2071c0478749015901ee2a28c6518560df422f80e080c331a42a28c6c80bb056c080802900ba15142e5806100f5017661585cb00c22f2402c805c824b31bc2a28c7280130a941d8804d0826002208dc0150233172c08082c7029e0312088c73507621d344b482110087073c021403582fa337c21180350019041e149811a81f30114058403d812a104c0264015802a041401e8c5b02b603e207ec3b500b2081a07ccc6d1852301c21180f881c30384604403d820a04cc00a81a502b63184612845f01fa2cd43a18d410afa040465782bf180600f45e140fd984a071c0be836d03c6))) (q (ReplayFast.packedGroup 6 0xec0098073006a04142e58101001a2c240f18b228013002404a8013012617040204013800e02040098015001201fc3bf80b8802b024c0d080fc8027041400380930082020403f8019010e1dfc5ee400b800e1c0c11181f9043202040218cff007d0006049801302261dfc00580f9002a001c009808100fe005c000400b8202001c0d0807d007200f406283a9040a002a00bc077195213543b4847307660e841b0804908361034202400180e6008c07480c700022eea009c013000e009400f802702020afc0738459020a01e400b816500331dfc61c401780f21dfc6094013800e024c0d0807901f9004628182050ab20182007c4e50752032a006c2c7010900260348007800e005c0048105186200cc5c480570126012a004c009002e140c044803880130044004801701260034021826d01ca13ec0078205041e0404164806b04cd003603c800d0e160142008c1f900160e841d48049081a0132005c00b0739003e0fa81f301ce002c0e783a901561572005c39b003607ca004c02909fa13e400b807b01ce01b423380f3003201d2003c0170126002c08082cd00e201cc0048007001e1d5c594806f0206103c016801110f6019c0178c32801f06f400e400982b6002403284bd02020b3415f8093001601bc206840f0022003c22f80370c1a0a1c091400f985e00d45fb400b808203e4005800c801300240098b90801300240078c788013002404a8b3e8013013c63c80a7003a3044031835901060024010887a801300ac0048c7d05b6108c050868d0e3a011c0dc8c368057018c053801d190a30441da831d18fa04b420d840b08e630dc02c80230126315a007c00f0efe3202007c00f0eae023c59f400f80f231f431b801d008e30dc02c800f081e0044206828712ce03c415f813701b63042009c00500ae041461b4007878e026c49d84590742016c032837b0e32001a005c055197a004c02a8cbd00162ccc49d80d3074200ac62840898e9a14ec39a858100f9018e65480768097008c03140478282012c023838d025e0e7c18588e4808f012c23780890256011a044c74d0f8a07b406e404b90f605040078caf013e02241cb80990f8a012c04e8d628133028c0b181f6811304bc052839e8007000c04440918006024200fc003003d025e00180e08057000c015409580060512047c00301ed01260018048811b000c0ed408780060e4a032c003031d00de00185fa802301ec5c7801118ee019463f803701c900463ab815b002200ec62a801d00060362040c003032500360068c4c80d70a4c035405b8006016a03bc00302e101d6016800480e3000c0c6401d800605f40388bcf0a2e00745e88489017e014a039c00302f901c600181451632000c00e8bd10eae2f3c5d5842300e2000c5e7801d17a22eac0e480e317a501c60f7805280df000c08f406980060b8a032c0030349009e3bf802680c301ac2dd80bc80bb000c049804105c606340398b1c804f009c00b801c804f000c03c80930082009c00f8bdc804f024c02080eb000605fc68980bb17e2017408080e7057e11642fd860d004d0176030828b00ca01ec02e4065800601e4030828b00d22f74032817c80d3000c049808d00810176001809300820014046805c80c30014001809300820634664808902aa2eec05b80c680bb031c5dd405581260102029c003002e2f5c049804100a62f840c98ce719fe1d5c1268b1e80a7014c5f48035175d014e0498041002e2f5c075877f17dd00d600180348087000c04c4023800611d200ec77f17a601e45e78003021d00160d8800382b6000c08c800500f200a40344005802e046400280fb020a001408c8003002e01f406680ed00ae01a406085b9000a320c2a28c868007000c0118010800b000c029821501ae014c0018215000a008c00e80b1002a017402180af016a16ca00ec053000a056c049804300d1001600e80050006014c0ad81a101ea085403080550206132c02184ee80ab018402981a1000a03d400e805d00a6015402180de80c316e40d0800501ea000c00e8053042a01e40e1854500c21d7c67f8053000608540f3806f00a6056c0218c4280df014c0ad810300aa170c5d3406180a6056c5af8a7117d629cc5fa8103081e015c0544047864a07da00ec0530006008c00e8637078e026c023872102c607dc0fa821903f20182029c0930006008c020815b0076024c0ad80410006008c058805280d3005c03e800300d2014c10a806f000601c42a280d7187501c600180d7187901be029805d002e01f40378057173615145cb406f800603240064069800603b406680750a850186366800280bb085c00140538212151403b4043811e000a01fcc9f04da0182019c0b300f9000e04981190005006e02181f4802b001405b8735076208441e480ce800700c4056801b0006010400a8b4700f22d0c1c4877f1691005604b80310036005c03e80ad00060104019801500a601e401f8c1480a7132c3bf8147192500560188041015a006c001801507121dfc6494015802a005c03e8038802b02b401880410036000c1c4800b012e043400b807d00de056c061803301ce061401f809500e2021c00a8c1a80672f9c03c8bdf07121dfc5f64003803602b404b80310082005c019807d0996051c0018bed0b86038c5f94033812e01640568033003600c4020805d028e) (q (ReplayFast.packedGroup 3 0x1d5c0098389000a041404080e3000200d45fc81b9175900060008be5010e30fa002c003001a01140078001000e024c02080810022002c04380050122022c02f80e4802306e422f808d00a5003e0018093008a01043ab80130016003c01a809717f9003e0008093008a0104005807b0116008a006c001000e024c02280410eae004c0ad800b001a003c621803517fd003e000808717d6025c029400d808a020467f800102020b241638105000e056c00780bf0a221d5c0b480d10516327c0088774800700040018081020a2cac01881b91635000e003800d020a1dfc0388cc901260104001807300ba06f4596400d82b6) (ReplayFast.packedGroup 0 0x9000e024c00180450082))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24143 : (runProg 6 (evenMask 217) (s24143,get4 s24143 0) p24143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h69 h74 h75 h85 h89 h101 h117 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u121 := (R u123 (R u113 (R u89 Z2934 89) 113) 123)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s24143 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4785,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1122 85),Z5895,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2110,(R Z7307 u75 75),Z2110,Z2110⟩,Z3147⟩,⟨⟨(R Z298 u69 69),Z5140,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1340 89),(R Z6260 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2359 48),Z7622,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3434⟩,⟨⟨(R Z586 u10 10),Z5312,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1580 32),Z6672,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2552 113),Z3645⟩,⟨⟨Z894,Z5668,Z894,Z894⟩,⟨Z1828,Z6955,Z1828,Z1828⟩,Z2823,Z3875⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4911,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1170 u21 21),Z6006,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2202,(R Z7396 u75 75),Z2202,Z2202⟩,(R Z3234 u59 59)⟩,⟨⟨Z336,Z5185,Z336,Z336⟩,⟨(R u32 Z1419 32),Z6324,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2403 48),Z3489⟩,⟨⟨(R Z639 u9 9),Z5368,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1632 32),Z6747,(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2646,Z3716⟩,⟨⟨Z936,Z5741,Z936,Z936⟩,⟨Z1924,Z7023,Z1924,Z1924⟩,Z2891,Z4009⟩⟩,⟨⟨⟨Z184,Z5058,Z184,Z184⟩,⟨(R u32 Z1210 32),Z6074,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2255 48),Z7470,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3318⟩,⟨⟨Z372,Z5230,Z372,Z372⟩,⟨Z1476,Z6386,Z1476,Z1476⟩,(R u112 Z2436 112),Z3531⟩,⟨⟨(R u74 Z702 74),Z5413,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1653 96),Z6850,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2679,Z3773⟩,⟨⟨Z989,Z5777,Z989,Z989⟩,⟨(R u101 Z2007 101),Z7082,(R u101 Z2007 101),(R u101 Z2007 101)⟩,(R u123 Z3030 123),Z4389⟩⟩,⟨⟨⟨Z256,Z5083,Z256,Z256⟩,⟨(R u89 Z1281 89),Z6136,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2316 u37 37),Z7538,(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3359⟩,⟨⟨(R u74 Z502 74),Z5269,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1534 32),Z6574,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2476 112),Z3613⟩,⟨⟨(R Z772 u75 75),Z5562,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6918 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u118 (R Z2784 u117 117) 118),Z3847⟩,⟨⟨Z1028,Z5852,Z1028,Z1028⟩,⟨(R u48 Z2047 48),Z7142,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3077 u59 59),Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1127 85),Z5954,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7316 u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z304,Z5146,Z304,Z304⟩,⟨(R u74 Z1353 74),(R Z6278 u75 75),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2363 48),Z7783,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3443⟩,⟨⟨(R u74 Z606 74),Z5334,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1600 96),(R Z6715 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2602 113),Z3658⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5697,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1843,Z6964,Z1843,Z1843⟩,(R Z2835 u117 117),Z3879⟩⟩,⟨⟨⟨Z160,Z4932,Z160,Z160⟩,⟨(R u85 Z1178 85),Z6020,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2217,Z7405,Z2217,Z2217⟩,(R u123 Z3254 123)⟩,⟨⟨Z346,Z5191,Z346,Z346⟩,⟨(R u32 Z1430 32),Z6336,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2407 48),Z3496⟩,⟨⟨Z654,Z5376,Z654,Z654⟩,⟨(R u32 Z1640 32),Z6780,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R (R Z2652 u50 50) u51 51),Z3756⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5745,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z7054 u75 75),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,Z2962,Z4029⟩⟩,⟨⟨⟨Z188,Z5062,Z188,Z188⟩,⟨(R u32 Z1218 32),Z6086,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2269 112),Z7478,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3325⟩,⟨⟨Z379,Z5248,Z379,Z379⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6400,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,(R u48 Z2458 48),Z3538⟩,⟨⟨Z735,Z5459,Z735,Z735⟩,⟨(R u96 Z1657 96),Z6870,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u118 Z2772 118),Z3799⟩,⟨⟨Z1001,Z5785,Z1001,Z1001⟩,⟨(R u101 Z2017 101),Z7091,(R u101 Z2017 101),(R u101 Z2017 101)⟩,(R u123 Z3035 123),Z4449⟩⟩,⟨⟨⟨Z263,Z5100,Z263,Z263⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6148,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u101 Z2329 101),Z7553,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3384⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z5287,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1548 96),Z6588,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2480 112),Z3617⟩,⟨⟨Z777,Z5574,Z777,Z777⟩,⟨Z1799,Z6932,Z1799,Z1799⟩,Z2790,Z3860⟩,⟨⟨Z1040,Z5857,Z1040,Z1040⟩,⟨(R u112 Z2061 112),Z7155,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3104,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z5966 u75 75),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z2159 u10 10),(R Z7331 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3179 u54 54)⟩,⟨⟨Z320,Z5152,Z320,Z320⟩,⟨(R u89 Z1388 89),(R Z6290 u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2377 112),Z7795,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3452⟩,⟨⟨Z621,Z5338,Z621,Z621⟩,⟨(R u96 Z1604 96),Z6724,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u123 (R u113 Z2612 113) 123),Z3680⟩,⟨⟨Z923,Z5707,Z923,Z923⟩,⟨(R Z1866 u98 98),Z6970,(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2840,Z3885⟩⟩,⟨⟨⟨Z172,Z5001,Z172,Z172⟩,⟨(R u85 Z1188 85),(R Z6038 u75 75),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u123 Z2227 123),Z7416,(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z350 u69 69),Z5203,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1444 96),Z6350,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2428 112),Z3505⟩,⟨⟨(R Z668 u69 69),Z5381,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1645 96),Z6792,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2670,Z3761⟩,⟨⟨Z971,Z5751,Z971,Z971⟩,⟨(R u118 (R u101 Z1960 101) 118),(R Z7067 u75 75),(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,Z2984,Z4197⟩⟩,⟨⟨⟨Z192,Z5067,Z192,Z192⟩,⟨(R u96 Z1232 96),(R Z6106 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2279 112),Z7495,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3331⟩,⟨⟨Z404,Z5260,Z404,Z404⟩,⟨(R u32 Z1520 32),Z6424,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2466 48),Z3564⟩,⟨⟨Z739,Z5505,Z739,Z739⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z6887,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,(R u118 Z2776 118),Z3826⟩,⟨⟨Z1014,Z5813,Z1014,Z1014⟩,⟨Z2030,Z7100,Z2030,Z2030⟩,(R u123 Z3045 123),Z4569⟩⟩,⟨⟨⟨Z287,Z5116,Z287,Z287⟩,⟨(R (R Z1328 u10 10) u25 25),Z6165,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u101 Z2338 101),Z7563,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3394⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z5298,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1559 96),Z6630,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2485 112),Z3632⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5603,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u97 97),Z6940,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2797,Z3864⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5865,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u112 Z2071 112),Z7162,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3109,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4902,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5994,Z1148,Z1148⟩,⟨(R Z2183 u98 98),(R Z7382 u75 75),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z326 u3 3),Z5173,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z6300,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,(R u112 Z2388 112),Z3458⟩,⟨⟨Z632,Z5359,Z632,Z632⟩,⟨(R u96 Z1608 96),Z6735,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u123 (R u113 Z2616 113) 123),Z3703⟩,⟨⟨(R Z931 u81 81),Z5720,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z7006,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,(R u118 Z2867 118),Z3981⟩⟩,⟨⟨⟨Z176,Z5053,Z176,Z176⟩,⟨Z1199,Z6048,Z1199,Z1199⟩,⟨(R u48 Z2247 48),Z7455,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z356,Z5217,Z356,Z356⟩,⟨(R u96 Z1451 96),Z6368,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2432 112),Z3512⟩,⟨⟨Z679,Z5406,Z679,Z679⟩,⟨(R u96 Z1649 96),Z6800,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2674,Z3765⟩,⟨⟨(R Z984 u81 81),Z5767,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1999 u37 37),Z7075,(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R Z2993 u121 121),Z4237⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5071,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1241 96),Z6118,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2295,Z7532,Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u74 Z498 74),Z5264,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1530 32),Z6436,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2472 112),Z3574⟩,⟨⟨Z747,Z5543,Z747,Z747⟩,⟨Z1765,Z6895,Z1765,Z1765⟩,(R u118 Z2780 118),Z3830⟩,⟨⟨Z1022,Z5834,Z1022,Z1022⟩,⟨(R u48 Z2039 48),Z7106,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u123 (R Z3049 u121 121) 123),Z4633⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5133,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 (R u74 Z1336 74) 89),(R Z6238 u75 75),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2349 48),Z7604,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5306,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z6650,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2506 113),Z3639⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5646,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1817 u97 97),Z6946,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2819,Z3870⟩,⟨⟨Z1095,Z5871,Z1095,Z1095⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7301 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3121,Z4768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4789,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1124 85),Z5930,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7311 u75 75),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z300,Z5143,Z300,Z300⟩,⟨(R u89 (R u74 Z1341 74) 89),(R Z6266 u75 75),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2360 48),Z7627,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3436⟩,⟨⟨(R Z588 u10 10),Z5317,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1581 32),Z6692,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u118 (R u113 Z2553 113) 118),Z3647⟩,⟨⟨(R Z904 u2 2),Z5669,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u34 Z1831 34),Z6956,(R u34 Z1831 34),(R u34 Z1831 34)⟩,Z2831,Z3876⟩⟩,⟨⟨⟨Z141,Z4916,Z141,Z141⟩,⟨(R Z1172 u21 21),Z6008,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2204,Z7398,Z2204,Z2204⟩,Z3235⟩,⟨⟨Z343,Z5186,Z343,Z343⟩,⟨(R u32 Z1424 32),Z6326,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2404 48),Z3491⟩,⟨⟨(R Z640 u9 9),Z5369,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1633 32),(R Z6764 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2647,Z3735⟩,⟨⟨Z941,Z5742,Z941,Z941⟩,⟨(R u34 Z1937 34),Z7024,(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2946,Z4013⟩⟩,⟨⟨⟨Z185,Z5059,Z185,Z185⟩,⟨(R u32 Z1212 32),Z6075,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2259 48),Z7473,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3319⟩,⟨⟨Z375,Z5236,Z375,Z375⟩,⟨Z1482,Z6388,Z1482,Z1482⟩,(R u112 Z2437 112),Z3533⟩,⟨⟨(R u74 Z715 74),Z5414,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1654 96),Z6852,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2680,Z3774⟩,⟨⟨Z992,Z5778,Z992,Z992⟩,⟨(R u101 Z2014 101),Z7086,(R u101 Z2014 101),(R u101 Z2014 101)⟩,(R u123 Z3031 123),Z4401⟩⟩,⟨⟨⟨Z257,Z5091,Z257,Z257⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6142,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2317 u37 37),Z7546,(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3373⟩,⟨⟨(R u74 Z503 74),Z5272,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1535 32),Z6578,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2477 112),Z3614⟩,⟨⟨(R Z773 u75 75),Z5563,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1796,(R Z6919 u75 75),Z1796,Z1796⟩,(R u118 (R Z2785 u117 117) 118),Z3848⟩,⟨⟨Z1029,Z5853,Z1029,Z1029⟩,⟨(R u48 Z2048 48),Z7144,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3078,Z4705⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4848,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5956,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7317 u75 75),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z308,Z5147,Z308,Z308⟩,⟨Z1360,(R Z6280 u75 75),Z1360,Z1360⟩,⟨(R u48 Z2364 48),Z7784,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3445⟩,⟨⟨(R Z616 u75 75),Z5335,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1601 96),Z6717,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u123 (R u113 Z2603 113) 123),Z3672⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5702,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1851,Z6965,Z1851,Z1851⟩,(R Z2836 u117 117),Z3880⟩⟩,⟨⟨⟨Z161,Z4942,Z161,Z161⟩,⟨(R u85 Z1185 85),Z6028,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u123 Z2218 123),Z7407,(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3261⟩,⟨⟨(R Z347 u69 69),Z5192,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1431 32),Z6340,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2409 48),Z3498⟩,⟨⟨Z660,Z5377,Z660,Z660⟩,⟨(R u32 Z1642 32),Z6786,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2661,Z3758⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5746,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u101 Z1954 101),(R Z7055 u75 75),(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z2965,Z4045⟩⟩,⟨⟨⟨Z189,Z5063,Z189,Z189⟩,⟨(R u32 Z1219 32),Z6089,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2273 112),Z7485,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3326⟩,⟨⟨Z380,Z5253,Z380,Z380⟩,⟨(R u85 Z1507 85),Z6414,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u48 Z2461 48),Z3539⟩,⟨⟨Z736,Z5464,Z736,Z736⟩,⟨(R u96 Z1658 96),Z6871,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u118 Z2773 118),Z3800⟩,⟨⟨Z1005,Z5787,Z1005,Z1005⟩,⟨(R u101 Z2018 101),Z7092,(R u101 Z2018 101),(R u101 Z2018 101)⟩,(R u123 Z3042 123),Z4493⟩⟩,⟨⟨⟨Z267,Z5104,Z267,Z267⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6156,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u101 Z2332 101),Z7554,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3385⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z5288,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1549 96),Z6592,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2482 112),Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5581,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1800,Z6933,Z1800,Z1800⟩,Z2791,Z3861⟩,⟨⟨Z1041,Z5859,Z1041,Z1041⟩,⟨(R u112 Z2064 112),Z7157,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3105,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4862,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1133,Z5970,Z1133,Z1133⟩,⟨(R u74 Z2166 74),(R Z7364 u75 75),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z321 u3 3),Z5156,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u123 (R u89 Z1390 89) 123),(R Z6292 u75 75),(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R u112 Z2378 112),Z7819,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3454⟩,⟨⟨Z622,Z5339,Z622,Z622⟩,⟨(R u96 Z1605 96),Z6725,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2613 113),Z3684⟩,⟨⟨Z927,Z5712,Z927,Z927⟩,⟨Z1869,Z7002,Z1869,Z1869⟩,(R Z2864 u54 54),Z3886⟩⟩,⟨⟨⟨Z173,Z5007,Z173,Z173⟩,⟨(R u85 Z1189 85),Z6042,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u123 Z2229 123),Z7417,(R u123 Z2229 123),(R u123 Z2229 123)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z352 u69 69),Z5204,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1445 96),Z6351,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2429 112),Z3506⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5395,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z6793,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2671,Z3762⟩,⟨⟨Z972,Z5760,Z972,Z972⟩,⟨Z1977,Z7068,Z1977,Z1977⟩,Z2985,Z4217⟩⟩,⟨⟨⟨Z193,Z5068,Z193,Z193⟩,⟨(R u96 Z1235 96),(R Z6108 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2280 112),Z7497,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3333⟩,⟨⟨Z405,Z5261,Z405,Z405⟩,⟨(R u32 Z1521 32),Z6426,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2468 48),Z3566⟩,⟨⟨Z740,Z5508,Z740,Z740⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z6888,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,(R u118 Z2777 118),Z3827⟩,⟨⟨Z1015,Z5815,Z1015,Z1015⟩,⟨(R u48 Z2032 48),Z7101,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u123 (R Z3046 u121 121) 123),Z4601⟩⟩,⟨⟨⟨Z288,Z5122,Z288,Z288⟩,⟨(R (R Z1330 u10 10) u25 25),Z6167,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2339 101),Z7565,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3395⟩,⟨⟨Z518,Z5303,Z518,Z518⟩,⟨(R u32 Z1573 32),Z6632,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2487 112),Z3633⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5616,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1813 u97 97),Z6942,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2801,Z3866⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5867,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2073 112),Z7167,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3114,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4903,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z5996,Z1155,Z1155⟩,⟨Z2189,(R Z7384 u75 75),Z2189,Z2189⟩,(R u118 Z3189 118)⟩,⟨⟨Z331,Z5178,Z331,Z331⟩,⟨Z1413,Z6314,Z1413,Z1413⟩,(R u112 Z2389 112),Z3460⟩,⟨⟨Z633,Z5360,Z633,Z633⟩,⟨(R u32 Z1627 32),Z6741,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2617 113),Z3704⟩,⟨⟨(R Z932 u81 81),Z5727,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z7008,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,(R u118 Z2869 118),Z3993⟩⟩,⟨⟨⟨Z177,Z5055,Z177,Z177⟩,⟨Z1201,Z6050,Z1201,Z1201⟩,⟨(R u48 Z2248 48),Z7457,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z359,Z5224,Z359,Z359⟩,⟨(R u96 Z1452 96),Z6376,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2433 112),Z3514⟩,⟨⟨Z680,Z5408,Z680,Z680⟩,⟨(R u96 Z1650 96),Z6802,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2675,Z3767⟩,⟨⟨(R Z985 u81 81),Z5773,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z2002,Z7076,Z2002,Z2002⟩,(R Z2994 u121 121),Z4249⟩⟩,⟨⟨⟨Z247,Z5072,Z247,Z247⟩,⟨(R u96 Z1242 96),Z6119,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2302,Z7533,Z2302,Z2302⟩,Z3341⟩,⟨⟨(R u74 Z499 74),Z5265,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1531 32),Z6440,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2473 112),Z3575⟩,⟨⟨Z748,Z5547,Z748,Z748⟩,⟨(R (R Z1787 u3 3) u33 33),Z6897,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u118 (R Z2781 u117 117) 118),Z3831⟩,⟨⟨Z1023,Z5836,Z1023,Z1023⟩,⟨(R u48 Z2041 48),Z7138,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u123 (R Z3051 u121 121) 123),Z4645⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5137,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1337 89),(R Z6242 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2350 48),Z7614,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3427⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5308,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z6652,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z3641⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5649,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z6950,Z1818,Z1818⟩,Z2820,Z3871⟩,⟨⟨(R Z1116 u21 21),Z5872,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7303 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3130 u57 57),Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5942,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7313 u75 75),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z302,Z5144,Z302,Z302⟩,⟨(R u89 Z1342 89),(R Z6270 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2361 48),Z7629,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3437⟩,⟨⟨Z590,Z5327,Z590,Z590⟩,⟨(R u32 Z1582 32),Z6700,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u118 (R u113 Z2555 113) 118),Z3649⟩,⟨⟨(R Z905 u50 50),Z5671,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u34 Z1833 34),Z6958,(R u34 Z1833 34),(R u34 Z1833 34)⟩,Z2833,Z3877⟩⟩,⟨⟨⟨Z158,Z4926,Z158,Z158⟩,⟨(R u85 Z1175 85),Z6014,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2207,Z7402,Z2207,Z2207⟩,(R Z3236 u59 59)⟩,⟨⟨Z344,Z5188,Z344,Z344⟩,⟨(R u32 Z1425 32),Z6328,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2405 48),Z3493⟩,⟨⟨(R Z644 u9 9),Z5370,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1636 32),(R Z6765 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2648,Z3739⟩,⟨⟨(R Z958 u51 51),Z5743,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u34 Z1942 34),Z7026,(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2958,Z4017⟩⟩,⟨⟨⟨Z186,Z5060,Z186,Z186⟩,⟨(R u32 Z1215 32),Z6076,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2260 48),Z7475,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3321⟩,⟨⟨Z377,Z5242,Z377,Z377⟩,⟨(R (R Z1487 u21 21) u25 25),Z6392,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,(R u48 Z2456 48),Z3534⟩,⟨⟨Z721,Z5416,Z721,Z721⟩,⟨(R u96 Z1655 96),Z6863,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u49 Z2692 49),Z3793⟩,⟨⟨Z993,Z5779,Z993,Z993⟩,⟨(R u101 Z2015 101),Z7088,(R u101 Z2015 101),(R u101 Z2015 101)⟩,(R u123 Z3032 123),Z4405⟩⟩,⟨⟨⟨Z261,Z5092,Z261,Z261⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6144,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2319 u37 37),Z7548,(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3375⟩,⟨⟨(R u74 Z504 74),Z5276,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1546 96),Z6580,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2478 112),Z3615⟩,⟨⟨Z774,Z5572,Z774,Z774⟩,⟨Z1797,(R Z6926 u75 75),Z1797,Z1797⟩,Z2787,Z3854⟩,⟨⟨Z1036,Z5855,Z1036,Z1036⟩,⟨(R u48 Z2050 48),Z7152,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u123 Z3080 123),Z4717⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4849,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1129 85),Z5958,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2136,(R Z7319 u75 75),Z2136,Z2136⟩,Z3158⟩,⟨⟨Z309,Z5148,Z309,Z309⟩,⟨(R Z1381 u25 25),(R Z6282 u75 75),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2375 112),Z7786,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3446⟩,⟨⟨Z618,Z5336,Z618,Z618⟩,⟨(R u96 Z1602 96),Z6718,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨Z920,Z5704,Z920,Z920⟩,⟨Z1854,Z6967,Z1854,Z1854⟩,(R Z2837 u117 117),Z3881⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4969,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1186 85),Z6030,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u123 Z2223 123),Z7410,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3264⟩,⟨⟨(R Z348 u69 69),Z5197,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1432 32),Z6346,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2410 48),Z3500⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5378,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z6787,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2664,Z3759⟩,⟨⟨Z967,Z5747,Z967,Z967⟩,⟨(R u118 (R u101 Z1958 101) 118),(R Z7062 u75 75),(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,(R (R Z2970 u50 50) u57 57),Z4101⟩⟩,⟨⟨⟨Z190,Z5064,Z190,Z190⟩,⟨(R u32 Z1221 32),Z6090,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2274 112),Z7492,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3327⟩,⟨⟨Z400,Z5258,Z400,Z400⟩,⟨(R u89 (R u85 Z1509 85) 89),Z6416,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,(R u48 Z2462 48),Z3540⟩,⟨⟨Z737,Z5467,Z737,Z737⟩,⟨(R u34 Z1723 34),Z6878,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u118 Z2774 118),Z3823⟩,⟨⟨Z1010,Z5788,Z1010,Z1010⟩,⟨(R u101 Z2019 101),Z7094,(R u101 Z2019 101),(R u101 Z2019 101)⟩,(R u123 Z3043 123),Z4509⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5105,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1307,Z6158,Z1307,Z1307⟩,⟨(R u101 Z2335 101),Z7556,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3392⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5291,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1556 96),Z6598,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2483 112),Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5586,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1809,Z6937,Z1809,Z1809⟩,Z2795,Z3862⟩,⟨⟨(R u85 Z1070 85),Z5863,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2065 112),Z7159,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3107,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4867,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,Z5974,Z1138,Z1138⟩,⟨(R u74 Z2169 74),(R Z7366 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3181⟩,⟨⟨(R Z322 u3 3),Z5160,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 Z1397 89),Z6294,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2385 112),Z7820,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3455⟩,⟨⟨Z627,Z5348,Z627,Z627⟩,⟨(R u96 Z1606 96),Z6728,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2614 113),Z3697⟩,⟨⟨Z928,Z5713,Z928,Z928⟩,⟨(R Z1870 u98 98),Z7003,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2865,Z3973⟩⟩,⟨⟨⟨Z174,Z5015,Z174,Z174⟩,⟨(R u85 Z1190 85),Z6044,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2237 u75 75),Z7419,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z353,Z5205,Z353,Z353⟩,⟨(R u96 Z1446 96),Z6352,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2430 112),Z3508⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5403,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1647 96),Z6797,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2672,Z3763⟩,⟨⟨Z979,Z5764,Z979,Z979⟩,⟨Z1996,Z7069,Z1996,Z1996⟩,Z2987,Z4221⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5069,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1236 96),Z6110,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2281 112),Z7498,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3335⟩,⟨⟨(R u74 Z496 74),Z5262,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1522 32),Z6428,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2469 48),Z3569⟩,⟨⟨Z741,Z5531,Z741,Z741⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6892,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,(R u118 Z2778 118),Z3828⟩,⟨⟨Z1018,Z5816,Z1018,Z1018⟩,⟨(R u48 Z2035 48),Z7103,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u123 (R Z3047 u121 121) 123),Z4617⟩⟩,⟨⟨⟨Z289,Z5127,Z289,Z289⟩,⟨(R (R Z1331 u10 10) u25 25),Z6168,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u101 Z2341 101),Z7601,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3397⟩,⟨⟨Z519,Z5304,Z519,Z519⟩,⟨(R u32 Z1574 32),Z6640,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u49 Z2501 49),Z3635⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5624,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1814 u97 97),Z6943,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2807,Z3868⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5869,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2076 112),Z7171,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z4762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4904,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z6002,Z1167,Z1167⟩,⟨Z2193,(R Z7385 u75 75),Z2193,Z2193⟩,Z3207⟩,⟨⟨Z332,Z5183,Z332,Z332⟩,⟨(R u32 Z1414 32),Z6316,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2390 112),Z3465⟩,⟨⟨Z634,Z5362,Z634,Z634⟩,⟨(R u32 Z1628 32),Z6742,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2628,Z3706⟩,⟨⟨(R Z933 u81 81),Z5733,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z7016,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,(R u118 Z2870 118),Z3997⟩⟩,⟨⟨⟨Z179,Z5056,Z179,Z179⟩,⟨(R u32 Z1206 32),Z6066,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2249 48),Z7460,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z365,Z5225,Z365,Z365⟩,⟨(R u96 Z1457 96),Z6378,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2434 112),Z3527⟩,⟨⟨(R Z694 u10 10),Z5409,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1651 96),Z6805,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2676,Z3769⟩,⟨⟨(R Z986 u81 81),Z5774,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u101 Z2004 101),Z7078,(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R Z2995 u121 121),Z4293⟩⟩,⟨⟨⟨Z249,Z5077,Z249,Z249⟩,⟨(R u96 Z1245 96),Z6120,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2305,Z7535,Z2305,Z2305⟩,Z3351⟩,⟨⟨(R u74 Z500 74),Z5266,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1532 32),Z6446,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2474 112),Z3577⟩,⟨⟨Z749,Z5548,Z749,Z749⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6898,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u118 (R Z2782 u117 117) 118),Z3832⟩,⟨⟨Z1025,Z5837,Z1025,Z1025⟩,⟨(R u48 Z2044 48),Z7139,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3052,Z4693⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5138,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1338 89),(R Z6244 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2351 48),Z7617,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3432⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5309,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z6660,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 (R u113 Z2549 113) 118),Z3642⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5651,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u34 Z1821 34),Z6952,(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2821,Z3873⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z5879,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7304 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3131 u57 57),Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z4828,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1126 85),Z5943,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7314 u75 75),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R Z3155 u117 117)⟩,⟨⟨Z303,Z5145,Z303,Z303⟩,⟨(R u89 (R u74 Z1343 74) 89),(R Z6272 u75 75),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2362 48),Z7631,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩,⟨⟨(R Z591 u10 10),Z5330,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1599 96),Z6708,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2557 113),Z3651⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5692,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u34 Z1834 34),Z6962,(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R Z2834 u117 117),Z3878⟩⟩,⟨⟨⟨Z159,Z4927,Z159,Z159⟩,⟨(R u85 Z1177 85),Z6018,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2211,Z7404,Z2211,Z2211⟩,(R u123 Z3248 123)⟩,⟨⟨Z345,Z5189,Z345,Z345⟩,⟨(R u32 Z1426 32),Z6334,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2406 48),Z3495⟩,⟨⟨Z648,Z5374,Z648,Z648⟩,⟨(R u32 Z1638 32),Z6779,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R (R Z2651 u50 50) u51 51),Z3741⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5744,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1948 u37 37) u54 54),Z7035,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,Z2959,Z4025⟩⟩,⟨⟨⟨Z187,Z5061,Z187,Z187⟩,⟨(R u32 Z1216 32),Z6078,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2261 48),Z7476,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3323⟩,⟨⟨Z378,Z5247,Z378,Z378⟩,⟨(R u89 (R u85 Z1497 85) 89),Z6398,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,(R u48 Z2457 48),Z3536⟩,⟨⟨Z724,Z5417,Z724,Z724⟩,⟨(R u96 Z1656 96),Z6865,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u118 Z2771 118),Z3794⟩,⟨⟨Z999,Z5784,Z999,Z999⟩,⟨(R u101 Z2016 101),Z7089,(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R u123 Z3034 123),Z4417⟩⟩,⟨⟨⟨Z262,Z5097,Z262,Z262⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6146,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u101 Z2326 101),Z7551,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3382⟩,⟨⟨(R u74 Z505 74),Z5280,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1547 96),Z6586,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2479 112),Z3616⟩,⟨⟨(R Z775 u75 75),Z5573,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1798,(R Z6929 u75 75),Z1798,Z1798⟩,Z2789,Z3859⟩,⟨⟨Z1037,Z5856,Z1037,Z1037⟩,⟨(R u112 Z2058 112),Z7154,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u123 Z3087 123),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4854,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5960,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u34 Z2144 34),(R Z7328 u75 75),(R u34 Z2144 34),(R u34 Z2144 34)⟩,Z3164⟩,⟨⟨Z310,Z5151,Z310,Z310⟩,⟨(R (R Z1382 u25 25) u59 59),(R Z6284 u75 75),(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨(R u112 Z2376 112),Z7793,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3447⟩,⟨⟨Z620,Z5337,Z620,Z620⟩,⟨(R u96 Z1603 96),Z6722,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2605 113),Z3679⟩,⟨⟨Z921,Z5706,Z921,Z921⟩,⟨(R Z1865 u98 98),Z6968,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R Z2839 u117 117),Z3884⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4992,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1187 85),Z6032,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2226,Z7414,Z2226,Z2226⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z349 u69 69),Z5198,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1440 96),Z6349,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2411 48),Z3501⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5380,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),Z6789,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2669,Z3760⟩,⟨⟨Z968,Z5749,Z968,Z968⟩,⟨(R u101 Z1959 101),(R Z7065 u75 75),(R u101 Z1959 101),(R u101 Z1959 101)⟩,(R (R Z2971 u50 50) u57 57),Z4169⟩⟩,⟨⟨⟨Z191,Z5065,Z191,Z191⟩,⟨(R u96 Z1229 96),Z6092,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2275 112),Z7494,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3328⟩,⟨⟨Z403,Z5259,Z403,Z403⟩,⟨(R u89 (R u85 Z1510 85) 89),Z6422,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,(R u48 Z2465 48),Z3542⟩,⟨⟨Z738,Z5470,Z738,Z738⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z6880,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,(R u118 Z2775 118),Z3825⟩,⟨⟨Z1011,Z5801,Z1011,Z1011⟩,⟨Z2028,Z7098,Z2028,Z2028⟩,(R u123 Z3044 123),Z4533⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5110,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1322,Z6160,Z1322,Z1322⟩,⟨(R u101 Z2336 101),Z7561,(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3393⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z5293,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1557 96),Z6600,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2484 112),Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5597,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1810,Z6939,Z1810,Z1810⟩,Z2796,Z3863⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5864,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2067 112),Z7160,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108,Z4755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4900,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1140 118),Z5978,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u74 Z2172 74),(R Z7369 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z323 u3 3),Z5167,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z6298,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨(R u112 Z2387 112),Z7839,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3456⟩,⟨⟨Z628,Z5353,Z628,Z628⟩,⟨(R u96 Z1607 96),Z6734,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u123 (R u113 Z2615 113) 123),Z3699⟩,⟨⟨(R Z930 u81 81),Z5714,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u101 Z1899 101),Z7005,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2866 u54 54),Z3977⟩⟩,⟨⟨⟨Z175,Z5020,Z175,Z175⟩,⟨Z1193,Z6046,Z1193,Z1193⟩,⟨(R u48 Z2243 48),Z7422,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z354,Z5211,Z354,Z354⟩,⟨(R u96 Z1450 96),Z6366,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2431 112),Z3510⟩,⟨⟨Z671,Z5404,Z671,Z671⟩,⟨(R u96 Z1648 96),Z6799,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2673,Z3764⟩,⟨⟨Z980,Z5766,Z980,Z980⟩,⟨Z1997,Z7073,Z1997,Z1997⟩,Z2988,Z4233⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5070,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1238 96),Z6114,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2286 112),Z7500,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3337⟩,⟨⟨(R u74 Z497 74),Z5263,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1523 32),Z6434,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2471 48),Z3572⟩,⟨⟨Z742,Z5537,Z742,Z742⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z6894,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,(R u118 Z2779 118),Z3829⟩,⟨⟨Z1019,Z5832,Z1019,Z1019⟩,⟨(R u48 Z2038 48),Z7104,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u123 (R Z3048 u121 121) 123),Z4629⟩⟩,⟨⟨⟨Z293,Z5128,Z293,Z293⟩,⟨(R u89 Z1335 89),(R Z6234 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2344,Z7602,Z2344,Z2344⟩,Z3399⟩,⟨⟨Z531,Z5305,Z531,Z531⟩,⟨(R u32 Z1575 32),Z6644,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3637⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5643,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1815 u97 97),Z6945,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2810 u51 51),Z3869⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5870,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,(R Z7294 u75 75),Z2083,Z2083⟩,Z3120,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4910,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u21 21),Z6004,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2198,(R Z7387 u75 75),Z2198,Z2198⟩,Z3211⟩,⟨⟨Z333,Z5184,Z333,Z333⟩,⟨(R u32 Z1418 32),Z6322,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2402 48),Z3488⟩,⟨⟨Z638,Z5363,Z638,Z638⟩,⟨(R u32 Z1629 32),Z6745,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2645,Z3708⟩,⟨⟨(R Z934 u81 81),Z5738,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z7019,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,(R u118 Z2878 118),Z4005⟩⟩,⟨⟨⟨Z183,Z5057,Z183,Z183⟩,⟨(R u32 Z1209 32),Z6073,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2254 48),Z7468,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3317⟩,⟨⟨Z366,Z5227,Z366,Z366⟩,⟨Z1466,Z6380,Z1466,Z1466⟩,(R u112 Z2435 112),Z3528⟩,⟨⟨(R Z697 u10 10),Z5412,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),Z6817,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2677,Z3771⟩,⟨⟨(R Z988 u81 81),Z5775,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u101 Z2006 101),Z7081,(R u101 Z2006 101),(R u101 Z2006 101)⟩,(R Z2997 u121 121),Z4349⟩⟩,⟨⟨⟨Z251,Z5078,Z251,Z251⟩,⟨(R u96 Z1247 96),Z6134,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2314,Z7536,Z2314,Z2314⟩,Z3352⟩,⟨⟨(R u74 Z501 74),Z5267,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1533 32),Z6448,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2475 112),Z3591⟩,⟨⟨(R Z771 u75 75),Z5550,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6900,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u118 (R Z2783 u117 117) 118),Z3842⟩,⟨⟨Z1027,Z5849,Z1027,Z1027⟩,⟨(R u48 Z2045 48),Z7141,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3075 u59 59),Z4697⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5139,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R Z6258 u75 75),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2352 48),Z7620,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3433⟩,⟨⟨Z565,Z5311,Z565,Z565⟩,⟨(R u32 Z1579 32),Z6664,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2550 113),Z3644⟩,⟨⟨Z883,Z5658,Z883,Z883⟩,⟨(R u34 Z1822 34),Z6953,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2822,Z3874⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z5891 u75 75),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7306 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3141,Z4779⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24143 ok24143)
